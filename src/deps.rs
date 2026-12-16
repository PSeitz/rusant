use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use ra_ap_syntax::SmolStr;
use rustc_hash::FxHashMap;

use crate::index::canonicalize_or_keep;

#[derive(Debug, Clone)]
pub enum CrateSource {
    Registry(String),
    Git(String, String),
    Path(PathBuf),
}

#[derive(Default)]
pub struct ExternalCrateCatalog {
    sources: FxHashMap<SmolStr, Vec<CrateSource>>,
    crate_to_package: FxHashMap<SmolStr, String>,
    cargo_home: Option<PathBuf>,
    sysroot_library: Option<Option<PathBuf>>,
}

impl ExternalCrateCatalog {
    pub fn build(cargo_locks: &[PathBuf]) -> Self {
        let cargo_home = std::env::var("CARGO_HOME")
            .ok()
            .filter(|s| !s.is_empty())
            .map(PathBuf::from)
            .or_else(|| Some(PathBuf::from(std::env::var("HOME").ok()?).join(".cargo")));
        let mut catalog = Self {
            cargo_home,
            ..Default::default()
        };
        for lock in cargo_locks {
            if let Some(tbl) = read_toml(lock) {
                catalog.parse_cargo_lock(&tbl);
            }
        }
        catalog
    }

    pub fn has_crate(&self, crate_ident: &str) -> bool {
        matches!(crate_ident, "std" | "core" | "alloc")
            || self.sources.contains_key(crate_ident)
            || self.crate_to_package.contains_key(crate_ident)
    }

    pub fn crate_for_path(&mut self, canon_file: &Path) -> Option<String> {
        if let Some(sysroot) = self.sysroot_library_dir() {
            let canon_sysroot = canonicalize_or_keep(&sysroot);
            if let Ok(rel) = canon_file.strip_prefix(&canon_sysroot) {
                return match rel.components().next()?.as_os_str().to_str()? {
                    first @ ("std" | "core" | "alloc") => Some(first.to_string()),
                    "stdarch" => Some("core".to_string()),
                    _ => None,
                };
            }
        }
        let manifest = canon_file
            .ancestors()
            .skip(1)
            .map(|d| d.join("Cargo.toml"))
            .find(|p| p.is_file())?;
        let crate_ident = read_package_name(&manifest)?.replace('-', "_");
        if !self.has_crate(&crate_ident) {
            return None;
        }
        let canon_dir = canonicalize_or_keep(&self.crate_dir(&crate_ident)?);
        canon_file.starts_with(&canon_dir).then_some(crate_ident)
    }

    pub fn crate_dir(&mut self, crate_ident: &str) -> Option<PathBuf> {
        if matches!(crate_ident, "std" | "core" | "alloc") {
            let dir = self.sysroot_library_dir()?.join(crate_ident);
            return dir.is_dir().then_some(dir);
        }
        let cargo_home = self.cargo_home.as_deref();
        let pkg = self.crate_to_package.get(crate_ident).map(String::as_str);
        if let Some(found) = self
            .sources
            .get(crate_ident)
            .into_iter()
            .flatten()
            .rev()
            .find_map(|src| match src {
                CrateSource::Path(p) => p.is_dir().then(|| p.clone()),
                CrateSource::Registry(ver) => {
                    let target = format!("{}-{ver}", pkg?);
                    registry_roots(cargo_home?)
                        .map(|d| d.join(&target))
                        .find(|p| p.is_dir())
                }
                CrateSource::Git(repo, rev) => find_git_checkout_dir(cargo_home?, pkg?, repo, rev),
            })
        {
            return Some(found);
        }
        find_newest_registry_dir(cargo_home?, pkg?)
    }

    fn sysroot_library_dir(&mut self) -> Option<PathBuf> {
        self.sysroot_library
            .get_or_insert_with(|| {
                let out = Command::new("rustc")
                    .args(["--print", "sysroot"])
                    .output()
                    .ok()
                    .filter(|o| o.status.success())?;
                let lib = PathBuf::from(String::from_utf8_lossy(&out.stdout).trim())
                    .join("lib/rustlib/src/rust/library");
                lib.is_dir().then_some(lib)
            })
            .clone()
    }

    fn parse_cargo_lock(&mut self, tbl: &toml::Table) {
        for pkg in tbl
            .get("package")
            .and_then(toml::Value::as_array)
            .into_iter()
            .flatten()
        {
            let (Some(name), Some(version), Some(src)) = (
                pkg.get("name").and_then(toml::Value::as_str),
                pkg.get("version").and_then(toml::Value::as_str),
                pkg.get("source").and_then(toml::Value::as_str),
            ) else {
                continue;
            };
            let entry = if src.starts_with("registry+") {
                Some(CrateSource::Registry(version.to_string()))
            } else if let Some((url, rev)) =
                src.strip_prefix("git+").and_then(|r| r.rsplit_once('#'))
            {
                let repo = url
                    .split('?')
                    .next()
                    .unwrap_or(url)
                    .trim_end_matches('/')
                    .trim_end_matches(".git")
                    .rsplit('/')
                    .next()
                    .unwrap_or("");
                let rev_prefix: String = rev.chars().take(7).collect();
                (!repo.is_empty() && !rev_prefix.is_empty())
                    .then(|| CrateSource::Git(repo.to_string(), rev_prefix))
            } else {
                None
            };
            if let Some(cs) = entry {
                let ident = SmolStr::new(name.replace('-', "_"));
                self.crate_to_package
                    .entry(ident.clone())
                    .or_insert_with(|| name.to_string());
                self.sources.entry(ident).or_default().push(cs);
            }
        }
    }

    pub fn register_manifest(
        &mut self,
        crate_dir: &Path,
    ) -> (Option<String>, FxHashMap<SmolStr, SmolStr>) {
        let mut aliases = FxHashMap::default();
        let Some(tbl) = read_toml(&crate_dir.join("Cargo.toml")) else {
            return (None, aliases);
        };
        let containers = [
            Some(&tbl),
            tbl.get("workspace").and_then(toml::Value::as_table),
        ]
        .into_iter()
        .flatten()
        .chain(
            tbl.get("target")
                .and_then(toml::Value::as_table)
                .into_iter()
                .flat_map(|t| t.values().filter_map(toml::Value::as_table)),
        );
        for c in containers {
            for sec in ["dependencies", "dev-dependencies", "build-dependencies"] {
                for (key, spec) in c
                    .get(sec)
                    .and_then(toml::Value::as_table)
                    .into_iter()
                    .flatten()
                {
                    let alias_ident = SmolStr::new(key.replace('-', "_"));
                    let pkg_name = spec
                        .get("package")
                        .and_then(toml::Value::as_str)
                        .unwrap_or(key);
                    let pkg_ident = SmolStr::new(pkg_name.replace('-', "_"));
                    if pkg_ident != alias_ident {
                        aliases.insert(alias_ident.clone(), pkg_ident.clone());
                    }
                    self.crate_to_package
                        .entry(pkg_ident.clone())
                        .or_insert_with(|| pkg_name.to_string());
                    if let Some(resolved) = spec
                        .get("path")
                        .and_then(toml::Value::as_str)
                        .map(|pv| crate_dir.join(pv))
                        .filter(|p| p.is_dir())
                    {
                        for id in [pkg_ident, alias_ident] {
                            self.sources
                                .entry(id)
                                .or_default()
                                .push(CrateSource::Path(resolved.clone()));
                        }
                    }
                }
            }
        }
        let pkg_name = table_package_name(&tbl);
        (pkg_name, aliases)
    }
}

fn dir_paths(dir: &Path) -> impl Iterator<Item = PathBuf> + use<> {
    fs::read_dir(dir)
        .ok()
        .into_iter()
        .flatten()
        .flatten()
        .map(|e| e.path())
}

fn registry_roots(cargo_home: &Path) -> impl Iterator<Item = PathBuf> + use<> {
    dir_paths(&cargo_home.join("registry/src"))
}

fn find_newest_registry_dir(cargo_home: &Path, pkg_name: &str) -> Option<PathBuf> {
    let prefix = format!("{pkg_name}-");
    registry_roots(cargo_home)
        .flat_map(|reg| dir_paths(&reg))
        .filter_map(|path| {
            let ver: Vec<u32> = {
                let rest = path
                    .is_dir()
                    .then(|| path.file_name()?.to_str()?.strip_prefix(&prefix))??;
                if !rest.as_bytes().first()?.is_ascii_digit() {
                    return None;
                }
                rest.split(|c: char| !c.is_ascii_digit())
                    .filter_map(|p| p.parse().ok())
                    .collect()
            };
            Some((ver, path))
        })
        .max_by(|a, b| a.0.cmp(&b.0))
        .map(|(_, p)| p)
}

fn find_git_checkout_dir(
    cargo_home: &Path,
    pkg_name: &str,
    repo_hint: &str,
    rev_prefix: &str,
) -> Option<PathBuf> {
    let prefix = format!("{repo_hint}-");
    let rev_dir = dir_paths(&cargo_home.join("git/checkouts"))
        .filter(|co| {
            co.file_name()
                .is_some_and(|n| n.to_string_lossy().starts_with(&prefix))
        })
        .map(|co| co.join(rev_prefix))
        .find(|d| d.is_dir())?;
    let has_pkg = |d: &Path| read_package_name(&d.join("Cargo.toml")).as_deref() == Some(pkg_name);
    if has_pkg(&rev_dir) {
        return Some(rev_dir);
    }
    dir_paths(&rev_dir)
        .find(|p| p.is_dir() && has_pkg(p))
        .or(Some(rev_dir))
}

fn read_toml(toml_path: &Path) -> Option<toml::Table> {
    fs::read_to_string(toml_path).ok()?.parse().ok()
}

fn table_package_name(tbl: &toml::Table) -> Option<String> {
    tbl.get("package")?
        .get("name")?
        .as_str()
        .map(str::to_string)
}

pub fn manifest_has_workspace(manifest: &Path) -> bool {
    read_toml(manifest).is_some_and(|t| t.contains_key("workspace"))
}

fn read_package_name(toml_path: &Path) -> Option<String> {
    table_package_name(&read_toml(toml_path)?)
}
