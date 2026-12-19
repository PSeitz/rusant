use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;

use ra_ap_syntax::SmolStr;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::fs::{FileSystem, OsFileSystem};

#[derive(Debug, Clone)]
pub enum CrateSource {
    Registry(String),
    Git(String, String),
    Path(PathBuf),
}

pub struct ManifestInfo {
    pub package_name: Option<String>,
    pub lib_name: Option<String>,
    pub extern_aliases: FxHashMap<SmolStr, SmolStr>,
    pub direct_deps: FxHashSet<SmolStr>,
}

pub struct ExternalCrateCatalog {
    fs: Arc<dyn FileSystem>,
    sources: FxHashMap<SmolStr, Vec<CrateSource>>,
    crate_to_package: FxHashMap<SmolStr, String>,
    workspace_dep_packages: FxHashMap<SmolStr, SmolStr>,
    cargo_home: Option<PathBuf>,
    sysroot_library: Option<Option<PathBuf>>,
}

impl Default for ExternalCrateCatalog {
    fn default() -> Self {
        Self {
            fs: Arc::new(OsFileSystem),
            sources: FxHashMap::default(),
            crate_to_package: FxHashMap::default(),
            workspace_dep_packages: FxHashMap::default(),
            cargo_home: None,
            sysroot_library: None,
        }
    }
}

impl ExternalCrateCatalog {
    pub fn build(cargo_locks: &[PathBuf], fs: Arc<dyn FileSystem>) -> Self {
        let cargo_home = std::env::var("CARGO_HOME")
            .ok()
            .filter(|s| !s.is_empty())
            .map(PathBuf::from)
            .or_else(|| {
                std::env::var("HOME")
                    .or_else(|_| std::env::var("USERPROFILE"))
                    .ok()
                    .filter(|s| !s.is_empty())
                    .map(|h| PathBuf::from(h).join(".cargo"))
            });
        let mut catalog = Self {
            fs,
            cargo_home,
            ..Default::default()
        };
        for lock in cargo_locks {
            if let Some(tbl) = read_toml(catalog.fs.as_ref(), lock) {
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
        if let Some(sysroot) = self.sysroot_library_dir()
            && let Ok(rel) = canon_file.strip_prefix(&sysroot)
        {
            return match rel.components().next()?.as_os_str().to_str()? {
                first @ ("std" | "core" | "alloc") => Some(first.to_string()),
                "stdarch" => Some("core".to_string()),
                _ => None,
            };
        }
        let manifest = canon_file
            .ancestors()
            .skip(1)
            .map(|d| d.join("Cargo.toml"))
            .find(|p| self.fs.is_file(p))?;
        let crate_ident = read_package_name(self.fs.as_ref(), &manifest)?.replace('-', "_");
        if !self.has_crate(&crate_ident) {
            return None;
        }
        let dir = self.crate_dir(&crate_ident)?;
        let canon_dir = self.fs.canonicalize(&dir);
        canon_file.starts_with(&canon_dir).then_some(crate_ident)
    }

    pub fn crate_dir(&mut self, crate_ident: &str) -> Option<PathBuf> {
        if matches!(crate_ident, "std" | "core" | "alloc") {
            let dir = self.sysroot_library_dir()?.join(crate_ident);
            return self.fs.is_dir(&dir).then_some(dir);
        }
        let cargo_home = self.cargo_home.as_deref();
        let pkg = self.crate_to_package.get(crate_ident).map(String::as_str);
        let fs = self.fs.as_ref();
        if let Some(found) = self
            .sources
            .get(crate_ident)
            .into_iter()
            .flatten()
            .rev()
            .find_map(|src| match src {
                CrateSource::Path(p) => fs.is_dir(p).then(|| p.clone()),
                CrateSource::Registry(dir_name) => registry_src_dirs(fs, cargo_home?)
                    .into_iter()
                    .map(|d| d.join(dir_name))
                    .find(|p| fs.is_dir(p)),
                CrateSource::Git(repo, rev) => {
                    find_git_checkout_dir(fs, cargo_home?, pkg?, repo, rev)
                }
            })
        {
            return Some(found);
        }
        find_newest_registry_dir(fs, cargo_home?, pkg?)
    }

    pub fn has_rust_src(&mut self) -> bool {
        self.sysroot_library_dir().is_some()
    }

    fn sysroot_library_dir(&mut self) -> Option<PathBuf> {
        let fs = Arc::clone(&self.fs);
        self.sysroot_library
            .get_or_insert_with(|| find_sysroot_library_dir(fs.as_ref()))
            .clone()
    }

    fn parse_cargo_lock(&mut self, tbl: &toml::Table) {
        for pkg in tbl
            .get("package")
            .and_then(toml::Value::as_array)
            .into_iter()
            .flatten()
        {
            let field = |k| pkg.get(k)?.as_str();
            let (Some(name), Some(version), Some(src)) =
                (field("name"), field("version"), field("source"))
            else {
                continue;
            };
            let Some(cs) = (if src.starts_with("registry+") {
                Some(CrateSource::Registry(format!("{name}-{version}")))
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
            }) else {
                continue;
            };
            let ident = SmolStr::new(name.replace('-', "_"));
            self.crate_to_package
                .entry(ident.clone())
                .or_insert_with(|| name.to_string());
            self.sources.entry(ident).or_default().push(cs);
        }
    }

    pub fn register_manifest(&mut self, crate_dir: &Path) -> ManifestInfo {
        let mut info = ManifestInfo {
            package_name: None,
            lib_name: None,
            extern_aliases: FxHashMap::default(),
            direct_deps: FxHashSet::default(),
        };
        let Some(tbl) = read_toml(self.fs.as_ref(), &crate_dir.join("Cargo.toml")) else {
            return info;
        };
        info.package_name = package_name_from_toml(&tbl);
        info.lib_name = tbl
            .get("lib")
            .and_then(toml::Value::as_table)
            .and_then(|t| t.get("name"))
            .and_then(toml::Value::as_str)
            .map(str::to_string);

        if let Some(ws_deps) = tbl
            .get("workspace")
            .and_then(toml::Value::as_table)
            .and_then(|w| w.get("dependencies"))
            .and_then(toml::Value::as_table)
        {
            for (key, spec) in ws_deps {
                let alias_ident = SmolStr::new(key.replace('-', "_"));
                let pkg_name = spec
                    .get("package")
                    .and_then(toml::Value::as_str)
                    .unwrap_or(key);
                let pkg_ident = SmolStr::new(pkg_name.replace('-', "_"));
                self.workspace_dep_packages
                    .insert(alias_ident, pkg_ident.clone());
                self.register_dep_spec(crate_dir, pkg_name, pkg_ident, spec);
            }
        }

        let pkg_containers = std::iter::once(&tbl).chain(
            tbl.get("target")
                .and_then(toml::Value::as_table)
                .into_iter()
                .flat_map(|t| t.values().filter_map(toml::Value::as_table)),
        );
        for c in pkg_containers {
            for (key, spec) in ["dependencies", "dev-dependencies", "build-dependencies"]
                .into_iter()
                .filter_map(|s| c.get(s)?.as_table())
                .flatten()
            {
                let alias_ident = SmolStr::new(key.replace('-', "_"));
                let explicit_pkg = spec.get("package").and_then(toml::Value::as_str);
                let pkg_ident = if let Some(pkg) = explicit_pkg {
                    SmolStr::new(pkg.replace('-', "_"))
                } else if spec.get("workspace").and_then(toml::Value::as_bool) == Some(true) {
                    self.workspace_dep_packages
                        .get(&alias_ident)
                        .cloned()
                        .unwrap_or_else(|| alias_ident.clone())
                } else {
                    alias_ident.clone()
                };
                if pkg_ident != alias_ident {
                    info.extern_aliases
                        .insert(alias_ident.clone(), pkg_ident.clone());
                }
                info.direct_deps.insert(pkg_ident.clone());
                info.direct_deps.insert(alias_ident);
                self.register_dep_spec(crate_dir, explicit_pkg.unwrap_or(key), pkg_ident, spec);
            }
        }
        info
    }

    fn register_dep_spec(
        &mut self,
        crate_dir: &Path,
        pkg_name: &str,
        pkg_ident: SmolStr,
        spec: &toml::Value,
    ) {
        self.crate_to_package
            .entry(pkg_ident.clone())
            .or_insert_with(|| pkg_name.to_string());
        if let Some(resolved) = spec
            .get("path")
            .and_then(toml::Value::as_str)
            .map(|pv| self.fs.canonicalize(&crate_dir.join(pv)))
            .filter(|p| self.fs.is_dir(p))
        {
            self.sources
                .entry(pkg_ident)
                .or_default()
                .push(CrateSource::Path(resolved));
        }
    }
}

fn registry_src_dirs(fs: &dyn FileSystem, cargo_home: &Path) -> Vec<PathBuf> {
    fs.list_dir(&cargo_home.join("registry/src"))
}

fn find_newest_registry_dir(
    fs: &dyn FileSystem,
    cargo_home: &Path,
    pkg_name: &str,
) -> Option<PathBuf> {
    let prefix = format!("{pkg_name}-");
    registry_src_dirs(fs, cargo_home)
        .into_iter()
        .flat_map(|reg| fs.list_dir(&reg))
        .filter_map(|path| {
            let rest = fs
                .is_dir(&path)
                .then(|| path.file_name()?.to_str()?.strip_prefix(&prefix))??;
            let ver: Vec<u32> = rest.as_bytes().first()?.is_ascii_digit().then(|| {
                rest.split(|c: char| !c.is_ascii_digit())
                    .filter_map(|p| p.parse().ok())
                    .collect()
            })?;
            Some((ver, path))
        })
        .max_by(|a, b| a.0.cmp(&b.0))
        .map(|(_, p)| p)
}

fn find_git_checkout_dir(
    fs: &dyn FileSystem,
    cargo_home: &Path,
    pkg_name: &str,
    repo_hint: &str,
    rev_prefix: &str,
) -> Option<PathBuf> {
    let prefix = format!("{repo_hint}-");
    let rev_dir = fs
        .list_dir(&cargo_home.join("git/checkouts"))
        .into_iter()
        .filter(|co| {
            co.file_name()
                .is_some_and(|n| n.to_string_lossy().starts_with(&prefix))
        })
        .map(|co| co.join(rev_prefix))
        .find(|d| fs.is_dir(d))?;
    let has_pkg =
        |d: &Path| read_package_name(fs, &d.join("Cargo.toml")).as_deref() == Some(pkg_name);
    if has_pkg(&rev_dir) {
        return Some(rev_dir);
    }
    fs.list_dir(&rev_dir)
        .into_iter()
        .find(|p| fs.is_dir(p) && has_pkg(p))
        .or(Some(rev_dir))
}

pub fn find_sysroot_library_dir(fs: &dyn FileSystem) -> Option<PathBuf> {
    let out = Command::new("rustc")
        .args(["--print", "sysroot"])
        .output()
        .ok()
        .filter(|o| o.status.success())?;
    let lib = PathBuf::from(String::from_utf8_lossy(&out.stdout).trim())
        .join("lib/rustlib/src/rust/library");
    fs.is_dir(&lib).then(|| fs.canonicalize(&lib))
}

fn read_toml(fs: &dyn FileSystem, toml_path: &Path) -> Option<toml::Table> {
    fs.read_to_string(toml_path).ok()?.parse().ok()
}

fn package_name_from_toml(tbl: &toml::Table) -> Option<String> {
    tbl.get("package")?
        .get("name")?
        .as_str()
        .map(str::to_string)
}

pub fn manifest_has_workspace(fs: &dyn FileSystem, manifest: &Path) -> bool {
    read_toml(fs, manifest).is_some_and(|t| t.contains_key("workspace"))
}

fn read_package_name(fs: &dyn FileSystem, toml_path: &Path) -> Option<String> {
    package_name_from_toml(&read_toml(fs, toml_path)?)
}
