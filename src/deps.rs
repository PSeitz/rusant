use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use ra_ap_syntax::SmolStr;
use rustc_hash::FxHashMap;
use serde::Deserialize;

#[derive(Debug, Clone)]
pub enum CrateSource {
    Registry {
        pkg_name: String,
        version: String,
    },
    Git {
        pkg_name: String,
        repo_hint: String,
        rev_prefix: String,
    },
    Path(PathBuf),
}

#[derive(Deserialize)]
struct CargoLock {
    #[serde(default)]
    package: Vec<LockPackage>,
}

#[derive(Deserialize)]
struct LockPackage {
    name: String,
    version: String,
    source: Option<String>,
}

#[derive(Deserialize, Default)]
struct CargoManifest {
    package: Option<ManifestPackage>,
    #[serde(flatten)]
    deps: DepTables,
    #[serde(default)]
    target: FxHashMap<String, DepTables>,
    workspace: Option<DepTables>,
}

#[derive(Deserialize)]
struct ManifestPackage {
    name: String,
}

#[derive(Deserialize, Default)]
struct DepTables {
    #[serde(default)]
    dependencies: FxHashMap<String, DepSpec>,
    #[serde(default, rename = "dev-dependencies")]
    dev_dependencies: FxHashMap<String, DepSpec>,
    #[serde(default, rename = "build-dependencies")]
    build_dependencies: FxHashMap<String, DepSpec>,
}

impl DepTables {
    fn into_iter(self) -> impl Iterator<Item = (String, DepSpec)> {
        self.dependencies
            .into_iter()
            .chain(self.dev_dependencies)
            .chain(self.build_dependencies)
    }
}

#[derive(Deserialize)]
#[serde(untagged)]
enum DepSpec {
    Detailed {
        package: Option<String>,
        path: Option<String>,
    },
    Ignored(#[allow(dead_code)] serde::de::IgnoredAny),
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
        let mut catalog = Self {
            cargo_home: detect_cargo_home(),
            ..Default::default()
        };
        for lock in cargo_locks {
            if let Ok(c) = fs::read_to_string(lock) {
                catalog.parse_cargo_lock(&c);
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
            let canon_sysroot = fs::canonicalize(&sysroot).unwrap_or(sysroot);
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
        let dir = self.crate_dir(&crate_ident)?;
        let canon_dir = fs::canonicalize(&dir).unwrap_or(dir);
        canon_file.starts_with(&canon_dir).then_some(crate_ident)
    }

    pub fn crate_dir(&mut self, crate_ident: &str) -> Option<PathBuf> {
        if matches!(crate_ident, "std" | "core" | "alloc") {
            let dir = self.sysroot_library_dir()?.join(crate_ident);
            return dir.is_dir().then_some(dir);
        }
        if let Some(candidates) = self.sources.get(crate_ident) {
            if let Some(p) = candidates.iter().rev().find_map(|s| match s {
                CrateSource::Path(p) if p.is_dir() => Some(p.clone()),
                _ => None,
            }) {
                return Some(p);
            }
            if let Some(cargo_home) = self.cargo_home.as_ref() {
                for src in candidates.iter().rev() {
                    let found = match src {
                        CrateSource::Registry { pkg_name, version } => {
                            find_registry_dir(cargo_home, pkg_name, version)
                        }
                        CrateSource::Git {
                            pkg_name,
                            repo_hint,
                            rev_prefix,
                        } => find_git_checkout_dir(cargo_home, pkg_name, repo_hint, rev_prefix),
                        CrateSource::Path(_) => None,
                    };
                    if found.is_some() {
                        return found;
                    }
                }
            }
        }
        let pkg_name = self.crate_to_package.get(crate_ident)?;
        find_newest_registry_dir(self.cargo_home.as_ref()?, pkg_name)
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

    fn parse_cargo_lock(&mut self, content: &str) {
        let Ok(lock) = toml::from_str::<CargoLock>(content) else {
            return;
        };
        for pkg in lock.package {
            let Some(src) = pkg.source else { continue };
            let ident = SmolStr::new(pkg.name.replace('-', "_"));
            if src.starts_with("registry+") {
                self.sources
                    .entry(ident)
                    .or_default()
                    .push(CrateSource::Registry {
                        pkg_name: pkg.name,
                        version: pkg.version,
                    });
            } else if let Some(rest) = src.strip_prefix("git+")
                && let Some((url, rev)) = rest.rsplit_once('#')
            {
                let repo_hint = url
                    .split('?')
                    .next()
                    .unwrap_or(url)
                    .trim_end_matches('/')
                    .trim_end_matches(".git")
                    .rsplit('/')
                    .next()
                    .unwrap_or("")
                    .to_string();
                let rev_prefix: String = rev.chars().take(7).collect();
                if !repo_hint.is_empty() && !rev_prefix.is_empty() {
                    self.sources
                        .entry(ident)
                        .or_default()
                        .push(CrateSource::Git {
                            pkg_name: pkg.name,
                            repo_hint,
                            rev_prefix,
                        });
                }
            }
        }
    }

    pub fn register_manifest(
        &mut self,
        crate_dir: &Path,
    ) -> (Option<String>, FxHashMap<SmolStr, SmolStr>) {
        let mut aliases = FxHashMap::default();
        let Ok(content) = fs::read_to_string(crate_dir.join("Cargo.toml")) else {
            return (None, aliases);
        };
        let Ok(manifest) = toml::from_str::<CargoManifest>(&content) else {
            return (None, aliases);
        };
        let all_deps = manifest
            .deps
            .into_iter()
            .chain(
                manifest
                    .workspace
                    .into_iter()
                    .flat_map(DepTables::into_iter),
            )
            .chain(manifest.target.into_values().flat_map(DepTables::into_iter));
        for (key, spec) in all_deps {
            let (package, path) = match spec {
                DepSpec::Detailed { package, path } => (package, path),
                DepSpec::Ignored(_) => (None, None),
            };
            let alias_ident = SmolStr::new(key.replace('-', "_"));
            let pkg_name = package.unwrap_or(key);
            let package_ident = SmolStr::new(pkg_name.replace('-', "_"));
            if package_ident != alias_ident {
                aliases.insert(alias_ident.clone(), package_ident.clone());
            }
            self.crate_to_package
                .entry(package_ident.clone())
                .or_insert(pkg_name);
            if let Some(pv) = path {
                let resolved = crate_dir.join(pv);
                if resolved.is_dir() {
                    for ident in [alias_ident, package_ident] {
                        self.sources
                            .entry(ident)
                            .or_default()
                            .push(CrateSource::Path(resolved.clone()));
                    }
                }
            }
        }
        (manifest.package.map(|p| p.name), aliases)
    }
}

fn detect_cargo_home() -> Option<PathBuf> {
    std::env::var("CARGO_HOME")
        .ok()
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .or_else(|| Some(PathBuf::from(std::env::var("HOME").ok()?).join(".cargo")))
}

fn find_registry_dir(cargo_home: &Path, pkg_name: &str, version: &str) -> Option<PathBuf> {
    let target = format!("{pkg_name}-{version}");
    fs::read_dir(cargo_home.join("registry/src"))
        .ok()?
        .flatten()
        .find_map(|d| {
            let p = d.path().join(&target);
            p.is_dir().then_some(p)
        })
}

fn find_newest_registry_dir(cargo_home: &Path, pkg_name: &str) -> Option<PathBuf> {
    let prefix = format!("{pkg_name}-");
    let mut newest: Option<(Vec<u32>, PathBuf)> = None;
    for reg in fs::read_dir(cargo_home.join("registry/src"))
        .ok()?
        .flatten()
    {
        let Ok(dirs) = fs::read_dir(reg.path()) else {
            continue;
        };
        for dir in dirs.flatten() {
            let path = dir.path();
            let name = dir.file_name();
            let Some(rest) = path
                .is_dir()
                .then(|| name.to_str()?.strip_prefix(&prefix))
                .flatten()
                .filter(|r| r.as_bytes().first().is_some_and(u8::is_ascii_digit))
            else {
                continue;
            };
            let ver: Vec<u32> = rest
                .split(|c: char| !c.is_ascii_digit())
                .filter_map(|p| p.parse().ok())
                .collect();
            if newest.as_ref().is_none_or(|(b, _)| ver > *b) {
                newest = Some((ver, path));
            }
        }
    }
    newest.map(|(_, p)| p)
}

fn find_git_checkout_dir(
    cargo_home: &Path,
    pkg_name: &str,
    repo_hint: &str,
    rev_prefix: &str,
) -> Option<PathBuf> {
    let prefix = format!("{repo_hint}-");
    for co in fs::read_dir(cargo_home.join("git/checkouts"))
        .ok()?
        .flatten()
    {
        if !co.file_name().to_string_lossy().starts_with(&prefix) {
            continue;
        }
        let rev_dir = co.path().join(rev_prefix);
        if !rev_dir.is_dir() {
            continue;
        }
        if has_package(&rev_dir.join("Cargo.toml"), pkg_name) {
            return Some(rev_dir);
        }
        if let Some(sub) = fs::read_dir(&rev_dir)
            .ok()
            .into_iter()
            .flatten()
            .flatten()
            .map(|e| e.path())
            .find(|p| p.is_dir() && has_package(&p.join("Cargo.toml"), pkg_name))
        {
            return Some(sub);
        }
        return Some(rev_dir);
    }
    None
}

pub fn manifest_has_workspace(manifest: &Path) -> bool {
    fs::read_to_string(manifest)
        .ok()
        .and_then(|c| toml::from_str::<CargoManifest>(&c).ok())
        .is_some_and(|m| m.workspace.is_some())
}

fn read_package_name(toml_path: &Path) -> Option<String> {
    let content = fs::read_to_string(toml_path).ok()?;
    Some(
        toml::from_str::<CargoManifest>(&content)
            .ok()?
            .package?
            .name,
    )
}

fn has_package(toml_path: &Path, pkg_name: &str) -> bool {
    read_package_name(toml_path).is_some_and(|n| n == pkg_name)
}
