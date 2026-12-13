use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use rustc_hash::FxHashMap;
use serde::Deserialize;

#[derive(Debug, Clone)]
pub enum ExternalSource {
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
    package: Option<NameOnly>,
    #[serde(flatten)]
    deps: DepTables,
    #[serde(default)]
    target: FxHashMap<String, DepTables>,
    workspace: Option<DepTables>,
}

#[derive(Deserialize)]
struct NameOnly {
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
    Other(#[allow(dead_code)] serde::de::IgnoredAny),
}

#[derive(Default)]
pub struct ExternalCrateCatalog {
    sources: FxHashMap<String, Vec<ExternalSource>>,
    manifest_deps: FxHashMap<String, String>,
    cargo_home: Option<PathBuf>,
    sysroot_library: Option<Option<PathBuf>>,
}

impl ExternalCrateCatalog {
    pub fn build(cargo_locks: &[PathBuf]) -> Self {
        let mut catalog = Self {
            sources: FxHashMap::default(),
            manifest_deps: FxHashMap::default(),
            cargo_home: detect_cargo_home(),
            sysroot_library: None,
        };
        for lock in cargo_locks {
            if let Ok(c) = fs::read_to_string(lock) {
                catalog.parse_cargo_lock(&c);
            }
        }
        catalog
    }

    pub fn is_known(&self, crate_ident: &str) -> bool {
        matches!(crate_ident, "std" | "core" | "alloc")
            || self.sources.contains_key(crate_ident)
            || self.manifest_deps.contains_key(crate_ident)
    }

    pub fn resolve_dir(&mut self, crate_ident: &str) -> Option<PathBuf> {
        if matches!(crate_ident, "std" | "core" | "alloc") {
            let dir = self.sysroot_library_dir()?.join(crate_ident);
            return dir.is_dir().then_some(dir);
        }
        if let Some(candidates) = self.sources.get(crate_ident) {
            for src in candidates.iter().rev() {
                if let ExternalSource::Path(p) = src
                    && p.is_dir()
                {
                    return Some(p.clone());
                }
            }
            if let Some(cargo_home) = self.cargo_home.as_ref() {
                for src in candidates.iter().rev() {
                    match src {
                        ExternalSource::Registry { pkg_name, version } => {
                            if let Some(d) = find_registry_dir(cargo_home, pkg_name, version) {
                                return Some(d);
                            }
                        }
                        ExternalSource::Git {
                            pkg_name,
                            repo_hint,
                            rev_prefix,
                        } => {
                            if let Some(d) =
                                find_git_checkout_dir(cargo_home, pkg_name, repo_hint, rev_prefix)
                            {
                                return Some(d);
                            }
                        }
                        ExternalSource::Path(_) => {}
                    }
                }
            }
        }
        // Fallback when no `Cargo.lock` is present (e.g. spawned directly in `~/.cargo/registry/src/...`).
        let pkg_name = self.manifest_deps.get(crate_ident)?;
        find_latest_registry_dir(self.cargo_home.as_ref()?, pkg_name)
    }

    fn sysroot_library_dir(&mut self) -> Option<PathBuf> {
        if let Some(cached) = &self.sysroot_library {
            return cached.clone();
        }
        let found = Command::new("rustc")
            .args(["--print", "sysroot"])
            .output()
            .ok()
            .filter(|o| o.status.success())
            .and_then(|o| {
                let lib = PathBuf::from(String::from_utf8_lossy(&o.stdout).trim())
                    .join("lib/rustlib/src/rust/library");
                lib.is_dir().then_some(lib)
            });
        self.sysroot_library = Some(found.clone());
        found
    }

    fn parse_cargo_lock(&mut self, content: &str) {
        let Ok(lock) = toml::from_str::<CargoLock>(content) else {
            return;
        };
        for pkg in lock.package {
            let Some(src) = pkg.source else { continue };
            let ident = pkg.name.replace('-', "_");
            if src.starts_with("registry+") {
                self.sources
                    .entry(ident)
                    .or_default()
                    .push(ExternalSource::Registry {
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
                        .push(ExternalSource::Git {
                            pkg_name: pkg.name,
                            repo_hint,
                            rev_prefix,
                        });
                }
            }
        }
    }

    pub fn parse_manifest(
        &mut self,
        crate_dir: &Path,
    ) -> (Option<String>, FxHashMap<String, String>) {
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
                DepSpec::Other(_) => (None, None),
            };
            let dep_ident = key.replace('-', "_");
            let pkg_name = package.unwrap_or(key);
            let real_ident = pkg_name.replace('-', "_");
            if real_ident != dep_ident {
                aliases.insert(dep_ident.clone(), real_ident.clone());
            }
            self.manifest_deps
                .entry(real_ident.clone())
                .or_insert_with(|| pkg_name.clone());
            if let Some(pv) = path {
                let resolved = crate_dir.join(pv);
                if resolved.is_dir() {
                    for ident in [dep_ident, real_ident] {
                        self.sources
                            .entry(ident)
                            .or_default()
                            .push(ExternalSource::Path(resolved.clone()));
                    }
                }
            }
        }
        (manifest.package.map(|p| p.name), aliases)
    }
}

fn detect_cargo_home() -> Option<PathBuf> {
    if let Ok(ch) = std::env::var("CARGO_HOME")
        && !ch.is_empty()
    {
        return Some(PathBuf::from(ch));
    }
    Some(PathBuf::from(std::env::var("HOME").ok()?).join(".cargo"))
}

fn find_registry_dir(cargo_home: &Path, pkg_name: &str, version: &str) -> Option<PathBuf> {
    let target = format!("{pkg_name}-{version}");
    fs::read_dir(cargo_home.join("registry/src"))
        .ok()?
        .flatten()
        .find_map(|e| {
            let c = e.path().join(&target);
            c.is_dir().then_some(c)
        })
}

fn find_latest_registry_dir(cargo_home: &Path, pkg_name: &str) -> Option<PathBuf> {
    let prefix = format!("{pkg_name}-");
    let mut best: Option<(Vec<u32>, PathBuf)> = None;
    for idx_dir in fs::read_dir(cargo_home.join("registry/src"))
        .ok()?
        .flatten()
    {
        let Ok(entries) = fs::read_dir(idx_dir.path()) else {
            continue;
        };
        for e in entries.flatten() {
            let p = e.path();
            if !p.is_dir() {
                continue;
            }
            let name = e.file_name();
            let Some(rest) = name.to_str().and_then(|s| s.strip_prefix(&prefix)) else {
                continue;
            };
            if !rest.as_bytes().first().is_some_and(u8::is_ascii_digit) {
                continue;
            }
            let ver: Vec<u32> = rest
                .split(|c: char| !c.is_ascii_digit())
                .filter_map(|part| part.parse().ok())
                .collect();
            if best.as_ref().is_none_or(|(b, _)| ver > *b) {
                best = Some((ver, p));
            }
        }
    }
    best.map(|(_, p)| p)
}

fn find_git_checkout_dir(
    cargo_home: &Path,
    pkg_name: &str,
    repo_hint: &str,
    rev_prefix: &str,
) -> Option<PathBuf> {
    let prefix = format!("{repo_hint}-");
    for entry in fs::read_dir(cargo_home.join("git/checkouts"))
        .ok()?
        .flatten()
    {
        if !entry.file_name().to_string_lossy().starts_with(&prefix) {
            continue;
        }
        let rev_dir = entry.path().join(rev_prefix);
        if !rev_dir.is_dir() {
            continue;
        }
        if has_package(&rev_dir.join("Cargo.toml"), pkg_name) {
            return Some(rev_dir);
        }
        if let Ok(subs) = fs::read_dir(&rev_dir) {
            for sub in subs.flatten() {
                let p = sub.path();
                if p.is_dir() && has_package(&p.join("Cargo.toml"), pkg_name) {
                    return Some(p);
                }
            }
        }
        return Some(rev_dir);
    }
    None
}

fn has_package(toml_path: &Path, pkg_name: &str) -> bool {
    fs::read_to_string(toml_path)
        .ok()
        .and_then(|c| toml::from_str::<CargoManifest>(&c).ok())
        .and_then(|m| m.package)
        .is_some_and(|p| p.name == pkg_name)
}
