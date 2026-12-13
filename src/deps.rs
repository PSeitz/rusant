use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use rustc_hash::FxHashMap;

#[derive(Debug, Clone)]
pub enum ExternalSource {
    Registry { pkg_name: String, version: String },
    Git { pkg_name: String, repo_hint: String, rev_prefix: String },
    Path(PathBuf),
}

#[derive(Default)]
pub struct ExternalCrateCatalog {
    /// Keyed by Rust crate identifier (`foo_bar`), value is candidate sources (newest/best last).
    sources: FxHashMap<String, Vec<ExternalSource>>,
    cargo_home: Option<PathBuf>,
    sysroot_library: Option<Option<PathBuf>>,
}

impl ExternalCrateCatalog {
    pub fn build(cargo_tomls: &[PathBuf], cargo_locks: &[PathBuf]) -> Self {
        let mut catalog = Self {
            sources: FxHashMap::default(),
            cargo_home: detect_cargo_home(),
            sysroot_library: None,
        };

        for lock in cargo_locks {
            if let Ok(content) = fs::read_to_string(lock) {
                catalog.parse_cargo_lock(&content);
            }
        }
        for toml in cargo_tomls {
            if let Ok(content) = fs::read_to_string(toml)
                && let Some(dir) = toml.parent()
            {
                catalog.parse_path_deps(&content, dir);
            }
        }

        catalog
    }

    pub fn is_known(&self, crate_ident: &str) -> bool {
        matches!(crate_ident, "std" | "core" | "alloc") || self.sources.contains_key(crate_ident)
    }

    pub fn resolve_dir(&mut self, crate_ident: &str) -> Option<PathBuf> {
        if matches!(crate_ident, "std" | "core" | "alloc") {
            let lib_root = self.sysroot_library_dir()?;
            let dir = lib_root.join(crate_ident);
            return dir.is_dir().then_some(dir);
        }

        let candidates = self.sources.get(crate_ident)?;
        // Prefer path deps first, then newest registry/git entry (reverse order in Cargo.lock).
        for src in candidates.iter().rev() {
            if let ExternalSource::Path(p) = src
                && p.is_dir()
            {
                return Some(p.clone());
            }
        }
        let cargo_home = self.cargo_home.as_ref()?;
        for src in candidates.iter().rev() {
            match src {
                ExternalSource::Registry { pkg_name, version } => {
                    if let Some(dir) = find_registry_dir(cargo_home, pkg_name, version) {
                        return Some(dir);
                    }
                }
                ExternalSource::Git {
                    pkg_name,
                    repo_hint,
                    rev_prefix,
                } => {
                    if let Some(dir) =
                        find_git_checkout_dir(cargo_home, pkg_name, repo_hint, rev_prefix)
                    {
                        return Some(dir);
                    }
                }
                ExternalSource::Path(_) => {}
            }
        }
        None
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
                let s = String::from_utf8_lossy(&o.stdout).trim().to_string();
                let lib = PathBuf::from(s).join("lib/rustlib/src/rust/library");
                lib.is_dir().then_some(lib)
            });
        self.sysroot_library = Some(found.clone());
        found
    }

    fn parse_cargo_lock(&mut self, content: &str) {
        let mut name: Option<String> = None;
        let mut version: Option<String> = None;
        let mut source: Option<String> = None;

        let flush = |catalog: &mut Self,
                     name: &mut Option<String>,
                     version: &mut Option<String>,
                     source: &mut Option<String>| {
            if let (Some(pkg_name), Some(ver), Some(src)) =
                (name.take(), version.take(), source.take())
            {
                let ident = pkg_name.replace('-', "_");
                if src.starts_with("registry+") {
                    catalog
                        .sources
                        .entry(ident)
                        .or_default()
                        .push(ExternalSource::Registry {
                            pkg_name,
                            version: ver,
                        });
                } else if let Some(rest) = src.strip_prefix("git+")
                    && let Some((url_part, rev)) = rest.rsplit_once('#')
                {
                    let repo_hint = extract_git_repo_name(url_part);
                    let rev_prefix: String = rev.chars().take(7).collect();
                    if !repo_hint.is_empty() && !rev_prefix.is_empty() {
                        catalog
                            .sources
                            .entry(ident)
                            .or_default()
                            .push(ExternalSource::Git {
                                pkg_name,
                                repo_hint,
                                rev_prefix,
                            });
                    }
                }
            } else {
                *name = None;
                *version = None;
                *source = None;
            }
        };

        for raw in content.lines() {
            let line = raw.trim();
            if line == "[[package]]" {
                flush(self, &mut name, &mut version, &mut source);
                continue;
            }
            if let Some(v) = parse_toml_string_field(line, "name") {
                name = Some(v);
            } else if let Some(v) = parse_toml_string_field(line, "version") {
                version = Some(v);
            } else if let Some(v) = parse_toml_string_field(line, "source") {
                source = Some(v);
            }
        }
        flush(self, &mut name, &mut version, &mut source);
    }

    /// Parse a crate's `Cargo.toml` to register any path dependencies and return
    /// renamed dependency aliases (`local_crate_ident -> real_crate_ident`, e.g.
    /// `common = { package = "tantivy-common", ... }` -> `"common" -> "tantivy_common"`).
    pub fn parse_crate_manifest_deps(&mut self, crate_dir: &Path) -> FxHashMap<String, String> {
        let mut aliases = FxHashMap::default();
        let Ok(content) = fs::read_to_string(crate_dir.join("Cargo.toml")) else {
            return aliases;
        };
        let mut in_deps = false;
        for raw in content.lines() {
            let line = raw.trim();
            if line.starts_with('[') {
                in_deps = line.contains("dependencies");
                continue;
            }
            if !in_deps {
                continue;
            }
            let Some((lhs, rhs)) = line.split_once('=') else {
                continue;
            };
            let dep_key = lhs.trim().trim_matches('"').trim_matches('\'');
            if dep_key.is_empty() || dep_key.contains(' ') {
                continue;
            }
            let dep_ident = dep_key.replace('-', "_");
            let real_ident = if let Some(pkg) = extract_inline_string(rhs, "package") {
                let real = pkg.replace('-', "_");
                if real != dep_ident {
                    aliases.insert(dep_ident.clone(), real.clone());
                }
                real
            } else {
                dep_ident.clone()
            };
            if let Some(path_val) = extract_inline_string(rhs, "path") {
                let resolved = crate_dir.join(path_val);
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
        aliases
    }

    fn parse_path_deps(&mut self, content: &str, toml_dir: &Path) {
        let mut in_deps = false;
        for raw in content.lines() {
            let line = raw.trim();
            if line.starts_with('[') {
                in_deps = line.contains("dependencies");
                continue;
            }
            if !in_deps || !line.contains("path") {
                continue;
            }
            let Some((lhs, rhs)) = line.split_once('=') else {
                continue;
            };
            let dep_key = lhs.trim().trim_matches('"').trim_matches('\'');
            if dep_key.is_empty() || dep_key.contains(' ') {
                continue;
            }
            let Some(path_val) = extract_inline_string(rhs, "path") else {
                continue;
            };
            let resolved = toml_dir.join(path_val);
            if resolved.is_dir() {
                let ident = dep_key.replace('-', "_");
                self.sources
                    .entry(ident)
                    .or_default()
                    .push(ExternalSource::Path(resolved));
            }
        }
    }
}

fn detect_cargo_home() -> Option<PathBuf> {
    if let Ok(ch) = std::env::var("CARGO_HOME")
        && !ch.is_empty()
    {
        return Some(PathBuf::from(ch));
    }
    let home = std::env::var("HOME").ok()?;
    Some(PathBuf::from(home).join(".cargo"))
}

fn find_registry_dir(cargo_home: &Path, pkg_name: &str, version: &str) -> Option<PathBuf> {
    let reg_src = cargo_home.join("registry").join("src");
    let target_folder = format!("{pkg_name}-{version}");
    let entries = fs::read_dir(reg_src).ok()?;
    for entry in entries.flatten() {
        let cand = entry.path().join(&target_folder);
        if cand.is_dir() {
            return Some(cand);
        }
    }
    None
}

fn find_git_checkout_dir(
    cargo_home: &Path,
    pkg_name: &str,
    repo_hint: &str,
    rev_prefix: &str,
) -> Option<PathBuf> {
    let checkouts = cargo_home.join("git").join("checkouts");
    let prefix = format!("{repo_hint}-");
    let entries = fs::read_dir(checkouts).ok()?;
    for entry in entries.flatten() {
        let fname = entry.file_name();
        let fname_str = fname.to_string_lossy();
        if !fname_str.starts_with(&prefix) {
            continue;
        }
        let rev_dir = entry.path().join(rev_prefix);
        if !rev_dir.is_dir() {
            continue;
        }
        // Check root Cargo.toml first; if it's a workspace, find the member crate matching pkg_name.
        if cargo_toml_has_package(&rev_dir.join("Cargo.toml"), pkg_name) {
            return Some(rev_dir);
        }
        if let Ok(sub_entries) = fs::read_dir(&rev_dir) {
            for sub in sub_entries.flatten() {
                let p = sub.path();
                if p.is_dir() && cargo_toml_has_package(&p.join("Cargo.toml"), pkg_name) {
                    return Some(p);
                }
            }
        }
        return Some(rev_dir);
    }
    None
}

fn cargo_toml_has_package(toml_path: &Path, pkg_name: &str) -> bool {
    let Ok(content) = fs::read_to_string(toml_path) else {
        return false;
    };
    let mut in_pkg = false;
    for raw in content.lines() {
        let line = raw.trim();
        if line.starts_with('[') {
            in_pkg = line == "[package]";
            continue;
        }
        if in_pkg && let Some(name) = parse_toml_string_field(line, "name") {
            return name == pkg_name;
        }
    }
    false
}

fn extract_git_repo_name(url_part: &str) -> String {
    let no_query = url_part.split('?').next().unwrap_or(url_part);
    let trimmed = no_query.trim_end_matches('/').trim_end_matches(".git");
    trimmed.rsplit('/').next().unwrap_or("").to_string()
}

fn parse_toml_string_field(line: &str, key: &str) -> Option<String> {
    let rest = line.strip_prefix(key)?;
    let rest = rest.trim_start();
    let val = rest.strip_prefix('=')?.trim();
    let val = val.split('#').next().unwrap_or("").trim();
    let val = val.strip_prefix('"')?.strip_suffix('"')?;
    Some(val.to_string())
}

fn extract_inline_string(rhs: &str, key: &str) -> Option<String> {
    let idx = rhs.find(key)?;
    let rest = rhs[idx + key.len()..].trim_start();
    let rest = rest.strip_prefix('=')?.trim_start();
    let rest = rest.strip_prefix('"')?;
    let end = rest.find('"')?;
    Some(rest[..end].to_string())
}
