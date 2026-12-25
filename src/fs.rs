use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use ignore::WalkBuilder;

/// Read-only filesystem interface used by indexing and dependency discovery.
pub trait FileSystem: Send + Sync + 'static {
    fn read_to_string(&self, path: &Path) -> io::Result<String>;
    fn is_file(&self, path: &Path) -> bool;
    fn is_dir(&self, path: &Path) -> bool;
    fn list_dir(&self, dir: &Path) -> Vec<PathBuf>;
    fn walk_files(
        &self,
        root: &Path,
        respect_ignore: bool,
        skip_dir: fn(&dyn FileSystem, &Path) -> bool,
    ) -> Vec<PathBuf>;
    fn canonicalize(&self, path: &Path) -> PathBuf;

    fn modified_stamp(&self, _path: &Path) -> Option<(u64, u64)> {
        None
    }

    fn exists(&self, path: &Path) -> bool {
        self.is_file(path) || self.is_dir(path)
    }
}

/// Real OS filesystem backed by `std::fs` and `ignore::WalkBuilder`.
#[derive(Default, Clone, Copy)]
pub struct OsFileSystem;

impl FileSystem for OsFileSystem {
    fn read_to_string(&self, path: &Path) -> io::Result<String> {
        fs::read_to_string(path)
    }

    fn is_file(&self, path: &Path) -> bool {
        path.is_file()
    }

    fn is_dir(&self, path: &Path) -> bool {
        path.is_dir()
    }

    fn modified_stamp(&self, path: &Path) -> Option<(u64, u64)> {
        let meta = fs::metadata(path).ok()?;
        let nanos = meta
            .modified()
            .ok()?
            .duration_since(std::time::UNIX_EPOCH)
            .ok()?
            .as_nanos() as u64;
        Some((nanos, meta.len()))
    }

    fn list_dir(&self, dir: &Path) -> Vec<PathBuf> {
        fs::read_dir(dir)
            .ok()
            .into_iter()
            .flatten()
            .flatten()
            .map(|e| e.path())
            .collect()
    }

    fn walk_files(
        &self,
        root: &Path,
        respect_ignore: bool,
        skip_dir: fn(&dyn FileSystem, &Path) -> bool,
    ) -> Vec<PathBuf> {
        WalkBuilder::new(root)
            .hidden(respect_ignore)
            .git_ignore(respect_ignore)
            .git_global(respect_ignore)
            .git_exclude(respect_ignore)
            .filter_entry(move |e| {
                e.depth() == 0
                    || !e.file_type().is_some_and(|ft| ft.is_dir())
                    || !skip_dir(&OsFileSystem, e.path())
            })
            .build()
            .flatten()
            .filter(|e| e.file_type().is_some_and(|ft| ft.is_file()))
            .map(|e| e.into_path())
            .collect()
    }

    fn canonicalize(&self, path: &Path) -> PathBuf {
        fs::canonicalize(path).unwrap_or_else(|_| {
            path.ancestors()
                .skip(1)
                .find_map(|anc| {
                    let rel = path.strip_prefix(anc).ok()?;
                    Some(fs::canonicalize(anc).ok()?.join(rel))
                })
                .unwrap_or_else(|| path.to_path_buf())
        })
    }
}

#[cfg(test)]
pub use memory::MemoryFileSystem;

#[cfg(test)]
mod memory {
    use std::collections::BTreeMap;
    use std::io;
    use std::path::{Component, Path, PathBuf};
    use std::sync::{Arc, RwLock};

    use rustc_hash::FxHashMap;

    use super::{FileSystem, OsFileSystem};

    #[derive(Default)]
    struct Inner {
        virtual_roots: Vec<PathBuf>,
        files: BTreeMap<PathBuf, (u64, String)>,
        next_version: u64,
        symlinks: FxHashMap<PathBuf, PathBuf>,
    }

    /// In-memory `FileSystem` for deterministic tests without touching disk.
    ///
    /// Paths under a registered virtual root or symlink stay purely in memory.
    /// When `os_fallback` is enabled, external paths outside virtual roots
    /// (such as the rustup sysroot for `core`/`alloc`/`std`) delegate to `OsFileSystem`.
    #[derive(Clone, Default)]
    pub struct MemoryFileSystem {
        inner: Arc<RwLock<Inner>>,
        os_fallback: bool,
    }

    impl MemoryFileSystem {
        pub fn new(root: impl AsRef<Path>) -> Self {
            Self::build(root.as_ref(), false)
        }

        pub fn with_os_fallback(root: impl AsRef<Path>) -> Self {
            Self::build(root.as_ref(), true)
        }

        fn build(root: &Path, os_fallback: bool) -> Self {
            let mut inner = Inner::default();
            inner.virtual_roots.push(normalize_path(root));
            Self {
                inner: Arc::new(RwLock::new(inner)),
                os_fallback,
            }
        }

        pub fn write(&self, path: impl AsRef<Path>, content: impl Into<String>) -> PathBuf {
            let canon = self.canonicalize(path.as_ref());
            let mut inner = self.inner.write().unwrap();
            inner.next_version += 1;
            let version = inner.next_version;
            inner.files.insert(canon.clone(), (version, content.into()));
            canon
        }

        pub fn remove(&self, path: impl AsRef<Path>) {
            let canon = self.canonicalize(path.as_ref());
            self.inner.write().unwrap().files.remove(&canon);
        }

        pub fn symlink(&self, link: impl AsRef<Path>, target: impl AsRef<Path>) {
            let mut inner = self.inner.write().unwrap();
            let link = normalize_path(link.as_ref());
            let target = normalize_path(target.as_ref());
            inner.virtual_roots.push(link.clone());
            inner.symlinks.insert(link, target);
        }

        fn resolve_virtual(&self, path: &Path) -> Option<PathBuf> {
            let inner = self.inner.read().unwrap();
            let norm = normalize_path(path);
            let is_virtual = inner.virtual_roots.iter().any(|r| norm.starts_with(r))
                || inner.files.contains_key(&norm);
            if !is_virtual {
                return None;
            }
            Some(resolve_symlinks(&norm, &inner.symlinks))
        }
    }

    impl FileSystem for MemoryFileSystem {
        fn read_to_string(&self, path: &Path) -> io::Result<String> {
            if let Some(canon) = self.resolve_virtual(path) {
                return self
                    .inner
                    .read()
                    .unwrap()
                    .files
                    .get(&canon)
                    .map(|(_, content)| content.clone())
                    .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, "not found"));
            }
            if self.os_fallback {
                return OsFileSystem.read_to_string(path);
            }
            Err(io::Error::new(io::ErrorKind::NotFound, "not found"))
        }

        fn modified_stamp(&self, path: &Path) -> Option<(u64, u64)> {
            if let Some(canon) = self.resolve_virtual(path) {
                return self
                    .inner
                    .read()
                    .unwrap()
                    .files
                    .get(&canon)
                    .map(|(ver, content)| (*ver, content.len() as u64));
            }
            self.os_fallback
                .then(|| OsFileSystem.modified_stamp(path))
                .flatten()
        }

        fn is_file(&self, path: &Path) -> bool {
            if let Some(canon) = self.resolve_virtual(path) {
                return self.inner.read().unwrap().files.contains_key(&canon);
            }
            self.os_fallback && OsFileSystem.is_file(path)
        }

        fn is_dir(&self, path: &Path) -> bool {
            if let Some(canon) = self.resolve_virtual(path) {
                let inner = self.inner.read().unwrap();
                return inner.virtual_roots.iter().any(|r| r == &canon)
                    || inner
                        .files
                        .keys()
                        .any(|p| p != &canon && p.starts_with(&canon));
            }
            self.os_fallback && OsFileSystem.is_dir(path)
        }

        fn list_dir(&self, dir: &Path) -> Vec<PathBuf> {
            if let Some(canon) = self.resolve_virtual(dir) {
                let inner = self.inner.read().unwrap();
                let mut children: Vec<PathBuf> = inner
                    .files
                    .keys()
                    .filter_map(|p| {
                        let first = p.strip_prefix(&canon).ok()?.components().next()?;
                        Some(canon.join(first))
                    })
                    .collect();
                children.sort();
                children.dedup();
                return children;
            }
            if self.os_fallback {
                return OsFileSystem.list_dir(dir);
            }
            Vec::new()
        }

        fn walk_files(
            &self,
            root: &Path,
            respect_ignore: bool,
            skip_dir: fn(&dyn FileSystem, &Path) -> bool,
        ) -> Vec<PathBuf> {
            if let Some(canon) = self.resolve_virtual(root) {
                let paths: Vec<PathBuf> = self
                    .inner
                    .read()
                    .unwrap()
                    .files
                    .keys()
                    .filter(|p| p.starts_with(&canon))
                    .cloned()
                    .collect();
                return paths
                    .into_iter()
                    .filter(|p| {
                        let mut dir = p.parent();
                        while let Some(d) = dir {
                            if d == canon {
                                break;
                            }
                            if skip_dir(self, d) {
                                return false;
                            }
                            dir = d.parent();
                        }
                        true
                    })
                    .collect();
            }
            if self.os_fallback {
                return OsFileSystem.walk_files(root, respect_ignore, skip_dir);
            }
            Vec::new()
        }

        fn canonicalize(&self, path: &Path) -> PathBuf {
            if let Some(canon) = self.resolve_virtual(path) {
                return canon;
            }
            if self.os_fallback {
                return OsFileSystem.canonicalize(path);
            }
            normalize_path(path)
        }
    }

    fn normalize_path(path: &Path) -> PathBuf {
        let mut out = PathBuf::new();
        for comp in path.components() {
            match comp {
                Component::CurDir => {}
                Component::ParentDir => {
                    out.pop();
                }
                other => out.push(other),
            }
        }
        out
    }

    fn resolve_symlinks(path: &Path, symlinks: &FxHashMap<PathBuf, PathBuf>) -> PathBuf {
        let mut cur = path.to_path_buf();
        for _ in 0..8 {
            let Some((link, target)) = symlinks
                .iter()
                .filter(|(l, _)| cur.starts_with(l))
                .max_by_key(|(l, _)| l.as_os_str().len())
            else {
                break;
            };
            let rel = cur.strip_prefix(link).unwrap();
            cur = normalize_path(&target.join(rel));
        }
        cur
    }
}
