use std::fs;
use std::path::{Path, PathBuf};

use ignore::WalkBuilder;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::deps::ExternalCrateCatalog;
use crate::parse::{
    Def, DefKind, FileSummary, ImplInfo, Span, TraitInfo, TypeHead, parse_file,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct FileId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct DefRef {
    pub file_id: FileId,
    pub def_idx: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ImplRef {
    pub file_id: FileId,
    pub impl_idx: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct TraitRef {
    pub file_id: FileId,
    pub trait_idx: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ModId {
    pub crate_id: Option<usize>,
    pub path: Vec<String>,
}

impl ModId {
    pub fn crate_root(crate_id: Option<usize>) -> Self {
        Self {
            crate_id,
            path: Vec::new(),
        }
    }

    pub fn child(&self, name: impl Into<String>) -> Self {
        let mut path = self.path.clone();
        path.push(name.into());
        Self {
            crate_id: self.crate_id,
            path,
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct ModuleScope {
    /// Module-level items (struct/enum/union/trait/type/fn/const/static/macro/inline mod).
    pub items: FxHashMap<String, Vec<DefRef>>,
    /// Direct child modules (inline `mod foo {}`, `mod foo;`, or child files).
    pub children: FxHashMap<String, ModId>,
    /// `use` imports in this module: `(file_id, use_idx)`.
    pub uses: Vec<(FileId, usize)>,
    /// Files contributing definitions to this module.
    pub files: Vec<FileId>,
    /// Explicit parent override (used for `#[path = "..."] mod foo;`).
    pub parent: Option<ModId>,
    /// `extern crate foo [as bar];` in this module: `local_name -> target_crate_name`.
    pub extern_crates: FxHashMap<String, String>,
}

#[derive(Debug, Clone, Default)]
pub struct LangItems {
    pub resolved: bool,
    pub deref: Option<DefRef>,
    pub into_iterator: Option<DefRef>,
    pub iterator: Option<DefRef>,
    pub future: Option<DefRef>,
    pub index: Option<DefRef>,
    pub fn_once: Option<DefRef>,
    pub fn_mut: Option<DefRef>,
    pub fn_trait: Option<DefRef>,
    pub option: Option<DefRef>,
    pub result: Option<DefRef>,
    pub clone: Option<DefRef>,
    pub copy: Option<DefRef>,
    pub default: Option<DefRef>,
    pub debug: Option<DefRef>,
    pub partial_eq: Option<DefRef>,
    pub eq: Option<DefRef>,
    pub partial_ord: Option<DefRef>,
    pub ord: Option<DefRef>,
    pub hash: Option<DefRef>,
}

#[derive(Debug, Clone)]
pub struct CrateInfo {
    pub name: String,
    pub root_dir: PathBuf,
    pub src_dir: PathBuf,
    /// Crate-root `extern crate real as alias;` mappings (`alias -> real`).
    pub extern_crates: FxHashMap<String, String>,
}

#[derive(Debug, Clone)]
pub struct FileEntry {
    pub path: PathBuf,
    pub crate_id: Option<usize>,
    pub mod_path: Vec<String>,
    pub is_external: bool,
    pub summary: FileSummary,
}

#[derive(Debug, Clone)]
pub struct RefCacheEntry {
    pub name: String,
    pub external_crate: Option<usize>,
    pub by_file: FxHashMap<FileId, Vec<Span>>,
    pub scanned_files: FxHashSet<FileId>,
}

#[derive(Default)]
pub struct WorkspaceIndex {
    pub root: PathBuf,
    pub crates: Vec<CrateInfo>,
    pub files: Vec<FileEntry>,
    pub path_to_id: FxHashMap<PathBuf, FileId>,
    pub modules: FxHashMap<ModId, ModuleScope>,
    /// Pending `#[path = "..."]` module links (`target_file_path -> (parent_mod, child_name)`).
    path_attr_links: FxHashMap<PathBuf, Vec<(ModId, String)>>,
    pub defs_by_name: FxHashMap<String, Vec<DefRef>>,
    /// Children owned by a parent `DefRef`:
    /// - Struct/Union -> record/tuple `Field` defs
    /// - Enum -> `Variant` defs
    /// - Variant -> record `Field` defs
    /// - Trait -> associated `Method`/`TypeAlias`/`Const` defs
    pub children_by_parent: FxHashMap<DefRef, Vec<DefRef>>,
    pub impls_by_head: FxHashMap<TypeHead, Vec<ImplRef>>,
    pub impls_by_trait: FxHashMap<String, Vec<ImplRef>>,
    pub traits_by_name: FxHashMap<String, Vec<TraitRef>>,
    pub trait_info_by_def: FxHashMap<DefRef, TraitRef>,
    pub open_buffers: FxHashMap<PathBuf, String>,
    pub external_catalog: ExternalCrateCatalog,
    attempted_external: FxHashSet<String>,
    pub refs_cache: Vec<RefCacheEntry>,
    pub lang_items: LangItems,
}

impl WorkspaceIndex {
    pub fn scan(root: &Path) -> Self {
        let root = canonicalize_or_keep(root);
        let mut rs_paths = Vec::new();
        let mut cargo_tomls = Vec::new();
        let mut cargo_locks = Vec::new();

        let walker = WalkBuilder::new(&root)
            .hidden(true)
            .git_ignore(true)
            .git_global(true)
            .git_exclude(true)
            .filter_entry(|entry| {
                if entry.depth() == 0 {
                    return true;
                }
                let name = entry.file_name().to_str().unwrap_or("");
                if name == "target" || name == ".git" || name == "node_modules" {
                    return false;
                }
                if entry.file_type().is_some_and(|ft| ft.is_dir())
                    && entry.path().join(".git").exists()
                {
                    return false;
                }
                true
            })
            .build();

        for entry in walker.flatten() {
            if !entry.file_type().is_some_and(|ft| ft.is_file()) {
                continue;
            }
            let path = entry.into_path();
            if path.extension().and_then(|e| e.to_str()) == Some("rs") {
                rs_paths.push(path);
            } else if path.file_name().and_then(|n| n.to_str()) == Some("Cargo.toml") {
                cargo_tomls.push(path);
            } else if path.file_name().and_then(|n| n.to_str()) == Some("Cargo.lock") {
                cargo_locks.push(path);
            }
        }

        for candidate in std::iter::once(root.join("Cargo.lock")).chain(
            cargo_tomls
                .iter()
                .filter_map(|p| p.parent().map(|d| d.join("Cargo.lock"))),
        ) {
            if candidate.is_file() && !cargo_locks.contains(&candidate) {
                cargo_locks.push(candidate);
            }
        }

        let mut crates = discover_crates(&cargo_tomls);
        crates.sort_by(|a, b| {
            b.root_dir
                .components()
                .count()
                .cmp(&a.root_dir.components().count())
        });

        let mut external_catalog = ExternalCrateCatalog::build(&cargo_tomls, &cargo_locks);
        for krate in &mut crates {
            let aliases = external_catalog.parse_crate_manifest_deps(&krate.root_dir);
            krate.extern_crates.extend(aliases);
        }
        let parsed = parse_paths_parallel(rs_paths);

        let mut index = WorkspaceIndex {
            root,
            crates,
            external_catalog,
            ..Default::default()
        };

        for (path, summary) in parsed {
            index.insert_new_file(path, summary, None, false);
        }

        release_unused_memory();

        index
    }

    pub fn ensure_external_crate(&mut self, crate_ident: &str) -> bool {
        if self.crates.iter().any(|c| c.name == crate_ident) {
            return true;
        }
        if !self.attempted_external.insert(crate_ident.to_string()) {
            return false;
        }
        if !self.external_catalog.is_known(crate_ident) {
            return false;
        }
        let Some(raw_dir) = self.external_catalog.resolve_dir(crate_ident) else {
            return false;
        };
        let crate_dir = canonicalize_or_keep(&raw_dir);
        let dep_aliases = self.external_catalog.parse_crate_manifest_deps(&crate_dir);
        let src_dir = crate_dir.join("src");
        let scan_root = if src_dir.is_dir() {
            src_dir.clone()
        } else {
            crate_dir.clone()
        };

        let mut rs_paths = Vec::new();
        let walker = WalkBuilder::new(&scan_root)
            .hidden(false)
            .git_ignore(false)
            .git_global(false)
            .git_exclude(false)
            .filter_entry(|entry| {
                if entry.depth() == 0 {
                    return true;
                }
                let name = entry.file_name().to_str().unwrap_or("");
                !matches!(
                    name,
                    "target" | ".git" | "tests" | "benches" | "examples" | "fuzz"
                )
            })
            .build();

        for entry in walker.flatten() {
            if entry.file_type().is_some_and(|ft| ft.is_file()) {
                let p = entry.into_path();
                if p.extension().and_then(|e| e.to_str()) == Some("rs")
                    && !self.path_to_id.contains_key(&p)
                {
                    rs_paths.push(p);
                }
            }
        }

        let crate_id = self.crates.len();
        self.crates.push(CrateInfo {
            name: crate_ident.to_string(),
            root_dir: crate_dir,
            src_dir,
            extern_crates: dep_aliases,
        });

        let parsed = parse_paths_parallel(rs_paths);
        for (path, summary) in parsed {
            self.insert_new_file(path, summary, Some(crate_id), true);
        }

        // Loading `core` may enable previously unresolved lang items.
        if crate_ident == "core" {
            self.lang_items.resolved = false;
        }

        release_unused_memory();
        true
    }

    #[cfg(test)]
    pub fn from_memory_files(root: PathBuf, files: Vec<(PathBuf, String)>) -> Self {
        let mut index = WorkspaceIndex {
            root,
            ..Default::default()
        };
        for (path, src) in files {
            let summary = parse_file(&src);
            index.open_buffers.insert(path.clone(), src);
            index.insert_new_file(path, summary, None, false);
        }
        index
    }

    pub fn get_file(&self, id: FileId) -> &FileEntry {
        &self.files[id.0 as usize]
    }

    pub fn get_def(&self, r: DefRef) -> &Def {
        &self.files[r.file_id.0 as usize].summary.defs[r.def_idx]
    }

    pub fn get_impl(&self, r: ImplRef) -> &ImplInfo {
        &self.files[r.file_id.0 as usize].summary.impls[r.impl_idx]
    }

    pub fn get_trait(&self, r: TraitRef) -> &TraitInfo {
        &self.files[r.file_id.0 as usize].summary.traits[r.trait_idx]
    }

    pub fn def_mod_id(&self, r: DefRef) -> ModId {
        let f = self.get_file(r.file_id);
        let d = &f.summary.defs[r.def_idx];
        let mut path = f.mod_path.clone();
        path.extend(d.mod_path.iter().cloned());
        ModId {
            crate_id: f.crate_id,
            path,
        }
    }

    pub fn impl_mod_id(&self, r: ImplRef) -> ModId {
        let f = self.get_file(r.file_id);
        let imp = &f.summary.impls[r.impl_idx];
        let mut path = f.mod_path.clone();
        path.extend(imp.mod_path.iter().cloned());
        ModId {
            crate_id: f.crate_id,
            path,
        }
    }

    pub fn file_mod_id(&self, file_id: FileId) -> ModId {
        let f = self.get_file(file_id);
        ModId {
            crate_id: f.crate_id,
            path: f.mod_path.clone(),
        }
    }

    pub fn file_id(&self, path: &Path) -> Option<FileId> {
        self.path_to_id
            .get(path)
            .copied()
            .or_else(|| self.path_to_id.get(&canonicalize_or_keep(path)).copied())
    }

    pub fn file_text(&self, path: &Path) -> Option<String> {
        if let Some(buf) = self.open_buffers.get(path) {
            return Some(buf.clone());
        }
        let canon = canonicalize_or_keep(path);
        if let Some(buf) = self.open_buffers.get(&canon) {
            return Some(buf.clone());
        }
        fs::read_to_string(&canon).ok()
    }

    pub fn open_file(&mut self, path: &Path, text: String) -> FileId {
        let canon = canonicalize_or_keep(path);
        self.open_buffers.insert(canon.clone(), text.clone());
        self.update_file_with_text(&canon, &text)
    }

    pub fn change_file(&mut self, path: &Path, text: String) -> FileId {
        let canon = canonicalize_or_keep(path);
        self.open_buffers.insert(canon.clone(), text.clone());
        self.update_file_with_text(&canon, &text)
    }

    pub fn close_file(&mut self, path: &Path) {
        let canon = canonicalize_or_keep(path);
        self.open_buffers.remove(&canon);
        if let Ok(disk_text) = fs::read_to_string(&canon) {
            self.update_file_with_text(&canon, &disk_text);
        }
    }

    pub fn reload_file_from_disk(&mut self, path: &Path) {
        let canon = canonicalize_or_keep(path);
        if self.open_buffers.contains_key(&canon) {
            return;
        }
        if let Ok(text) = fs::read_to_string(&canon) {
            self.update_file_with_text(&canon, &text);
        }
    }

    fn update_file_with_text(&mut self, path: &Path, text: &str) -> FileId {
        let summary = parse_file(text);
        if let Some(&file_id) = self.path_to_id.get(path) {
            self.remove_file_entries(file_id);
            self.files[file_id.0 as usize].summary = summary;
            self.index_file_entries(file_id);
            for cache in &mut self.refs_cache {
                cache.by_file.remove(&file_id);
                cache.scanned_files.remove(&file_id);
            }
            file_id
        } else {
            let is_external = !path.starts_with(&self.root);
            self.insert_new_file(path.to_path_buf(), summary, None, is_external)
        }
    }

    fn insert_new_file(
        &mut self,
        path: PathBuf,
        summary: FileSummary,
        explicit_crate_id: Option<usize>,
        is_external: bool,
    ) -> FileId {
        let file_id = FileId(self.files.len() as u32);
        let crate_id = explicit_crate_id.or_else(|| self.find_crate_id(&path));
        let mod_path = compute_file_mod_path(&path, crate_id.map(|i| &self.crates[i]), &self.root);
        self.path_to_id.insert(path.clone(), file_id);
        self.files.push(FileEntry {
            path,
            crate_id,
            mod_path,
            is_external,
            summary,
        });
        self.index_file_entries(file_id);
        file_id
    }

    fn index_file_entries(&mut self, file_id: FileId) {
        let crate_id = self.files[file_id.0 as usize].crate_id;
        let file_mod_path = self.files[file_id.0 as usize].mod_path.clone();
        let file_path = self.files[file_id.0 as usize].path.clone();
        let file_mod_id = ModId {
            crate_id,
            path: file_mod_path.clone(),
        };

        // Ensure module chain from crate root down to `file_mod_id` exists in `self.modules`.
        self.ensure_mod_chain(&file_mod_id);
        let scope = self.modules.entry(file_mod_id.clone()).or_default();
        if !scope.files.contains(&file_id) {
            scope.files.push(file_id);
        }

        // Apply any pending `#[path = "..."]` links targeting this file.
        if let Some(links) = self.path_attr_links.get(&file_path).cloned() {
            for (parent_mod, child_name) in links {
                self.modules
                    .entry(parent_mod.clone())
                    .or_default()
                    .children
                    .insert(child_name, file_mod_id.clone());
                self.modules.entry(file_mod_id.clone()).or_default().parent = Some(parent_mod);
            }
        }

        // Collect data to insert without holding borrows on `self.files`.
        let def_count = self.files[file_id.0 as usize].summary.defs.len();
        for def_idx in 0..def_count {
            let dref = DefRef { file_id, def_idx };
            let (name, kind, is_pub, parent_def, impl_idx, def_mod_path) = {
                let d = &self.files[file_id.0 as usize].summary.defs[def_idx];
                (
                    d.name.clone(),
                    d.kind,
                    d.is_pub,
                    d.parent_def,
                    d.impl_idx,
                    d.mod_path.clone(),
                )
            };

            self.defs_by_name.entry(name.clone()).or_default().push(dref);

            if let Some(pidx) = parent_def {
                let parent_ref = DefRef {
                    file_id,
                    def_idx: pidx,
                };
                self.children_by_parent
                    .entry(parent_ref)
                    .or_default()
                    .push(dref);
            }

            // Module-level items go into their `ModuleScope`.
            if parent_def.is_none() && impl_idx.is_none() {
                let mut full_path = file_mod_path.clone();
                full_path.extend(def_mod_path);
                let mod_id = ModId {
                    crate_id,
                    path: full_path,
                };
                self.ensure_mod_chain(&mod_id);
                self.modules
                    .entry(mod_id.clone())
                    .or_default()
                    .items
                    .entry(name.clone())
                    .or_default()
                    .push(dref);

                if kind == DefKind::Module {
                    let child_mod = mod_id.child(name.clone());
                    self.modules
                        .entry(mod_id)
                        .or_default()
                        .children
                        .insert(name.clone(), child_mod.clone());
                    let cscope = self.modules.entry(child_mod).or_default();
                    if !cscope.files.contains(&file_id) {
                        cscope.files.push(file_id);
                    }
                }

                // `#[macro_export]` macros are also available at the crate root.
                if kind == DefKind::Macro && is_pub {
                    let root_mod = ModId::crate_root(crate_id);
                    self.modules
                        .entry(root_mod)
                        .or_default()
                        .items
                        .entry(name)
                        .or_default()
                        .push(dref);
                }
            }
        }

        // Index `use` imports in their enclosing module.
        let use_mod_paths: Vec<Vec<String>> = self.files[file_id.0 as usize]
            .summary
            .uses
            .iter()
            .map(|u| u.mod_path.clone())
            .collect();
        for (use_idx, ump) in use_mod_paths.into_iter().enumerate() {
            let mut full_path = file_mod_path.clone();
            full_path.extend(ump);
            let mod_id = ModId {
                crate_id,
                path: full_path,
            };
            self.ensure_mod_chain(&mod_id);
            self.modules
                .entry(mod_id)
                .or_default()
                .uses
                .push((file_id, use_idx));
        }

        // Index `extern crate` declarations.
        let extern_crates: Vec<(Vec<String>, String, Option<String>)> = self.files
            [file_id.0 as usize]
            .summary
            .extern_crates
            .iter()
            .map(|ec| (ec.mod_path.clone(), ec.name.clone(), ec.alias.clone()))
            .collect();
        for (emp, real_name, alias) in extern_crates {
            let local = alias.unwrap_or_else(|| real_name.clone());
            let mut full_path = file_mod_path.clone();
            full_path.extend(emp.clone());
            let mod_id = ModId {
                crate_id,
                path: full_path.clone(),
            };
            self.modules
                .entry(mod_id)
                .or_default()
                .extern_crates
                .insert(local.clone(), real_name.clone());
            if full_path.is_empty()
                && let Some(cid) = crate_id
            {
                self.crates[cid].extern_crates.insert(local, real_name);
            }
        }

        // Link `mod foo;` declarations (especially `#[path = "..."]`).
        let mod_decls: Vec<(Vec<String>, String, Option<String>)> = self.files[file_id.0 as usize]
            .summary
            .mod_decls
            .iter()
            .map(|md| (md.mod_path.clone(), md.name.clone(), md.path_attr.clone()))
            .collect();
        for (dmp, name, path_attr) in mod_decls {
            let mut full_path = file_mod_path.clone();
            full_path.extend(dmp);
            let parent_mod = ModId {
                crate_id,
                path: full_path,
            };
            if let Some(attr) = path_attr
                && let Some(dir) = file_path.parent()
            {
                let target_path = canonicalize_or_keep(&dir.join(&attr));
                if let Some(&target_fid) = self.path_to_id.get(&target_path) {
                    let target_mod = self.file_mod_id(target_fid);
                    self.modules
                        .entry(parent_mod.clone())
                        .or_default()
                        .children
                        .insert(name, target_mod.clone());
                    self.modules.entry(target_mod).or_default().parent = Some(parent_mod);
                } else {
                    self.path_attr_links
                        .entry(target_path)
                        .or_default()
                        .push((parent_mod, name));
                }
            }
        }

        // Index impl blocks by coarse `TypeHead` and trait short name.
        let impl_meta: Vec<(TypeHead, Option<String>)> = self.files[file_id.0 as usize]
            .summary
            .impls
            .iter()
            .map(|imp| (imp.head(), imp.trait_short_name()))
            .collect();
        for (impl_idx, (head, trait_short)) in impl_meta.into_iter().enumerate() {
            let iref = ImplRef { file_id, impl_idx };
            self.impls_by_head.entry(head).or_default().push(iref);
            if let Some(tn) = trait_short {
                self.impls_by_trait.entry(tn).or_default().push(iref);
            }
        }

        // Index traits.
        let trait_meta: Vec<(usize, String)> = self.files[file_id.0 as usize]
            .summary
            .traits
            .iter()
            .map(|tr| (tr.def_idx, tr.name.clone()))
            .collect();
        for (trait_idx, (def_idx, name)) in trait_meta.into_iter().enumerate() {
            let tref = TraitRef { file_id, trait_idx };
            self.traits_by_name.entry(name).or_default().push(tref);
            self.trait_info_by_def
                .insert(DefRef { file_id, def_idx }, tref);
        }
    }

    fn ensure_mod_chain(&mut self, mod_id: &ModId) {
        let mut cur = ModId::crate_root(mod_id.crate_id);
        self.modules.entry(cur.clone()).or_default();
        for seg in &mod_id.path {
            let next = cur.child(seg.clone());
            self.modules
                .entry(cur.clone())
                .or_default()
                .children
                .entry(seg.clone())
                .or_insert_with(|| next.clone());
            self.modules.entry(next.clone()).or_default();
            cur = next;
        }
    }

    fn remove_file_entries(&mut self, file_id: FileId) {
        let entry = &self.files[file_id.0 as usize];
        let crate_id = entry.crate_id;
        let file_mod_path = entry.mod_path.clone();

        let mut def_names = FxHashSet::default();
        let mut touched_mods: FxHashSet<ModId> = FxHashSet::default();
        touched_mods.insert(ModId {
            crate_id,
            path: file_mod_path.clone(),
        });
        touched_mods.insert(ModId::crate_root(crate_id));

        for (def_idx, def) in entry.summary.defs.iter().enumerate() {
            def_names.insert(def.name.clone());
            let dref = DefRef { file_id, def_idx };
            self.children_by_parent.remove(&dref);
            self.trait_info_by_def.remove(&dref);

            let mut full_path = file_mod_path.clone();
            full_path.extend(def.mod_path.iter().cloned());
            touched_mods.insert(ModId {
                crate_id,
                path: full_path.clone(),
            });
            if def.kind == DefKind::Module {
                full_path.push(def.name.clone());
                touched_mods.insert(ModId {
                    crate_id,
                    path: full_path,
                });
            }
        }
        for u in &entry.summary.uses {
            let mut full_path = file_mod_path.clone();
            full_path.extend(u.mod_path.iter().cloned());
            touched_mods.insert(ModId {
                crate_id,
                path: full_path,
            });
        }

        for name in def_names {
            if let Some(vec) = self.defs_by_name.get_mut(&name) {
                vec.retain(|r| r.file_id != file_id);
            }
        }

        for mid in touched_mods {
            if let Some(scope) = self.modules.get_mut(&mid) {
                for vec in scope.items.values_mut() {
                    vec.retain(|r| r.file_id != file_id);
                }
                scope.items.retain(|_, v| !v.is_empty());
                scope.uses.retain(|(fid, _)| *fid != file_id);
            }
        }

        let impl_heads: Vec<TypeHead> = entry.summary.impls.iter().map(ImplInfo::head).collect();
        let impl_traits: Vec<String> = entry
            .summary
            .impls
            .iter()
            .filter_map(ImplInfo::trait_short_name)
            .collect();
        for h in impl_heads {
            if let Some(vec) = self.impls_by_head.get_mut(&h) {
                vec.retain(|r| r.file_id != file_id);
            }
        }
        for tn in impl_traits {
            if let Some(vec) = self.impls_by_trait.get_mut(&tn) {
                vec.retain(|r| r.file_id != file_id);
            }
        }

        let trait_names: Vec<String> = entry
            .summary
            .traits
            .iter()
            .map(|t| t.name.clone())
            .collect();
        for tr in trait_names {
            if let Some(vec) = self.traits_by_name.get_mut(&tr) {
                vec.retain(|r| r.file_id != file_id);
            }
        }
    }

    fn find_crate_id(&self, path: &Path) -> Option<usize> {
        self.crates
            .iter()
            .position(|c| path.starts_with(&c.root_dir))
    }

    pub fn crate_name(&self, crate_id: Option<usize>) -> Option<&str> {
        crate_id.and_then(|id| self.crates.get(id).map(|c| c.name.as_str()))
    }

    pub fn crate_id_by_name(&self, name: &str) -> Option<usize> {
        self.crates.iter().position(|c| c.name == name)
    }
}

fn parse_paths_parallel(rs_paths: Vec<PathBuf>) -> Vec<(PathBuf, FileSummary)> {
    if rs_paths.is_empty() {
        return Vec::new();
    }
    rayon::ThreadPoolBuilder::new()
        .num_threads(4)
        .build()
        .map(|pool| {
            pool.install(|| {
                rs_paths
                    .into_par_iter()
                    .filter_map(|path| {
                        let src = fs::read_to_string(&path).ok()?;
                        let summary = parse_file(&src);
                        Some((path, summary))
                    })
                    .collect()
            })
        })
        .unwrap_or_default()
}

#[cfg(target_os = "macos")]
fn release_unused_memory() {
    unsafe extern "C" {
        fn malloc_zone_pressure_relief(zone: *mut std::ffi::c_void, goal: usize) -> usize;
    }
    unsafe {
        malloc_zone_pressure_relief(std::ptr::null_mut(), 0);
    }
}

#[cfg(not(target_os = "macos"))]
fn release_unused_memory() {}

pub fn canonicalize_or_keep(path: &Path) -> PathBuf {
    fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

fn discover_crates(cargo_tomls: &[PathBuf]) -> Vec<CrateInfo> {
    let mut crates = Vec::new();
    for toml_path in cargo_tomls {
        let Ok(content) = fs::read_to_string(toml_path) else {
            continue;
        };
        let Some(name) = parse_package_name(&content) else {
            continue;
        };
        let Some(root_dir) = toml_path.parent() else {
            continue;
        };
        crates.push(CrateInfo {
            name: name.replace('-', "_"),
            root_dir: root_dir.to_path_buf(),
            src_dir: root_dir.join("src"),
            extern_crates: FxHashMap::default(),
        });
    }
    crates
}

fn parse_package_name(toml: &str) -> Option<String> {
    let mut in_package = false;
    for raw_line in toml.lines() {
        let line = raw_line.trim();
        if line.starts_with('[') {
            in_package = line == "[package]";
            continue;
        }
        if !in_package {
            continue;
        }
        if let Some(rest) = line.strip_prefix("name") {
            let rest = rest.trim_start();
            if let Some(val) = rest.strip_prefix('=') {
                let val = val.split('#').next().unwrap_or("").trim();
                let val = val.trim_matches('"').trim_matches('\'');
                if !val.is_empty() {
                    return Some(val.to_string());
                }
            }
        }
    }
    None
}

fn compute_file_mod_path(path: &Path, krate: Option<&CrateInfo>, root: &Path) -> Vec<String> {
    let base = krate
        .map(|c| {
            if path.starts_with(&c.src_dir) {
                c.src_dir.as_path()
            } else {
                c.root_dir.as_path()
            }
        })
        .unwrap_or(root);
    let Ok(rel) = path.strip_prefix(base) else {
        return Vec::new();
    };
    let mut segs: Vec<String> = rel
        .components()
        .filter_map(|c| c.as_os_str().to_str().map(str::to_string))
        .collect();
    if krate.is_none() && segs.first().map(String::as_str) == Some("src") {
        segs.remove(0);
    }
    if let Some(last) = segs.last_mut()
        && let Some(stem) = last.strip_suffix(".rs")
    {
        *last = stem.to_string();
    }
    if matches!(
        segs.last().map(String::as_str),
        Some("mod" | "lib" | "main")
    ) {
        segs.pop();
    }
    segs
}
