use std::fs;
use std::path::{Path, PathBuf};

use ignore::WalkBuilder;
use ra_ap_syntax::ast::{self, HasName};
use ra_ap_syntax::{AstNode, Edition, NodeOrToken, SourceFile, SyntaxNode, TextRange};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::deps::ExternalCrateCatalog;
use crate::parse::{Def, DefKind, FileSummary, ImplBlock, TypeHead, parse_file, strip_raw_ident};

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
    pub items: FxHashMap<String, Vec<DefRef>>,
    pub children: FxHashMap<String, ModId>,
    pub uses: Vec<(FileId, usize)>,
    pub files: Vec<FileId>,
    pub parent: Option<ModId>,
    pub extern_crates: FxHashMap<String, String>,
}

#[derive(Debug, Clone)]
pub struct Crate {
    pub name: String,
    pub root_dir: PathBuf,
    pub src_dir: PathBuf,
    pub extern_crates: FxHashMap<String, String>,
}

#[derive(Debug, Clone)]
pub struct IndexedFile {
    pub path: PathBuf,
    pub crate_id: Option<usize>,
    pub mod_path: Vec<String>,
    pub is_external: bool,
    pub summary: FileSummary,
}

impl IndexedFile {
    fn sub_mod(&self, rel: &[String]) -> ModId {
        let mut path = Vec::with_capacity(self.mod_path.len() + rel.len());
        path.extend_from_slice(&self.mod_path);
        path.extend_from_slice(rel);
        ModId {
            crate_id: self.crate_id,
            path,
        }
    }
}

#[derive(Debug, Clone)]
struct UnloadedModuleFile {
    path: PathBuf,
    is_external: bool,
}

#[derive(Default)]
pub struct WorkspaceIndex {
    pub root: PathBuf,
    pub crates: Vec<Crate>,
    pub files: Vec<IndexedFile>,
    pub path_to_id: FxHashMap<PathBuf, FileId>,
    pub modules: FxHashMap<ModId, ModuleScope>,
    unloaded_mods: FxHashMap<ModId, UnloadedModuleFile>,
    test_mods: FxHashSet<ModId>,
    pub impls_by_head: FxHashMap<TypeHead, Vec<ImplRef>>,
    pub impls_by_trait: FxHashMap<String, Vec<ImplRef>>,
    pub assoc_bounds_by_trait: FxHashMap<String, Vec<(DefRef, String)>>,
    pub open_buffers: FxHashMap<PathBuf, String>,
    pub external_catalog: ExternalCrateCatalog,
    checked_external_crates: FxHashSet<String>,
    ast_cache: FxHashMap<FileId, SourceFile>,
    pub core_traits: Option<FxHashMap<&'static str, DefRef>>,
}

impl WorkspaceIndex {
    pub fn scan(root: &Path) -> Self {
        let root = resolve_workspace_root(&canonicalize_or_keep(root));
        let (mut rs_paths, mut cargo_tomls, mut cargo_locks) = (Vec::new(), Vec::new(), Vec::new());

        let walker = WalkBuilder::new(&root)
            .hidden(true)
            .git_ignore(true)
            .git_global(true)
            .git_exclude(true)
            .filter_entry(|e| {
                e.depth() == 0
                    || (!matches!(
                        e.file_name().to_str().unwrap_or(""),
                        "target" | ".git" | "node_modules"
                    ) && !(e.file_type().is_some_and(|ft| ft.is_dir())
                        && e.path().join(".git").exists()))
            })
            .build();

        for dir_item in walker
            .flatten()
            .filter(|e| e.file_type().is_some_and(|ft| ft.is_file()))
        {
            let path = dir_item.into_path();
            match path.file_name().and_then(|n| n.to_str()) {
                Some("Cargo.toml") => cargo_tomls.push(path),
                Some("Cargo.lock") => cargo_locks.push(path),
                _ if path.extension().and_then(|e| e.to_str()) == Some("rs") => rs_paths.push(path),
                _ => {}
            }
        }

        for cand in std::iter::once(root.join("Cargo.lock")).chain(
            cargo_tomls
                .iter()
                .filter_map(|p| p.parent().map(|d| d.join("Cargo.lock"))),
        ) {
            if cand.is_file() && !cargo_locks.contains(&cand) {
                cargo_locks.push(cand);
            }
        }

        let mut external_catalog = ExternalCrateCatalog::build(&cargo_locks);
        let mut crates: Vec<Crate> = cargo_tomls
            .iter()
            .filter_map(|p| {
                let root_dir = p.parent()?.to_path_buf();
                let (name, extern_crates) = external_catalog.register_manifest(&root_dir);
                Some(Crate {
                    name: name?.replace('-', "_"),
                    src_dir: root_dir.join("src"),
                    root_dir,
                    extern_crates,
                })
            })
            .collect();
        crates.sort_by(|a, b| {
            b.root_dir
                .components()
                .count()
                .cmp(&a.root_dir.components().count())
        });

        let mut index = WorkspaceIndex {
            root,
            crates,
            external_catalog,
            ..Default::default()
        };
        let fids: Vec<FileId> = parse_paths_parallel(rs_paths)
            .into_iter()
            .map(|(path, summary)| index.push_file(path, summary, None, false))
            .collect();
        for fid in fids {
            index.register_file(fid);
        }
        release_unused_memory();
        index
    }

    pub fn load_unloaded_mod(&mut self, mod_id: &ModId) {
        let mut cur = ModId::crate_root(mod_id.crate_id);
        for seg in &mod_id.path {
            cur = cur.child(seg.clone());
            if let Some(unloaded) = self.unloaded_mods.remove(&cur) {
                if self.path_to_id.contains_key(&unloaded.path) {
                    continue;
                }
                let Ok(text) = fs::read_to_string(&unloaded.path) else {
                    continue;
                };
                let summary = parse_file(&text);
                let fid = FileId(self.files.len() as u32);
                self.path_to_id.insert(unloaded.path.clone(), fid);
                self.files.push(IndexedFile {
                    path: unloaded.path,
                    crate_id: cur.crate_id,
                    mod_path: cur.path.clone(),
                    is_external: unloaded.is_external,
                    summary,
                });
                self.register_file(fid);
            }
        }
    }

    pub fn load_unloaded_mod_for_path(&mut self, path: &Path) {
        let canon = canonicalize_or_keep(path);
        while !self.path_to_id.contains_key(&canon) {
            let next = self.unloaded_mods.iter().find_map(|(mid, unloaded)| {
                if unloaded.path == canon {
                    return Some(mid.clone());
                }
                let is_dir_mod = matches!(
                    unloaded.path.file_name().and_then(|n| n.to_str()),
                    Some("mod.rs" | "lib.rs" | "main.rs")
                );
                if is_dir_mod && unloaded.path.parent().is_some_and(|d| canon.starts_with(d)) {
                    return Some(mid.clone());
                }
                None
            });
            let Some(mid) = next else {
                break;
            };
            self.load_unloaded_mod(&mid);
        }
    }

    pub fn ensure_external_crate(&mut self, crate_ident: &str) -> bool {
        if self.crates.iter().any(|c| c.name == crate_ident) {
            return true;
        }
        if !self.checked_external_crates.insert(crate_ident.to_string())
            || !self.external_catalog.has_crate(crate_ident)
        {
            return false;
        }
        let Some(raw_dir) = self.external_catalog.crate_dir(crate_ident) else {
            return false;
        };
        let crate_dir = canonicalize_or_keep(&raw_dir);
        let (_, dep_aliases) = self.external_catalog.register_manifest(&crate_dir);
        let src_dir = crate_dir.join("src");
        let scan_root = if src_dir.is_dir() {
            src_dir.clone()
        } else {
            crate_dir.clone()
        };

        let walker = WalkBuilder::new(&scan_root)
            .hidden(false)
            .git_ignore(false)
            .git_global(false)
            .git_exclude(false)
            .filter_entry(|e| {
                e.depth() == 0
                    || !matches!(
                        e.file_name().to_str().unwrap_or(""),
                        "target" | ".git" | "tests" | "benches" | "examples" | "fuzz"
                    )
            })
            .build();
        let rs_paths: Vec<PathBuf> = walker
            .flatten()
            .filter(|e| e.file_type().is_some_and(|ft| ft.is_file()))
            .map(|e| e.into_path())
            .filter(|p| {
                p.extension().and_then(|e| e.to_str()) == Some("rs")
                    && !self.path_to_id.contains_key(p)
            })
            .collect();

        let crate_id = self.crates.len();
        self.crates.push(Crate {
            name: crate_ident.to_string(),
            root_dir: crate_dir,
            src_dir,
            extern_crates: dep_aliases,
        });
        let fids: Vec<FileId> = parse_paths_parallel(rs_paths)
            .into_iter()
            .map(|(path, summary)| self.push_file(path, summary, Some(crate_id), true))
            .collect();
        for fid in fids {
            self.register_file(fid);
        }
        if crate_ident == "core" {
            self.core_traits = None;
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
        let fids: Vec<FileId> = files
            .into_iter()
            .map(|(path, src)| {
                let summary = parse_file(&src);
                index.open_buffers.insert(path.clone(), src);
                index.push_file(path, summary, None, false)
            })
            .collect();
        for fid in fids {
            index.register_file(fid);
        }
        index
    }

    pub fn get_file(&self, id: FileId) -> &IndexedFile {
        &self.files[id.0 as usize]
    }
    pub fn get_def(&self, r: DefRef) -> &Def {
        &self.files[r.file_id.0 as usize].summary.defs[r.def_idx]
    }
    pub fn get_impl(&self, r: ImplRef) -> &ImplBlock {
        &self.files[r.file_id.0 as usize].summary.impls[r.impl_idx]
    }

    pub fn children_of(&self, parent: DefRef) -> Vec<DefRef> {
        self.get_file(parent.file_id)
            .summary
            .defs
            .iter()
            .enumerate()
            .filter(|(_, d)| d.parent_def == Some(parent.def_idx))
            .map(|(def_idx, _)| DefRef {
                file_id: parent.file_id,
                def_idx,
            })
            .collect()
    }

    pub fn file_ast(&mut self, file_id: FileId) -> Option<SourceFile> {
        if let Some(sf) = self.ast_cache.get(&file_id) {
            return Some(sf.clone());
        }
        let path = self.get_file(file_id).path.clone();
        let sf = SourceFile::parse(&self.file_text(&path)?, Edition::CURRENT).tree();
        if self.ast_cache.len() >= 1024 {
            self.ast_cache.clear();
        }
        self.ast_cache.insert(file_id, sf.clone());
        Some(sf)
    }

    pub fn syntax_at(&mut self, file_id: FileId, range: TextRange) -> Option<SyntaxNode> {
        let sf = self.file_ast(file_id)?;
        let node = match sf.syntax().covering_element(range) {
            NodeOrToken::Node(n) => n,
            NodeOrToken::Token(t) => t.parent()?,
        };
        node.ancestors().find(|n| n.text_range() == range)
    }

    pub fn ast_node<N: AstNode>(&mut self, file_id: FileId, range: TextRange) -> Option<N> {
        let sf = self.file_ast(file_id)?;
        let node = match sf.syntax().covering_element(range) {
            NodeOrToken::Node(n) => n,
            NodeOrToken::Token(t) => t.parent()?,
        };
        node.ancestors()
            .find_map(|n| N::cast(n).filter(|c| c.syntax().text_range() == range))
    }

    pub fn def_node<N: AstNode>(&mut self, r: DefRef) -> Option<N> {
        let range = self.get_def(r).range;
        self.ast_node(r.file_id, range)
    }

    pub fn impl_node(&mut self, r: ImplRef) -> Option<ast::Impl> {
        let range = self.get_impl(r).range;
        self.ast_node(r.file_id, range)
    }

    pub fn def_mod_id(&self, r: DefRef) -> ModId {
        let f = self.get_file(r.file_id);
        let mut path = f.mod_path.clone();
        path.extend(f.summary.defs[r.def_idx].mod_path.iter().cloned());
        ModId {
            crate_id: f.crate_id,
            path,
        }
    }

    pub fn impl_mod_id(&self, r: ImplRef) -> ModId {
        let f = self.get_file(r.file_id);
        let mut path = f.mod_path.clone();
        path.extend(f.summary.impls[r.impl_idx].mod_path.iter().cloned());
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

    pub fn enclosing_mod_id(&self, file_id: FileId, node: &SyntaxNode) -> ModId {
        let mut mod_id = self.file_mod_id(file_id);
        let mut inline: Vec<String> = node
            .ancestors()
            .filter_map(ast::Module::cast)
            .filter(|m| m.item_list().is_some())
            .filter_map(|m| m.name().map(|n| strip_raw_ident(&n.text())))
            .collect();
        inline.reverse();
        mod_id.path.extend(inline);
        mod_id
    }

    pub fn is_test_file(&self, fid: FileId) -> bool {
        let f = self.get_file(fid);
        let base = f
            .crate_id
            .map(|cid| self.crates[cid].root_dir.as_path())
            .unwrap_or(&self.root);
        if let Ok(rel) = f.path.strip_prefix(base)
            && rel
                .components()
                .next()
                .is_some_and(|c| c.as_os_str() == "tests")
        {
            return true;
        }
        let mut cur = ModId::crate_root(f.crate_id);
        for seg in &f.mod_path {
            cur = cur.child(seg.clone());
            if self.test_mods.contains(&cur) {
                return true;
            }
        }
        false
    }

    pub fn has_indexed_file(&self, path: &Path) -> bool {
        let canon = canonicalize_or_keep(path);
        if let Some(&fid) = self.path_to_id.get(&canon) {
            return self.files[fid.0 as usize].crate_id.is_some();
        }
        self.unloaded_mods.values().any(|m| m.path == canon)
    }

    pub fn connect_external_file(&mut self, canon_path: &Path) -> bool {
        if self.has_indexed_file(canon_path) {
            return true;
        }
        let Some(crate_ident) = self.external_catalog.crate_for_path(canon_path) else {
            return false;
        };
        if !self.ensure_external_crate(&crate_ident) {
            return false;
        }
        self.load_unloaded_mod_for_path(canon_path);
        self.has_indexed_file(canon_path)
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
        self.open_buffers
            .get(&canon)
            .cloned()
            .or_else(|| fs::read_to_string(&canon).ok())
    }

    pub fn set_file_text(&mut self, path: &Path, text: String) -> FileId {
        let canon = canonicalize_or_keep(path);
        self.open_buffers.insert(canon.clone(), text.clone());
        self.reindex_file(&canon, &text)
    }

    pub fn close_file(&mut self, path: &Path) {
        let canon = canonicalize_or_keep(path);
        self.open_buffers.remove(&canon);
        if let Ok(t) = fs::read_to_string(&canon) {
            self.reindex_file(&canon, &t);
        }
    }

    pub fn reload_from_disk(&mut self, path: &Path) {
        let canon = canonicalize_or_keep(path);
        if !self.open_buffers.contains_key(&canon)
            && let Ok(t) = fs::read_to_string(&canon)
        {
            self.reindex_file(&canon, &t);
        }
    }

    fn reindex_file(&mut self, path: &Path, text: &str) -> FileId {
        self.load_unloaded_mod_for_path(path);
        let summary = parse_file(text);
        let file_id = if let Some(&fid) = self.path_to_id.get(path) {
            for scope in self.modules.values_mut() {
                for vec in scope.items.values_mut() {
                    vec.retain(|r| r.file_id != fid);
                }
                scope.items.retain(|_, v| !v.is_empty());
                scope.uses.retain(|(id, _)| *id != fid);
            }
            for vec in self.impls_by_head.values_mut() {
                vec.retain(|r| r.file_id != fid);
            }
            for vec in self.impls_by_trait.values_mut() {
                vec.retain(|r| r.file_id != fid);
            }
            for vec in self.assoc_bounds_by_trait.values_mut() {
                vec.retain(|(r, _)| r.file_id != fid);
            }
            self.files[fid.0 as usize].summary = summary;
            self.register_file(fid);
            fid
        } else {
            let fid = self.push_file(
                path.to_path_buf(),
                summary,
                None,
                !path.starts_with(&self.root),
            );
            self.register_file(fid);
            fid
        };
        self.ast_cache.remove(&file_id);
        file_id
    }

    fn push_file(
        &mut self,
        path: PathBuf,
        summary: FileSummary,
        explicit_crate_id: Option<usize>,
        is_external: bool,
    ) -> FileId {
        let file_id = FileId(self.files.len() as u32);
        let crate_id = explicit_crate_id.or_else(|| {
            self.crates
                .iter()
                .position(|c| path.starts_with(&c.root_dir))
        });
        let mod_path = compute_file_mod_path(&path, crate_id.map(|i| &self.crates[i]), &self.root);
        self.path_to_id.insert(path.clone(), file_id);
        self.files.push(IndexedFile {
            path,
            crate_id,
            mod_path,
            is_external,
            summary,
        });
        file_id
    }

    fn register_file(&mut self, file_id: FileId) {
        let file = &self.files[file_id.0 as usize];
        let file_mod = file.sub_mod(&[]);
        ensure_mod_chain(&mut self.modules, &file_mod);
        let scope = self.modules.entry(file_mod).or_default();
        if !scope.files.contains(&file_id) {
            scope.files.push(file_id);
        }

        for (def_idx, d) in file.summary.defs.iter().enumerate() {
            if d.parent_def.is_some() || d.impl_idx.is_some() {
                continue;
            }
            let mod_id = file.sub_mod(&d.mod_path);
            let dref = DefRef { file_id, def_idx };
            ensure_mod_chain(&mut self.modules, &mod_id);
            self.modules
                .entry(mod_id.clone())
                .or_default()
                .items
                .entry(d.name.clone())
                .or_default()
                .push(dref);
            if d.kind == DefKind::Module {
                let child = mod_id.child(&d.name);
                link_child_mod(&mut self.modules, mod_id, d.name.clone(), child.clone());
                let cs = self.modules.entry(child).or_default();
                if !cs.files.contains(&file_id) {
                    cs.files.push(file_id);
                }
            } else if d.kind == DefKind::Macro && d.is_pub {
                self.modules
                    .entry(ModId::crate_root(file.crate_id))
                    .or_default()
                    .items
                    .entry(d.name.clone())
                    .or_default()
                    .push(dref);
            }
        }

        for (use_idx, u) in file.summary.uses.iter().enumerate() {
            let mod_id = file.sub_mod(&u.mod_path);
            ensure_mod_chain(&mut self.modules, &mod_id);
            self.modules
                .entry(mod_id)
                .or_default()
                .uses
                .push((file_id, use_idx));
        }

        for ec in &file.summary.extern_crates {
            let local = ec.alias.as_ref().unwrap_or(&ec.name);
            let mod_id = file.sub_mod(&ec.mod_path);
            if mod_id.path.is_empty()
                && let Some(cid) = file.crate_id
            {
                self.crates[cid]
                    .extern_crates
                    .insert(local.clone(), ec.name.clone());
            }
            self.modules
                .entry(mod_id)
                .or_default()
                .extern_crates
                .insert(local.clone(), ec.name.clone());
        }

        for (impl_idx, imp) in file.summary.impls.iter().enumerate() {
            let iref = ImplRef { file_id, impl_idx };
            self.impls_by_head
                .entry(imp.self_head.clone())
                .or_default()
                .push(iref);
            if let Some(tn) = &imp.trait_short {
                self.impls_by_trait
                    .entry(tn.clone())
                    .or_default()
                    .push(iref);
            }
        }

        for ab in &file.summary.assoc_bounds {
            let owner = DefRef {
                file_id,
                def_idx: ab.owner_trait_idx,
            };
            self.assoc_bounds_by_trait
                .entry(ab.bound_trait_short.clone())
                .or_default()
                .push((owner, ab.assoc_name.clone()));
        }

        self.register_mod_decls(file_id);
    }

    fn register_mod_decls(&mut self, file_id: FileId) {
        let file = &self.files[file_id.0 as usize];
        let in_crate_src = file
            .crate_id
            .is_some_and(|cid| file.path.starts_with(&self.crates[cid].src_dir));

        for md in &file.summary.mod_decls {
            let parent = file.sub_mod(&md.mod_path);
            let child = parent.child(&md.name);
            if md.is_cfg_test {
                self.test_mods.insert(child.clone());
            }
            let target_path = if let Some(attr) = &md.path_attr {
                file.path
                    .parent()
                    .map(|d| canonicalize_or_keep(&d.join(attr)))
            } else if !in_crate_src {
                resolve_mod_decl_file(&file.path, &md.mod_path, &md.name)
            } else {
                None
            };
            let Some(target_path) = target_path else {
                continue;
            };
            if let Some(&tfid) = self.path_to_id.get(&target_path) {
                let tmod = self.files[tfid.0 as usize].sub_mod(&[]);
                if md.is_cfg_test {
                    self.test_mods.insert(tmod.clone());
                }
                link_child_mod(&mut self.modules, parent, md.name.clone(), tmod);
            } else if target_path.is_file() {
                link_child_mod(&mut self.modules, parent, md.name.clone(), child.clone());
                self.unloaded_mods.insert(
                    child,
                    UnloadedModuleFile {
                        path: target_path,
                        is_external: file.is_external,
                    },
                );
            }
        }
    }

    pub fn crate_name(&self, crate_id: Option<usize>) -> Option<&str> {
        crate_id.and_then(|id| self.crates.get(id).map(|c| c.name.as_str()))
    }

    pub fn crate_id_by_name(&self, name: &str) -> Option<usize> {
        self.crates.iter().position(|c| c.name == name)
    }
}

fn ensure_mod_chain(modules: &mut FxHashMap<ModId, ModuleScope>, mod_id: &ModId) {
    let mut cur = ModId::crate_root(mod_id.crate_id);
    modules.entry(cur.clone()).or_default();
    for seg in &mod_id.path {
        let next = cur.child(seg.clone());
        modules
            .entry(cur.clone())
            .or_default()
            .children
            .entry(seg.clone())
            .or_insert_with(|| next.clone());
        modules.entry(next.clone()).or_default();
        cur = next;
    }
}

fn link_child_mod(
    modules: &mut FxHashMap<ModId, ModuleScope>,
    parent: ModId,
    name: String,
    child: ModId,
) {
    modules
        .entry(parent.clone())
        .or_default()
        .children
        .insert(name, child.clone());
    modules.entry(child).or_default().parent = Some(parent);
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
                    .filter_map(|p| Some((p.clone(), parse_file(&fs::read_to_string(&p).ok()?))))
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

pub(crate) fn resolve_workspace_root(root: &Path) -> PathBuf {
    // `core_arch` inside rustup's sysroot is mounted into `core` via `#[path]`; promote it to `core`.
    let parts: Vec<&str> = root
        .components()
        .filter_map(|c| c.as_os_str().to_str())
        .collect();
    if let Some(pos) = parts.windows(2).rposition(|w| w == ["library", "stdarch"]) {
        let core_dir: PathBuf = root
            .components()
            .take(pos + 1)
            .collect::<PathBuf>()
            .join("core");
        if core_dir.join("Cargo.toml").is_file() {
            return core_dir;
        }
    }

    // If spawned in a member subcrate, walk up to the enclosing Cargo `[workspace]`.
    if !manifest_has_workspace(&root.join("Cargo.toml")) {
        let mut cur = root.parent();
        while let Some(dir) = cur {
            if manifest_has_workspace(&dir.join("Cargo.toml")) {
                return dir.to_path_buf();
            }
            if dir.join(".git").exists() {
                break;
            }
            cur = dir.parent();
        }
    }

    root.to_path_buf()
}

fn manifest_has_workspace(manifest: &Path) -> bool {
    let Ok(content) = fs::read_to_string(manifest) else {
        return false;
    };
    #[derive(serde::Deserialize)]
    struct WorkspaceSection {
        workspace: Option<serde::de::IgnoredAny>,
    }
    toml::from_str::<WorkspaceSection>(&content).is_ok_and(|m| m.workspace.is_some())
}

pub fn canonicalize_or_keep(path: &Path) -> PathBuf {
    fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

fn compute_file_mod_path(path: &Path, krate: Option<&Crate>, root: &Path) -> Vec<String> {
    let base = krate.map_or(root, |c| {
        if path.starts_with(&c.src_dir) {
            &c.src_dir
        } else {
            &c.root_dir
        }
    });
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

fn resolve_mod_decl_file(
    file_path: &Path,
    inline_mod_path: &[String],
    name: &str,
) -> Option<PathBuf> {
    let dir = file_path.parent()?;
    let stem = file_path.file_stem()?.to_str()?;
    let mut base = if matches!(stem, "mod" | "lib" | "main") {
        dir.to_path_buf()
    } else {
        dir.join(stem)
    };
    for seg in inline_mod_path {
        base.push(seg);
    }
    for cand in [
        base.join(format!("{name}.rs")),
        base.join(name).join("mod.rs"),
    ] {
        if cand.is_file() {
            return Some(canonicalize_or_keep(&cand));
        }
    }
    None
}
