use std::fs;
use std::path::{Path, PathBuf};

use ignore::WalkBuilder;
use ra_ap_syntax::ast::{self, HasName};
use ra_ap_syntax::{AstNode, NodeOrToken, SmolStr, SourceFile, SyntaxNode, TextRange};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::deps::{ExternalCrateCatalog, manifest_has_workspace};
use crate::parse::{
    Def, DefKind, DefOwner, FileSummary, ImplBlock, TypeHead, parse_file, parse_source_file,
    strip_raw_ident,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct FileId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct DefRef {
    pub file_id: FileId,
    pub def_idx: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ImplRef {
    pub file_id: FileId,
    pub impl_idx: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ModId {
    pub crate_id: Option<usize>,
    pub path: Vec<SmolStr>,
}

impl ModId {
    pub fn crate_root(crate_id: Option<usize>) -> Self {
        Self {
            crate_id,
            path: Vec::new(),
        }
    }

    pub fn child(&self, name: impl Into<SmolStr>) -> Self {
        let mut path = Vec::with_capacity(self.path.len() + 1);
        path.extend(self.path.iter().cloned());
        path.push(name.into());
        Self {
            crate_id: self.crate_id,
            path,
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct ModuleScope {
    pub items: FxHashMap<SmolStr, Vec<DefRef>>,
    pub children: FxHashMap<SmolStr, ModId>,
    pub files: Vec<FileId>,
    pub parent: Option<ModId>,
}

impl ModuleScope {
    fn add_file(&mut self, fid: FileId) {
        if !self.files.contains(&fid) {
            self.files.push(fid);
        }
    }

    fn add_item(&mut self, name: SmolStr, dref: DefRef) {
        self.items.entry(name).or_default().push(dref);
    }
}

#[derive(Debug, Clone)]
pub struct Crate {
    pub name: SmolStr,
    pub root_dir: PathBuf,
    pub src_dir: PathBuf,
    pub extern_crates: FxHashMap<SmolStr, SmolStr>,
}

#[derive(Debug, Clone)]
pub struct IndexedFile {
    pub path: PathBuf,
    pub crate_id: Option<usize>,
    pub mod_path: Vec<SmolStr>,
    pub is_external: bool,
    pub summary: FileSummary,
}

impl IndexedFile {
    fn sub_mod(&self, mod_idx: u16) -> ModId {
        let rel = self.summary.mod_path(mod_idx);
        let mut path = Vec::with_capacity(self.mod_path.len() + rel.len());
        path.extend(self.mod_path.iter().cloned());
        path.extend(rel.iter().cloned());
        ModId {
            crate_id: self.crate_id,
            path,
        }
    }
}

#[derive(Default)]
pub struct WorkspaceIndex {
    pub root: PathBuf,
    pub crates: Vec<Crate>,
    pub files: Vec<IndexedFile>,
    pub path_to_id: FxHashMap<PathBuf, FileId>,
    pub modules: FxHashMap<ModId, ModuleScope>,
    unloaded_mods: FxHashMap<ModId, (PathBuf, bool)>,
    test_mods: FxHashSet<ModId>,
    pub impls_by_head: FxHashMap<TypeHead, Vec<ImplRef>>,
    pub impls_by_trait: FxHashMap<SmolStr, Vec<ImplRef>>,
    pub assoc_bounds_by_trait: FxHashMap<SmolStr, Vec<(DefRef, SmolStr)>>,
    pub open_buffers: FxHashMap<PathBuf, String>,
    pub external_catalog: ExternalCrateCatalog,
    checked_external_crates: FxHashSet<SmolStr>,
    ast_cache: Vec<(FileId, SourceFile)>,
    pub core_traits: Option<FxHashMap<&'static str, DefRef>>,
}

impl WorkspaceIndex {
    pub fn scan(root: &Path) -> Self {
        let root = resolve_workspace_root(&canonicalize_or_keep(root));
        let (mut rs_paths, mut cargo_tomls, mut cargo_locks) = (Vec::new(), Vec::new(), Vec::new());

        for path in walk_files(&root, true, |e| {
            !matches!(
                e.file_name().to_str().unwrap_or(""),
                "target" | ".git" | "node_modules"
            ) && !(e.file_type().is_some_and(|ft| ft.is_dir()) && e.path().join(".git").exists())
        }) {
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
                    name: SmolStr::new(name?.replace('-', "_")),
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
        index.ingest_paths(rs_paths, None, false);
        index
    }

    fn ingest_paths(&mut self, rs_paths: Vec<PathBuf>, crate_id: Option<usize>, is_external: bool) {
        let fids: Vec<FileId> = par_filter_map(rs_paths, |p| {
            let text = fs::read_to_string(&p).ok()?;
            Some((p, parse_file(&text)))
        })
        .into_iter()
        .map(|(path, summary)| self.push_file(path, summary, crate_id, None, is_external))
        .collect();
        for fid in fids {
            self.register_file(fid);
        }
        release_unused_memory();
    }

    pub fn load_unloaded_mod(&mut self, mod_id: &ModId) {
        let mut cur = ModId::crate_root(mod_id.crate_id);
        for seg in &mod_id.path {
            cur = cur.child(seg.clone());
            let Some((path, is_external)) = self.unloaded_mods.remove(&cur) else {
                continue;
            };
            if self.path_to_id.contains_key(&path) {
                continue;
            }
            let Ok(text) = fs::read_to_string(&path) else {
                continue;
            };
            let fid = self.push_file(
                path,
                parse_file(&text),
                cur.crate_id,
                Some(cur.path.clone()),
                is_external,
            );
            self.register_file(fid);
        }
    }

    pub fn load_unloaded_mod_for_path(&mut self, path: &Path) {
        let canon = canonicalize_or_keep(path);
        while !self.path_to_id.contains_key(&canon) {
            let Some(mid) = self.unloaded_mods.iter().find_map(|(mid, (upath, _))| {
                let is_dir_mod = matches!(
                    upath.file_name().and_then(|n| n.to_str()),
                    Some("mod.rs" | "lib.rs" | "main.rs")
                );
                (upath == &canon
                    || (is_dir_mod && upath.parent().is_some_and(|d| canon.starts_with(d))))
                .then(|| mid.clone())
            }) else {
                break;
            };
            self.load_unloaded_mod(&mid);
        }
    }

    pub fn ensure_external_crate(&mut self, crate_ident: &str) -> Option<usize> {
        if let Some(id) = self.crate_id_by_name(crate_ident) {
            return Some(id);
        }
        if !self
            .checked_external_crates
            .insert(SmolStr::new(crate_ident))
            || !self.external_catalog.has_crate(crate_ident)
        {
            return None;
        }
        let crate_dir = canonicalize_or_keep(&self.external_catalog.crate_dir(crate_ident)?);
        let (_, extern_crates) = self.external_catalog.register_manifest(&crate_dir);
        let src_dir = crate_dir.join("src");
        let scan_root = if src_dir.is_dir() {
            &src_dir
        } else {
            &crate_dir
        };

        let rs_paths: Vec<PathBuf> = walk_files(scan_root, false, |e| {
            let name = e.file_name().to_str().unwrap_or("");
            if e.file_type().is_some_and(|ft| ft.is_dir()) {
                !matches!(
                    name,
                    "target" | ".git" | "tests" | "benches" | "examples" | "fuzz"
                )
            } else {
                name.ends_with(".rs")
            }
        })
        .into_iter()
        .filter(|p| !self.path_to_id.contains_key(p))
        .collect();

        let crate_id = self.crates.len();
        self.crates.push(Crate {
            name: SmolStr::new(crate_ident),
            root_dir: crate_dir,
            src_dir,
            extern_crates,
        });
        self.ingest_paths(rs_paths, Some(crate_id), true);
        if crate_ident == "core" {
            self.core_traits = None;
        }
        Some(crate_id)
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
                index.push_file(path, summary, None, None, false)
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
        &self.files[r.file_id.0 as usize].summary.defs[r.def_idx as usize]
    }
    pub fn get_impl(&self, r: ImplRef) -> &ImplBlock {
        &self.files[r.file_id.0 as usize].summary.impls[r.impl_idx as usize]
    }

    pub fn def_container(&self, r: DefRef) -> Option<String> {
        let sum = &self.get_file(r.file_id).summary;
        match sum.defs[r.def_idx as usize].owner {
            DefOwner::Module => None,
            DefOwner::Def(pidx) => {
                let p = &sum.defs[pidx as usize];
                Some(match p.owner {
                    DefOwner::Def(gp) => format!("{}::{}", sum.defs[gp as usize].name, p.name),
                    _ => p.name.to_string(),
                })
            }
            DefOwner::Impl(iidx) => Some(
                sum.impls[iidx as usize]
                    .self_head
                    .short_name()
                    .map_or_else(|| "Self".into(), |s| s.to_string()),
            ),
        }
    }

    pub fn def_trait_name(&self, r: DefRef) -> Option<&str> {
        let sum = &self.get_file(r.file_id).summary;
        match sum.defs[r.def_idx as usize].owner {
            DefOwner::Def(pidx) => {
                let p = &sum.defs[pidx as usize];
                (p.kind == DefKind::Trait).then_some(p.name.as_str())
            }
            DefOwner::Impl(iidx) => sum.impls[iidx as usize].trait_short.as_deref(),
            DefOwner::Module => None,
        }
    }

    pub fn parent_of(&self, r: DefRef) -> Option<DefRef> {
        match self.get_def(r).owner {
            DefOwner::Def(def_idx) => Some(DefRef {
                file_id: r.file_id,
                def_idx,
            }),
            _ => None,
        }
    }

    pub fn children_of(&self, parent: DefRef) -> impl Iterator<Item = DefRef> + '_ {
        self.get_file(parent.file_id)
            .summary
            .defs
            .iter()
            .enumerate()
            .filter(move |(_, d)| d.owner == DefOwner::Def(parent.def_idx))
            .map(move |(def_idx, _)| DefRef {
                file_id: parent.file_id,
                def_idx: def_idx as u32,
            })
    }

    pub fn find_child(&self, parent: DefRef, name: &str, kind: Option<DefKind>) -> Option<DefRef> {
        self.children_of(parent).find(|&c| {
            let d = self.get_def(c);
            d.name == name && kind.is_none_or(|k| d.kind == k)
        })
    }

    fn module_files<'a>(
        &'a self,
        mod_id: &'a ModId,
    ) -> impl Iterator<Item = (FileId, &'a IndexedFile, &'a [SmolStr])> {
        self.modules
            .get(mod_id)
            .into_iter()
            .flat_map(|s| &s.files)
            .filter_map(|&fid| {
                let file = self.get_file(fid);
                let rel = mod_id.path.strip_prefix(file.mod_path.as_slice())?;
                Some((fid, file, rel))
            })
    }

    pub fn module_uses(&self, mod_id: &ModId) -> Vec<(FileId, u32)> {
        self.module_files(mod_id)
            .flat_map(|(fid, file, rel)| {
                file.summary
                    .uses
                    .iter()
                    .enumerate()
                    .filter(move |(_, u)| file.summary.mod_path(u.mod_idx) == rel)
                    .map(move |(uidx, _)| (fid, uidx as u32))
            })
            .collect()
    }

    pub fn module_extern_crate(&self, mod_id: &ModId, name: &str) -> Option<SmolStr> {
        self.module_files(mod_id).find_map(|(_, file, rel)| {
            file.summary.extern_crates.iter().find_map(|ec| {
                (file.summary.mod_path(ec.mod_idx) == rel
                    && ec.alias.as_deref().unwrap_or(ec.name.as_str()) == name)
                    .then(|| ec.name.clone())
            })
        })
    }

    pub fn impl_items(&self, iref: ImplRef) -> impl Iterator<Item = DefRef> + '_ {
        self.get_file(iref.file_id)
            .summary
            .defs
            .iter()
            .enumerate()
            .filter(move |(_, d)| d.owner == DefOwner::Impl(iref.impl_idx))
            .map(move |(def_idx, _)| DefRef {
                file_id: iref.file_id,
                def_idx: def_idx as u32,
            })
    }

    fn cached_ast(&mut self, file_id: FileId) -> Option<SourceFile> {
        let pos = self.ast_cache.iter().position(|(id, _)| *id == file_id)?;
        let entry = self.ast_cache.remove(pos);
        let sf = entry.1.clone();
        self.ast_cache.push(entry);
        Some(sf)
    }

    pub fn file_ast_with_text(&mut self, file_id: FileId, text: &str) -> SourceFile {
        if let Some(sf) = self.cached_ast(file_id) {
            return sf;
        }
        let sf = parse_source_file(text);
        if self.ast_cache.len() >= 64 {
            self.ast_cache.remove(0);
        }
        self.ast_cache.push((file_id, sf.clone()));
        sf
    }

    pub fn file_ast(&mut self, file_id: FileId) -> Option<SourceFile> {
        if let Some(sf) = self.cached_ast(file_id) {
            return Some(sf);
        }
        let path = self.get_file(file_id).path.clone();
        let text = self.file_text(&path)?;
        Some(self.file_ast_with_text(file_id, &text))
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
        self.syntax_at(file_id, range)?
            .ancestors()
            .take_while(|n| n.text_range() == range)
            .find_map(N::cast)
    }

    pub fn def_at_range(
        &self,
        file_id: FileId,
        range: TextRange,
        kind: Option<DefKind>,
    ) -> Option<DefRef> {
        let def_idx = self
            .get_file(file_id)
            .summary
            .defs
            .iter()
            .position(|d| d.range == range && kind.is_none_or(|k| d.kind == k))?;
        Some(DefRef {
            file_id,
            def_idx: def_idx as u32,
        })
    }

    pub fn def_node<N: AstNode>(&mut self, r: DefRef) -> Option<N> {
        self.ast_node(r.file_id, self.get_def(r).range)
    }

    pub fn def_ty_ast(&mut self, r: DefRef) -> Option<ast::Type> {
        self.syntax_at(r.file_id, self.get_def(r).range)?
            .children()
            .find_map(ast::Type::cast)
    }

    pub fn impl_node(&mut self, r: ImplRef) -> Option<ast::Impl> {
        self.ast_node(r.file_id, self.get_impl(r).range)
    }

    pub fn def_mod_id(&self, r: DefRef) -> ModId {
        let f = self.get_file(r.file_id);
        f.sub_mod(f.summary.defs[r.def_idx as usize].mod_idx)
    }

    pub fn impl_mod_id(&self, r: ImplRef) -> ModId {
        let f = self.get_file(r.file_id);
        f.sub_mod(f.summary.impls[r.impl_idx as usize].mod_idx)
    }

    pub fn file_mod_id(&self, file_id: FileId) -> ModId {
        self.get_file(file_id).sub_mod(0)
    }

    pub fn enclosing_mod_id(&self, file_id: FileId, node: &SyntaxNode) -> ModId {
        let mut mod_id = self.file_mod_id(file_id);
        let mut inline: Vec<SmolStr> = node
            .ancestors()
            .filter_map(ast::Module::cast)
            .filter(|m| m.item_list().is_some())
            .filter_map(|m| m.name().map(|n| SmolStr::new(strip_raw_ident(n.text()))))
            .collect();
        inline.reverse();
        mod_id.path.extend(inline);
        mod_id
    }

    pub fn is_test_file(&self, fid: FileId) -> bool {
        let f = self.get_file(fid);
        let base = f.crate_id.map_or(self.root.as_path(), |cid| {
            self.crates[cid].root_dir.as_path()
        });
        if f.path
            .strip_prefix(base)
            .ok()
            .and_then(|rel| rel.components().next())
            .is_some_and(|c| c.as_os_str() == "tests")
        {
            return true;
        }
        let mut cur = ModId::crate_root(f.crate_id);
        f.mod_path.iter().any(|seg| {
            cur = cur.child(seg.clone());
            self.test_mods.contains(&cur)
        })
    }

    pub fn has_indexed_file(&self, path: &Path) -> bool {
        let canon = canonicalize_or_keep(path);
        self.path_to_id.get(&canon).map_or_else(
            || self.unloaded_mods.values().any(|(p, _)| p == &canon),
            |&fid| self.files[fid.0 as usize].crate_id.is_some(),
        )
    }

    pub fn connect_external_file(&mut self, canon_path: &Path) -> bool {
        if self.has_indexed_file(canon_path) {
            return true;
        }
        let Some(crate_ident) = self.external_catalog.crate_for_path(canon_path) else {
            return false;
        };
        if self.ensure_external_crate(&crate_ident).is_none() {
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
        self.open_buffers.get(path).cloned().or_else(|| {
            let canon = canonicalize_or_keep(path);
            self.open_buffers
                .get(&canon)
                .cloned()
                .or_else(|| fs::read_to_string(&canon).ok())
        })
    }

    pub fn set_file_text(&mut self, path: &Path, text: String) -> FileId {
        let canon = canonicalize_or_keep(path);
        self.open_buffers.insert(canon.clone(), text.clone());
        self.reindex_file(&canon, &text)
    }

    pub fn close_file(&mut self, path: &Path) {
        self.open_buffers.remove(&canonicalize_or_keep(path));
        self.reload_from_disk(path);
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
                scope
                    .items
                    .values_mut()
                    .for_each(|v| v.retain(|r| r.file_id != fid));
                scope.items.retain(|_, v| !v.is_empty());
            }
            self.impls_by_head
                .values_mut()
                .for_each(|v| v.retain(|r| r.file_id != fid));
            self.impls_by_trait
                .values_mut()
                .for_each(|v| v.retain(|r| r.file_id != fid));
            self.assoc_bounds_by_trait
                .values_mut()
                .for_each(|v| v.retain(|(r, _)| r.file_id != fid));
            self.files[fid.0 as usize].summary = summary;
            fid
        } else {
            self.push_file(
                path.to_path_buf(),
                summary,
                None,
                None,
                !path.starts_with(&self.root),
            )
        };
        self.register_file(file_id);
        self.ast_cache.retain(|(id, _)| *id != file_id);
        file_id
    }

    fn push_file(
        &mut self,
        path: PathBuf,
        summary: FileSummary,
        explicit_crate_id: Option<usize>,
        explicit_mod_path: Option<Vec<SmolStr>>,
        is_external: bool,
    ) -> FileId {
        let file_id = FileId(self.files.len() as u32);
        let crate_id = explicit_crate_id.or_else(|| {
            self.crates
                .iter()
                .position(|c| path.starts_with(&c.root_dir))
        });
        let mod_path = explicit_mod_path.unwrap_or_else(|| {
            compute_file_mod_path(&path, crate_id.map(|i| &self.crates[i]), &self.root)
        });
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
        let file_mod = file.sub_mod(0);
        ensure_mod_chain(&mut self.modules, &file_mod);
        self.modules.entry(file_mod).or_default().add_file(file_id);

        for (def_idx, d) in file.summary.defs.iter().enumerate() {
            if d.owner != DefOwner::Module {
                continue;
            }
            let mod_id = file.sub_mod(d.mod_idx);
            let dref = DefRef {
                file_id,
                def_idx: def_idx as u32,
            };
            ensure_mod_chain(&mut self.modules, &mod_id);
            self.modules
                .entry(mod_id.clone())
                .or_default()
                .add_item(d.name.clone(), dref);
            if d.kind == DefKind::Module {
                let child = mod_id.child(d.name.clone());
                link_child_mod(&mut self.modules, mod_id, d.name.clone(), child.clone());
                self.modules.entry(child).or_default().add_file(file_id);
            } else if d.kind == DefKind::Macro && d.is_pub {
                self.modules
                    .entry(ModId::crate_root(file.crate_id))
                    .or_default()
                    .add_item(d.name.clone(), dref);
            }
        }

        if let Some(cid) = file.crate_id
            && file.mod_path.is_empty()
        {
            for ec in &file.summary.extern_crates {
                if ec.mod_idx == 0 {
                    let local = ec.alias.as_ref().unwrap_or(&ec.name);
                    self.crates[cid]
                        .extern_crates
                        .insert(local.clone(), ec.name.clone());
                }
            }
        }

        for (impl_idx, imp) in file.summary.impls.iter().enumerate() {
            let iref = ImplRef {
                file_id,
                impl_idx: impl_idx as u32,
            };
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

        let assoc_bounds = std::mem::take(&mut self.files[file_id.0 as usize].summary.assoc_bounds);
        for ab in assoc_bounds {
            let owner = DefRef {
                file_id,
                def_idx: ab.owner_trait_idx,
            };
            self.assoc_bounds_by_trait
                .entry(ab.bound_trait_short)
                .or_default()
                .push((owner, ab.assoc_name));
        }

        self.register_mod_decls(file_id);
    }

    fn register_mod_decls(&mut self, file_id: FileId) {
        let mod_decls = std::mem::take(&mut self.files[file_id.0 as usize].summary.mod_decls);
        let file = &self.files[file_id.0 as usize];
        let in_crate_src = file
            .crate_id
            .is_some_and(|cid| file.path.starts_with(&self.crates[cid].src_dir));

        for md in mod_decls {
            let parent = file.sub_mod(md.mod_idx);
            let child = parent.child(md.name.clone());
            if md.is_cfg_test {
                self.test_mods.insert(child.clone());
            }
            let target_path = if let Some(attr) = &md.path_attr {
                file.path
                    .parent()
                    .map(|d| canonicalize_or_keep(&d.join(&**attr)))
            } else if !in_crate_src {
                resolve_mod_decl_file(&file.path, file.summary.mod_path(md.mod_idx), &md.name)
            } else {
                None
            };
            let Some(target_path) = target_path else {
                continue;
            };
            if let Some(&tfid) = self.path_to_id.get(&target_path) {
                let tmod = self.files[tfid.0 as usize].sub_mod(0);
                if md.is_cfg_test {
                    self.test_mods.insert(tmod.clone());
                }
                link_child_mod(&mut self.modules, parent, md.name, tmod);
            } else if target_path.is_file() {
                link_child_mod(&mut self.modules, parent, md.name, child.clone());
                self.unloaded_mods
                    .insert(child, (target_path, file.is_external));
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

fn walk_files(
    root: &Path,
    respect_ignore: bool,
    filter: impl Fn(&ignore::DirEntry) -> bool + Send + Sync + 'static,
) -> Vec<PathBuf> {
    WalkBuilder::new(root)
        .hidden(respect_ignore)
        .git_ignore(respect_ignore)
        .git_global(respect_ignore)
        .git_exclude(respect_ignore)
        .filter_entry(move |e| e.depth() == 0 || filter(e))
        .build()
        .flatten()
        .filter(|e| e.file_type().is_some_and(|ft| ft.is_file()))
        .map(|e| e.into_path())
        .collect()
}

fn ensure_mod_chain(modules: &mut FxHashMap<ModId, ModuleScope>, mod_id: &ModId) {
    let mut cur = ModId::crate_root(mod_id.crate_id);
    modules.entry(cur.clone()).or_default();
    for seg in &mod_id.path {
        let next = cur.child(seg.clone());
        modules
            .entry(cur)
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
    name: SmolStr,
    child: ModId,
) {
    modules
        .entry(parent.clone())
        .or_default()
        .children
        .insert(name, child.clone());
    modules.entry(child).or_default().parent = Some(parent);
}

pub fn par_filter_map<T: Send, R: Send>(
    items: Vec<T>,
    f: impl Fn(T) -> Option<R> + Sync,
) -> Vec<R> {
    let n = items.len();
    if n <= 1 {
        return items.into_iter().filter_map(f).collect();
    }
    let threads = std::thread::available_parallelism()
        .map_or(4, usize::from)
        .min(4)
        .min(n);
    let queue = std::sync::Mutex::new(items.into_iter());
    std::thread::scope(|s| {
        let handles: Vec<_> = (0..threads)
            .map(|_| {
                s.spawn(|| {
                    std::iter::from_fn(|| queue.lock().unwrap().next())
                        .filter_map(&f)
                        .collect::<Vec<_>>()
                })
            })
            .collect();
        handles
            .into_iter()
            .flat_map(|h| h.join().unwrap())
            .collect()
    })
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
    let parts: Vec<&str> = root
        .components()
        .filter_map(|c| c.as_os_str().to_str())
        .collect();
    if let Some(pos) = parts.windows(2).rposition(|w| w == ["library", "stdarch"]) {
        let core_dir = root
            .components()
            .take(pos + 1)
            .collect::<PathBuf>()
            .join("core");
        if core_dir.join("Cargo.toml").is_file() {
            return core_dir;
        }
    }
    if !manifest_has_workspace(&root.join("Cargo.toml")) {
        for dir in root.ancestors().skip(1) {
            if manifest_has_workspace(&dir.join("Cargo.toml")) {
                return dir.to_path_buf();
            }
            if dir.join(".git").exists() {
                break;
            }
        }
    }
    root.to_path_buf()
}

pub fn canonicalize_or_keep(path: &Path) -> PathBuf {
    fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

fn compute_file_mod_path(path: &Path, krate: Option<&Crate>, root: &Path) -> Vec<SmolStr> {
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
    let mut segs: Vec<SmolStr> = rel
        .components()
        .filter_map(|c| c.as_os_str().to_str().map(SmolStr::new))
        .collect();
    if krate.is_none() && segs.first().map(SmolStr::as_str) == Some("src") {
        segs.remove(0);
    }
    if let Some(last) = segs.last_mut()
        && let Some(stem) = last.strip_suffix(".rs")
    {
        *last = SmolStr::new(stem);
    }
    if matches!(
        segs.last().map(SmolStr::as_str),
        Some("mod" | "lib" | "main")
    ) {
        segs.pop();
    }
    segs
}

fn resolve_mod_decl_file(
    file_path: &Path,
    inline_mod_path: &[SmolStr],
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
        base.push(seg.as_str());
    }
    [
        base.join(format!("{name}.rs")),
        base.join(name).join("mod.rs"),
    ]
    .into_iter()
    .find(|cand| cand.is_file())
    .map(|cand| canonicalize_or_keep(&cand))
}
