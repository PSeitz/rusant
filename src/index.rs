use std::fs;
use std::path::{Path, PathBuf};

use ignore::WalkBuilder;
use ra_ap_syntax::ast::{self, HasName};
use ra_ap_syntax::{AstNode, NodeOrToken, SmolStr, SourceFile, SyntaxNode, TextRange};
use rustc_hash::{FxHashMap, FxHashSet};
use tantivy_common::read_u32_vint;
use tantivy_stacker::{ArenaHashMap, ExpUnrolledLinkedList, MemoryArena};

use crate::deps::{ExternalCrateCatalog, manifest_has_workspace};
use crate::parse::{
    Def, DefKind, DefOwner, FileIndexData, FileSummary, ImplBlock, ImplTarget, ModuleDeclaration,
    UseImport, parse_file, parse_source_file, strip_raw_prefix,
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
        let mut path = self.path.clone();
        path.push(name.into());
        Self {
            crate_id: self.crate_id,
            path,
        }
    }

    pub fn parent(&self, index: &WorkspaceIndex) -> Self {
        if let Some(p) = index.modules.get(self).and_then(|s| s.parent.as_ref()) {
            return p.clone();
        }
        let mut path = self.path.clone();
        path.pop();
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
    fn push_file(&mut self, fid: FileId) {
        if !self.files.contains(&fid) {
            self.files.push(fid);
        }
    }
    fn push_item(&mut self, name: SmolStr, dref: DefRef) {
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
    fn inline_module(&self, mod_idx: u16) -> ModId {
        let mut path = self.mod_path.clone();
        path.extend(self.summary.mod_path(mod_idx).iter().cloned());
        ModId {
            crate_id: self.crate_id,
            path,
        }
    }
}

/// Maps Rust identifiers to the files that contain them.
///
/// Newly indexed files append to `postings` (`tantivy-stacker`). Because `postings` is
/// append-only, edited files store their current identifiers in `edited_files`. Lookups skip
/// stale `postings` entries for files in `edited_files` and check `edited_files` instead.
#[derive(Default)]
struct IdentifierIndex {
    postings: ArenaHashMap,
    arena: MemoryArena,
    edited_files: FxHashMap<FileId, Vec<SmolStr>>,
}

impl IdentifierIndex {
    fn add_file(&mut self, file_id: FileId, identifiers: &[SmolStr]) {
        for identifier in identifiers {
            self.postings.mutate_or_create(
                identifier.as_bytes(),
                |existing: Option<ExpUnrolledLinkedList>| {
                    let mut list = existing.unwrap_or_default();
                    list.writer(&mut self.arena).write_u32_vint(file_id.0);
                    list
                },
            );
        }
    }

    fn replace_file(&mut self, file_id: FileId, identifiers: Vec<SmolStr>) {
        self.edited_files.insert(file_id, identifiers);
    }

    fn files_containing(&self, identifiers: &[SmolStr]) -> Vec<FileId> {
        let mut out = Vec::new();
        let mut seen = FxHashSet::default();
        let mut buf = Vec::new();
        for identifier in identifiers {
            if let Some(list) = self
                .postings
                .get::<ExpUnrolledLinkedList>(identifier.as_bytes())
            {
                buf.clear();
                list.read_to_end(&self.arena, &mut buf);
                let mut cursor = &buf[..];
                while !cursor.is_empty() {
                    let fid = FileId(read_u32_vint(&mut cursor));
                    if !self.edited_files.contains_key(&fid) && seen.insert(fid) {
                        out.push(fid);
                    }
                }
            }
        }
        for (&fid, file_identifiers) in &self.edited_files {
            if identifiers.iter().any(|id| file_identifiers.contains(id)) && seen.insert(fid) {
                out.push(fid);
            }
        }
        out
    }
}

#[derive(Default)]
pub struct WorkspaceIndex {
    pub root: PathBuf,
    pub crates: Vec<Crate>,
    pub files: Vec<IndexedFile>,
    pub path_to_id: FxHashMap<PathBuf, FileId>,
    pub modules: FxHashMap<ModId, ModuleScope>,
    deferred_modules: FxHashMap<ModId, (PathBuf, bool)>,
    test_modules: FxHashSet<ModId>,
    identifier_index: IdentifierIndex,
    pub impls_by_target: FxHashMap<ImplTarget, Vec<ImplRef>>,
    pub associated_type_bounds_by_trait: FxHashMap<SmolStr, Vec<(DefRef, SmolStr)>>,
    pub open_buffers: FxHashMap<PathBuf, String>,
    pub external_catalog: ExternalCrateCatalog,
    tried_external_crates: FxHashSet<SmolStr>,
    syntax_cache: Vec<(FileId, SourceFile)>,
    pub core_traits: Option<FxHashMap<&'static str, DefRef>>,
}

impl WorkspaceIndex {
    pub fn scan(root: &Path) -> Self {
        let root = resolve_workspace_root(&canonicalize_or_keep(root));
        let (mut rs_paths, mut cargo_tomls) = (Vec::new(), Vec::new());

        for path in walk_files(&root, true, |e| {
            !matches!(
                e.file_name().to_str().unwrap_or(""),
                "target" | ".git" | "node_modules"
            ) && !(e.file_type().is_some_and(|ft| ft.is_dir()) && e.path().join(".git").exists())
        }) {
            if path.file_name().and_then(|n| n.to_str()) == Some("Cargo.toml") {
                cargo_tomls.push(path);
            } else if path.extension().and_then(|e| e.to_str()) == Some("rs") {
                rs_paths.push(path);
            }
        }

        let mut cargo_locks: Vec<PathBuf> = std::iter::once(root.join("Cargo.lock"))
            .chain(
                cargo_tomls
                    .iter()
                    .filter_map(|p| Some(p.parent()?.join("Cargo.lock"))),
            )
            .filter(|p| p.is_file())
            .collect();
        cargo_locks.sort();
        cargo_locks.dedup();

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
        crates.sort_by_key(|c| std::cmp::Reverse(c.root_dir.components().count()));

        let mut index = WorkspaceIndex {
            root,
            crates,
            external_catalog,
            ..Default::default()
        };
        index.index_files(rs_paths, None, false);
        index
    }

    fn index_files(&mut self, rs_paths: Vec<PathBuf>, crate_id: Option<usize>, is_external: bool) {
        let pending: Vec<_> = parallel_filter_map(rs_paths, |p| {
            let text = fs::read_to_string(&p).ok()?;
            Some((p, parse_file(&text)))
        })
        .into_iter()
        .map(|(path, (summary, index_data))| {
            (
                self.insert_file(path, summary, crate_id, None, is_external),
                index_data,
            )
        })
        .collect();
        self.register_files(pending);
        release_unused_memory();
    }

    fn register_files(&mut self, pending: Vec<(FileId, FileIndexData)>) {
        for (fid, index_data) in pending {
            let identifiers = self.register_file(fid, index_data);
            self.identifier_index.add_file(fid, &identifiers);
        }
    }

    pub fn load_deferred_module(&mut self, mod_id: &ModId) {
        let mut cur = ModId::crate_root(mod_id.crate_id);
        for seg in &mod_id.path {
            cur = cur.child(seg.clone());
            let Some((path, is_external)) = self.deferred_modules.remove(&cur) else {
                continue;
            };
            if self.path_to_id.contains_key(&path) {
                continue;
            }
            let Ok(text) = fs::read_to_string(&path) else {
                continue;
            };
            let (summary, index_data) = parse_file(&text);
            let fid = self.insert_file(
                path,
                summary,
                cur.crate_id,
                Some(cur.path.clone()),
                is_external,
            );
            let identifiers = self.register_file(fid, index_data);
            self.identifier_index.add_file(fid, &identifiers);
        }
    }

    pub fn load_deferred_module_for_path(&mut self, path: &Path) {
        if self.deferred_modules.is_empty() || self.path_to_id.contains_key(path) {
            return;
        }
        let canon = canonicalize_or_keep(path);
        while !self.path_to_id.contains_key(&canon) {
            let Some(mid) = self.deferred_modules.iter().find_map(|(mid, (upath, _))| {
                let is_dir_mod = upath
                    .file_stem()
                    .and_then(|s| s.to_str())
                    .is_some_and(is_module_root_stem);
                (upath == &canon
                    || (is_dir_mod && upath.parent().is_some_and(|d| canon.starts_with(d))))
                .then(|| mid.clone())
            }) else {
                break;
            };
            self.load_deferred_module(&mid);
        }
    }

    pub fn load_external_crate(&mut self, crate_ident: &str) -> Option<usize> {
        if let Some(id) = self.crates.iter().position(|c| c.name == crate_ident) {
            return Some(id);
        }
        if !self.tried_external_crates.insert(SmolStr::new(crate_ident))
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
        self.index_files(rs_paths, Some(crate_id), true);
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
        let pending: Vec<_> = files
            .into_iter()
            .map(|(path, src)| {
                let (summary, index_data) = parse_file(&src);
                index.open_buffers.insert(path.clone(), src);
                (
                    index.insert_file(path, summary, None, None, false),
                    index_data,
                )
            })
            .collect();
        index.register_files(pending);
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
                    .target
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
            DefOwner::Impl(iidx) => sum.impls[iidx as usize].trait_name.as_deref(),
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

    fn owned_defs(&self, file_id: FileId, owner: DefOwner) -> impl Iterator<Item = DefRef> + '_ {
        self.get_file(file_id)
            .summary
            .defs
            .iter()
            .enumerate()
            .filter(move |(_, d)| d.owner == owner)
            .map(move |(def_idx, _)| DefRef {
                file_id,
                def_idx: def_idx as u32,
            })
    }

    pub fn children_of(&self, parent: DefRef) -> impl Iterator<Item = DefRef> + '_ {
        self.owned_defs(parent.file_id, DefOwner::Def(parent.def_idx))
    }

    pub fn find_child(&self, parent: DefRef, name: &str, kind: Option<DefKind>) -> Option<DefRef> {
        self.children_of(parent).find(|&c| {
            let d = self.get_def(c);
            d.name == name && kind.is_none_or(|k| d.kind == k)
        })
    }

    pub fn module_uses(&self, mod_id: &ModId) -> Vec<UseImport> {
        self.modules
            .get(mod_id)
            .into_iter()
            .flat_map(|s| &s.files)
            .flat_map(|&fid| {
                let file = self.get_file(fid);
                mod_id
                    .path
                    .strip_prefix(file.mod_path.as_slice())
                    .into_iter()
                    .flat_map(move |rel| {
                        file.summary
                            .uses
                            .iter()
                            .filter(move |u| file.summary.mod_path(u.mod_idx) == rel)
                            .cloned()
                    })
            })
            .collect()
    }

    pub fn impl_items(&self, iref: ImplRef) -> impl Iterator<Item = DefRef> + '_ {
        self.owned_defs(iref.file_id, DefOwner::Impl(iref.impl_idx))
    }

    pub fn trait_impls(&self, trait_name: &str) -> Vec<ImplRef> {
        self.identifier_index
            .files_containing(&[SmolStr::new(trait_name)])
            .into_iter()
            .flat_map(|fid| {
                self.get_file(fid)
                    .summary
                    .impls
                    .iter()
                    .enumerate()
                    .filter_map(move |(ii, imp)| {
                        (imp.trait_name.as_deref() == Some(trait_name)).then_some(ImplRef {
                            file_id: fid,
                            impl_idx: ii as u32,
                        })
                    })
            })
            .collect()
    }

    fn cached_syntax(&mut self, file_id: FileId) -> Option<SourceFile> {
        let pos = self
            .syntax_cache
            .iter()
            .position(|(id, _)| *id == file_id)?;
        let cached = self.syntax_cache.remove(pos);
        let sf = cached.1.clone();
        self.syntax_cache.push(cached);
        Some(sf)
    }

    pub fn file_syntax_with_text(&mut self, file_id: FileId, text: &str) -> SourceFile {
        if let Some(sf) = self.cached_syntax(file_id) {
            return sf;
        }
        let sf = parse_source_file(text);
        if self.syntax_cache.len() >= 64 {
            self.syntax_cache.remove(0);
        }
        self.syntax_cache.push((file_id, sf.clone()));
        sf
    }

    pub fn file_syntax(&mut self, file_id: FileId) -> Option<SourceFile> {
        if let Some(sf) = self.cached_syntax(file_id) {
            return Some(sf);
        }
        let text = self.file_text(&self.get_file(file_id).path)?;
        Some(self.file_syntax_with_text(file_id, &text))
    }

    pub fn syntax_at(&mut self, file_id: FileId, range: TextRange) -> Option<SyntaxNode> {
        let sf = self.file_syntax(file_id)?;
        let node = match sf.syntax().covering_element(range) {
            NodeOrToken::Node(n) => n,
            NodeOrToken::Token(t) => t.parent()?,
        };
        node.ancestors().find(|n| n.text_range() == range)
    }

    fn syntax_node<N: AstNode>(&mut self, file_id: FileId, range: TextRange) -> Option<N> {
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
        self.syntax_node(r.file_id, self.get_def(r).range)
    }

    pub fn def_type_syntax(&mut self, r: DefRef) -> Option<ast::Type> {
        self.syntax_at(r.file_id, self.get_def(r).range)?
            .children()
            .find_map(ast::Type::cast)
    }

    pub fn impl_node(&mut self, r: ImplRef) -> Option<ast::Impl> {
        self.syntax_node(r.file_id, self.get_impl(r).range)
    }

    pub fn def_mod_id(&self, r: DefRef) -> ModId {
        let f = self.get_file(r.file_id);
        f.inline_module(f.summary.defs[r.def_idx as usize].mod_idx)
    }

    pub fn impl_mod_id(&self, r: ImplRef) -> ModId {
        let f = self.get_file(r.file_id);
        f.inline_module(f.summary.impls[r.impl_idx as usize].mod_idx)
    }

    pub fn enclosing_mod_id(&self, file_id: FileId, node: &SyntaxNode) -> ModId {
        let mut mod_id = self.get_file(file_id).inline_module(0);
        let mut inline: Vec<SmolStr> = node
            .ancestors()
            .filter_map(ast::Module::cast)
            .filter(|m| m.item_list().is_some())
            .filter_map(|m| m.name().map(|n| SmolStr::new(strip_raw_prefix(n.text()))))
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
            .is_ok_and(|rel| rel.starts_with("tests"))
        {
            return true;
        }
        let mut cur = ModId::crate_root(f.crate_id);
        f.mod_path.iter().any(|seg| {
            cur = cur.child(seg.clone());
            self.test_modules.contains(&cur)
        })
    }

    pub fn contains_file(&self, canon: &Path) -> bool {
        self.file_id(canon)
            .is_some_and(|fid| self.files[fid.0 as usize].crate_id.is_some())
            || self.deferred_modules.values().any(|(p, _)| p == canon)
    }

    pub fn try_load_external_file(&mut self, canon_path: &Path) -> bool {
        if self.contains_file(canon_path) {
            return true;
        }
        let Some(krate) = self.external_catalog.crate_for_path(canon_path) else {
            return false;
        };
        if self.load_external_crate(&krate).is_some() {
            self.load_deferred_module_for_path(canon_path);
        }
        self.contains_file(canon_path)
    }

    pub fn file_id(&self, path: &Path) -> Option<FileId> {
        self.path_to_id
            .get(path)
            .or_else(|| self.path_to_id.get(&canonicalize_or_keep(path)))
            .copied()
    }

    pub fn file_text(&self, path: &Path) -> Option<String> {
        self.open_buffers
            .get(path)
            .or_else(|| self.open_buffers.get(&canonicalize_or_keep(path)))
            .cloned()
            .or_else(|| fs::read_to_string(path).ok())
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
        self.load_deferred_module_for_path(path);
        let (summary, index_data) = parse_file(text);
        let (file_id, was_indexed) = if let Some(&fid) = self.path_to_id.get(path) {
            for scope in self.modules.values_mut() {
                scope.items.retain(|_, v| {
                    v.retain(|r| r.file_id != fid);
                    !v.is_empty()
                });
            }
            self.impls_by_target
                .values_mut()
                .for_each(|v| v.retain(|r| r.file_id != fid));
            self.associated_type_bounds_by_trait
                .values_mut()
                .for_each(|v| v.retain(|(r, _)| r.file_id != fid));
            self.files[fid.0 as usize].summary = summary;
            (fid, true)
        } else {
            (
                self.insert_file(
                    path.to_path_buf(),
                    summary,
                    None,
                    None,
                    !path.starts_with(&self.root),
                ),
                false,
            )
        };
        let identifiers = self.register_file(file_id, index_data);
        if was_indexed {
            self.identifier_index.replace_file(file_id, identifiers);
        } else {
            self.identifier_index.add_file(file_id, &identifiers);
        }
        self.syntax_cache.retain(|(id, _)| *id != file_id);
        file_id
    }

    fn insert_file(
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
            file_module_path(&path, crate_id.map(|i| &self.crates[i]), &self.root)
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

    fn register_file(&mut self, file_id: FileId, index_data: FileIndexData) -> Vec<SmolStr> {
        let file = &self.files[file_id.0 as usize];
        let file_mod = file.inline_module(0);
        ensure_module_chain(&mut self.modules, &file_mod).push_file(file_id);

        for (def_idx, d) in file.summary.defs.iter().enumerate() {
            if d.owner != DefOwner::Module {
                continue;
            }
            let mod_id = file.inline_module(d.mod_idx);
            let dref = DefRef {
                file_id,
                def_idx: def_idx as u32,
            };
            ensure_module_chain(&mut self.modules, &mod_id).push_item(d.name.clone(), dref);
            if d.kind == DefKind::Module {
                let child = mod_id.child(d.name.clone());
                link_child_module(&mut self.modules, mod_id, d.name.clone(), child)
                    .push_file(file_id);
            } else if d.kind == DefKind::Macro && d.is_pub {
                self.modules
                    .entry(ModId::crate_root(file.crate_id))
                    .or_default()
                    .push_item(d.name.clone(), dref);
            }
        }

        if let Some(cid) = file.crate_id
            && file.mod_path.is_empty()
        {
            self.crates[cid]
                .extern_crates
                .extend(index_data.root_extern_crates);
        }
        for (impl_idx, imp) in file.summary.impls.iter().enumerate() {
            self.impls_by_target
                .entry(imp.target.clone())
                .or_default()
                .push(ImplRef {
                    file_id,
                    impl_idx: impl_idx as u32,
                });
        }
        for (def_idx, assoc_name, bound_trait_name) in index_data.associated_type_bounds {
            self.associated_type_bounds_by_trait
                .entry(bound_trait_name)
                .or_default()
                .push((DefRef { file_id, def_idx }, assoc_name));
        }
        self.register_module_declarations(file_id, index_data.module_declarations);
        index_data.identifiers
    }

    pub fn files_containing_identifiers(&self, identifiers: &[SmolStr]) -> Vec<FileId> {
        self.identifier_index.files_containing(identifiers)
    }

    fn register_module_declarations(
        &mut self,
        file_id: FileId,
        module_declarations: Vec<ModuleDeclaration>,
    ) {
        let file = &self.files[file_id.0 as usize];
        let in_crate_src = file
            .crate_id
            .is_some_and(|cid| file.path.starts_with(&self.crates[cid].src_dir));

        for md in module_declarations {
            let parent = file.inline_module(md.mod_idx);
            let child = parent.child(md.name.clone());
            if md.is_cfg_test {
                self.test_modules.insert(child.clone());
            }
            let target_path = md
                .path_attr
                .as_deref()
                .and_then(|a| file.path.parent().map(|d| canonicalize_or_keep(&d.join(a))))
                .or_else(|| {
                    (!in_crate_src).then(|| {
                        resolve_module_declaration_file(
                            &file.path,
                            file.summary.mod_path(md.mod_idx),
                            &md.name,
                        )
                    })?
                });
            let Some(target_path) = target_path else {
                continue;
            };
            if let Some(&tfid) = self.path_to_id.get(&target_path) {
                let tmod = self.files[tfid.0 as usize].inline_module(0);
                if md.is_cfg_test {
                    self.test_modules.insert(tmod.clone());
                }
                link_child_module(&mut self.modules, parent, md.name, tmod);
            } else if target_path.is_file() {
                link_child_module(&mut self.modules, parent, md.name, child.clone());
                self.deferred_modules
                    .insert(child, (target_path, file.is_external));
            }
        }
    }

    pub fn crate_name(&self, crate_id: Option<usize>) -> Option<&str> {
        crate_id.and_then(|id| self.crates.get(id).map(|c| c.name.as_str()))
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

fn ensure_module_chain<'a>(
    modules: &'a mut FxHashMap<ModId, ModuleScope>,
    mod_id: &ModId,
) -> &'a mut ModuleScope {
    let mut cur = ModId::crate_root(mod_id.crate_id);
    for seg in &mod_id.path {
        let next = cur.child(seg.clone());
        modules
            .entry(cur)
            .or_default()
            .children
            .entry(seg.clone())
            .or_insert_with(|| next.clone());
        cur = next;
    }
    modules.entry(cur).or_default()
}

fn link_child_module(
    modules: &mut FxHashMap<ModId, ModuleScope>,
    parent: ModId,
    name: SmolStr,
    child: ModId,
) -> &mut ModuleScope {
    modules
        .entry(parent.clone())
        .or_default()
        .children
        .insert(name, child.clone());
    let scope = modules.entry(child).or_default();
    scope.parent = Some(parent);
    scope
}

pub fn parallel_filter_map<T: Send, R: Send>(
    items: Vec<T>,
    f: impl Fn(T) -> Option<R> + Sync,
) -> Vec<R> {
    if items.len() <= 1 {
        return items.into_iter().filter_map(f).collect();
    }
    let threads = std::thread::available_parallelism()
        .map_or(4, usize::from)
        .min(4)
        .min(items.len());
    let queue = std::sync::Mutex::new(items.into_iter());
    std::thread::scope(|s| {
        let workers: Vec<_> = (0..threads)
            .map(|_| {
                s.spawn(|| {
                    std::iter::from_fn(|| queue.lock().unwrap().next())
                        .filter_map(&f)
                        .collect::<Vec<_>>()
                })
            })
            .collect();
        workers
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

fn is_module_root_stem(stem: &str) -> bool {
    matches!(stem, "mod" | "lib" | "main")
}

pub(crate) fn resolve_workspace_root(root: &Path) -> PathBuf {
    let parts: Vec<_> = root.components().collect();
    if let Some(pos) = parts
        .windows(2)
        .rposition(|w| w[0].as_os_str() == "library" && w[1].as_os_str() == "stdarch")
    {
        let core = parts[..=pos].iter().collect::<PathBuf>().join("core");
        if core.join("Cargo.toml").is_file() {
            return core;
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

fn file_module_path(path: &Path, krate: Option<&Crate>, root: &Path) -> Vec<SmolStr> {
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
    if krate.is_none() && segs.first().is_some_and(|s| s == "src") {
        segs.remove(0);
    }
    if let Some(last) = segs.last_mut()
        && let Some(stem) = last.strip_suffix(".rs")
    {
        *last = SmolStr::new(stem);
    }
    if segs.last().is_some_and(|s| is_module_root_stem(s)) {
        segs.pop();
    }
    segs
}

fn resolve_module_declaration_file(
    file_path: &Path,
    inline_mod_path: &[SmolStr],
    name: &str,
) -> Option<PathBuf> {
    let (dir, stem) = (file_path.parent()?, file_path.file_stem()?.to_str()?);
    let mut base = if is_module_root_stem(stem) {
        dir.to_path_buf()
    } else {
        dir.join(stem)
    };
    base.extend(inline_mod_path.iter().map(SmolStr::as_str));
    [
        base.join(format!("{name}.rs")),
        base.join(name).join("mod.rs"),
    ]
    .into_iter()
    .find(|p| p.is_file())
    .map(|p| canonicalize_or_keep(&p))
}
