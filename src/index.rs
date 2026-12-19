use std::path::{Path, PathBuf};
use std::sync::Arc;

use ra_ap_syntax::ast::{self, HasName};
use ra_ap_syntax::{AstNode, NodeOrToken, SmolStr, SourceFile, SyntaxNode, TextRange};
use rustc_hash::{FxHashMap, FxHashSet};
use tantivy_common::read_u32_vint;
use tantivy_stacker::{ArenaHashMap, ExpUnrolledLinkedList, MemoryArena};

use crate::deps::{ExternalCrateCatalog, manifest_has_workspace};
use crate::fs::{FileSystem, OsFileSystem};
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

#[derive(Debug, Clone, Default)]
pub struct Crate {
    pub name: SmolStr,
    pub root_dir: PathBuf,
    pub src_dir: PathBuf,
    pub root_file: Option<PathBuf>,
    pub deps: FxHashSet<SmolStr>,
    pub has_manifest: bool,
    pub is_external: bool,
    manifest_extern_crates: FxHashMap<SmolStr, SmolStr>,
    file_extern_crates: Vec<(FileId, SmolStr, SmolStr)>,
}

impl Crate {
    pub fn extern_crate_target(&self, name: &str) -> Option<&SmolStr> {
        self.file_extern_crates
            .iter()
            .rev()
            .find(|(_, local, _)| local == name)
            .map(|(_, _, target)| target)
            .or_else(|| self.manifest_extern_crates.get(name))
    }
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
    pub fn inline_module(&self, mod_idx: u16) -> ModId {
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

pub struct WorkspaceIndex {
    pub root: PathBuf,
    fs: Arc<dyn FileSystem>,
    pub crates: Vec<Crate>,
    pub files: Vec<IndexedFile>,
    pub path_to_id: FxHashMap<PathBuf, FileId>,
    pub modules: FxHashMap<ModId, ModuleScope>,
    deferred_modules: FxHashMap<ModId, (FileId, PathBuf, bool)>,
    test_modules: FxHashMap<ModId, Vec<FileId>>,
    identifier_index: IdentifierIndex,
    /// Maps a target name to `(declaring_file, alias_name, is_type_alias)`.
    aliases: FxHashMap<SmolStr, Vec<(FileId, SmolStr, bool)>>,
    impls_by_target: FxHashMap<ImplTarget, Vec<ImplRef>>,
    associated_type_bounds_by_trait: FxHashMap<SmolStr, Vec<(DefRef, SmolStr)>>,
    pub open_buffers: FxHashMap<PathBuf, String>,
    pub external_catalog: ExternalCrateCatalog,
    tried_external_crates: FxHashSet<SmolStr>,
    syntax_cache: Vec<(FileId, SourceFile)>,
    pub core_traits: Option<FxHashMap<&'static str, DefRef>>,
}

impl Default for WorkspaceIndex {
    fn default() -> Self {
        Self {
            root: PathBuf::new(),
            fs: Arc::new(OsFileSystem),
            crates: Vec::new(),
            files: Vec::new(),
            path_to_id: FxHashMap::default(),
            modules: FxHashMap::default(),
            deferred_modules: FxHashMap::default(),
            test_modules: FxHashMap::default(),
            identifier_index: IdentifierIndex::default(),
            aliases: FxHashMap::default(),
            impls_by_target: FxHashMap::default(),
            associated_type_bounds_by_trait: FxHashMap::default(),
            open_buffers: FxHashMap::default(),
            external_catalog: ExternalCrateCatalog::default(),
            tried_external_crates: FxHashSet::default(),
            syntax_cache: Vec::new(),
            core_traits: None,
        }
    }
}

impl WorkspaceIndex {
    pub fn scan(root: &Path) -> Self {
        Self::scan_with_fs(root, Arc::new(OsFileSystem))
    }

    pub fn scan_with_fs(root: &Path, fs: Arc<dyn FileSystem>) -> Self {
        let root = resolve_workspace_root(fs.as_ref(), &fs.canonicalize(root));
        let (mut rs_paths, mut cargo_tomls) = (Vec::new(), Vec::new());

        for path in fs.walk_files(&root, true, |fs, dir| {
            matches!(
                dir.file_name().and_then(|n| n.to_str()).unwrap_or(""),
                "target" | ".git" | "node_modules"
            ) || fs.exists(&dir.join(".git"))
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
            .filter(|p| fs.is_file(p))
            .collect();
        cargo_locks.sort();
        cargo_locks.dedup();

        let mut external_catalog = ExternalCrateCatalog::build(&cargo_locks, Arc::clone(&fs));
        cargo_tomls.sort_by_key(|p| p.components().count());
        let mut crates = Vec::new();
        for p in &cargo_tomls {
            let Some(root_dir) = p.parent().map(Path::to_path_buf) else {
                continue;
            };
            let manifest = external_catalog.register_manifest(&root_dir);
            let Some(pkg_name) = manifest.package_name else {
                continue;
            };
            let name = SmolStr::new(manifest.lib_name.unwrap_or(pkg_name).replace('-', "_"));
            let src_dir = root_dir.join("src");
            let main_rs = src_dir.join("main.rs");
            let externs = manifest.extern_aliases;
            let mut target_deps = manifest.direct_deps.clone();
            target_deps.insert(name.clone());
            let mut push_crate = |name, src_dir, root_file, deps| {
                crates.push(Crate {
                    name,
                    root_dir: root_dir.clone(),
                    src_dir,
                    root_file,
                    deps,
                    has_manifest: true,
                    is_external: false,
                    manifest_extern_crates: externs.clone(),
                    ..Default::default()
                });
            };
            push_crate(name.clone(), src_dir.clone(), None, manifest.direct_deps);
            if fs.is_file(&src_dir.join("lib.rs")) && fs.is_file(&main_rs) {
                push_crate(name, main_rs.clone(), Some(main_rs), target_deps.clone());
            }
            for rel_dir in ["src/bin", "tests", "examples", "benches"] {
                for ep in fs.list_dir(&root_dir.join(rel_dir)) {
                    let (root_file, t_src_dir) =
                        if fs.is_file(&ep) && ep.extension().is_some_and(|e| e == "rs") {
                            (ep.clone(), ep)
                        } else if fs.is_file(&ep.join("main.rs")) {
                            (ep.join("main.rs"), ep)
                        } else {
                            continue;
                        };
                    if let Some(stem) = t_src_dir.file_stem().and_then(|s| s.to_str()) {
                        push_crate(
                            SmolStr::new(stem.replace('-', "_")),
                            t_src_dir,
                            Some(root_file),
                            target_deps.clone(),
                        );
                    }
                }
            }
        }
        crates.sort_by_key(|c| {
            (
                std::cmp::Reverse(c.root_dir.components().count()),
                std::cmp::Reverse(c.root_file.is_some()),
                std::cmp::Reverse(c.src_dir.components().count()),
            )
        });

        let mut index = WorkspaceIndex {
            root,
            fs,
            crates,
            external_catalog,
            ..Default::default()
        };
        index.index_files(rs_paths, None, false);
        index
    }

    fn index_files(&mut self, rs_paths: Vec<PathBuf>, crate_id: Option<usize>, is_external: bool) {
        let fs = Arc::clone(&self.fs);
        let pending: Vec<_> = parallel_filter_map(rs_paths, |p| {
            let text = fs.read_to_string(&p).ok()?;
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
            let Some((_, path, is_external)) = self.deferred_modules.remove(&cur) else {
                continue;
            };
            if self.path_to_id.contains_key(&path) {
                continue;
            }
            let Ok(text) = self.fs.read_to_string(&path) else {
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
        let canon = self.fs.canonicalize(path);
        while !self.path_to_id.contains_key(&canon) {
            let Some(mid) = self
                .deferred_modules
                .iter()
                .find_map(|(mid, (_, upath, _))| {
                    let is_dir_mod = upath
                        .file_stem()
                        .and_then(|s| s.to_str())
                        .is_some_and(is_module_root_stem);
                    (upath == &canon
                        || (is_dir_mod && upath.parent().is_some_and(|d| canon.starts_with(d))))
                    .then(|| mid.clone())
                })
            else {
                break;
            };
            self.load_deferred_module(&mid);
        }
    }

    pub fn load_external_crate(&mut self, crate_ident: &str) -> Option<usize> {
        if let Some(id) = self
            .crates
            .iter()
            .position(|c| c.root_file.is_none() && c.name == crate_ident)
            .or_else(|| self.crates.iter().position(|c| c.name == crate_ident))
        {
            return Some(id);
        }
        if !self.tried_external_crates.insert(SmolStr::new(crate_ident))
            || !self.external_catalog.has_crate(crate_ident)
        {
            return None;
        }
        let crate_dir = self
            .fs
            .canonicalize(&self.external_catalog.crate_dir(crate_ident)?);
        let manifest = self.external_catalog.register_manifest(&crate_dir);
        let src_dir = crate_dir.join("src");
        let scan_root = if self.fs.is_dir(&src_dir) {
            &src_dir
        } else {
            &crate_dir
        };
        let rs_paths: Vec<PathBuf> = self
            .fs
            .walk_files(scan_root, false, |_, dir| {
                matches!(
                    dir.file_name().and_then(|n| n.to_str()).unwrap_or(""),
                    "target" | ".git" | "tests" | "benches" | "examples" | "fuzz"
                )
            })
            .into_iter()
            .filter(|p| {
                p.extension().and_then(|e| e.to_str()) == Some("rs")
                    && !self.path_to_id.contains_key(p)
            })
            .collect();

        let crate_id = self.crates.len();
        self.crates.push(Crate {
            name: SmolStr::new(crate_ident),
            root_dir: crate_dir,
            src_dir,
            deps: manifest.direct_deps,
            has_manifest: true,
            is_external: true,
            manifest_extern_crates: manifest.extern_aliases,
            ..Default::default()
        });
        self.index_files(rs_paths, Some(crate_id), true);
        if crate_ident == "core" {
            self.core_traits = None;
        }
        Some(crate_id)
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
            DefOwner::Module | DefOwner::Local => None,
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
            DefOwner::Module | DefOwner::Local => None,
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

    pub fn alias_names(&self, seeds: &[SmolStr], include_type_aliases: bool) -> Vec<SmolStr> {
        let (mut out, mut seen) = (Vec::new(), FxHashSet::default());
        for s in seeds {
            if seen.insert(s.clone()) {
                out.push(s.clone());
            }
        }
        let mut i = 0;
        while i < out.len() {
            let cur = out[i].clone();
            i += 1;
            for (_, alias, is_type) in self.aliases.get(&cur).into_iter().flatten() {
                if (!is_type || include_type_aliases) && seen.insert(alias.clone()) {
                    out.push(alias.clone());
                }
            }
        }
        out
    }

    fn collect_aliased<'a, T: Clone + 'a>(
        &'a self,
        name: &SmolStr,
        get: impl Fn(SmolStr) -> Option<&'a Vec<T>>,
    ) -> Vec<T> {
        self.alias_names(std::slice::from_ref(name), true)
            .into_iter()
            .flat_map(|n| get(n).into_iter().flatten().cloned())
            .collect()
    }

    pub fn impls_for_target(&self, target: &ImplTarget) -> Vec<ImplRef> {
        match target {
            ImplTarget::Named(name) => {
                self.collect_aliased(name, |n| self.impls_by_target.get(&ImplTarget::Named(n)))
            }
            other => self.impls_by_target.get(other).cloned().unwrap_or_default(),
        }
    }

    pub fn associated_type_bounds(&self, trait_name: &str) -> Vec<(DefRef, SmolStr)> {
        self.collect_aliased(&SmolStr::new(trait_name), |n| {
            self.associated_type_bounds_by_trait.get(&n)
        })
    }

    pub fn trait_impls(&self, trait_name: &str) -> Vec<ImplRef> {
        let names = self.alias_names(&[SmolStr::new(trait_name)], true);
        self.identifier_index
            .files_containing(&names)
            .into_iter()
            .flat_map(|fid| {
                let names = &names;
                self.get_file(fid)
                    .summary
                    .impls
                    .iter()
                    .enumerate()
                    .filter_map(move |(ii, imp)| {
                        imp.trait_name
                            .as_ref()
                            .is_some_and(|tn| names.contains(tn))
                            .then_some(ImplRef {
                                file_id: fid,
                                impl_idx: ii as u32,
                            })
                    })
            })
            .collect()
    }

    pub fn cached_syntax(&mut self, file_id: FileId) -> Option<SourceFile> {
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
        if self.syntax_cache.len() >= 256 {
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

    fn any_module_ancestor(&self, start: &ModId, mut pred: impl FnMut(&ModId) -> bool) -> bool {
        let mut cur = start.clone();
        for _ in 0..32 {
            if pred(&cur) {
                return true;
            }
            let next = cur.parent(self);
            if next == cur {
                break;
            }
            cur = next;
        }
        false
    }

    pub fn is_descendant_module(&self, child: &ModId, ancestor: &ModId) -> bool {
        self.any_module_ancestor(child, |m| m == ancestor)
    }

    pub fn is_test_file(&self, fid: FileId) -> bool {
        let f = self.get_file(fid);
        let base = f.crate_id.map_or(self.root.as_path(), |cid| {
            self.crates[cid].root_dir.as_path()
        });
        f.path
            .strip_prefix(base)
            .is_ok_and(|rel| rel.starts_with("tests"))
            || self.any_module_ancestor(&f.inline_module(0), |m| self.test_modules.contains_key(m))
    }

    pub fn contains_file(&self, canon: &Path) -> bool {
        self.file_id(canon)
            .is_some_and(|fid| self.files[fid.0 as usize].crate_id.is_some())
            || self.deferred_modules.values().any(|(_, p, _)| p == canon)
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
            .or_else(|| self.path_to_id.get(&self.fs.canonicalize(path)))
            .copied()
    }

    pub fn file_text(&self, path: &Path) -> Option<String> {
        self.open_buffers
            .get(path)
            .or_else(|| self.open_buffers.get(&self.fs.canonicalize(path)))
            .cloned()
            .or_else(|| self.fs.read_to_string(path).ok())
    }

    pub fn set_file_text(&mut self, path: &Path, text: String) -> FileId {
        let canon = self.fs.canonicalize(path);
        self.open_buffers.insert(canon.clone(), text.clone());
        self.reindex_file(&canon, &text)
    }

    pub fn close_file(&mut self, path: &Path) {
        self.open_buffers.remove(&self.fs.canonicalize(path));
        self.reload_from_disk(path);
    }

    pub fn reload_from_disk(&mut self, path: &Path) {
        let canon = self.fs.canonicalize(path);
        if self.open_buffers.contains_key(&canon) {
            return;
        }
        match self.fs.read_to_string(&canon) {
            Ok(t) => _ = self.reindex_file(&canon, &t),
            Err(_) if !self.fs.exists(&canon) => self.remove_file(&canon),
            Err(_) => {}
        }
    }

    pub fn remove_file(&mut self, path: &Path) {
        let canon = self.fs.canonicalize(path);
        let Some(fid) = self.path_to_id.remove(&canon) else {
            return;
        };
        self.unregister_file(fid);
        self.files[fid.0 as usize].summary = FileSummary::default();
        self.identifier_index.replace_file(fid, Vec::new());
    }

    fn unregister_file(&mut self, fid: FileId) {
        for scope in self.modules.values_mut() {
            retain_nonempty(&mut scope.items, |r| r.file_id != fid);
            scope.files.retain(|&f| f != fid);
        }
        self.deferred_modules.retain(|_, (f, _, _)| *f != fid);
        self.modules.retain(|m, s| {
            !s.files.is_empty()
                || !s.items.is_empty()
                || !s.children.is_empty()
                || self.deferred_modules.contains_key(m)
        });
        let live: FxHashSet<ModId> = self.modules.keys().cloned().collect();
        for scope in self.modules.values_mut() {
            scope.children.retain(|_, c| live.contains(c));
        }
        retain_nonempty(&mut self.test_modules, |&f| f != fid);
        if let Some(cid) = self.files[fid.0 as usize].crate_id {
            self.crates[cid]
                .file_extern_crates
                .retain(|(f, _, _)| *f != fid);
        }
        retain_nonempty(&mut self.impls_by_target, |r| r.file_id != fid);
        retain_nonempty(&mut self.associated_type_bounds_by_trait, |(r, _)| {
            r.file_id != fid
        });
        retain_nonempty(&mut self.aliases, |(f, _, _)| *f != fid);
        self.syntax_cache.retain(|(id, _)| *id != fid);
    }

    fn reindex_file(&mut self, path: &Path, text: &str) -> FileId {
        self.load_deferred_module_for_path(path);
        let (summary, index_data) = parse_file(text);
        let (file_id, was_indexed) = if let Some(&fid) = self.path_to_id.get(path) {
            self.unregister_file(fid);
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
            self.crates.iter().position(|c| {
                path.starts_with(if c.root_file.is_some() {
                    &c.src_dir
                } else {
                    &c.root_dir
                })
            })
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

        for (mod_idx, src, alias, is_type) in index_data.aliases {
            let src = match src.as_str() {
                "self" => file.inline_module(mod_idx).path.pop(),
                "super" => {
                    let mut p = file.inline_module(mod_idx).path;
                    p.pop();
                    p.pop()
                }
                _ => Some(src),
            };
            if let Some(src) = src {
                self.aliases
                    .entry(src)
                    .or_default()
                    .push((file_id, alias, is_type));
            }
        }

        if let Some(cid) = file.crate_id
            && file.mod_path.is_empty()
        {
            for (local, orig) in index_data.root_extern_crates {
                self.crates[cid]
                    .file_extern_crates
                    .push((file_id, local, orig));
            }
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
        let in_crate_src = file.crate_id.is_some_and(|cid| {
            let c = &self.crates[cid];
            c.root_file.is_none() && file.path.starts_with(&c.src_dir)
        });
        for md in module_declarations {
            let parent = file.inline_module(md.mod_idx);
            let child = parent.child(md.name.clone());
            if md.is_cfg_test {
                self.test_modules
                    .entry(child.clone())
                    .or_default()
                    .push(file_id);
            }
            if in_crate_src && md.path_attr.is_none() {
                continue;
            }
            let Some(target_path) = resolve_mod_file(
                self.fs.as_ref(),
                &file.path,
                file.mod_path.is_empty(),
                file.summary.mod_path(md.mod_idx),
                &md,
            ) else {
                continue;
            };
            let (target_mod, defer) = if let Some(&tfid) = self.path_to_id.get(&target_path) {
                (self.files[tfid.0 as usize].inline_module(0), false)
            } else if self.fs.is_file(&target_path) {
                (child.clone(), true)
            } else {
                continue;
            };
            if md.is_cfg_test && target_mod != child {
                self.test_modules
                    .entry(target_mod.clone())
                    .or_default()
                    .push(file_id);
            }
            link_child_module(&mut self.modules, parent, md.name, target_mod.clone());
            if defer {
                self.deferred_modules
                    .insert(target_mod, (file_id, target_path, file.is_external));
            }
        }
    }

    pub fn crate_name(&self, crate_id: Option<usize>) -> Option<&str> {
        crate_id.and_then(|id| self.crates.get(id).map(|c| c.name.as_str()))
    }

    /// True if `from` can transitively reach `to` via Cargo dependencies.
    /// External targets and crates without a manifest conservatively return true.
    pub fn crate_can_reach(&self, from: Option<usize>, to: Option<usize>) -> bool {
        if from == to {
            return true;
        }
        let (Some(from_id), Some(to_id)) = (from, to) else {
            return true;
        };
        if self.crates[to_id].is_external || !self.crates[from_id].has_manifest {
            return true;
        }
        let target_name = &self.crates[to_id].name;
        let mut visited = FxHashSet::default();
        let mut stack = vec![from_id];
        while let Some(cid) = stack.pop() {
            if !visited.insert(cid) {
                continue;
            }
            let c = &self.crates[cid];
            let dep_names = c
                .deps
                .iter()
                .chain(c.manifest_extern_crates.values())
                .chain(c.file_extern_crates.iter().map(|(_, _, t)| t));
            for dep in dep_names {
                if dep == target_name {
                    return true;
                }
                for (next_id, next_crate) in self.crates.iter().enumerate() {
                    if !next_crate.is_external
                        && next_crate.root_file.is_none()
                        && &next_crate.name == dep
                        && !visited.contains(&next_id)
                    {
                        stack.push(next_id);
                    }
                }
            }
        }
        false
    }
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

pub(crate) fn resolve_workspace_root(fs: &dyn FileSystem, root: &Path) -> PathBuf {
    let parts: Vec<_> = root.components().collect();
    if let Some(pos) = parts
        .windows(2)
        .rposition(|w| w[0].as_os_str() == "library" && w[1].as_os_str() == "stdarch")
    {
        let core = parts[..=pos].iter().collect::<PathBuf>().join("core");
        if fs.is_file(&core.join("Cargo.toml")) {
            return core;
        }
    }
    if !manifest_has_workspace(fs, &root.join("Cargo.toml")) {
        for dir in root.ancestors().skip(1) {
            if manifest_has_workspace(fs, &dir.join("Cargo.toml")) {
                return dir.to_path_buf();
            }
            if fs.exists(&dir.join(".git")) {
                break;
            }
        }
    }
    root.to_path_buf()
}

fn file_module_path(path: &Path, krate: Option<&Crate>, root: &Path) -> Vec<SmolStr> {
    if krate.is_some_and(|c| c.root_file.as_deref() == Some(path)) {
        return Vec::new();
    }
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

fn retain_nonempty<K, V>(map: &mut FxHashMap<K, Vec<V>>, mut keep: impl FnMut(&V) -> bool) {
    map.retain(|_, v| {
        v.retain(&mut keep);
        !v.is_empty()
    });
}

fn resolve_mod_file(
    fs: &dyn FileSystem,
    file_path: &Path,
    is_crate_root: bool,
    inline_mod_path: &[SmolStr],
    md: &ModuleDeclaration,
) -> Option<PathBuf> {
    let (dir, stem) = (file_path.parent()?, file_path.file_stem()?.to_str()?);
    let mut base = if is_crate_root || is_module_root_stem(stem) {
        dir.to_path_buf()
    } else {
        dir.join(stem)
    };
    base.extend(inline_mod_path.iter().map(SmolStr::as_str));
    if let Some(attr) = md.path_attr.as_deref() {
        let nested = (!inline_mod_path.is_empty()).then(|| base.join(attr));
        let chosen = nested
            .filter(|p| fs.is_file(p))
            .unwrap_or_else(|| dir.join(attr));
        return Some(fs.canonicalize(&chosen));
    }
    [
        base.join(format!("{}.rs", md.name)),
        base.join(md.name.as_str()).join("mod.rs"),
    ]
    .into_iter()
    .find(|p| fs.is_file(p))
    .map(|p| fs.canonicalize(&p))
}
