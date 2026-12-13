use std::path::PathBuf;

use ra_ap_syntax::ast;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::index::{DefRef, ModId, WorkspaceIndex};
use crate::parse::{DefKind, Pos, PrimTy, Span, TypeHead, path_segments};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Namespace {
    Type,
    Value,
    Macro,
    Any,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum ResolvedItem {
    Def(DefRef),
    Module(ModId),
    Primitive(PrimTy),
}

pub fn matches_namespace(kind: DefKind, ns: Namespace) -> bool {
    match ns {
        Namespace::Any => true,
        Namespace::Type => matches!(
            kind,
            DefKind::Struct
                | DefKind::Enum
                | DefKind::Union
                | DefKind::Trait
                | DefKind::TypeAlias
                | DefKind::Module
        ),
        Namespace::Value => matches!(
            kind,
            DefKind::Function
                | DefKind::Method
                | DefKind::Const
                | DefKind::Static
                | DefKind::Variant
                | DefKind::Struct
        ),
        Namespace::Macro => kind == DefKind::Macro,
    }
}

pub fn resolve_path(
    index: &mut WorkspaceIndex,
    cur_mod: &ModId,
    segments: &[String],
    ns: Namespace,
) -> Vec<ResolvedItem> {
    Resolver::new(index).path(cur_mod, segments, ns, true, 0)
}

pub fn resolve_path_no_prelude(
    index: &mut WorkspaceIndex,
    cur_mod: &ModId,
    segments: &[String],
    ns: Namespace,
) -> Vec<ResolvedItem> {
    Resolver::new(index).path(cur_mod, segments, ns, false, 0)
}

pub fn resolve_use_path_from(
    index: &mut WorkspaceIndex,
    mod_id: &ModId,
    path: &[String],
    ns: Namespace,
) -> Vec<ResolvedItem> {
    Resolver::new(index).use_path(mod_id, path, ns, 0)
}

struct Resolver<'a> {
    index: &'a mut WorkspaceIndex,
    in_stack: FxHashSet<(ModId, String, Namespace)>,
    failed: FxHashSet<(ModId, String, Namespace)>,
}

impl<'a> Resolver<'a> {
    fn new(index: &'a mut WorkspaceIndex) -> Self {
        Self {
            index,
            in_stack: FxHashSet::default(),
            failed: FxHashSet::default(),
        }
    }

    fn path(
        &mut self,
        cur_mod: &ModId,
        segments: &[String],
        ns: Namespace,
        allow_prelude: bool,
        depth: u8,
    ) -> Vec<ResolvedItem> {
        if segments.is_empty() || depth > 16 {
            return Vec::new();
        }
        if segments.len() == 1
            && ns == Namespace::Type
            && let Some(p) = PrimTy::from_name(&segments[0])
        {
            return vec![ResolvedItem::Primitive(p)];
        }

        let (mut current, rest): (Vec<ResolvedItem>, &[String]) = match segments[0].as_str() {
            "crate" => (
                vec![ResolvedItem::Module(ModId::crate_root(cur_mod.crate_id))],
                &segments[1..],
            ),
            "self" => (vec![ResolvedItem::Module(cur_mod.clone())], &segments[1..]),
            "super" => {
                let (mut m, mut i) = (cur_mod.clone(), 0);
                while i < segments.len() && segments[i] == "super" {
                    m = parent_mod(self.index, &m);
                    i += 1;
                }
                (vec![ResolvedItem::Module(m)], &segments[i..])
            }
            first => {
                let first_ns = if segments.len() > 1 {
                    Namespace::Type
                } else {
                    ns
                };
                let mut found = self.in_module(cur_mod, first, first_ns, false, depth);
                if found.is_empty()
                    && let Some(cm) = self.crate_name(cur_mod, first)
                {
                    found.push(ResolvedItem::Module(cm));
                }
                if found.is_empty()
                    && segments.len() > 1
                    && let Some(p) = PrimTy::from_name(first)
                {
                    found.push(ResolvedItem::Primitive(p));
                }
                if found.is_empty() && allow_prelude {
                    found = self.in_prelude(cur_mod, first, first_ns, depth + 1);
                }
                if found.is_empty()
                    && segments.len() == 1
                    && ns == Namespace::Any
                    && let Some(p) = PrimTy::from_name(first)
                {
                    found.push(ResolvedItem::Primitive(p));
                }
                (found, &segments[1..])
            }
        };

        for (idx, seg) in rest.iter().enumerate() {
            let seg_ns = if idx + 1 == rest.len() {
                ns
            } else {
                Namespace::Type
            };
            let mut next = Vec::new();
            for item in current {
                match item {
                    ResolvedItem::Module(mid) => {
                        let pub_only = mid != *cur_mod && mid.crate_id != cur_mod.crate_id;
                        next.extend(self.in_module(&mid, seg, seg_ns, pub_only, depth));
                    }
                    ResolvedItem::Def(dref) => {
                        next.extend(self.member_of_def(dref, seg, seg_ns, depth + 1))
                    }
                    ResolvedItem::Primitive(prim) => {
                        next.extend(self.member_of_primitive(prim, seg))
                    }
                }
            }
            dedup_resolved(&mut next);
            current = next;
            if current.is_empty() {
                break;
            }
        }
        current
    }

    fn crate_name(&mut self, cur_mod: &ModId, name: &str) -> Option<ModId> {
        let target = self
            .index
            .modules
            .get(cur_mod)
            .and_then(|s| s.extern_crates.get(name))
            .or_else(|| {
                cur_mod
                    .crate_id
                    .and_then(|cid| self.index.crates[cid].extern_crates.get(name))
            })
            .cloned()
            .unwrap_or_else(|| name.to_string());
        let cid = self.index.crate_id_by_name(&target).or_else(|| {
            (self.index.external_catalog.is_known(&target)
                && self.index.ensure_external_crate(&target))
            .then(|| self.index.crate_id_by_name(&target))
            .flatten()
        })?;
        Some(ModId::crate_root(Some(cid)))
    }

    fn in_prelude(
        &mut self,
        cur_mod: &ModId,
        name: &str,
        ns: Namespace,
        depth: u8,
    ) -> Vec<ResolvedItem> {
        let krate = prelude_crate(self.index, cur_mod);
        if !self.index.ensure_external_crate(krate) {
            return Vec::new();
        }
        let Some(cid) = self.index.crate_id_by_name(krate) else {
            return Vec::new();
        };
        for ed in ["rust_2024", "v1"] {
            let pmod = ModId {
                crate_id: Some(cid),
                path: vec!["prelude".into(), ed.into()],
            };
            let hits = self.in_module(&pmod, name, ns, true, depth);
            if !hits.is_empty() {
                return hits;
            }
        }
        Vec::new()
    }

    fn in_module(
        &mut self,
        mod_id: &ModId,
        name: &str,
        ns: Namespace,
        pub_only: bool,
        depth: u8,
    ) -> Vec<ResolvedItem> {
        if depth > 16 {
            return Vec::new();
        }
        let key = (mod_id.clone(), name.to_string(), ns);
        if self.failed.contains(&key) || !self.in_stack.insert(key.clone()) {
            return Vec::new();
        }
        let out = self.in_module_body(mod_id, name, ns, pub_only, depth);
        self.in_stack.remove(&key);
        if out.is_empty() {
            self.failed.insert(key);
        }
        out
    }

    fn in_module_body(
        &mut self,
        mod_id: &ModId,
        name: &str,
        ns: Namespace,
        pub_only: bool,
        depth: u8,
    ) -> Vec<ResolvedItem> {
        let mut out = Vec::new();
        if let Some(scope) = self.index.modules.get(mod_id) {
            for &dref in scope.items.get(name).into_iter().flatten() {
                let kind = self.index.get_def(dref).kind;
                if matches_namespace(kind, ns) {
                    if kind == DefKind::Module
                        && let Some(child) = scope.children.get(name)
                    {
                        out.push(ResolvedItem::Module(child.clone()));
                    } else {
                        out.push(ResolvedItem::Def(dref));
                    }
                }
            }
            if matches!(ns, Namespace::Type | Namespace::Any)
                && let Some(child) = scope.children.get(name)
            {
                let item = ResolvedItem::Module(child.clone());
                if !out.contains(&item) {
                    out.push(item);
                }
            }
        }
        if !out.is_empty() {
            return out;
        }

        if matches!(ns, Namespace::Type | Namespace::Any)
            && let Some(real) = self
                .index
                .modules
                .get(mod_id)
                .and_then(|s| s.extern_crates.get(name).cloned())
            && self.index.ensure_external_crate(&real)
            && let Some(cid) = self.index.crate_id_by_name(&real)
        {
            return vec![ResolvedItem::Module(ModId::crate_root(Some(cid)))];
        }

        let uses = module_uses(self.index, mod_id);
        for (path, alias, is_glob, is_pub) in &uses {
            if *is_glob || (pub_only && !*is_pub) || alias.as_deref() == Some("_") {
                continue;
            }
            if alias.as_deref().or_else(|| path.last().map(String::as_str)) == Some(name) {
                out.extend(self.use_path(mod_id, path, ns, depth + 1));
            }
        }
        if !out.is_empty() {
            dedup_resolved(&mut out);
            return out;
        }

        for (path, _, is_glob, is_pub) in &uses {
            if !*is_glob || (pub_only && !*is_pub) {
                continue;
            }
            for target in self.use_path(mod_id, path, Namespace::Type, depth + 1) {
                match target {
                    ResolvedItem::Module(tmod) => {
                        let tpub = tmod != *mod_id && tmod.crate_id != mod_id.crate_id;
                        out.extend(self.in_module(&tmod, name, ns, tpub, depth + 1));
                    }
                    ResolvedItem::Def(dref) if self.index.get_def(dref).kind == DefKind::Enum => {
                        for c in self.index.children_of(dref) {
                            let cd = self.index.get_def(c);
                            if cd.name == name && matches_namespace(cd.kind, ns) {
                                out.push(ResolvedItem::Def(c));
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        dedup_resolved(&mut out);
        out
    }

    fn use_path(
        &mut self,
        mod_id: &ModId,
        path: &[String],
        ns: Namespace,
        depth: u8,
    ) -> Vec<ResolvedItem> {
        let hits = self.path(mod_id, path, ns, false, depth);
        if !hits.is_empty() {
            return hits;
        }
        if !mod_id.path.is_empty()
            && !matches!(
                path.first().map(String::as_str),
                Some("crate" | "self" | "super")
            )
        {
            return self.path(&ModId::crate_root(mod_id.crate_id), path, ns, false, depth);
        }
        Vec::new()
    }

    fn member_of_def(
        &mut self,
        dref: DefRef,
        seg: &str,
        ns: Namespace,
        depth: u8,
    ) -> Vec<ResolvedItem> {
        if depth > 16 {
            return Vec::new();
        }
        let kind = self.index.get_def(dref).kind;
        if kind == DefKind::TypeAlias
            && let Some(segs) = self
                .index
                .def_node::<ast::TypeAlias>(dref)
                .and_then(|ta| ta.ty())
                .and_then(|t| ast_ty_path_segs(&t))
        {
            let alias_mod = self.index.def_mod_id(dref);
            let mut out = Vec::new();
            for t in self.path(&alias_mod, &segs, Namespace::Type, true, depth + 1) {
                match t {
                    ResolvedItem::Def(td) if td != dref => {
                        out.extend(self.member_of_def(td, seg, ns, depth + 1))
                    }
                    ResolvedItem::Primitive(p) => out.extend(self.member_of_primitive(p, seg)),
                    _ => {}
                }
            }
            if !out.is_empty() {
                return out;
            }
        }

        let mut out: Vec<ResolvedItem> = self
            .index
            .children_of(dref)
            .into_iter()
            .filter(|&c| {
                let cd = self.index.get_def(c);
                cd.name == seg && matches_namespace(cd.kind, ns)
            })
            .map(ResolvedItem::Def)
            .collect();
        if !out.is_empty() || !matches!(kind, DefKind::Struct | DefKind::Enum | DefKind::Union) {
            return out;
        }

        let head = TypeHead::Named(self.index.get_def(dref).name.clone());
        let impl_refs = self
            .index
            .impls_by_head
            .get(&head)
            .cloned()
            .unwrap_or_default();
        for want_inherent in [true, false] {
            for &iref in &impl_refs {
                let imp = self.index.get_impl(iref);
                if imp.trait_short.is_none() != want_inherent
                    || !imp.items.iter().any(|&idx| {
                        self.index
                            .get_def(DefRef {
                                file_id: iref.file_id,
                                def_idx: idx,
                            })
                            .name
                            == seg
                    })
                {
                    continue;
                }
                let imp_mod = self.index.impl_mod_id(iref);
                let self_segs = self
                    .index
                    .impl_node(iref)
                    .and_then(|n| n.self_ty())
                    .and_then(|t| ast_ty_path_segs(&t));
                if self_segs.is_some_and(|segs| {
                    self.path(&imp_mod, &segs, Namespace::Type, true, depth + 1)
                        .contains(&ResolvedItem::Def(dref))
                }) {
                    for idx in self.index.get_impl(iref).items.clone() {
                        let r = DefRef {
                            file_id: iref.file_id,
                            def_idx: idx,
                        };
                        let id = self.index.get_def(r);
                        if id.name == seg && matches_namespace(id.kind, ns) {
                            out.push(ResolvedItem::Def(r));
                        }
                    }
                }
            }
            if !out.is_empty() {
                return out;
            }
        }
        out
    }

    fn member_of_primitive(&mut self, prim: PrimTy, seg: &str) -> Vec<ResolvedItem> {
        self.index.ensure_external_crate("core");
        if prim == PrimTy::STR {
            self.index.ensure_external_crate("alloc");
        }
        let mut out = Vec::new();
        for &iref in self
            .index
            .impls_by_head
            .get(&TypeHead::Primitive(prim))
            .into_iter()
            .flatten()
        {
            let imp = self.index.get_impl(iref);
            if imp.trait_short.is_some() {
                continue;
            }
            for &idx in &imp.items {
                let r = DefRef {
                    file_id: iref.file_id,
                    def_idx: idx,
                };
                if self.index.get_def(r).name == seg {
                    out.push(ResolvedItem::Def(r));
                }
            }
        }
        out
    }
}

fn parent_mod(index: &WorkspaceIndex, mod_id: &ModId) -> ModId {
    if let Some(p) = index.modules.get(mod_id).and_then(|s| s.parent.as_ref()) {
        return p.clone();
    }
    let mut path = mod_id.path.clone();
    path.pop();
    ModId {
        crate_id: mod_id.crate_id,
        path,
    }
}

fn prelude_crate(index: &WorkspaceIndex, cur_mod: &ModId) -> &'static str {
    if matches!(index.crate_name(cur_mod.crate_id), Some("core" | "alloc")) {
        "core"
    } else {
        "std"
    }
}

fn module_uses(
    index: &WorkspaceIndex,
    mod_id: &ModId,
) -> Vec<(Vec<String>, Option<String>, bool, bool)> {
    index
        .modules
        .get(mod_id)
        .map(|s| {
            s.uses
                .iter()
                .filter_map(|&(fid, uidx)| {
                    let u = index.get_file(fid).summary.uses.get(uidx)?;
                    Some((u.path.clone(), u.alias.clone(), u.is_glob, u.is_pub))
                })
                .collect()
        })
        .unwrap_or_default()
}

fn ast_ty_path_segs(ty: &ast::Type) -> Option<Vec<String>> {
    match ty {
        ast::Type::PathType(pt) => pt.path().map(|p| path_segments(&p)),
        ast::Type::RefType(rt) => rt.ty().and_then(|t| ast_ty_path_segs(&t)),
        ast::Type::ParenType(pt) => pt.ty().and_then(|t| ast_ty_path_segs(&t)),
        _ => None,
    }
}

pub fn in_scope_traits(index: &mut WorkspaceIndex, cur_mod: &ModId) -> Vec<DefRef> {
    let (mut traits, mut seen, mut visited) =
        (Vec::new(), FxHashSet::default(), FxHashSet::default());
    collect_module_traits(
        index,
        cur_mod,
        false,
        &mut visited,
        &mut seen,
        &mut traits,
        0,
    );
    let krate = prelude_crate(index, cur_mod);
    if index.ensure_external_crate(krate)
        && let Some(cid) = index.crate_id_by_name(krate)
    {
        let pmod = ModId {
            crate_id: Some(cid),
            path: vec!["prelude".into(), "rust_2024".into()],
        };
        collect_module_traits(index, &pmod, true, &mut visited, &mut seen, &mut traits, 0);
    }
    traits
}

fn collect_module_traits(
    index: &mut WorkspaceIndex,
    mod_id: &ModId,
    pub_only: bool,
    visited: &mut FxHashSet<ModId>,
    seen: &mut FxHashSet<DefRef>,
    out: &mut Vec<DefRef>,
    depth: u8,
) {
    if depth > 12 || !visited.insert(mod_id.clone()) {
        return;
    }
    if let Some(scope) = index.modules.get(mod_id) {
        for &dref in scope.items.values().flatten() {
            if index.get_def(dref).kind == DefKind::Trait && seen.insert(dref) {
                out.push(dref);
            }
        }
    }
    for (path, _, is_glob, is_pub) in module_uses(index, mod_id) {
        if pub_only && !is_pub {
            continue;
        }
        for t in Resolver::new(index).use_path(mod_id, &path, Namespace::Type, depth + 1) {
            match t {
                ResolvedItem::Module(tmod) if is_glob => {
                    let tpub = tmod != *mod_id && tmod.crate_id != mod_id.crate_id;
                    collect_module_traits(index, &tmod, tpub, visited, seen, out, depth + 1);
                }
                ResolvedItem::Def(d)
                    if !is_glob && index.get_def(d).kind == DefKind::Trait && seen.insert(d) =>
                {
                    out.push(d);
                }
                _ => {}
            }
        }
    }
}

const LANG_PATHS: &[(&str, &[&str])] = &[
    ("Deref", &["ops", "Deref"]),
    ("IntoIterator", &["iter", "IntoIterator"]),
    ("Iterator", &["iter", "Iterator"]),
    ("Future", &["future", "Future"]),
    ("Index", &["ops", "Index"]),
    ("FnOnce", &["ops", "FnOnce"]),
    ("FnMut", &["ops", "FnMut"]),
    ("Fn", &["ops", "Fn"]),
    ("Option", &["option", "Option"]),
    ("Result", &["result", "Result"]),
    ("Clone", &["clone", "Clone"]),
    ("Copy", &["marker", "Copy"]),
    ("Default", &["default", "Default"]),
    ("Debug", &["fmt", "Debug"]),
    ("PartialEq", &["cmp", "PartialEq"]),
    ("Eq", &["cmp", "Eq"]),
    ("PartialOrd", &["cmp", "PartialOrd"]),
    ("Ord", &["cmp", "Ord"]),
    ("Hash", &["hash", "Hash"]),
];

pub fn lang_item(index: &mut WorkspaceIndex, name: &str) -> Option<DefRef> {
    if index.lang_items.is_none() {
        index.ensure_external_crate("core");
        let mut map = FxHashMap::default();
        if let Some(cid) = index.crate_id_by_name("core") {
            let root = ModId::crate_root(Some(cid));
            for &(key, segs) in LANG_PATHS {
                let s: Vec<String> = segs.iter().map(|x| (*x).to_string()).collect();
                if let Some(d) = resolve_path_no_prelude(index, &root, &s, Namespace::Type)
                    .into_iter()
                    .find_map(|r| match r {
                        ResolvedItem::Def(d) => Some(d),
                        _ => None,
                    })
                {
                    map.insert(key, d);
                }
            }
        }
        index.lang_items = Some(map);
    }
    index.lang_items.as_ref()?.get(name).copied()
}

pub fn module_locations(index: &WorkspaceIndex, mod_id: &ModId) -> Vec<(PathBuf, Span)> {
    let Some(scope) = index.modules.get(mod_id) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    if let Some(last) = mod_id.path.last()
        && let Some(defs) = index
            .modules
            .get(&parent_mod(index, mod_id))
            .and_then(|s| s.items.get(last))
    {
        for &dref in defs {
            let d = index.get_def(dref);
            if d.kind == DefKind::Module {
                out.push((index.get_file(dref.file_id).path.clone(), d.name_span));
            }
        }
    }
    if out.is_empty() {
        let zero = Span {
            start: Pos { line: 0, col: 0 },
            end: Pos { line: 0, col: 0 },
        };
        out.extend(
            scope
                .files
                .iter()
                .map(|&fid| (index.get_file(fid).path.clone(), zero)),
        );
    }
    out
}

fn dedup_resolved(items: &mut Vec<ResolvedItem>) {
    let mut seen = FxHashSet::default();
    items.retain(|i| seen.insert(i.clone()));
}
