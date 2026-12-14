use std::path::PathBuf;

use ra_ap_syntax::SmolStr;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::index::{DefRef, ModId, WorkspaceIndex};
use crate::parse::{DefKind, Pos, PrimTy, Span};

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
    Resolver::new(index, true).resolve_path(cur_mod, segments, ns, true, 0)
}

pub fn resolve_path_no_prelude(
    index: &mut WorkspaceIndex,
    cur_mod: &ModId,
    segments: &[String],
    ns: Namespace,
) -> Vec<ResolvedItem> {
    Resolver::new(index, true).resolve_path(cur_mod, segments, ns, false, 0)
}

pub fn resolve_use_path_from(
    index: &mut WorkspaceIndex,
    mod_id: &ModId,
    path: &[String],
    ns: Namespace,
) -> Vec<ResolvedItem> {
    Resolver::new(index, true).resolve_use_path(mod_id, path, ns, 0)
}

pub fn in_scope_traits(
    index: &mut WorkspaceIndex,
    cur_mod: &ModId,
    load_external: bool,
) -> Vec<DefRef> {
    let (mut traits, mut seen, mut visited) =
        (Vec::new(), FxHashSet::default(), FxHashSet::default());
    Resolver::new(index, load_external).collect_traits(
        cur_mod,
        false,
        &mut visited,
        &mut seen,
        &mut traits,
        0,
    );
    if let Some(pmod) = prelude_mod(index, cur_mod, "rust_2024", true) {
        Resolver::new(index, true).collect_traits(
            &pmod,
            true,
            &mut visited,
            &mut seen,
            &mut traits,
            0,
        );
    }
    traits
}

struct Resolver<'a> {
    index: &'a mut WorkspaceIndex,
    load_external: bool,
    active_lookups: FxHashSet<(ModId, SmolStr, Namespace)>,
    empty_lookups: FxHashSet<(ModId, SmolStr, Namespace)>,
}

impl<'a> Resolver<'a> {
    fn new(index: &'a mut WorkspaceIndex, load_external: bool) -> Self {
        Self {
            index,
            load_external,
            active_lookups: FxHashSet::default(),
            empty_lookups: FxHashSet::default(),
        }
    }

    fn resolve_path(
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
                let mut found = self.lookup_in_module(cur_mod, first, first_ns, false, depth);
                if found.is_empty()
                    && let Some(cm) = self.resolve_crate_root(cur_mod, first)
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
                    for ed in ["rust_2024", "v1"] {
                        if let Some(pmod) = prelude_mod(self.index, cur_mod, ed, self.load_external)
                        {
                            found = self.lookup_in_module(&pmod, first, first_ns, true, depth + 1);
                            if !found.is_empty() {
                                break;
                            }
                        }
                    }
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
                        next.extend(self.lookup_in_module(&mid, seg, seg_ns, pub_only, depth));
                    }
                    ResolvedItem::Def(dref) => {
                        for c in self.index.children_of(dref) {
                            let cd = self.index.get_def(c);
                            if cd.name == seg.as_str() && matches_namespace(cd.kind, seg_ns) {
                                next.push(ResolvedItem::Def(c));
                            }
                        }
                    }
                    ResolvedItem::Primitive(_) => {}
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

    fn resolve_crate_root(&mut self, cur_mod: &ModId, name: &str) -> Option<ModId> {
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
            .unwrap_or_else(|| SmolStr::new(name));
        let cid = self.index.crate_id_by_name(&target).or_else(|| {
            (self.load_external
                && self.index.external_catalog.has_crate(&target)
                && self.index.ensure_external_crate(&target))
            .then(|| self.index.crate_id_by_name(&target))
            .flatten()
        })?;
        Some(ModId::crate_root(Some(cid)))
    }

    fn lookup_in_module(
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
        let key = (mod_id.clone(), SmolStr::new(name), ns);
        if self.empty_lookups.contains(&key) || !self.active_lookups.insert(key.clone()) {
            return Vec::new();
        }
        let out = self.search_module(mod_id, name, ns, pub_only, depth);
        self.active_lookups.remove(&key);
        if out.is_empty() {
            self.empty_lookups.insert(key);
        }
        out
    }

    fn search_module(
        &mut self,
        mod_id: &ModId,
        name: &str,
        ns: Namespace,
        pub_only: bool,
        depth: u8,
    ) -> Vec<ResolvedItem> {
        self.index.load_unloaded_mod(mod_id);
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
            && let Some(crate_name) = self
                .index
                .modules
                .get(mod_id)
                .and_then(|s| s.extern_crates.get(name).cloned())
            && (self.index.crate_id_by_name(&crate_name).is_some()
                || (self.load_external && self.index.ensure_external_crate(&crate_name)))
            && let Some(cid) = self.index.crate_id_by_name(&crate_name)
        {
            return vec![ResolvedItem::Module(ModId::crate_root(Some(cid)))];
        }

        let uses = self
            .index
            .modules
            .get(mod_id)
            .map_or_else(Vec::new, |s| s.uses.clone());
        for &(fid, uidx) in &uses {
            let Some(u) = self.index.get_file(fid).summary.uses.get(uidx as usize) else {
                continue;
            };
            if !u.is_glob
                && (!pub_only || u.is_pub)
                && u.alias.as_deref() != Some("_")
                && u.alias.as_deref().or_else(|| u.last_seg()) == Some(name)
            {
                let path = u.segments();
                out.extend(self.resolve_use_path(mod_id, &path, ns, depth + 1));
            }
        }
        if !out.is_empty() {
            dedup_resolved(&mut out);
            return out;
        }

        for &(fid, uidx) in &uses {
            let Some(u) = self.index.get_file(fid).summary.uses.get(uidx as usize) else {
                continue;
            };
            if !u.is_glob || (pub_only && !u.is_pub) {
                continue;
            }
            let path = u.segments();
            for target in self.resolve_use_path(mod_id, &path, Namespace::Type, depth + 1) {
                match target {
                    ResolvedItem::Module(tmod) => {
                        let tpub = tmod != *mod_id && tmod.crate_id != mod_id.crate_id;
                        out.extend(self.lookup_in_module(&tmod, name, ns, tpub, depth + 1));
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

    fn resolve_use_path(
        &mut self,
        mod_id: &ModId,
        path: &[String],
        ns: Namespace,
        depth: u8,
    ) -> Vec<ResolvedItem> {
        let hits = self.resolve_path(mod_id, path, ns, false, depth);
        if !hits.is_empty()
            || mod_id.path.is_empty()
            || matches!(
                path.first().map(String::as_str),
                Some("crate" | "self" | "super")
            )
        {
            return hits;
        }
        self.resolve_path(&ModId::crate_root(mod_id.crate_id), path, ns, false, depth)
    }

    fn collect_traits(
        &mut self,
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
        if let Some(scope) = self.index.modules.get(mod_id) {
            for &dref in scope.items.values().flatten() {
                if self.index.get_def(dref).kind == DefKind::Trait && seen.insert(dref) {
                    out.push(dref);
                }
            }
        }
        let uses = self
            .index
            .modules
            .get(mod_id)
            .map_or_else(Vec::new, |s| s.uses.clone());
        for (fid, uidx) in uses {
            let Some(u) = self.index.get_file(fid).summary.uses.get(uidx as usize) else {
                continue;
            };
            if pub_only && !u.is_pub {
                continue;
            }
            let (path, is_glob) = (u.segments(), u.is_glob);
            // Non-glob lowercase imports (e.g. `use tracing::info;`) are functions/modules, not traits;
            // still resolve them if already loaded, without eagerly parsing external crates.
            let allow_load = self.load_external
                && (is_glob
                    || u.last_seg()
                        .is_none_or(|s| !s.starts_with(|c: char| c.is_ascii_lowercase())));
            let prev = self.load_external;
            self.load_external = allow_load;
            let resolved = self.resolve_use_path(mod_id, &path, Namespace::Type, depth + 1);
            self.load_external = prev;
            for t in resolved {
                match t {
                    ResolvedItem::Module(tmod) if is_glob => {
                        let tpub = tmod != *mod_id && tmod.crate_id != mod_id.crate_id;
                        self.collect_traits(&tmod, tpub, visited, seen, out, depth + 1);
                    }
                    ResolvedItem::Def(d)
                        if !is_glob
                            && self.index.get_def(d).kind == DefKind::Trait
                            && seen.insert(d) =>
                    {
                        out.push(d);
                    }
                    _ => {}
                }
            }
        }
    }
}

fn prelude_mod(
    index: &mut WorkspaceIndex,
    cur_mod: &ModId,
    edition: &'static str,
    load: bool,
) -> Option<ModId> {
    let krate = if matches!(index.crate_name(cur_mod.crate_id), Some("core" | "alloc")) {
        "core"
    } else {
        "std"
    };
    if load {
        index.ensure_external_crate(krate);
    }
    Some(ModId {
        crate_id: Some(index.crate_id_by_name(krate)?),
        path: vec![SmolStr::new_static("prelude"), SmolStr::new_static(edition)],
    })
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

const CORE_TRAIT_PATHS: &[(&str, &[&str])] = &[
    ("Deref", &["ops", "Deref"]),
    ("IntoIterator", &["iter", "IntoIterator"]),
    ("Future", &["future", "Future"]),
    ("Index", &["ops", "Index"]),
    ("Try", &["ops", "Try"]),
    ("FnOnce", &["ops", "FnOnce"]),
    ("FnMut", &["ops", "FnMut"]),
    ("Fn", &["ops", "Fn"]),
];

pub fn core_trait(index: &mut WorkspaceIndex, name: &str) -> Option<DefRef> {
    if index.core_traits.is_none() {
        index.ensure_external_crate("core");
        let mut map = FxHashMap::default();
        if let Some(cid) = index.crate_id_by_name("core") {
            let root = ModId::crate_root(Some(cid));
            for &(key, segs) in CORE_TRAIT_PATHS {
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
        index.core_traits = Some(map);
    }
    index.core_traits.as_ref()?.get(name).copied()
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
            .and_then(|s| s.items.get(last.as_str()))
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
