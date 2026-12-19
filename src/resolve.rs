use ra_ap_syntax::{AstNode, SmolStr, SyntaxNode, TextRange, ast};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::index::{DefRef, FileId, ModId, WorkspaceIndex};
use crate::parse::{DefKind, PrimitiveType, UseImport, parse_use_item};

#[derive(Debug, Clone, Default)]
pub struct BlockScope {
    pub range: TextRange,
    pub defs: Vec<DefRef>,
    pub uses: Vec<UseImport>,
}

pub fn block_scope_from_stmt_list(
    index: &WorkspaceIndex,
    file_id: FileId,
    sl: &ast::StmtList,
) -> BlockScope {
    let mut scope = BlockScope {
        range: sl.syntax().text_range(),
        ..Default::default()
    };
    for stmt in sl.statements() {
        let ast::Stmt::Item(item) = stmt else {
            continue;
        };
        match item {
            ast::Item::Use(u) => scope.uses.extend(parse_use_item(&u, 0)),
            other => {
                if let Some(dref) = index.def_at_range(file_id, other.syntax().text_range(), None) {
                    scope.defs.push(dref);
                }
            }
        }
    }
    scope
}

/// Collects enclosing block scopes from outermost to innermost for `node`.
pub fn block_scopes_at(
    index: &WorkspaceIndex,
    file_id: FileId,
    node: &SyntaxNode,
) -> Vec<BlockScope> {
    let mut scopes: Vec<_> = node
        .ancestors()
        .take_while(|a| !ast::Module::can_cast(a.kind()))
        .filter_map(|a| ast::BlockExpr::cast(a)?.stmt_list())
        .map(|sl| block_scope_from_stmt_list(index, file_id, &sl))
        .filter(|s| !s.defs.is_empty() || !s.uses.is_empty())
        .collect();
    scopes.reverse();
    scopes
}

fn single_namespaces(ns: Namespace) -> &'static [Namespace] {
    match ns {
        Namespace::Any => &[Namespace::Type, Namespace::Value, Namespace::Macro],
        Namespace::Type => &[Namespace::Type],
        Namespace::Value => &[Namespace::Value],
        Namespace::Macro => &[Namespace::Macro],
    }
}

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
    Primitive(PrimitiveType),
}

impl ResolvedItem {
    pub fn as_def(&self) -> Option<DefRef> {
        match *self {
            ResolvedItem::Def(d) => Some(d),
            _ => None,
        }
    }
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

pub fn resolve_path<S: AsRef<str>>(
    index: &mut WorkspaceIndex,
    cur_mod: &ModId,
    local_scopes: &[BlockScope],
    segments: &[S],
    ns: Namespace,
) -> Vec<ResolvedItem> {
    let segs: Vec<&str> = segments.iter().map(AsRef::as_ref).collect();
    Resolver::new(index).resolve_path(cur_mod, local_scopes, &segs, ns, true, 0)
}

pub fn resolve_use_path_from<S: AsRef<str>>(
    index: &mut WorkspaceIndex,
    mod_id: &ModId,
    path: &[S],
    ns: Namespace,
) -> Vec<ResolvedItem> {
    let segs: Vec<&str> = path.iter().map(AsRef::as_ref).collect();
    Resolver::new(index).resolve_use_path(mod_id, &segs, ns, 0)
}

pub fn in_scope_traits(
    index: &mut WorkspaceIndex,
    cur_mod: &ModId,
    local_scopes: &[BlockScope],
) -> Vec<DefRef> {
    let (mut traits, mut visited) = (Vec::new(), FxHashSet::default());
    let mut r = Resolver::new(index);
    for bs in local_scopes {
        for &d in &bs.defs {
            if r.index.get_def(d).kind == DefKind::Trait && !traits.contains(&d) {
                traits.push(d);
            }
        }
        r.collect_traits_from_uses(cur_mod, &bs.uses, false, &mut visited, &mut traits, 0);
    }
    r.collect_traits(cur_mod, false, &mut visited, &mut traits, 0);
    if let Some(pmod) = prelude_module(r.index, cur_mod, "rust_2024") {
        r.collect_traits(&pmod, true, &mut visited, &mut traits, 0);
    }
    traits
}

type LookupKey = (ModId, SmolStr, Namespace, bool);

struct Resolver<'a> {
    index: &'a mut WorkspaceIndex,
    /// Keys currently active on the recursion stack.
    in_progress: FxHashSet<LookupKey>,
    /// Minimum depth at which a key returned empty (0 = proved empty at all depths).
    failed_depth: FxHashMap<LookupKey, u8>,
    /// Keys cached in `failed_depth` while an active ancestor cycle was hit; evicted if an ancestor succeeds.
    cycle_tainted: Vec<LookupKey>,
    hit_depth_limit: bool,
    hit_cycle: bool,
    lookup_budget: u32,
}

impl<'a> Resolver<'a> {
    fn new(index: &'a mut WorkspaceIndex) -> Self {
        Self {
            index,
            in_progress: FxHashSet::default(),
            failed_depth: FxHashMap::default(),
            cycle_tainted: Vec::new(),
            hit_depth_limit: false,
            hit_cycle: false,
            lookup_budget: 1024,
        }
    }

    fn resolve_path(
        &mut self,
        cur_mod: &ModId,
        local_scopes: &[BlockScope],
        segments: &[&str],
        ns: Namespace,
        allow_prelude: bool,
        depth: u8,
    ) -> Vec<ResolvedItem> {
        if segments.is_empty() || depth > 16 {
            self.hit_depth_limit |= depth > 16;
            return Vec::new();
        }

        let (mut current, rest): (Vec<ResolvedItem>, &[&str]) = match segments[0] {
            "crate" => (
                vec![ResolvedItem::Module(ModId::crate_root(cur_mod.crate_id))],
                &segments[1..],
            ),
            "self" => (vec![ResolvedItem::Module(cur_mod.clone())], &segments[1..]),
            "super" => {
                let (mut m, mut i) = (cur_mod.clone(), 0);
                while i < segments.len() && segments[i] == "super" {
                    m = m.parent(self.index);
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
                let mut found: Vec<_> = single_namespaces(first_ns)
                    .iter()
                    .flat_map(|&single_ns| {
                        self.lookup_first_segment(
                            cur_mod,
                            local_scopes,
                            first,
                            single_ns,
                            allow_prelude,
                            depth,
                        )
                    })
                    .collect();
                dedup_items(&mut found);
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
                    ResolvedItem::Module(mid) => next.extend(self.lookup_in_module(
                        &mid,
                        seg,
                        seg_ns,
                        mid.crate_id != cur_mod.crate_id,
                        depth,
                    )),
                    ResolvedItem::Def(dref) => {
                        next.extend(matching_children(self.index, dref, seg, seg_ns));
                    }
                    ResolvedItem::Primitive(_) => {}
                }
            }
            dedup_items(&mut next);
            current = next;
            if current.is_empty() {
                break;
            }
        }
        current
    }

    fn lookup_first_segment(
        &mut self,
        cur_mod: &ModId,
        local_scopes: &[BlockScope],
        name: &str,
        ns: Namespace,
        allow_prelude: bool,
        depth: u8,
    ) -> Vec<ResolvedItem> {
        for bs in local_scopes.iter().rev() {
            let defs: Vec<_> = bs
                .defs
                .iter()
                .copied()
                .filter(|&d| {
                    let def = self.index.get_def(d);
                    def.name == name && matches_namespace(def.kind, ns)
                })
                .map(ResolvedItem::Def)
                .collect();
            if !defs.is_empty() {
                return defs;
            }
            let via_uses = self.lookup_in_uses(cur_mod, &bs.uses, name, ns, false, depth);
            if !via_uses.is_empty() {
                return via_uses;
            }
        }
        let hit = self.lookup_in_module(cur_mod, name, ns, false, depth);
        if !hit.is_empty() {
            return hit;
        }
        if ns == Namespace::Type
            && let Some(cm) = self.resolve_crate_root(cur_mod, name)
        {
            return vec![ResolvedItem::Module(cm)];
        }
        if allow_prelude {
            for ed in ["rust_2024", "v1"] {
                if let Some(pmod) = prelude_module(self.index, cur_mod, ed) {
                    let hits = self.lookup_in_module(&pmod, name, ns, true, depth + 1);
                    if !hits.is_empty() {
                        return hits;
                    }
                }
            }
        }
        if ns == Namespace::Type
            && let Some(p) = PrimitiveType::from_name(name)
        {
            return vec![ResolvedItem::Primitive(p)];
        }
        Vec::new()
    }

    fn resolve_crate_root(&mut self, cur_mod: &ModId, name: &str) -> Option<ModId> {
        let target = cur_mod
            .crate_id
            .and_then(|cid| self.index.crates[cid].extern_crate_target(name))
            .cloned()
            .unwrap_or_else(|| SmolStr::new(name));
        Some(ModId::crate_root(Some(
            self.index.load_external_crate(&target)?,
        )))
    }

    fn lookup_in_module(
        &mut self,
        mod_id: &ModId,
        name: &str,
        ns: Namespace,
        pub_only: bool,
        depth: u8,
    ) -> Vec<ResolvedItem> {
        if ns == Namespace::Any {
            let mut out: Vec<_> = single_namespaces(ns)
                .iter()
                .flat_map(|&s| self.lookup_in_module(mod_id, name, s, pub_only, depth))
                .collect();
            dedup_items(&mut out);
            return out;
        }
        if depth > 16 || self.lookup_budget == 0 {
            self.hit_depth_limit = true;
            return Vec::new();
        }
        let key = (mod_id.clone(), SmolStr::new(name), ns, pub_only);
        if self.in_progress.contains(&key) {
            self.hit_cycle = true;
            return Vec::new();
        }
        if self.failed_depth.get(&key).is_some_and(|&d| d <= depth) {
            return Vec::new();
        }
        self.lookup_budget -= 1;
        self.in_progress.insert(key.clone());
        let saved_depth_limit = std::mem::replace(&mut self.hit_depth_limit, false);
        let saved_cycle = std::mem::replace(&mut self.hit_cycle, false);
        let out = self.search_module(mod_id, name, ns, pub_only, depth);
        let child_depth_limit = self.hit_depth_limit;
        let child_cycle = self.hit_cycle;
        self.hit_depth_limit = saved_depth_limit || child_depth_limit;
        self.hit_cycle = saved_cycle || child_cycle;
        self.in_progress.remove(&key);
        if out.is_empty() {
            let recorded_depth = if child_depth_limit { depth } else { 0 };
            self.failed_depth
                .entry(key.clone())
                .and_modify(|d| *d = (*d).min(recorded_depth))
                .or_insert(recorded_depth);
            if child_cycle {
                self.cycle_tainted.push(key);
            }
        } else if !self.cycle_tainted.is_empty() {
            for tainted in self.cycle_tainted.drain(..) {
                self.failed_depth.remove(&tainted);
            }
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
        self.index.load_deferred_module(mod_id);
        let mut out = Vec::new();
        if let Some(scope) = self.index.modules.get(mod_id) {
            for &dref in scope.items.get(name).into_iter().flatten() {
                let kind = self.index.get_def(dref).kind;
                if matches_namespace(kind, ns)
                    && !(kind == DefKind::Module && scope.children.contains_key(name))
                {
                    out.push(ResolvedItem::Def(dref));
                }
            }
            if ns == Namespace::Type
                && let Some(child) = scope.children.get(name)
            {
                out.push(ResolvedItem::Module(child.clone()));
            }
        }
        if !out.is_empty() {
            return out;
        }
        if ns == Namespace::Type
            && mod_id.path.is_empty()
            && mod_id
                .crate_id
                .is_some_and(|cid| self.index.crates[cid].extern_crate_target(name).is_some())
            && let Some(cm) = self.resolve_crate_root(mod_id, name)
        {
            return vec![ResolvedItem::Module(cm)];
        }

        let uses = self.index.module_uses(mod_id);
        self.lookup_in_uses(mod_id, &uses, name, ns, pub_only, depth)
    }

    fn lookup_in_uses(
        &mut self,
        mod_id: &ModId,
        uses: &[UseImport],
        name: &str,
        ns: Namespace,
        pub_only: bool,
        depth: u8,
    ) -> Vec<ResolvedItem> {
        let mut out = Vec::new();
        for u in uses
            .iter()
            .filter(|u| !u.is_glob && (!pub_only || u.is_pub) && u.bound_name() == Some(name))
        {
            out.extend(self.resolve_use(mod_id, &u.path, ns, depth + 1));
        }
        if !out.is_empty() {
            dedup_items(&mut out);
            return out;
        }
        for u in uses.iter().filter(|u| u.is_glob && (!pub_only || u.is_pub)) {
            for target in self.resolve_use(mod_id, &u.path, Namespace::Type, depth + 1) {
                match target {
                    ResolvedItem::Module(tmod) => out.extend(self.lookup_in_module(
                        &tmod,
                        name,
                        ns,
                        tmod.crate_id != mod_id.crate_id,
                        depth + 1,
                    )),
                    ResolvedItem::Def(dref) if self.index.get_def(dref).kind == DefKind::Enum => {
                        out.extend(matching_children(self.index, dref, name, ns));
                    }
                    _ => {}
                }
            }
        }
        dedup_items(&mut out);
        out
    }

    fn resolve_use(
        &mut self,
        mod_id: &ModId,
        path: &str,
        ns: Namespace,
        depth: u8,
    ) -> Vec<ResolvedItem> {
        let segs: Vec<&str> = path.split("::").collect();
        self.resolve_use_path(mod_id, &segs, ns, depth)
    }

    fn resolve_use_path(
        &mut self,
        mod_id: &ModId,
        path: &[&str],
        ns: Namespace,
        depth: u8,
    ) -> Vec<ResolvedItem> {
        let hits = self.resolve_path(mod_id, &[], path, ns, false, depth);
        if !hits.is_empty()
            || mod_id.path.is_empty()
            || matches!(path.first().copied(), Some("crate" | "self" | "super"))
        {
            return hits;
        }
        self.resolve_path(
            &ModId::crate_root(mod_id.crate_id),
            &[],
            path,
            ns,
            false,
            depth,
        )
    }

    fn collect_traits(
        &mut self,
        mod_id: &ModId,
        pub_only: bool,
        visited: &mut FxHashSet<ModId>,
        out: &mut Vec<DefRef>,
        depth: u8,
    ) {
        if depth > 12 || !visited.insert(mod_id.clone()) {
            return;
        }
        if let Some(scope) = self.index.modules.get(mod_id) {
            for &d in scope.items.values().flatten() {
                if self.index.get_def(d).kind == DefKind::Trait && !out.contains(&d) {
                    out.push(d);
                }
            }
        }
        let uses = self.index.module_uses(mod_id);
        self.collect_traits_from_uses(mod_id, &uses, pub_only, visited, out, depth);
    }

    fn collect_traits_from_uses(
        &mut self,
        mod_id: &ModId,
        uses: &[UseImport],
        pub_only: bool,
        visited: &mut FxHashSet<ModId>,
        out: &mut Vec<DefRef>,
        depth: u8,
    ) {
        for u in uses.iter().filter(|u| !pub_only || u.is_pub) {
            for t in self.resolve_use(mod_id, &u.path, Namespace::Type, depth + 1) {
                match t {
                    ResolvedItem::Module(tmod) if u.is_glob => {
                        let tpub = tmod.crate_id != mod_id.crate_id;
                        self.collect_traits(&tmod, tpub, visited, out, depth + 1);
                    }
                    ResolvedItem::Def(d)
                        if !u.is_glob
                            && self.index.get_def(d).kind == DefKind::Trait
                            && !out.contains(&d) =>
                    {
                        out.push(d);
                    }
                    _ => {}
                }
            }
        }
    }
}

fn matching_children<'a>(
    index: &'a WorkspaceIndex,
    parent: DefRef,
    name: &'a str,
    ns: Namespace,
) -> impl Iterator<Item = ResolvedItem> + 'a {
    index
        .children_of(parent)
        .filter(move |&c| {
            let cd = index.get_def(c);
            cd.name == name && matches_namespace(cd.kind, ns)
        })
        .map(ResolvedItem::Def)
}

pub(crate) fn prelude_module(
    index: &mut WorkspaceIndex,
    cur_mod: &ModId,
    edition: &'static str,
) -> Option<ModId> {
    let krate = if matches!(index.crate_name(cur_mod.crate_id), Some("core" | "alloc")) {
        "core"
    } else {
        "std"
    };
    Some(ModId {
        crate_id: Some(index.load_external_crate(krate)?),
        path: vec![SmolStr::new_static("prelude"), SmolStr::new_static(edition)],
    })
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
    ("Add", &["ops", "Add"]),
    ("Sub", &["ops", "Sub"]),
    ("Mul", &["ops", "Mul"]),
    ("Div", &["ops", "Div"]),
    ("Rem", &["ops", "Rem"]),
    ("BitAnd", &["ops", "BitAnd"]),
    ("BitOr", &["ops", "BitOr"]),
    ("BitXor", &["ops", "BitXor"]),
    ("Shl", &["ops", "Shl"]),
    ("Shr", &["ops", "Shr"]),
    ("Neg", &["ops", "Neg"]),
    ("Not", &["ops", "Not"]),
];

pub fn resolve_core_item(index: &mut WorkspaceIndex, segs: &[&str]) -> Option<DefRef> {
    let cid = index.load_external_crate("core")?;
    Resolver::new(index)
        .resolve_path(
            &ModId::crate_root(Some(cid)),
            &[],
            segs,
            Namespace::Type,
            false,
            0,
        )
        .iter()
        .find_map(ResolvedItem::as_def)
}

pub fn core_trait(index: &mut WorkspaceIndex, name: &str) -> Option<DefRef> {
    if index.core_traits.is_none() {
        let map = CORE_TRAIT_PATHS
            .iter()
            .filter_map(|&(key, segs)| Some((key, resolve_core_item(index, segs)?)))
            .collect();
        index.core_traits = Some(map);
    }
    index.core_traits.as_ref()?.get(name).copied()
}

fn dedup_items(items: &mut Vec<ResolvedItem>) {
    let mut seen = FxHashSet::default();
    items.retain(|i| seen.insert(i.clone()));
}
