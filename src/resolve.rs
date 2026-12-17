use ra_ap_syntax::SmolStr;
use rustc_hash::FxHashSet;

use crate::index::{DefRef, ModId, WorkspaceIndex};
use crate::parse::{DefKind, PrimitiveType};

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
    segments: &[S],
    ns: Namespace,
) -> Vec<ResolvedItem> {
    let segs: Vec<&str> = segments.iter().map(AsRef::as_ref).collect();
    Resolver::new(index).resolve_path(cur_mod, &segs, ns, true, 0)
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

pub fn in_scope_traits(index: &mut WorkspaceIndex, cur_mod: &ModId) -> Vec<DefRef> {
    let (mut traits, mut visited) = (Vec::new(), FxHashSet::default());
    let mut r = Resolver::new(index);
    r.collect_traits(cur_mod, false, &mut visited, &mut traits, 0);
    if let Some(pmod) = prelude_module(r.index, cur_mod, "rust_2024") {
        r.collect_traits(&pmod, true, &mut visited, &mut traits, 0);
    }
    traits
}

struct Resolver<'a> {
    index: &'a mut WorkspaceIndex,
    /// Lookup keys currently on the recursion stack or known to return no results. Removed once a lookup succeeds.
    skip_lookups: FxHashSet<(ModId, SmolStr, Namespace)>,
}

impl<'a> Resolver<'a> {
    fn new(index: &'a mut WorkspaceIndex) -> Self {
        Self {
            index,
            skip_lookups: FxHashSet::default(),
        }
    }

    fn resolve_path(
        &mut self,
        cur_mod: &ModId,
        segments: &[&str],
        ns: Namespace,
        allow_prelude: bool,
        depth: u8,
    ) -> Vec<ResolvedItem> {
        if segments.is_empty() || depth > 16 {
            return Vec::new();
        }
        if segments.len() == 1
            && ns == Namespace::Type
            && let Some(p) = PrimitiveType::from_name(segments[0])
        {
            return vec![ResolvedItem::Primitive(p)];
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
                let mut found = self.lookup_in_module(cur_mod, first, first_ns, false, depth);
                if found.is_empty()
                    && matches!(first_ns, Namespace::Type | Namespace::Any)
                    && let Some(cm) = self.resolve_crate_root(cur_mod, first)
                {
                    found.push(ResolvedItem::Module(cm));
                }
                if found.is_empty() && allow_prelude {
                    found = ["rust_2024", "v1"]
                        .into_iter()
                        .find_map(|ed| {
                            let pmod = prelude_module(self.index, cur_mod, ed)?;
                            let hits =
                                self.lookup_in_module(&pmod, first, first_ns, true, depth + 1);
                            (!hits.is_empty()).then_some(hits)
                        })
                        .unwrap_or_default();
                }
                if found.is_empty()
                    && matches!(first_ns, Namespace::Type | Namespace::Any)
                    && let Some(p) = PrimitiveType::from_name(first)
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

    fn resolve_crate_root(&mut self, cur_mod: &ModId, name: &str) -> Option<ModId> {
        let target = cur_mod
            .crate_id
            .and_then(|cid| self.index.crates[cid].extern_crates.get(name))
            .cloned()
            .unwrap_or_else(|| SmolStr::new(name));
        Some(ModId::crate_root(Some(
            self.index.ensure_external_crate(&target)?,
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
        if depth > 16 {
            return Vec::new();
        }
        let key = (mod_id.clone(), SmolStr::new(name), ns);
        if !self.skip_lookups.insert(key.clone()) {
            return Vec::new();
        }
        let out = self.search_module(mod_id, name, ns, pub_only, depth);
        if !out.is_empty() {
            self.skip_lookups.remove(&key);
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
        self.index.load_deferred_mod(mod_id);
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
            if matches!(ns, Namespace::Type | Namespace::Any)
                && let Some(child) = scope.children.get(name)
            {
                out.push(ResolvedItem::Module(child.clone()));
            }
        }
        if !out.is_empty() {
            return out;
        }
        if matches!(ns, Namespace::Type | Namespace::Any)
            && mod_id.path.is_empty()
            && mod_id
                .crate_id
                .is_some_and(|cid| self.index.crates[cid].extern_crates.contains_key(name))
            && let Some(cm) = self.resolve_crate_root(mod_id, name)
        {
            return vec![ResolvedItem::Module(cm)];
        }

        let uses = self.index.module_uses(mod_id);
        for u in uses.iter().filter(|u| {
            !u.is_glob
                && (!pub_only || u.is_pub)
                && u.alias.as_deref() != Some("_")
                && u.alias.as_deref().unwrap_or_else(|| u.last_segment()) == name
        }) {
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
        let hits = self.resolve_path(mod_id, path, ns, false, depth);
        if !hits.is_empty()
            || mod_id.path.is_empty()
            || matches!(path.first().copied(), Some("crate" | "self" | "super"))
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
        for u in self
            .index
            .module_uses(mod_id)
            .into_iter()
            .filter(|u| !pub_only || u.is_pub)
        {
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

fn prelude_module(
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
        crate_id: Some(index.ensure_external_crate(krate)?),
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
];

pub fn resolve_core_item(index: &mut WorkspaceIndex, segs: &[&str]) -> Option<DefRef> {
    let cid = index.ensure_external_crate("core")?;
    Resolver::new(index)
        .resolve_path(
            &ModId::crate_root(Some(cid)),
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
