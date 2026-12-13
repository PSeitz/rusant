use rustc_hash::FxHashSet;

use crate::index::{DefRef, ModId, WorkspaceIndex};
use crate::parse::{DefKind, PrimTy};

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

#[derive(Default)]
struct ResolveGuard {
    in_stack: FxHashSet<(ModId, String, Namespace)>,
    failed: FxHashSet<(ModId, String, Namespace)>,
}

/// Resolve a Rust path (`segments`) from `cur_mod` in the given `Namespace`.
pub fn resolve_path(
    index: &mut WorkspaceIndex,
    cur_mod: &ModId,
    segments: &[String],
    ns: Namespace,
) -> Vec<ResolvedItem> {
    let mut guard = ResolveGuard::default();
    resolve_path_inner(index, cur_mod, segments, ns, true, &mut guard, 0)
}

/// Resolve a path without triggering the `std` prelude fallback (used internally
/// when resolving prelude paths themselves or avoiding unnecessary `std` loads).
pub fn resolve_path_no_prelude(
    index: &mut WorkspaceIndex,
    cur_mod: &ModId,
    segments: &[String],
    ns: Namespace,
) -> Vec<ResolvedItem> {
    let mut guard = ResolveGuard::default();
    resolve_path_inner(index, cur_mod, segments, ns, false, &mut guard, 0)
}

fn resolve_path_inner(
    index: &mut WorkspaceIndex,
    cur_mod: &ModId,
    segments: &[String],
    ns: Namespace,
    allow_prelude: bool,
    visited: &mut ResolveGuard,
    depth: u8,
) -> Vec<ResolvedItem> {
    if segments.is_empty() || depth > 16 {
        return Vec::new();
    }

    // Single-segment primitive in type position (`u8`, `str`, `bool`, ...).
    if segments.len() == 1
        && ns == Namespace::Type
        && let Some(prim) = PrimTy::from_name(&segments[0])
    {
        return vec![ResolvedItem::Primitive(prim)];
    }

    let (mut current, rest): (Vec<ResolvedItem>, &[String]) = match segments[0].as_str() {
        "crate" => (
            vec![ResolvedItem::Module(ModId::crate_root(cur_mod.crate_id))],
            &segments[1..],
        ),
        "self" => (vec![ResolvedItem::Module(cur_mod.clone())], &segments[1..]),
        "super" => {
            let mut m = cur_mod.clone();
            let mut i = 0;
            while i < segments.len() && segments[i] == "super" {
                m = parent_mod(index, &m);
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
            let mut found = resolve_in_module(
                index,
                cur_mod,
                first,
                first_ns,
                false,
                visited,
                depth,
            );

            // Check crate-root `extern crate` alias (e.g. `alloc_crate` in `std`) or known crate name.
            if found.is_empty()
                && let Some(crate_mod) = resolve_crate_name(index, cur_mod, first)
            {
                found.push(ResolvedItem::Module(crate_mod));
            }

            // Check primitive type for multi-segment associated paths like `u64::from_le_bytes` or `str::from_utf8`.
            if found.is_empty()
                && segments.len() > 1
                && let Some(prim) = PrimTy::from_name(first)
            {
                found.push(ResolvedItem::Primitive(prim));
            }

            // Check Rust prelude (`std::prelude::rust_2024` or `core::prelude::rust_2024`).
            if found.is_empty() && allow_prelude {
                found = resolve_in_prelude(index, cur_mod, first, first_ns, visited, depth + 1);
            }

            // Single-segment primitive in `Any` namespace as fallback.
            if found.is_empty()
                && segments.len() == 1
                && ns == Namespace::Any
                && let Some(prim) = PrimTy::from_name(first)
            {
                found.push(ResolvedItem::Primitive(prim));
            }

            (found, &segments[1..])
        }
    };

    for (idx, seg) in rest.iter().enumerate() {
        let is_last = idx + 1 == rest.len();
        let seg_ns = if is_last { ns } else { Namespace::Type };
        let mut next = Vec::new();

        for item in current {
            match item {
                ResolvedItem::Module(mid) => {
                    let pub_only = mid != *cur_mod && mid.crate_id != cur_mod.crate_id;
                    let hits = resolve_in_module(
                        index,
                        &mid,
                        seg,
                        seg_ns,
                        pub_only,
                        visited,
                        depth,
                    );
                    next.extend(hits);
                }
                ResolvedItem::Def(dref) => {
                    next.extend(resolve_member_of_def(index, dref, seg, seg_ns, visited, depth + 1));
                }
                ResolvedItem::Primitive(prim) => {
                    next.extend(resolve_member_of_primitive(index, prim, seg));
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

fn parent_mod(index: &WorkspaceIndex, mod_id: &ModId) -> ModId {
    if let Some(scope) = index.modules.get(mod_id)
        && let Some(parent) = &scope.parent
    {
        return parent.clone();
    }
    let mut path = mod_id.path.clone();
    path.pop();
    ModId {
        crate_id: mod_id.crate_id,
        path,
    }
}

fn resolve_crate_name(
    index: &mut WorkspaceIndex,
    cur_mod: &ModId,
    name: &str,
) -> Option<ModId> {
    // 1. Check module-local `extern crate` alias.
    let mut target_name = name.to_string();
    if let Some(scope) = index.modules.get(cur_mod)
        && let Some(real) = scope.extern_crates.get(name)
    {
        target_name = real.clone();
    } else if let Some(cid) = cur_mod.crate_id
        && let Some(real) = index.crates[cid].extern_crates.get(name)
    {
        target_name = real.clone();
    }

    if let Some(cid) = index.crate_id_by_name(&target_name) {
        return Some(ModId::crate_root(Some(cid)));
    }
    if index.external_catalog.is_known(&target_name)
        && index.ensure_external_crate(&target_name)
        && let Some(cid) = index.crate_id_by_name(&target_name)
    {
        return Some(ModId::crate_root(Some(cid)));
    }
    None
}

fn resolve_in_prelude(
    index: &mut WorkspaceIndex,
    cur_mod: &ModId,
    name: &str,
    ns: Namespace,
    visited: &mut ResolveGuard,
    depth: u8,
) -> Vec<ResolvedItem> {
    let cur_crate_name = index.crate_name(cur_mod.crate_id);
    let prelude_crate = if matches!(cur_crate_name, Some("core" | "alloc")) {
        "core"
    } else {
        "std"
    };

    if !index.ensure_external_crate(prelude_crate) {
        return Vec::new();
    }
    let Some(cid) = index.crate_id_by_name(prelude_crate) else {
        return Vec::new();
    };
    let prelude_mod = ModId {
        crate_id: Some(cid),
        path: vec!["prelude".to_string(), "rust_2024".to_string()],
    };
    let hits = resolve_in_module(index, &prelude_mod, name, ns, true, visited, depth);
    if !hits.is_empty() {
        return hits;
    }
    // Fallback to `v1` in case an older toolchain lacks `rust_2024`.
    let v1_mod = ModId {
        crate_id: Some(cid),
        path: vec!["prelude".to_string(), "v1".to_string()],
    };
    resolve_in_module(index, &v1_mod, name, ns, true, visited, depth)
}

fn resolve_in_module(
    index: &mut WorkspaceIndex,
    mod_id: &ModId,
    name: &str,
    ns: Namespace,
    pub_only: bool,
    visited: &mut ResolveGuard,
    depth: u8,
) -> Vec<ResolvedItem> {
    if depth > 16 {
        return Vec::new();
    }
    let key = (mod_id.clone(), name.to_string(), ns);
    if visited.failed.contains(&key) || !visited.in_stack.insert(key.clone()) {
        return Vec::new();
    }
    let out = resolve_in_module_body(index, mod_id, name, ns, pub_only, visited, depth);
    visited.in_stack.remove(&key);
    if out.is_empty() {
        visited.failed.insert(key);
    }
    out
}

fn resolve_in_module_body(
    index: &mut WorkspaceIndex,
    mod_id: &ModId,
    name: &str,
    ns: Namespace,
    pub_only: bool,
    visited: &mut ResolveGuard,
    depth: u8,
) -> Vec<ResolvedItem> {

    let mut out = Vec::new();

    // 1. Direct items declared in this module.
    if let Some(scope) = index.modules.get(mod_id) {
        if let Some(defs) = scope.items.get(name) {
            for &dref in defs {
                let kind = index.get_def(dref).kind;
                if matches_namespace(kind, ns) {
                    if kind == DefKind::Module {
                        if let Some(child) = scope.children.get(name) {
                            out.push(ResolvedItem::Module(child.clone()));
                        } else {
                            out.push(ResolvedItem::Def(dref));
                        }
                    } else {
                        out.push(ResolvedItem::Def(dref));
                    }
                }
            }
        }

        // 2. Direct child module (`mod foo;` or child file `foo.rs` / `foo/mod.rs`).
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

    // 3. Module-local `extern crate` alias.
    if matches!(ns, Namespace::Type | Namespace::Any) {
        let extern_target = index
            .modules
            .get(mod_id)
            .and_then(|s| s.extern_crates.get(name).cloned());
        if let Some(real_name) = extern_target {
            if index.ensure_external_crate(&real_name)
                && let Some(cid) = index.crate_id_by_name(&real_name)
            {
                return vec![ResolvedItem::Module(ModId::crate_root(Some(cid)))];
            }
        }
    }

    // Snapshot `use` imports in this module so we can borrow `index` mutably for lazy loads.
    let uses: Vec<(Vec<String>, Option<String>, bool, bool)> = index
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
        .unwrap_or_default();

    // 4. Explicit `use` imports (skip private imports when traversing from outside the module).
    for (path, alias, is_glob, is_pub) in &uses {
        if *is_glob || (pub_only && !*is_pub) {
            continue;
        }
        if alias.as_deref() == Some("_") {
            continue;
        }
        let local = alias
            .as_deref()
            .or_else(|| path.last().map(String::as_str));
        if local != Some(name) {
            continue;
        }
        let hits = resolve_use_path(index, mod_id, path, ns, visited, depth + 1);
        out.extend(hits);
    }

    if !out.is_empty() {
        dedup_resolved(&mut out);
        return out;
    }

    // 5. Glob `use` imports (`use foo::*;`).
    for (path, _, is_glob, is_pub) in &uses {
        if !*is_glob || (pub_only && !*is_pub) {
            continue;
        }
        let targets = resolve_use_path(index, mod_id, path, Namespace::Type, visited, depth + 1);
        for target in targets {
            match target {
                ResolvedItem::Module(target_mod) => {
                    let target_pub_only =
                        target_mod != *mod_id && target_mod.crate_id != mod_id.crate_id;
                    let hits = resolve_in_module(
                        index,
                        &target_mod,
                        name,
                        ns,
                        target_pub_only,
                        visited,
                        depth + 1,
                    );
                    out.extend(hits);
                }
                ResolvedItem::Def(dref) if index.get_def(dref).kind == DefKind::Enum => {
                    if let Some(children) = index.children_by_parent.get(&dref) {
                        for &c in children {
                            if index.get_def(c).name == name
                                && matches_namespace(index.get_def(c).kind, ns)
                            {
                                out.push(ResolvedItem::Def(c));
                            }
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

/// Resolve a path appearing in a `use` statement inside `mod_id`.
/// Handles Rust 2018 (`crate::`, `self::`, `super::`, external crate, local submodule)
/// as well as Rust 2015 crate-relative `use foo::Bar;` when `foo` lives at crate root.
fn resolve_use_path(
    index: &mut WorkspaceIndex,
    mod_id: &ModId,
    path: &[String],
    ns: Namespace,
    visited: &mut ResolveGuard,
    depth: u8,
) -> Vec<ResolvedItem> {
    let hits = resolve_path_inner(index, mod_id, path, ns, false, visited, depth);
    if !hits.is_empty() {
        return hits;
    }
    // Fallback for Rust 2015-style crate-root-relative `use` paths when `mod_id` is nested.
    if !mod_id.path.is_empty()
        && !matches!(
            path.first().map(String::as_str),
            Some("crate" | "self" | "super")
        )
    {
        let root = ModId::crate_root(mod_id.crate_id);
        return resolve_path_inner(index, &root, path, ns, false, visited, depth);
    }
    Vec::new()
}

fn resolve_member_of_def(
    index: &mut WorkspaceIndex,
    dref: DefRef,
    seg: &str,
    ns: Namespace,
    visited: &mut ResolveGuard,
    depth: u8,
) -> Vec<ResolvedItem> {
    if depth > 16 {
        return Vec::new();
    }
    let kind = index.get_def(dref).kind;

    // Follow simple type alias `type Alias = Target;` -> `Alias::Assoc`.
    if kind == DefKind::TypeAlias {
        if let Some(crate::parse::SyntaxType::Path { segments, .. }) =
            index.get_def(dref).return_type.clone()
        {
            let alias_mod = index.def_mod_id(dref);
            let targets =
                resolve_path_inner(index, &alias_mod, &segments, Namespace::Type, true, visited, depth + 1);
            let mut out = Vec::new();
            for t in targets {
                match t {
                    ResolvedItem::Def(target_def) if target_def != dref => {
                        out.extend(resolve_member_of_def(index, target_def, seg, ns, visited, depth + 1));
                    }
                    ResolvedItem::Primitive(p) => {
                        out.extend(resolve_member_of_primitive(index, p, seg));
                    }
                    _ => {}
                }
            }
            if !out.is_empty() {
                return out;
            }
        }
    }

    let mut out = Vec::new();

    // 1. Direct children: enum variants, trait associated items.
    if let Some(children) = index.children_by_parent.get(&dref) {
        for &c in children {
            let cd = index.get_def(c);
            if cd.name == seg && matches_namespace(cd.kind, ns) {
                out.push(ResolvedItem::Def(c));
            }
        }
    }
    if !out.is_empty() {
        return out;
    }

    // 2. Associated items in inherent impls of `dref` (e.g. `S3Storage::new`, `Vec::with_capacity`).
    if matches!(kind, DefKind::Struct | DefKind::Enum | DefKind::Union) {
        let name = index.get_def(dref).name.clone();
        let head = crate::parse::TypeHead::Named(name);
        let impl_refs: Vec<_> = index
            .impls_by_head
            .get(&head)
            .cloned()
            .unwrap_or_default();

        // Check inherent impls first, then trait impls on `dref`.
        for want_inherent in [true, false] {
            for iref in &impl_refs {
                let imp = index.get_impl(*iref);
                let is_inherent = imp.trait_ty.is_none();
                if is_inherent != want_inherent {
                    continue;
                }
                let has_item = imp
                    .items
                    .iter()
                    .any(|&idx| index.get_def(DefRef { file_id: iref.file_id, def_idx: idx }).name == seg);
                if !has_item {
                    continue;
                }
                // Verify the impl's self type actually resolves to `dref` (eliminates short-name collisions!).
                let imp_mod = index.impl_mod_id(*iref);
                let self_segs = match &imp.self_ty {
                    crate::parse::SyntaxType::Path { segments, .. } => Some(segments.clone()),
                    crate::parse::SyntaxType::Ref { inner, .. } => {
                        if let crate::parse::SyntaxType::Path { segments, .. } = inner.as_ref() {
                            Some(segments.clone())
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                let matches_self = self_segs.is_some_and(|segs| {
                    resolve_path_inner(index, &imp_mod, &segs, Namespace::Type, true, visited, depth + 1)
                        .iter()
                        .any(|r| matches!(r, ResolvedItem::Def(rdef) if *rdef == dref))
                });
                if matches_self {
                    let items = index.get_impl(*iref).items.clone();
                    for idx in items {
                        let item_ref = DefRef {
                            file_id: iref.file_id,
                            def_idx: idx,
                        };
                        let id = index.get_def(item_ref);
                        if id.name == seg && matches_namespace(id.kind, ns) {
                            out.push(ResolvedItem::Def(item_ref));
                        }
                    }
                }
            }
            if !out.is_empty() {
                return out;
            }
        }
    }

    out
}

fn resolve_member_of_primitive(
    index: &mut WorkspaceIndex,
    prim: PrimTy,
    seg: &str,
) -> Vec<ResolvedItem> {
    index.ensure_external_crate("core");
    if prim == PrimTy::Str {
        index.ensure_external_crate("alloc");
    }
    let head = crate::parse::TypeHead::Primitive(prim);
    let mut out = Vec::new();
    if let Some(impls) = index.impls_by_head.get(&head) {
        for &iref in impls {
            let imp = index.get_impl(iref);
            if imp.trait_ty.is_some() {
                continue;
            }
            for &idx in &imp.items {
                let dref = DefRef {
                    file_id: iref.file_id,
                    def_idx: idx,
                };
                if index.get_def(dref).name == seg {
                    out.push(ResolvedItem::Def(dref));
                }
            }
        }
    }
    out
}

/// Collect all traits in scope in `cur_mod` (local declarations, explicit `use` including `as _`,
/// glob `use`, and prelude traits).
pub fn in_scope_traits(
    index: &mut WorkspaceIndex,
    cur_mod: &ModId,
    load_external: bool,
) -> Vec<DefRef> {
    let mut traits = Vec::new();
    let mut seen_traits = FxHashSet::default();
    let mut visited_mods = FxHashSet::default();

    collect_module_traits(
        index,
        cur_mod,
        false,
        load_external,
        &mut visited_mods,
        &mut seen_traits,
        &mut traits,
        0,
    );

    // Include prelude traits.
    let cur_crate_name = index.crate_name(cur_mod.crate_id);
    let prelude_crate = if matches!(cur_crate_name, Some("core" | "alloc")) {
        "core"
    } else {
        "std"
    };
    let prelude_ready = if load_external {
        index.ensure_external_crate(prelude_crate)
    } else {
        index.crate_id_by_name(prelude_crate).is_some()
    };
    if prelude_ready && let Some(cid) = index.crate_id_by_name(prelude_crate) {
        let prelude_mod = ModId {
            crate_id: Some(cid),
            path: vec!["prelude".to_string(), "rust_2024".to_string()],
        };
        collect_module_traits(
            index,
            &prelude_mod,
            true,
            load_external,
            &mut visited_mods,
            &mut seen_traits,
            &mut traits,
            0,
        );
    }

    traits
}

#[allow(clippy::too_many_arguments)]
fn collect_module_traits(
    index: &mut WorkspaceIndex,
    mod_id: &ModId,
    pub_only: bool,
    load_external: bool,
    visited_mods: &mut FxHashSet<ModId>,
    seen_traits: &mut FxHashSet<DefRef>,
    out: &mut Vec<DefRef>,
    depth: u8,
) {
    if depth > 12 || !visited_mods.insert(mod_id.clone()) {
        return;
    }

    if let Some(scope) = index.modules.get(mod_id) {
        for defs in scope.items.values() {
            for &dref in defs {
                if index.get_def(dref).kind == DefKind::Trait && seen_traits.insert(dref) {
                    out.push(dref);
                }
            }
        }
    }

    let uses: Vec<(Vec<String>, bool, bool)> = index
        .modules
        .get(mod_id)
        .map(|s| {
            s.uses
                .iter()
                .filter_map(|&(fid, uidx)| {
                    let u = index.get_file(fid).summary.uses.get(uidx)?;
                    Some((u.path.clone(), u.is_glob, u.is_pub))
                })
                .collect()
        })
        .unwrap_or_default();

    for (path, is_glob, is_pub) in uses {
        if pub_only && !is_pub {
            continue;
        }
        // Avoid triggering external crate scans unless requested.
        if !load_external
            && let Some(first) = path.first()
            && !matches!(first.as_str(), "crate" | "self" | "super")
            && index.crate_id_by_name(first).is_none()
            && index.external_catalog.is_known(first)
        {
            continue;
        }

        if is_glob {
            let mut v = ResolveGuard::default();
            let targets = resolve_use_path(index, mod_id, &path, Namespace::Type, &mut v, depth + 1);
            for t in targets {
                if let ResolvedItem::Module(tmod) = t {
                    let t_pub_only = tmod != *mod_id && tmod.crate_id != mod_id.crate_id;
                    collect_module_traits(
                        index,
                        &tmod,
                        t_pub_only,
                        load_external,
                        visited_mods,
                        seen_traits,
                        out,
                        depth + 1,
                    );
                }
            }
        } else {
            let mut v = ResolveGuard::default();
            let targets = resolve_use_path(index, mod_id, &path, Namespace::Type, &mut v, depth + 1);
            for t in targets {
                if let ResolvedItem::Def(dref) = t
                    && index.get_def(dref).kind == DefKind::Trait
                    && seen_traits.insert(dref)
                {
                    out.push(dref);
                }
            }
        }
    }
}

/// Lazily resolve Rust's canonical lang traits/types from `core` (e.g. `Deref`, `IntoIterator`,
/// `Iterator`, `Future`, `Index`, `FnOnce`, `FnMut`, `Fn`, `Option`, `Result`, derive traits).
pub fn ensure_lang_items(index: &mut WorkspaceIndex) {
    if index.lang_items.resolved {
        return;
    }
    index.ensure_external_crate("core");
    index.lang_items.resolved = true;

    let Some(core_cid) = index.crate_id_by_name("core") else {
        return;
    };
    let core_root = ModId::crate_root(Some(core_cid));

    let lookup = |index: &mut WorkspaceIndex, segs: &[&str]| -> Option<DefRef> {
        let s: Vec<String> = segs.iter().map(|x| (*x).to_string()).collect();
        resolve_path_no_prelude(index, &core_root, &s, Namespace::Type)
            .into_iter()
            .find_map(|r| match r {
                ResolvedItem::Def(d) => Some(d),
                _ => None,
            })
    };

    index.lang_items.deref = lookup(index, &["ops", "Deref"]);
    index.lang_items.into_iterator = lookup(index, &["iter", "IntoIterator"]);
    index.lang_items.iterator = lookup(index, &["iter", "Iterator"]);
    index.lang_items.future = lookup(index, &["future", "Future"]);
    index.lang_items.index = lookup(index, &["ops", "Index"]);
    index.lang_items.fn_once = lookup(index, &["ops", "FnOnce"]);
    index.lang_items.fn_mut = lookup(index, &["ops", "FnMut"]);
    index.lang_items.fn_trait = lookup(index, &["ops", "Fn"]);
    index.lang_items.option = lookup(index, &["option", "Option"]);
    index.lang_items.result = lookup(index, &["result", "Result"]);
    index.lang_items.clone = lookup(index, &["clone", "Clone"]);
    index.lang_items.copy = lookup(index, &["marker", "Copy"]);
    index.lang_items.default = lookup(index, &["default", "Default"]);
    index.lang_items.debug = lookup(index, &["fmt", "Debug"]);
    index.lang_items.partial_eq = lookup(index, &["cmp", "PartialEq"]);
    index.lang_items.eq = lookup(index, &["cmp", "Eq"]);
    index.lang_items.partial_ord = lookup(index, &["cmp", "PartialOrd"]);
    index.lang_items.ord = lookup(index, &["cmp", "Ord"]);
    index.lang_items.hash = lookup(index, &["hash", "Hash"]);
}

pub fn derived_trait_def(index: &mut WorkspaceIndex, derive_name: &str) -> Option<DefRef> {
    ensure_lang_items(index);
    match derive_name {
        "Clone" => index.lang_items.clone,
        "Copy" => index.lang_items.copy,
        "Default" => index.lang_items.default,
        "Debug" => index.lang_items.debug,
        "PartialEq" => index.lang_items.partial_eq,
        "Eq" => index.lang_items.eq,
        "PartialOrd" => index.lang_items.partial_ord,
        "Ord" => index.lang_items.ord,
        "Hash" => index.lang_items.hash,
        _ => None,
    }
}

/// Convert a `ModId` into concrete file/inline-mod `Location`s for goto-definition on module segments.
pub fn module_locations(index: &WorkspaceIndex, mod_id: &ModId) -> Vec<(std::path::PathBuf, crate::parse::Span)> {
    let mut out = Vec::new();
    let Some(scope) = index.modules.get(mod_id) else {
        return out;
    };
    let zero_span = crate::parse::Span {
        start: crate::parse::Pos { line: 0, col: 0 },
        end: crate::parse::Pos { line: 0, col: 0 },
    };
    // Check if there's an inline `mod name { ... }` def in the parent module.
    if let Some(last) = mod_id.path.last() {
        let parent = parent_mod(index, mod_id);
        if let Some(pscope) = index.modules.get(&parent)
            && let Some(defs) = pscope.items.get(last)
        {
            for &dref in defs {
                let d = index.get_def(dref);
                if d.kind == DefKind::Module {
                    out.push((index.get_file(dref.file_id).path.clone(), d.name_span));
                }
            }
        }
    }
    if out.is_empty() {
        for &fid in &scope.files {
            out.push((index.get_file(fid).path.clone(), zero_span));
        }
    }
    out
}

fn dedup_resolved(items: &mut Vec<ResolvedItem>) {
    let mut seen = FxHashSet::default();
    items.retain(|item| seen.insert(item.clone()));
}
