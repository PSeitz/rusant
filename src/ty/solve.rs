use rustc_hash::{FxHashMap, FxHashSet};

use crate::index::{DefRef, ImplRef, ModId, WorkspaceIndex};
use crate::parse::{DefKind, GenericsDef, PrimTy, SyntaxType, TypeHead};
use crate::resolve::{derived_trait_def, ensure_lang_items, in_scope_traits};
use crate::ty::lower::{
    FnSig, LoweringCtx, field_type, fn_signature, lower_syntax_type, lower_trait_bound,
    trait_declares_assoc,
};
use crate::ty::{TraitBound, Ty, UnifyTable};

#[derive(Debug, Clone)]
pub struct MatchedImpl {
    pub impl_ref: Option<ImplRef>,
    pub trait_args: Vec<Ty>,
    pub impl_bindings: FxHashMap<String, Ty>,
    pub assoc_overrides: Vec<(String, Ty)>,
}

#[derive(Debug, Clone)]
pub struct MethodResolution {
    pub def: DefRef,
    pub sig: FnSig,
}

#[derive(Debug, Clone)]
pub struct FieldResolution {
    pub def: Option<DefRef>,
    pub ty: Ty,
}

/// Collect transitive supertraits of `trait_def` with generic arguments substituted.
pub fn trait_supertraits(
    index: &mut WorkspaceIndex,
    table: &mut UnifyTable,
    trait_def: DefRef,
    trait_args: &[Ty],
) -> Vec<TraitBound> {
    let mut out = Vec::new();
    let mut visited = FxHashSet::default();
    visited.insert(trait_def);
    let mut queue = vec![(trait_def, trait_args.to_vec())];

    while let Some((cur_def, cur_args)) = queue.pop() {
        let Some(&tref) = index.trait_info_by_def.get(&cur_def) else {
            continue;
        };
        let supertraits = index.get_trait(tref).supertraits.clone();
        if supertraits.is_empty() {
            continue;
        }
        let mut ctx = LoweringCtx::new(index.def_mod_id(cur_def));
        if let Some(g) = index.get_def(cur_def).generics.clone() {
            for (i, p) in g.params.iter().enumerate() {
                let ty = cur_args
                    .get(i)
                    .cloned()
                    .unwrap_or_else(|| table.new_var());
                ctx.params.insert(p.name.clone(), ty);
            }
        }
        for st in &supertraits {
            if let Some(tb) = lower_trait_bound(index, table, &ctx, st, 0) {
                if visited.insert(tb.trait_def) {
                    queue.push((tb.trait_def, tb.args.clone()));
                    out.push(tb);
                }
            }
        }
    }
    out
}

/// Ensure stdlib crates providing inherent/trait impls for built-in types are loaded.
fn ensure_builtin_impls_loaded(index: &mut WorkspaceIndex, ty: &Ty) {
    match ty.strip_refs() {
        Ty::Slice(_) | Ty::Array(_) | Ty::Primitive(PrimTy::Str) => {
            index.ensure_external_crate("core");
            index.ensure_external_crate("alloc");
        }
        Ty::Primitive(_) | Ty::Ptr { .. } => {
            index.ensure_external_crate("core");
        }
        _ => {}
    }
}

pub fn find_trait_impl(
    index: &mut WorkspaceIndex,
    table: &mut UnifyTable,
    self_ty: &Ty,
    trait_def: DefRef,
    trait_args: &[Ty],
    depth: u8,
) -> Option<MatchedImpl> {
    if depth > 6 {
        return None;
    }
    let self_ty = table.resolve_shallow(self_ty);
    if matches!(self_ty, Ty::Unknown | Ty::Infer(_) | Ty::Never) {
        return None;
    }

    ensure_builtin_impls_loaded(index, &self_ty);

    // 1. Check bounds on `RigidParam`, `DynTrait`, `ImplTrait` (including transitive supertraits).
    let direct_bounds: Option<&[TraitBound]> = match &self_ty {
        Ty::RigidParam { bounds, .. } | Ty::DynTrait(bounds) | Ty::ImplTrait(bounds) => {
            Some(bounds.as_slice())
        }
        _ => None,
    };
    if let Some(bounds) = direct_bounds {
        let bounds_owned = bounds.to_vec();
        for b in bounds_owned {
            let candidates = std::iter::once(b.clone())
                .chain(trait_supertraits(index, table, b.trait_def, &b.args));
            for cand in candidates {
                if cand.trait_def != trait_def {
                    continue;
                }
                let snap = table.snapshot();
                let mut ok = true;
                for (a, b_arg) in trait_args.iter().zip(cand.args.iter()) {
                    if !table.unify_strict(a, b_arg) {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    return Some(MatchedImpl {
                        impl_ref: None,
                        trait_args: cand.args,
                        impl_bindings: FxHashMap::default(),
                        assoc_overrides: cand.assoc_bindings,
                    });
                }
                table.rollback(snap);
            }
        }
    }

    // 2. Check `Closure` / `FnPtr` against `FnOnce` / `FnMut` / `Fn`.
    if let Ty::Closure { params, ret } | Ty::FnPtr { params, ret } = &self_ty {
        ensure_lang_items(index);
        let is_fn_trait = [
            index.lang_items.fn_once,
            index.lang_items.fn_mut,
            index.lang_items.fn_trait,
        ]
        .contains(&Some(trait_def));
        if is_fn_trait {
            let arg_tuple = Ty::Tuple(params.clone());
            let snap = table.snapshot();
            let ok = trait_args
                .first()
                .is_none_or(|a| table.unify_strict(a, &arg_tuple));
            if ok {
                return Some(MatchedImpl {
                    impl_ref: None,
                    trait_args: vec![arg_tuple],
                    impl_bindings: FxHashMap::default(),
                    assoc_overrides: vec![("Output".to_string(), (**ret).clone())],
                });
            }
            table.rollback(snap);
        }
    }

    // 3. Candidate explicit impls indexed by `TypeHead` (concrete head first, then blanket).
    let target_trait_name = index.get_def(trait_def).name.clone();
    let mut candidate_impls = Vec::new();
    if let Some(head) = self_ty.head(index)
        && let Some(list) = index.impls_by_head.get(&head)
    {
        candidate_impls.extend(list.iter().copied());
    }
    if let Some(blankets) = index.impls_by_head.get(&TypeHead::Blanket) {
        for &iref in blankets {
            if index.get_impl(iref).trait_short_name().as_deref() == Some(target_trait_name.as_str())
            {
                candidate_impls.push(iref);
            }
        }
    }

    for iref in candidate_impls {
        let imp = index.get_impl(iref);
        if imp.trait_ty.is_none() {
            continue;
        }
        if imp.trait_short_name().as_deref() != Some(target_trait_name.as_str()) {
            continue;
        }
        if let Some(matched) =
            try_match_trait_impl(index, table, iref, &self_ty, trait_def, trait_args, depth)
        {
            return Some(matched);
        }
    }

    // 4. Synthesized `#[derive(...)]` impls on ADTs.
    if let Ty::Adt { def, .. } = &self_ty {
        let derives = index.get_def(*def).derives.clone();
        for derive_name in derives {
            if derived_trait_def(index, &derive_name) == Some(trait_def) {
                return Some(MatchedImpl {
                    impl_ref: None,
                    trait_args: trait_args.to_vec(),
                    impl_bindings: FxHashMap::default(),
                    assoc_overrides: Vec::new(),
                });
            }
        }
    }

    // 4b. Built-in Rust language trait impls on primitive types (macro-generated in `core`).
    if let Ty::Primitive(p) = &self_ty
        && primitive_implements_lang_trait(index, *p, trait_def)
    {
        return Some(MatchedImpl {
            impl_ref: None,
            trait_args: trait_args.to_vec(),
            impl_bindings: FxHashMap::default(),
            assoc_overrides: Vec::new(),
        });
    }

    // 5. Sound Rust `IntoIterator` invariant for macro-generated iterators (e.g. `core::slice::Iter`):
    //    If `J` appears as `type IntoIter = J` in an `impl IntoIterator` with `type Item = I`,
    //    Rust's trait definition guarantees `J: Iterator<Item = I>`.
    ensure_lang_items(index);
    if index.lang_items.iterator == Some(trait_def)
        && let Some(into_iter_trait) = index.lang_items.into_iterator
        && let Some(item_ty) =
            infer_iterator_item_via_into_iterator(index, table, &self_ty, into_iter_trait)
    {
        return Some(MatchedImpl {
            impl_ref: None,
            trait_args: Vec::new(),
            impl_bindings: FxHashMap::default(),
            assoc_overrides: vec![("Item".to_string(), item_ty)],
        });
    }

    None
}

fn primitive_implements_lang_trait(
    index: &mut WorkspaceIndex,
    p: PrimTy,
    trait_def: DefRef,
) -> bool {
    ensure_lang_items(index);
    let li = &index.lang_items;
    let is_float = matches!(p, PrimTy::F32 | PrimTy::F64);
    let is_str = matches!(p, PrimTy::Str);

    if li.debug == Some(trait_def)
        || li.partial_eq == Some(trait_def)
        || li.partial_ord == Some(trait_def)
    {
        return true;
    }
    if !is_str
        && (li.clone == Some(trait_def)
            || li.copy == Some(trait_def)
            || li.default == Some(trait_def))
    {
        return true;
    }
    if !is_float
        && (li.eq == Some(trait_def)
            || li.ord == Some(trait_def)
            || li.hash == Some(trait_def))
    {
        return true;
    }
    false
}

fn try_match_trait_impl(
    index: &mut WorkspaceIndex,
    table: &mut UnifyTable,
    iref: ImplRef,
    self_ty: &Ty,
    trait_def: DefRef,
    trait_args: &[Ty],
    depth: u8,
) -> Option<MatchedImpl> {
    let imp = index.get_impl(iref).clone();
    let imp_trait_st = imp.trait_ty.as_ref()?;
    let imp_mod = index.impl_mod_id(iref);

    let snap = table.snapshot();
    let mut ctx = LoweringCtx::new(imp_mod);
    if let Some(g) = &imp.generics {
        for p in &g.params {
            ctx.params.insert(p.name.clone(), table.new_var());
        }
        ctx.record_syntax_bounds(g);
    }

    let Some(bound) = lower_trait_bound(index, table, &ctx, imp_trait_st, 0) else {
        table.rollback(snap);
        return None;
    };
    if bound.trait_def != trait_def {
        table.rollback(snap);
        return None;
    }

    let lowered_self = lower_syntax_type(index, table, &ctx, &imp.self_ty, 0);
    if !table.unify_strict(&lowered_self, self_ty) {
        table.rollback(snap);
        return None;
    }

    for (want, got) in trait_args.iter().zip(bound.args.iter()) {
        if !table.unify_strict(want, got) {
            table.rollback(snap);
            return None;
        }
    }

    // Verify `where` and inline generic bounds when matching blanket or constrained impls
    // (e.g. `impl<I: Iterator> IntoIterator for I` or `where I: SliceIndex<[T]>`).
    if let Some(g) = &imp.generics
        && !check_impl_bounds(index, table, &ctx, g, depth + 1)
    {
        table.rollback(snap);
        return None;
    }

    Some(MatchedImpl {
        impl_ref: Some(iref),
        trait_args: bound.args,
        impl_bindings: ctx.params,
        assoc_overrides: bound.assoc_bindings,
    })
}

fn check_impl_bounds(
    index: &mut WorkspaceIndex,
    table: &mut UnifyTable,
    ctx: &LoweringCtx,
    generics: &GenericsDef,
    depth: u8,
) -> bool {
    if depth > 6 {
        return true;
    }
    for p in &generics.params {
        let Some(param_ty) = ctx.params.get(&p.name) else {
            continue;
        };
        let resolved = table.resolve_shallow(param_ty);
        if matches!(resolved, Ty::Infer(_) | Ty::Unknown) {
            continue;
        }
        for b in &p.bounds {
            let Some(tb) = lower_trait_bound(index, table, ctx, b, 0) else {
                continue;
            };
            if !is_verifiable_bound(index, tb.trait_def) {
                continue;
            }
            let norm_args: Vec<Ty> = tb
                .args
                .iter()
                .map(|a| normalize_ty(index, table, a, 0))
                .collect();
            let Some(matched) =
                find_trait_impl(index, table, &resolved, tb.trait_def, &norm_args, depth)
            else {
                return false;
            };
            for (k, want_ty) in &tb.assoc_bindings {
                if let Some((_, got_ty)) = matched.assoc_overrides.iter().find(|(ak, _)| ak == k) {
                    table.unify(want_ty, got_ty);
                }
            }
        }
    }
    for wb in &generics.where_bounds {
        let subject = lower_syntax_type(index, table, ctx, &wb.ty, 0);
        let resolved = table.resolve_shallow(&subject);
        if matches!(resolved, Ty::Infer(_) | Ty::Unknown) {
            continue;
        }
        for b in &wb.bounds {
            let Some(tb) = lower_trait_bound(index, table, ctx, b, 0) else {
                continue;
            };
            if !is_verifiable_bound(index, tb.trait_def) {
                continue;
            }
            let norm_args: Vec<Ty> = tb
                .args
                .iter()
                .map(|a| normalize_ty(index, table, a, 0))
                .collect();
            let Some(matched) =
                find_trait_impl(index, table, &resolved, tb.trait_def, &norm_args, depth)
            else {
                return false;
            };
            for (k, want_ty) in &tb.assoc_bindings {
                if let Some((_, got_ty)) = matched.assoc_overrides.iter().find(|(ak, _)| ak == k) {
                    table.unify(want_ty, got_ty);
                }
            }
        }
    }
    true
}

/// Skip auto-traits / marker traits (`Sized`, `Send`, `Sync`, `Unpin`) whose impls are
/// compiler-synthesized rather than written as `impl` blocks.
fn is_verifiable_bound(index: &WorkspaceIndex, trait_def: DefRef) -> bool {
    let name = index.get_def(trait_def).name.as_str();
    !matches!(
        name,
        "Sized" | "Send" | "Sync" | "Unpin" | "Copy" | "MetaSized" | "PointeeSized" | "Allocator"
    )
}

fn infer_iterator_item_via_into_iterator(
    index: &mut WorkspaceIndex,
    table: &mut UnifyTable,
    iter_ty: &Ty,
    into_iter_trait: DefRef,
) -> Option<Ty> {
    let impls = index.impls_by_trait.get("IntoIterator")?.clone();
    for iref in impls {
        let imp = index.get_impl(iref).clone();
        let mut into_iter_st = None;
        let mut item_st = None;
        for &idx in &imp.items {
            let d = index.get_def(DefRef {
                file_id: iref.file_id,
                def_idx: idx,
            });
            if d.kind == DefKind::TypeAlias {
                if d.name == "IntoIter" {
                    into_iter_st = d.return_type.clone();
                } else if d.name == "Item" {
                    item_st = d.return_type.clone();
                }
            }
        }
        let (Some(into_st), Some(item_st)) = (into_iter_st, item_st) else {
            continue;
        };

        // Fast head check before full lowering.
        if let Some(iter_name) = iter_ty.head(index)
            && let TypeHead::Named(want) = iter_name
            && into_st.short_name().as_deref() != Some(want.as_str())
        {
            continue;
        }

        let snap = table.snapshot();
        let mut ctx = LoweringCtx::new(index.impl_mod_id(iref));
        if let Some(g) = &imp.generics {
            for p in &g.params {
                ctx.params.insert(p.name.clone(), table.new_var());
            }
        }
        let Some(imp_trait_st) = &imp.trait_ty else {
            table.rollback(snap);
            continue;
        };
        let Some(bound) = lower_trait_bound(index, table, &ctx, imp_trait_st, 0) else {
            table.rollback(snap);
            continue;
        };
        if bound.trait_def != into_iter_trait {
            table.rollback(snap);
            continue;
        }
        let lowered_into = lower_syntax_type(index, table, &ctx, &into_st, 0);
        if table.unify_strict(&lowered_into, iter_ty) {
            let lowered_item = lower_syntax_type(index, table, &ctx, &item_st, 0);
            return Some(table.resolve_deep(&lowered_item));
        }
        table.rollback(snap);
    }
    None
}

/// Normalize associated type projections (`<T as Trait>::Assoc`) to their concrete types.
pub fn normalize_ty(
    index: &mut WorkspaceIndex,
    table: &mut UnifyTable,
    ty: &Ty,
    depth: u8,
) -> Ty {
    if depth > 10 {
        return table.resolve_shallow(ty);
    }
    let resolved = table.resolve_shallow(ty);
    match resolved {
        Ty::Projection {
            self_ty,
            trait_def,
            trait_args,
            assoc,
        } => {
            let norm_self = normalize_ty(index, table, &self_ty, depth + 1);
            let norm_args: Vec<Ty> = trait_args
                .iter()
                .map(|a| normalize_ty(index, table, a, depth + 1))
                .collect();

            if let Some(matched) =
                find_trait_impl(index, table, &norm_self, trait_def, &norm_args, 0)
            {
                for (k, v) in &matched.assoc_overrides {
                    if k == &assoc {
                        return normalize_ty(index, table, v, depth + 1);
                    }
                }
                if let Some(iref) = matched.impl_ref
                    && let Some(rhs_ty) = lower_impl_assoc_type(
                        index,
                        table,
                        iref,
                        &norm_self,
                        &matched.impl_bindings,
                        &assoc,
                    )
                {
                    return normalize_ty(index, table, &rhs_ty, depth + 1);
                }
            }

            Ty::Projection {
                self_ty: Box::new(norm_self),
                trait_def,
                trait_args: norm_args,
                assoc,
            }
        }
        Ty::Adt { def, args } => Ty::Adt {
            def,
            args: args
                .iter()
                .map(|a| normalize_ty(index, table, a, depth + 1))
                .collect(),
        },
        Ty::Ref { mutable, inner } => Ty::Ref {
            mutable,
            inner: Box::new(normalize_ty(index, table, &inner, depth + 1)),
        },
        Ty::Ptr { mutable, inner } => Ty::Ptr {
            mutable,
            inner: Box::new(normalize_ty(index, table, &inner, depth + 1)),
        },
        Ty::Slice(inner) => Ty::Slice(Box::new(normalize_ty(index, table, &inner, depth + 1))),
        Ty::Array(inner) => Ty::Array(Box::new(normalize_ty(index, table, &inner, depth + 1))),
        Ty::Tuple(elems) => Ty::Tuple(
            elems
                .iter()
                .map(|e| normalize_ty(index, table, e, depth + 1))
                .collect(),
        ),
        other => other,
    }
}

/// Lower `type Assoc = RHS;` inside a matched `impl`, handling `T::InnerAssoc` references
/// using the impl's generic bounds (e.g. `where I: SliceIndex<[T]>` -> `<I as SliceIndex<[T]>>::Output`).
fn lower_impl_assoc_type(
    index: &mut WorkspaceIndex,
    table: &mut UnifyTable,
    iref: ImplRef,
    self_ty: &Ty,
    impl_bindings: &FxHashMap<String, Ty>,
    assoc: &str,
) -> Option<Ty> {
    let imp = index.get_impl(iref).clone();
    let rhs_st = imp.items.iter().find_map(|&idx| {
        let d = index.get_def(DefRef {
            file_id: iref.file_id,
            def_idx: idx,
        });
        if d.kind == DefKind::TypeAlias && d.name == assoc {
            d.return_type.clone()
        } else {
            None
        }
    })?;

    let mut ctx = LoweringCtx::new(index.impl_mod_id(iref)).with_self_ty(Some(self_ty.clone()));
    for (k, v) in impl_bindings {
        ctx.params.insert(k.clone(), v.clone());
    }

    // Handle `T::Assoc` in the impl's associated type RHS using the impl's generic/where bounds.
    if let SyntaxType::Path { segments, .. } = &rhs_st
        && segments.len() == 2
        && let Some(param_ty) = ctx.params.get(&segments[0]).cloned()
        && let Some(g) = &imp.generics
        && let Some(proj) = project_from_impl_generics(index, table, &ctx, g, &segments[0], &param_ty, &segments[1])
    {
        return Some(proj);
    }

    Some(lower_syntax_type(index, table, &ctx, &rhs_st, 0))
}

fn project_from_impl_generics(
    index: &mut WorkspaceIndex,
    table: &mut UnifyTable,
    ctx: &LoweringCtx,
    generics: &GenericsDef,
    param_name: &str,
    param_ty: &Ty,
    assoc: &str,
) -> Option<Ty> {
    let mut candidate_bounds = Vec::new();
    for p in &generics.params {
        if p.name == param_name {
            candidate_bounds.extend(p.bounds.iter().cloned());
        }
    }
    for wb in &generics.where_bounds {
        if let SyntaxType::Path { segments, .. } = &wb.ty
            && segments.len() == 1
            && segments[0] == param_name
        {
            candidate_bounds.extend(wb.bounds.iter().cloned());
        }
    }

    for st in candidate_bounds {
        let Some(tb) = lower_trait_bound(index, table, ctx, &st, 0) else {
            continue;
        };
        let all = std::iter::once(tb.clone())
            .chain(trait_supertraits(index, table, tb.trait_def, &tb.args));
        for b in all {
            for (k, v) in &b.assoc_bindings {
                if k == assoc {
                    return Some(v.clone());
                }
            }
            if trait_declares_assoc(index, b.trait_def, assoc) {
                return Some(Ty::Projection {
                    self_ty: Box::new(param_ty.clone()),
                    trait_def: b.trait_def,
                    trait_args: b.args,
                    assoc: assoc.to_string(),
                });
            }
        }
    }
    None
}

/// Compute Rust's autoderef chain: `T`, stripping `&`/`&mut`, stepping through `<T as Deref>::Target`,
/// and unsizing `[T; N]` -> `[T]`.
pub fn autoderef_chain(index: &mut WorkspaceIndex, table: &mut UnifyTable, ty: &Ty) -> Vec<Ty> {
    ensure_lang_items(index);
    let mut chain = Vec::new();
    let mut cur = normalize_ty(index, table, ty, 0);

    for _ in 0..8 {
        if matches!(cur, Ty::Unknown | Ty::Infer(_) | Ty::Never) {
            break;
        }
        if chain.contains(&cur) {
            break;
        }
        chain.push(cur.clone());

        if let Ty::Ref { inner, .. } = &cur {
            cur = normalize_ty(index, table, inner, 0);
            continue;
        }

        if let Some(deref_trait) = index.lang_items.deref {
            let proj = Ty::Projection {
                self_ty: Box::new(cur.clone()),
                trait_def: deref_trait,
                trait_args: Vec::new(),
                assoc: "Target".to_string(),
            };
            let target = normalize_ty(index, table, &proj, 0);
            if !matches!(target, Ty::Projection { .. } | Ty::Unknown | Ty::Infer(_)) {
                cur = target;
                continue;
            }
        }

        if let Ty::Array(elem) = cur {
            let slice = Ty::Slice(elem);
            if !chain.contains(&slice) {
                chain.push(slice);
            }
        }
        break;
    }

    chain
}

/// Resolve `receiver.method::<turbofish_args>(...)` following Rust's method resolution order:
/// 1. Inherent methods (and bound methods on `T` / `dyn Trait` / `impl Trait`) along autoderef.
/// 2. In-scope trait methods along autoderef (checking `&T` and `&mut T` auto-ref at each step).
pub fn resolve_method_call(
    index: &mut WorkspaceIndex,
    table: &mut UnifyTable,
    cur_mod: &ModId,
    receiver_ty: &Ty,
    method_name: &str,
    turbofish_args: &[Ty],
    cached_traits: &mut Option<Vec<DefRef>>,
) -> Option<MethodResolution> {
    let chain = autoderef_chain(index, table, receiver_ty);
    if chain.is_empty() {
        return None;
    }

    // Phase 1: inherent impls + trait-object/type-param bounds along the autoderef chain.
    for step in &chain {
        ensure_builtin_impls_loaded(index, step);

        if let Some(res) =
            find_inherent_method(index, table, step, method_name, turbofish_args)
        {
            return Some(res);
        }

        if let Some(res) =
            find_bound_method(index, table, step, method_name, turbofish_args)
        {
            return Some(res);
        }
    }

    // Phase 2: in-scope traits along the autoderef chain (with auto-ref `&T` / `&mut T`).
    let candidate_traits = cached_traits.get_or_insert_with(|| {
        let traits = in_scope_traits(index, cur_mod, true);
        let mut all = Vec::new();
        let mut seen = FxHashSet::default();
        for tdef in traits {
            if seen.insert(tdef) {
                all.push(tdef);
            }
            for sup in trait_supertraits(index, table, tdef, &[]) {
                if seen.insert(sup.trait_def) {
                    all.push(sup.trait_def);
                }
            }
        }
        all
    });

    // Filter down to in-scope traits that actually declare `method_name`.
    let matching_traits: Vec<(DefRef, DefRef)> = candidate_traits
        .iter()
        .copied()
        .filter_map(|tdef| {
            let mdef = trait_method_def(index, tdef, method_name)?;
            Some((tdef, mdef))
        })
        .collect();

    if matching_traits.is_empty() {
        return None;
    }

    for step in &chain {
        let receivers = [
            step.clone(),
            Ty::Ref {
                mutable: false,
                inner: Box::new(step.clone()),
            },
            Ty::Ref {
                mutable: true,
                inner: Box::new(step.clone()),
            },
        ];
        for recv in &receivers {
            for &(trait_def, trait_method) in &matching_traits {
                let Some(matched) = find_trait_impl(index, table, recv, trait_def, &[], 0) else {
                    continue;
                };
                // Prefer the concrete impl's method definition if it overrides the trait method.
                let resolved_def = matched
                    .impl_ref
                    .and_then(|iref| impl_method_def(index, iref, method_name))
                    .unwrap_or(trait_method);

                let sig = if resolved_def == trait_method {
                    lower_trait_method_sig(
                        index,
                        table,
                        trait_def,
                        trait_method,
                        recv,
                        &matched.trait_args,
                        turbofish_args,
                    )
                } else {
                    fn_signature(
                        index,
                        table,
                        resolved_def,
                        Some(recv.clone()),
                        Some(&matched.impl_bindings),
                        Some((trait_def, matched.trait_args.clone())),
                        turbofish_args,
                    )
                };
                return Some(MethodResolution {
                    def: resolved_def,
                    sig: normalize_sig(index, table, sig),
                });
            }
        }
    }

    None
}

fn find_inherent_method(
    index: &mut WorkspaceIndex,
    table: &mut UnifyTable,
    step: &Ty,
    method_name: &str,
    turbofish_args: &[Ty],
) -> Option<MethodResolution> {
    let head = step.head(index)?;
    let impls = index.impls_by_head.get(&head)?.clone();

    for iref in impls {
        let imp = index.get_impl(iref);
        if imp.trait_ty.is_some() {
            continue;
        }
        let Some(mdef) = impl_method_def(index, iref, method_name) else {
            continue;
        };
        if index.get_def(mdef).self_param.is_none() {
            continue;
        }

        let imp_clone = imp.clone();
        let snap = table.snapshot();
        let mut ctx = LoweringCtx::new(index.impl_mod_id(iref));
        if let Some(g) = &imp_clone.generics {
            for p in &g.params {
                ctx.params.insert(p.name.clone(), table.new_var());
            }
        }
        let lowered_self = lower_syntax_type(index, table, &ctx, &imp_clone.self_ty, 0);
        if !table.unify_strict(&lowered_self, step) {
            table.rollback(snap);
            continue;
        }

        let sig = fn_signature(
            index,
            table,
            mdef,
            Some(step.clone()),
            Some(&ctx.params),
            None,
            turbofish_args,
        );
        return Some(MethodResolution {
            def: mdef,
            sig: normalize_sig(index, table, sig),
        });
    }
    None
}

fn find_bound_method(
    index: &mut WorkspaceIndex,
    table: &mut UnifyTable,
    step: &Ty,
    method_name: &str,
    turbofish_args: &[Ty],
) -> Option<MethodResolution> {
    let bounds: Vec<TraitBound> = match step {
        Ty::RigidParam { bounds, .. } | Ty::DynTrait(bounds) | Ty::ImplTrait(bounds) => {
            bounds.clone()
        }
        _ => return None,
    };

    for b in bounds {
        let all = std::iter::once(b.clone())
            .chain(trait_supertraits(index, table, b.trait_def, &b.args));
        for tb in all {
            let Some(mdef) = trait_method_def(index, tb.trait_def, method_name) else {
                continue;
            };
            let sig = lower_trait_method_sig(
                index,
                table,
                tb.trait_def,
                mdef,
                step,
                &tb.args,
                turbofish_args,
            );
            return Some(MethodResolution {
                def: mdef,
                sig: normalize_sig(index, table, sig),
            });
        }
    }
    None
}

fn normalize_sig(index: &mut WorkspaceIndex, table: &mut UnifyTable, sig: FnSig) -> FnSig {
    let params = sig
        .params
        .iter()
        .map(|p| normalize_ty(index, table, p, 0))
        .collect();
    let ret = normalize_ty(index, table, &sig.ret, 0);
    let param_bounds = sig
        .param_bounds
        .into_iter()
        .map(|(ty, tb)| {
            let args = tb
                .args
                .iter()
                .map(|a| normalize_ty(index, table, a, 0))
                .collect();
            let assoc_bindings = tb
                .assoc_bindings
                .into_iter()
                .map(|(k, v)| (k, normalize_ty(index, table, &v, 0)))
                .collect();
            (
                ty,
                TraitBound {
                    trait_def: tb.trait_def,
                    args,
                    assoc_bindings,
                },
            )
        })
        .collect();
    FnSig {
        params,
        ret,
        param_bounds,
    }
}

fn lower_trait_method_sig(
    index: &mut WorkspaceIndex,
    table: &mut UnifyTable,
    trait_def: DefRef,
    method_def: DefRef,
    self_ty: &Ty,
    trait_args: &[Ty],
    turbofish_args: &[Ty],
) -> FnSig {
    let mut bindings = FxHashMap::default();
    if let Some(g) = index.get_def(trait_def).generics.clone() {
        for (i, p) in g.params.iter().enumerate() {
            let ty = trait_args
                .get(i)
                .cloned()
                .unwrap_or_else(|| table.new_var());
            bindings.insert(p.name.clone(), ty);
        }
    }
    fn_signature(
        index,
        table,
        method_def,
        Some(self_ty.clone()),
        Some(&bindings),
        Some((trait_def, trait_args.to_vec())),
        turbofish_args,
    )
}

fn impl_method_def(index: &WorkspaceIndex, iref: ImplRef, method_name: &str) -> Option<DefRef> {
    index.get_impl(iref).items.iter().find_map(|&idx| {
        let dref = DefRef {
            file_id: iref.file_id,
            def_idx: idx,
        };
        let d = index.get_def(dref);
        (matches!(d.kind, DefKind::Method | DefKind::Function) && d.name == method_name)
            .then_some(dref)
    })
}

fn trait_method_def(index: &WorkspaceIndex, trait_def: DefRef, method_name: &str) -> Option<DefRef> {
    index.children_by_parent.get(&trait_def)?.iter().find_map(|&c| {
        let d = index.get_def(c);
        (matches!(d.kind, DefKind::Method | DefKind::Function)
            && d.self_param.is_some()
            && d.name == method_name)
            .then_some(c)
    })
}

/// Resolve `receiver.field` (struct/union field or tuple `.0`) along Rust's autoderef chain.
pub fn resolve_field_access(
    index: &mut WorkspaceIndex,
    table: &mut UnifyTable,
    receiver_ty: &Ty,
    field_name: &str,
) -> Option<FieldResolution> {
    let chain = autoderef_chain(index, table, receiver_ty);
    for step in chain {
        match step {
            Ty::Adt { def, args } => {
                if let Some(children) = index.children_by_parent.get(&def).cloned() {
                    for fdef in children {
                        let d = index.get_def(fdef);
                        if d.kind == DefKind::Field && d.name == field_name {
                            let fty = field_type(index, table, def, &args, fdef);
                            let norm = normalize_ty(index, table, &fty, 0);
                            return Some(FieldResolution {
                                def: Some(fdef),
                                ty: norm,
                            });
                        }
                    }
                }
            }
            Ty::Tuple(elems) => {
                if let Ok(idx) = field_name.parse::<usize>()
                    && let Some(elem_ty) = elems.get(idx)
                {
                    return Some(FieldResolution {
                        def: None,
                        ty: normalize_ty(index, table, elem_ty, 0),
                    });
                }
            }
            _ => {}
        }
    }
    None
}
