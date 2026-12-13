use ra_ap_syntax::AstNode;
use ra_ap_syntax::ast::{self, HasAttrs, HasGenericParams, HasTypeBounds};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::index::{DefRef, ImplRef, ModId, WorkspaceIndex};
use crate::parse::{DefKind, PrimTy, TypeHead, extract_derives};
use crate::resolve::{in_scope_traits, lang_item};
use crate::ty::lower::{
    BoundSubject, FnSig, LoweringCtx, bound_types, def_generics, generic_bounds,
};
use crate::ty::{Solver, TraitBound, Ty};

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

fn synthetic_match(trait_args: Vec<Ty>, assoc_overrides: Vec<(String, Ty)>) -> MatchedImpl {
    MatchedImpl {
        impl_ref: None,
        trait_args,
        impl_bindings: FxHashMap::default(),
        assoc_overrides,
    }
}

impl<'a> Solver<'a> {
    pub fn expand_bound(&mut self, root: &TraitBound) -> Vec<TraitBound> {
        let mut out = vec![root.clone()];
        let mut visited: FxHashSet<DefRef> = [root.trait_def].into_iter().collect();
        let mut queue = vec![(root.trait_def, root.args.clone())];
        while let Some((cur_def, cur_args)) = queue.pop() {
            let Some(t_node) = self.index.def_node::<ast::Trait>(cur_def) else {
                continue;
            };
            let supers = bound_types(t_node.type_bound_list());
            if supers.is_empty() {
                continue;
            }
            let mut ctx = LoweringCtx::new(self.index.def_mod_id(cur_def));
            ctx.bind_generics(self.table, t_node.generic_param_list().as_ref(), &cur_args);
            for st in &supers {
                if let Some(tb) = self.lower_trait_bound(&ctx, st, 0)
                    && visited.insert(tb.trait_def)
                {
                    queue.push((tb.trait_def, tb.args.clone()));
                    out.push(tb);
                }
            }
        }
        out
    }

    fn ensure_builtins(&mut self, ty: &Ty) {
        match ty.strip_refs() {
            Ty::Slice(_) | Ty::Array(_) | Ty::Primitive(PrimTy::STR) => {
                self.index.ensure_external_crate("core");
                self.index.ensure_external_crate("alloc");
            }
            Ty::Primitive(_) | Ty::Ptr { .. } => {
                self.index.ensure_external_crate("core");
            }
            _ => {}
        }
    }

    pub fn find_trait_impl(
        &mut self,
        self_ty: &Ty,
        trait_def: DefRef,
        trait_args: &[Ty],
        depth: u8,
    ) -> Option<MatchedImpl> {
        if depth > 6 {
            return None;
        }
        let self_ty = self.table.resolve_shallow(self_ty);
        if matches!(self_ty, Ty::Unknown | Ty::Infer(_) | Ty::Never) {
            return None;
        }
        self.ensure_builtins(&self_ty);

        if let Ty::RigidParam { bounds, .. } | Ty::Opaque { bounds, .. } = &self_ty {
            for b in bounds.clone() {
                for cand in self.expand_bound(&b) {
                    if cand.trait_def != trait_def {
                        continue;
                    }
                    let snap = self.table.snapshot();
                    if trait_args
                        .iter()
                        .zip(&cand.args)
                        .all(|(a, b)| self.table.unify_strict(a, b))
                    {
                        return Some(synthetic_match(cand.args, cand.assoc_bindings));
                    }
                    self.table.rollback(snap);
                }
            }
        }

        if let Ty::Fn { params, ret, .. } = &self_ty
            && ["FnOnce", "FnMut", "Fn"]
                .iter()
                .any(|k| lang_item(self.index, k) == Some(trait_def))
        {
            let tuple = Ty::Tuple(params.clone());
            let snap = self.table.snapshot();
            if trait_args
                .first()
                .is_none_or(|w| self.table.unify_strict(w, &tuple))
            {
                return Some(synthetic_match(
                    vec![tuple],
                    vec![("Output".into(), (**ret).clone())],
                ));
            }
            self.table.rollback(snap);
        }

        if let Ty::Adt { def, .. } = &self_ty
            && let Some(attrs) = self.index.def_node::<ast::AnyHasAttrs>(*def)
            && extract_derives(attrs.attrs())
                .iter()
                .any(|d| lang_item(self.index, d) == Some(trait_def))
        {
            return Some(synthetic_match(trait_args.to_vec(), Vec::new()));
        }

        if let Ty::Primitive(p) = &self_ty
            && primitive_implements_lang_trait(self.index, *p, trait_def)
        {
            return Some(synthetic_match(trait_args.to_vec(), Vec::new()));
        }

        let trait_name = self.index.get_def(trait_def).name.clone();
        let heads: Vec<TypeHead> = self_ty
            .head(self.index)
            .into_iter()
            .chain(std::iter::once(TypeHead::Blanket))
            .collect();
        for head in heads {
            let Some(impls) = self.index.impls_by_head.get(&head).cloned() else {
                continue;
            };
            for iref in impls {
                let Some(tshort) = self.index.get_impl(iref).trait_short.as_deref() else {
                    continue;
                };
                if tshort != trait_name
                    && !self
                        .index
                        .get_file(iref.file_id)
                        .summary
                        .uses
                        .iter()
                        .any(|u| u.alias.as_deref() == Some(tshort))
                {
                    continue;
                }
                if let Some(m) =
                    self.try_match_trait_impl(iref, &self_ty, trait_def, trait_args, depth)
                {
                    return Some(m);
                }
            }
        }

        if lang_item(self.index, "Iterator") == Some(trait_def)
            && let Some(into_iter) = lang_item(self.index, "IntoIterator")
            && let Some(item_ty) = self.infer_iterator_item(&self_ty, into_iter)
        {
            return Some(synthetic_match(Vec::new(), vec![("Item".into(), item_ty)]));
        }
        None
    }

    fn try_match_trait_impl(
        &mut self,
        iref: ImplRef,
        self_ty: &Ty,
        trait_def: DefRef,
        trait_args: &[Ty],
        depth: u8,
    ) -> Option<MatchedImpl> {
        let imp_node = self.index.impl_node(iref)?;
        let (imp_trait, imp_self) = (imp_node.trait_()?, imp_node.self_ty()?);
        let (gpl, wc) = (imp_node.generic_param_list(), imp_node.where_clause());

        let snap = self.table.snapshot();
        let mut ctx = LoweringCtx::new(self.index.impl_mod_id(iref));
        ctx.bind_generics(self.table, gpl.as_ref(), &[]);
        ctx.record_ast_bounds(gpl.as_ref(), wc.as_ref());

        let Some(bound) = self.lower_trait_bound(&ctx, &imp_trait, 0) else {
            self.table.rollback(snap);
            return None;
        };
        if bound.trait_def != trait_def {
            self.table.rollback(snap);
            return None;
        }
        let lowered_self = self.lower_ty(&ctx, &imp_self);
        if !self.table.unify_strict(&lowered_self, self_ty)
            || !trait_args
                .iter()
                .zip(&bound.args)
                .all(|(w, g)| self.table.unify_strict(w, g))
            || !self.check_impl_bounds(&ctx, gpl.as_ref(), wc.as_ref(), depth + 1)
        {
            self.table.rollback(snap);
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
        &mut self,
        ctx: &LoweringCtx,
        gpl: Option<&ast::GenericParamList>,
        wc: Option<&ast::WhereClause>,
        depth: u8,
    ) -> bool {
        if depth > 6 {
            return true;
        }
        for (subj, bs) in generic_bounds(gpl, wc) {
            let subject = match subj {
                BoundSubject::Param(name) => match ctx.params.get(&name) {
                    Some(t) => t.clone(),
                    None => continue,
                },
                BoundSubject::Type(ty) => self.lower_ty(ctx, &ty),
            };
            let resolved = self.table.resolve_shallow(&subject);
            if matches!(resolved, Ty::Infer(_) | Ty::Unknown) {
                continue;
            }
            for b in bs {
                let Some(tb) = self.lower_trait_bound(ctx, &b, 0) else {
                    continue;
                };
                if matches!(
                    self.index.get_def(tb.trait_def).name.as_str(),
                    "Sized"
                        | "Send"
                        | "Sync"
                        | "Unpin"
                        | "Copy"
                        | "MetaSized"
                        | "PointeeSized"
                        | "Allocator"
                ) {
                    continue;
                }
                let norm_args: Vec<Ty> = tb.args.iter().map(|a| self.normalize(a, 0)).collect();
                let Some(matched) =
                    self.find_trait_impl(&resolved, tb.trait_def, &norm_args, depth)
                else {
                    return false;
                };
                for (k, want) in &tb.assoc_bindings {
                    if let Some((_, got)) = matched.assoc_overrides.iter().find(|(ak, _)| ak == k) {
                        self.table.unify(want, got);
                    }
                }
            }
        }
        true
    }

    fn infer_iterator_item(&mut self, iter_ty: &Ty, into_iter_trait: DefRef) -> Option<Ty> {
        let impls = self.index.impls_by_trait.get("IntoIterator")?.clone();
        let want_name = match iter_ty.head(self.index) {
            Some(TypeHead::Named(n)) => Some(n),
            _ => None,
        };
        for iref in impls {
            let assoc_ty = |index: &mut WorkspaceIndex, name: &str| {
                let r = index.get_impl(iref).items.iter().copied().find_map(|idx| {
                    let r = DefRef {
                        file_id: iref.file_id,
                        def_idx: idx,
                    };
                    let d = index.get_def(r);
                    (d.kind == DefKind::TypeAlias && d.name == name).then_some(r)
                })?;
                index.def_node::<ast::TypeAlias>(r)?.ty()
            };
            let Some(into_ast) = assoc_ty(self.index, "IntoIter") else {
                continue;
            };
            if let Some(ref wn) = want_name
                && !into_ast.syntax().text().to_string().contains(wn.as_str())
            {
                continue;
            }
            let (Some(item_ast), Some(imp_node)) =
                (assoc_ty(self.index, "Item"), self.index.impl_node(iref))
            else {
                continue;
            };
            let Some(imp_trait) = imp_node.trait_() else {
                continue;
            };

            let snap = self.table.snapshot();
            let mut ctx = LoweringCtx::new(self.index.impl_mod_id(iref));
            ctx.bind_generics(self.table, imp_node.generic_param_list().as_ref(), &[]);
            if self
                .lower_trait_bound(&ctx, &imp_trait, 0)
                .is_some_and(|b| b.trait_def == into_iter_trait)
            {
                let lowered_into = self.lower_ty(&ctx, &into_ast);
                if self.table.unify_strict(&lowered_into, iter_ty) {
                    let item = self.lower_ty(&ctx, &item_ast);
                    return Some(self.table.resolve_deep(&item));
                }
            }
            self.table.rollback(snap);
        }
        None
    }

    pub fn normalize(&mut self, ty: &Ty, depth: u8) -> Ty {
        if depth > 10 {
            return self.table.resolve_shallow(ty);
        }
        let resolved = self.table.resolve_shallow(ty);
        if let Ty::Projection {
            self_ty,
            trait_def,
            trait_args,
            assoc,
        } = resolved
        {
            let norm_self = self.normalize(&self_ty, depth + 1);
            let norm_args: Vec<Ty> = trait_args
                .iter()
                .map(|a| self.normalize(a, depth + 1))
                .collect();
            if let Some(matched) = self.find_trait_impl(&norm_self, trait_def, &norm_args, 0) {
                if let Some((_, v)) = matched.assoc_overrides.iter().find(|(k, _)| k == &assoc) {
                    return self.normalize(v, depth + 1);
                }
                if let Some(iref) = matched.impl_ref
                    && let Some(rhs) =
                        self.lower_impl_assoc(iref, &norm_self, &matched.impl_bindings, &assoc)
                {
                    return self.normalize(&rhs, depth + 1);
                }
            }
            return Ty::Projection {
                self_ty: Box::new(norm_self),
                trait_def,
                trait_args: norm_args,
                assoc,
            };
        }
        resolved.fold(&mut |child| self.normalize(child, depth + 1))
    }

    fn lower_impl_assoc(
        &mut self,
        iref: ImplRef,
        self_ty: &Ty,
        bindings: &FxHashMap<String, Ty>,
        assoc: &str,
    ) -> Option<Ty> {
        let assoc_def = self
            .index
            .get_impl(iref)
            .items
            .iter()
            .copied()
            .find_map(|idx| {
                let r = DefRef {
                    file_id: iref.file_id,
                    def_idx: idx,
                };
                let d = self.index.get_def(r);
                (d.kind == DefKind::TypeAlias && d.name == assoc).then_some(r)
            })?;
        let rhs_ast = self.index.def_node::<ast::TypeAlias>(assoc_def)?.ty()?;
        let imp_node = self.index.impl_node(iref)?;
        let mut ctx =
            LoweringCtx::new(self.index.impl_mod_id(iref)).with_self_ty(Some(self_ty.clone()));
        ctx.params
            .extend(bindings.iter().map(|(k, v)| (k.clone(), v.clone())));
        ctx.record_ast_bounds(
            imp_node.generic_param_list().as_ref(),
            imp_node.where_clause().as_ref(),
        );
        Some(self.lower_ty(&ctx, &rhs_ast))
    }

    pub fn autoderef_chain(&mut self, ty: &Ty) -> Vec<Ty> {
        let deref_trait = lang_item(self.index, "Deref");
        let mut chain = Vec::new();
        let mut cur = self.normalize(ty, 0);
        for _ in 0..8 {
            if matches!(cur, Ty::Unknown | Ty::Infer(_) | Ty::Never) || chain.contains(&cur) {
                break;
            }
            chain.push(cur.clone());
            if let Ty::Ref { inner, .. } = &cur {
                cur = self.normalize(inner, 0);
                continue;
            }
            if let Some(dt) = deref_trait {
                let target = self.normalize(
                    &Ty::Projection {
                        self_ty: Box::new(cur.clone()),
                        trait_def: dt,
                        trait_args: Vec::new(),
                        assoc: "Target".into(),
                    },
                    0,
                );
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

    pub fn resolve_assoc_fn(
        &mut self,
        cur_mod: &ModId,
        receiver_ty: &Ty,
        name: &str,
        turbofish: &[Ty],
        require_self: bool,
        cached_traits: &mut Option<Vec<DefRef>>,
    ) -> Option<MethodResolution> {
        let steps = if require_self {
            self.autoderef_chain(receiver_ty)
        } else {
            let norm = self.normalize(receiver_ty, 0);
            if matches!(norm, Ty::Unknown | Ty::Infer(_) | Ty::Never) {
                return None;
            }
            vec![norm]
        };

        for step in &steps {
            self.ensure_builtins(step);
            if let Some(r) = self.find_inherent_method(step, name, turbofish, require_self) {
                return Some(r);
            }
            if let Some(r) = self.find_bound_method(step, name, turbofish, require_self) {
                return Some(r);
            }
        }

        let candidate_traits = cached_traits.get_or_insert_with(|| {
            let (mut all, mut seen) = (Vec::new(), FxHashSet::default());
            for tdef in in_scope_traits(self.index, cur_mod) {
                let root = TraitBound {
                    trait_def: tdef,
                    args: Vec::new(),
                    assoc_bindings: Vec::new(),
                };
                for b in self.expand_bound(&root) {
                    if seen.insert(b.trait_def) {
                        all.push(b.trait_def);
                    }
                }
            }
            all
        });
        let matching: Vec<(DefRef, DefRef)> = candidate_traits
            .iter()
            .filter_map(|&tdef| {
                Some((
                    tdef,
                    trait_method_def(self.index, tdef, name, require_self)?,
                ))
            })
            .collect();
        if matching.is_empty() {
            return None;
        }

        for step in &steps {
            let recvs: Vec<Ty> = if require_self {
                vec![
                    step.clone(),
                    Ty::Ref {
                        mutable: false,
                        inner: Box::new(step.clone()),
                    },
                    Ty::Ref {
                        mutable: true,
                        inner: Box::new(step.clone()),
                    },
                ]
            } else {
                vec![step.clone()]
            };
            for recv in &recvs {
                for &(trait_def, trait_method) in &matching {
                    let Some(matched) = self.find_trait_impl(recv, trait_def, &[], 0) else {
                        continue;
                    };
                    let resolved_def = matched
                        .impl_ref
                        .and_then(|iref| impl_method_def(self.index, iref, name))
                        .unwrap_or(trait_method);
                    let mut sig = if resolved_def == trait_method {
                        self.lower_trait_method_sig(
                            trait_def,
                            trait_method,
                            recv,
                            &matched.trait_args,
                            turbofish,
                        )
                    } else {
                        self.fn_signature(
                            resolved_def,
                            Some(recv.clone()),
                            Some(&matched.impl_bindings),
                            Some((trait_def, matched.trait_args.clone())),
                            turbofish,
                        )
                    };
                    if !require_self && self.index.get_def(resolved_def).has_self {
                        sig.params.insert(0, recv.clone());
                    }
                    return Some(MethodResolution {
                        def: resolved_def,
                        sig: self.normalize_sig(sig),
                    });
                }
            }
        }
        None
    }

    fn find_inherent_method(
        &mut self,
        step: &Ty,
        name: &str,
        turbofish: &[Ty],
        require_self: bool,
    ) -> Option<MethodResolution> {
        for iref in self
            .index
            .impls_by_head
            .get(&step.head(self.index)?)?
            .clone()
        {
            if self.index.get_impl(iref).trait_short.is_some() {
                continue;
            }
            let Some(mdef) = impl_method_def(self.index, iref, name) else {
                continue;
            };
            if require_self && !self.index.get_def(mdef).has_self {
                continue;
            }
            let Some(imp_node) = self.index.impl_node(iref) else {
                continue;
            };
            let Some(imp_self_ast) = imp_node.self_ty() else {
                continue;
            };
            let snap = self.table.snapshot();
            let mut ctx = LoweringCtx::new(self.index.impl_mod_id(iref));
            ctx.bind_generics(self.table, imp_node.generic_param_list().as_ref(), &[]);
            let lowered_self = self.lower_ty(&ctx, &imp_self_ast);
            if !self.table.unify_strict(&lowered_self, step) {
                self.table.rollback(snap);
                continue;
            }
            let mut sig =
                self.fn_signature(mdef, Some(step.clone()), Some(&ctx.params), None, turbofish);
            if !require_self && self.index.get_def(mdef).has_self {
                sig.params.insert(0, step.clone());
            }
            return Some(MethodResolution {
                def: mdef,
                sig: self.normalize_sig(sig),
            });
        }
        None
    }

    fn find_bound_method(
        &mut self,
        step: &Ty,
        name: &str,
        turbofish: &[Ty],
        require_self: bool,
    ) -> Option<MethodResolution> {
        let (Ty::RigidParam { bounds, .. } | Ty::Opaque { bounds, .. }) = step else {
            return None;
        };
        for b in bounds.clone() {
            for tb in self.expand_bound(&b) {
                let Some(mdef) = trait_method_def(self.index, tb.trait_def, name, require_self)
                else {
                    continue;
                };
                let mut sig =
                    self.lower_trait_method_sig(tb.trait_def, mdef, step, &tb.args, turbofish);
                if !require_self && self.index.get_def(mdef).has_self {
                    sig.params.insert(0, step.clone());
                }
                return Some(MethodResolution {
                    def: mdef,
                    sig: self.normalize_sig(sig),
                });
            }
        }
        None
    }

    fn normalize_sig(&mut self, sig: FnSig) -> FnSig {
        FnSig {
            params: sig.params.iter().map(|p| self.normalize(p, 0)).collect(),
            ret: self.normalize(&sig.ret, 0),
            param_bounds: sig
                .param_bounds
                .into_iter()
                .map(|(s, b)| (self.normalize(&s, 0), b.fold(&mut |t| self.normalize(t, 0))))
                .collect(),
        }
    }

    fn lower_trait_method_sig(
        &mut self,
        trait_def: DefRef,
        method_def: DefRef,
        self_ty: &Ty,
        trait_args: &[Ty],
        turbofish: &[Ty],
    ) -> FnSig {
        let mut ctx = LoweringCtx::new(self.index.def_mod_id(trait_def));
        let (gpl, _) = def_generics(self.index, trait_def);
        ctx.bind_generics(self.table, gpl.as_ref(), trait_args);
        self.fn_signature(
            method_def,
            Some(self_ty.clone()),
            Some(&ctx.params),
            Some((trait_def, trait_args.to_vec())),
            turbofish,
        )
    }

    pub fn resolve_field_access(
        &mut self,
        receiver_ty: &Ty,
        field_name: &str,
    ) -> Option<FieldResolution> {
        for step in self.autoderef_chain(receiver_ty) {
            match step {
                Ty::Tuple(elems) => {
                    if let Ok(idx) = field_name.parse::<usize>()
                        && let Some(et) = elems.get(idx)
                    {
                        return Some(FieldResolution {
                            def: None,
                            ty: et.clone(),
                        });
                    }
                }
                Ty::Adt { def, args } => {
                    for c in self.index.children_of(def) {
                        let cd = self.index.get_def(c);
                        if cd.kind == DefKind::Field && cd.name == field_name {
                            let fty = self.field_type(def, &args, c);
                            return Some(FieldResolution {
                                def: Some(c),
                                ty: self.normalize(&fty, 0),
                            });
                        }
                    }
                }
                _ => {}
            }
        }
        None
    }
}

fn primitive_implements_lang_trait(
    index: &mut WorkspaceIndex,
    p: PrimTy,
    trait_def: DefRef,
) -> bool {
    let any = |index: &mut WorkspaceIndex, names: &[&str]| {
        names.iter().any(|n| lang_item(index, n) == Some(trait_def))
    };
    any(index, &["Debug", "PartialEq", "PartialOrd"])
        || (p != PrimTy::STR && any(index, &["Clone", "Copy", "Default"]))
        || (!p.is_float() && any(index, &["Eq", "Ord", "Hash"]))
}

fn impl_method_def(index: &WorkspaceIndex, iref: ImplRef, name: &str) -> Option<DefRef> {
    index.get_impl(iref).items.iter().copied().find_map(|idx| {
        let r = DefRef {
            file_id: iref.file_id,
            def_idx: idx,
        };
        let d = index.get_def(r);
        (d.kind == DefKind::Method && d.name == name).then_some(r)
    })
}

fn trait_method_def(
    index: &WorkspaceIndex,
    trait_def: DefRef,
    name: &str,
    require_self: bool,
) -> Option<DefRef> {
    index.children_of(trait_def).into_iter().find(|&c| {
        let d = index.get_def(c);
        d.kind == DefKind::Method && d.name == name && (!require_self || d.has_self)
    })
}
