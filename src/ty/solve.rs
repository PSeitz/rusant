use ra_ap_syntax::ast::{self, HasAttrs, HasGenericParams, HasTypeBounds};
use ra_ap_syntax::{AstNode, SmolStr};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::index::{DefRef, ImplRef, ModId, WorkspaceIndex};
use crate::parse::{DefKind, PrimTy, TypeHead, extract_derive_paths, trait_assoc_bound_lists};
use crate::resolve::{Namespace, ResolvedItem, core_trait, in_scope_traits, resolve_path};
use crate::ty::lower::{FnSig, LowerScope, bound_types};
use crate::ty::{Solver, TraitBound, Ty, core_fn_traits};

#[derive(Debug, Clone)]
pub struct MatchedImpl {
    pub impl_ref: Option<ImplRef>,
    pub trait_args: Vec<Ty>,
    pub impl_bindings: FxHashMap<String, Ty>,
    pub assoc_bindings: Vec<(String, Ty)>,
}

impl MatchedImpl {
    fn without_block(trait_args: Vec<Ty>, assoc_bindings: Vec<(String, Ty)>) -> Self {
        Self {
            impl_ref: None,
            trait_args,
            impl_bindings: FxHashMap::default(),
            assoc_bindings,
        }
    }
}

#[derive(Debug, Clone)]
pub struct ResolvedAssocFn {
    pub def: DefRef,
    pub sig: FnSig,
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
            let mut scope = LowerScope::new(self.index.def_mod_id(cur_def));
            scope.bind_generics(self.table, t_node.generic_param_list().as_ref(), &cur_args);
            for st in &supers {
                if let Some(tb) = self.lower_trait_bound(&scope, st, 0)
                    && visited.insert(tb.trait_def)
                {
                    queue.push((tb.trait_def, tb.args.clone()));
                    out.push(tb);
                }
            }
        }
        out
    }

    fn load_builtin_crates(&mut self, ty: &Ty) {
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
        if depth > 8 {
            return None;
        }
        let self_ty = self.table.resolve_shallow(self_ty);
        if self_ty.is_unresolved() {
            return None;
        }
        self.load_builtin_crates(&self_ty);

        for b in self_ty.bounds().to_vec() {
            for cand in self.expand_bound(&b) {
                if cand.trait_def != trait_def {
                    continue;
                }
                let snap = self.table.snapshot();
                if self.table.unify_strict_all(trait_args, &cand.args) {
                    return Some(MatchedImpl::without_block(cand.args, cand.assoc_bindings));
                }
                self.table.rollback(snap);
            }
        }

        if let Ty::Fn { params, ret, .. } = &self_ty
            && core_fn_traits(self.index).contains(&Some(trait_def))
        {
            let tuple = Ty::Tuple(params.clone());
            let snap = self.table.snapshot();
            if trait_args
                .first()
                .is_none_or(|w| self.table.unify_strict(w, &tuple))
            {
                return Some(MatchedImpl::without_block(
                    vec![tuple],
                    vec![("Output".into(), (**ret).clone())],
                ));
            }
            self.table.rollback(snap);
        }

        if let Ty::Adt { def, .. } = &self_ty
            && self.matches_derive(*def, trait_def)
        {
            return Some(MatchedImpl::without_block(trait_args.to_vec(), Vec::new()));
        }

        let trait_name = self.index.get_def(trait_def).name.clone();
        for head in self_ty
            .head(self.index)
            .into_iter()
            .chain(std::iter::once(TypeHead::Blanket))
        {
            let Some(impls) = self.index.impls_by_head.get(&head).cloned() else {
                continue;
            };
            for iref in impls {
                let Some(tshort) = self.index.get_impl(iref).trait_short.as_deref() else {
                    continue;
                };
                if tshort != trait_name.as_str()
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

        if self.active_assoc_traits.insert(trait_def) {
            let res = self.find_via_assoc_type_bounds(&self_ty, trait_def, trait_args, depth + 1);
            self.active_assoc_traits.remove(&trait_def);
            return res;
        }
        None
    }

    fn matches_derive(&mut self, adt_def: DefRef, trait_def: DefRef) -> bool {
        let Some(attrs) = self.index.def_node::<ast::AnyHasAttrs>(adt_def) else {
            return false;
        };
        let trait_name = self.index.get_def(trait_def).name.clone();
        let trait_crate = self.index.get_file(trait_def.file_id).crate_id;
        let adt_mod = self.index.def_mod_id(adt_def);
        extract_derive_paths(attrs.attrs())
            .into_iter()
            .filter(|p| p.last().map(String::as_str) == Some(trait_name.as_str()))
            .any(|path| {
                resolve_path(self.index, &adt_mod, &path, Namespace::Type)
                    .contains(&ResolvedItem::Def(trait_def))
                    || resolve_path(self.index, &adt_mod, &path, Namespace::Macro)
                        .into_iter()
                        .any(|r| matches!(r, ResolvedItem::Def(d) if self.index.get_file(d.file_id).crate_id == trait_crate))
            })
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
        let scope = self.impl_scope(iref, &imp_node, true);

        let bound = self
            .lower_trait_bound(&scope, &imp_trait, 0)
            .filter(|b| b.trait_def == trait_def);
        if let Some(bound) = bound {
            let lowered_self = self.lower_ty(&scope, &imp_self);
            if self.table.unify_strict(&lowered_self, self_ty)
                && self.table.unify_strict_all(trait_args, &bound.args)
                && self.check_impl_bounds(&scope, gpl.as_ref(), wc.as_ref(), depth + 1)
            {
                return Some(MatchedImpl {
                    impl_ref: Some(iref),
                    trait_args: bound.args,
                    impl_bindings: scope.params,
                    assoc_bindings: bound.assoc_bindings,
                });
            }
        }
        self.table.rollback(snap);
        None
    }

    fn check_impl_bounds(
        &mut self,
        scope: &LowerScope,
        gpl: Option<&ast::GenericParamList>,
        wc: Option<&ast::WhereClause>,
        depth: u8,
    ) -> bool {
        if depth > 8 {
            return true;
        }
        for (subject, tb) in self.lower_generic_bounds(scope, gpl, wc) {
            let resolved = self.table.resolve_shallow(&subject);
            if matches!(resolved, Ty::Infer(_) | Ty::Unknown)
                || is_builtin_marker_trait(self.index, tb.trait_def)
            {
                continue;
            }
            let norm_args: Vec<Ty> = tb
                .args
                .iter()
                .map(|a| self.normalize(a, depth + 1))
                .collect();
            let Some(matched) = self.find_trait_impl(&resolved, tb.trait_def, &norm_args, depth)
            else {
                return false;
            };
            for (k, want) in &tb.assoc_bindings {
                if let Some((_, got)) = matched.assoc_bindings.iter().find(|(ak, _)| ak == k) {
                    self.table.unify(want, got);
                }
            }
        }
        true
    }

    fn find_via_assoc_type_bounds(
        &mut self,
        self_ty: &Ty,
        trait_def: DefRef,
        trait_args: &[Ty],
        depth: u8,
    ) -> Option<MatchedImpl> {
        let trait_name = self.index.get_def(trait_def).name.clone();
        let bounded_assocs = self.index.assoc_bounds_by_trait.get(&trait_name)?.clone();
        let want_name = self_ty.head(self.index).and_then(|h| match h {
            TypeHead::Named(n) => Some(n),
            TypeHead::Primitive(p) => Some(SmolStr::new_static(p.as_str())),
            _ => None,
        });

        for (owner_trait, assoc_name) in bounded_assocs {
            let owner_name = self.index.get_def(owner_trait).name.clone();
            let Some(impls) = self.index.impls_by_trait.get(&owner_name).cloned() else {
                continue;
            };
            let mut bound_ty_ast: Option<Option<ast::Type>> = None;
            let mut tr_gpl = None;
            let owner_mod = self.index.def_mod_id(owner_trait);

            for iref in impls {
                let Some(assoc_ast) = impl_assoc_ty_ast(self.index, iref, &assoc_name) else {
                    continue;
                };
                if let Some(ref wn) = want_name
                    && !assoc_ast.syntax().text().to_string().contains(wn.as_str())
                {
                    continue;
                }
                let bound_ast = bound_ty_ast.get_or_insert_with(|| {
                    let tr_node = self.index.def_node::<ast::Trait>(owner_trait)?;
                    tr_gpl = tr_node.generic_param_list();
                    let snap = self.table.snapshot();
                    let mut probe = LowerScope::new(owner_mod.clone());
                    probe.bind_generics(self.table, tr_gpl.as_ref(), &[]);
                    let found = trait_assoc_bound_lists(&tr_node)
                        .into_iter()
                        .filter(|(name, _)| name == &assoc_name)
                        .flat_map(|(_, bl)| bound_types(Some(bl)))
                        .find(|t| {
                            self.lower_trait_bound(&probe, t, 0)
                                .is_some_and(|b| b.trait_def == trait_def)
                        });
                    self.table.rollback(snap);
                    found
                });
                let Some(bound_ty_ast) = bound_ast.clone() else {
                    break;
                };
                let snap = self.table.snapshot();
                if let Some(m) = self.match_assoc_bound_impl(
                    iref,
                    owner_trait,
                    &owner_mod,
                    tr_gpl.as_ref(),
                    &assoc_ast,
                    &bound_ty_ast,
                    self_ty,
                    trait_args,
                    depth,
                ) {
                    return Some(m);
                }
                self.table.rollback(snap);
            }
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    fn match_assoc_bound_impl(
        &mut self,
        iref: ImplRef,
        owner_trait: DefRef,
        owner_mod: &ModId,
        tr_gpl: Option<&ast::GenericParamList>,
        assoc_ast: &ast::Type,
        bound_ty_ast: &ast::Type,
        self_ty: &Ty,
        trait_args: &[Ty],
        depth: u8,
    ) -> Option<MatchedImpl> {
        let imp_node = self.index.impl_node(iref)?;
        let (imp_trait, imp_self) = (imp_node.trait_()?, imp_node.self_ty()?);
        let imp_scope = self.impl_scope(iref, &imp_node, false);
        let imp_tb = self
            .lower_trait_bound(&imp_scope, &imp_trait, 0)
            .filter(|b| b.trait_def == owner_trait)?;
        let la = self.lower_ty(&imp_scope, assoc_ast);
        if !self.table.unify_strict(&la, self_ty) {
            return None;
        }
        let lowered_self = self.lower_ty(&imp_scope, &imp_self);
        let mut tr_scope = LowerScope::new(owner_mod.clone());
        tr_scope.self_ty = Some(lowered_self.clone());
        tr_scope.trait_context = Some((owner_trait, imp_tb.args.clone()));
        tr_scope.bind_generics(self.table, tr_gpl, &imp_tb.args);
        let resolved = self.lower_trait_bound(&tr_scope, bound_ty_ast, 0)?;

        let resolved_args: Vec<Ty> = resolved
            .args
            .iter()
            .map(|a| self.normalize(a, depth + 1))
            .collect();
        if !self.table.unify_strict_all(trait_args, &resolved_args) {
            return None;
        }
        let resolved_assocs = resolved
            .assoc_bindings
            .iter()
            .map(|(k, v)| (k.clone(), self.normalize(v, depth + 1)))
            .collect();
        Some(MatchedImpl::without_block(resolved_args, resolved_assocs))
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
            if let Some(matched) =
                self.find_trait_impl(&norm_self, trait_def, &norm_args, depth + 1)
            {
                if let Some((_, v)) = matched.assoc_bindings.iter().find(|(k, _)| k == &assoc) {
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
        resolved.fold(&mut |child| self.normalize(child, depth))
    }

    fn lower_impl_assoc(
        &mut self,
        iref: ImplRef,
        self_ty: &Ty,
        bindings: &FxHashMap<String, Ty>,
        assoc: &str,
    ) -> Option<Ty> {
        let rhs_ast = impl_assoc_ty_ast(self.index, iref, assoc)?;
        let imp_node = self.index.impl_node(iref)?;
        let mut scope = LowerScope::new(self.index.impl_mod_id(iref));
        scope.self_ty = Some(self_ty.clone());
        scope.params = bindings.clone();
        scope.add_param_bounds(
            imp_node.generic_param_list().as_ref(),
            imp_node.where_clause().as_ref(),
        );
        Some(self.lower_ty(&scope, &rhs_ast))
    }

    pub fn project_core_trait(
        &mut self,
        self_ty: Ty,
        trait_name: &str,
        trait_args: Vec<Ty>,
        assoc: &str,
    ) -> Ty {
        let Some(trait_def) = core_trait(self.index, trait_name) else {
            return Ty::Unknown;
        };
        let norm = self.normalize(
            &Ty::Projection {
                self_ty: Box::new(self_ty),
                trait_def,
                trait_args,
                assoc: assoc.into(),
            },
            0,
        );
        if matches!(norm, Ty::Projection { .. }) {
            Ty::Unknown
        } else {
            norm
        }
    }

    pub fn autoderef_chain(&mut self, ty: &Ty) -> Vec<Ty> {
        let mut chain = Vec::new();
        let mut cur = self.normalize(ty, 0);
        for _ in 0..8 {
            if cur.is_unresolved() || chain.contains(&cur) {
                break;
            }
            chain.push(cur.clone());
            if let Ty::Ref { inner, .. } = &cur {
                cur = self.normalize(inner, 0);
                continue;
            }
            let target = self.project_core_trait(cur.clone(), "Deref", Vec::new(), "Target");
            if !matches!(target, Ty::Unknown | Ty::Infer(_)) {
                cur = target;
                continue;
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
    ) -> Option<ResolvedAssocFn> {
        let steps = if require_self {
            self.autoderef_chain(receiver_ty)
        } else {
            let norm = self.normalize(receiver_ty, 0);
            if norm.is_unresolved() {
                return None;
            }
            vec![norm]
        };

        for step in &steps {
            self.load_builtin_crates(step);
            if let Some(r) = self
                .find_inherent_method(step, name, turbofish, require_self)
                .or_else(|| self.find_bound_method(step, name, turbofish, require_self))
            {
                return Some(r);
            }
        }

        let candidate_traits = cached_traits.get_or_insert_with(|| {
            let (mut all, mut seen) = (Vec::new(), FxHashSet::default());
            for tdef in in_scope_traits(self.index, cur_mod) {
                for b in self.expand_bound(&TraitBound::new(tdef, Vec::new())) {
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
                    find_assoc_fn(self.index, self.index.children_of(tdef), name, require_self)?,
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
                        .and_then(|iref| {
                            find_assoc_fn(
                                self.index,
                                self.index.impl_items(iref),
                                name,
                                require_self,
                            )
                        })
                        .unwrap_or(trait_method);
                    let impl_bindings =
                        (resolved_def != trait_method).then_some(&matched.impl_bindings);
                    let sig = self.fn_signature(
                        resolved_def,
                        Some(recv.clone()),
                        impl_bindings,
                        Some((trait_def, matched.trait_args.clone())),
                        turbofish,
                    );
                    return Some(self.normalize_assoc_fn_match(
                        resolved_def,
                        sig,
                        recv,
                        require_self,
                    ));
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
    ) -> Option<ResolvedAssocFn> {
        for iref in self
            .index
            .impls_by_head
            .get(&step.head(self.index)?)?
            .clone()
        {
            if self.index.get_impl(iref).trait_short.is_some() {
                continue;
            }
            let Some(mdef) =
                find_assoc_fn(self.index, self.index.impl_items(iref), name, require_self)
            else {
                continue;
            };
            let Some(imp_node) = self.index.impl_node(iref) else {
                continue;
            };
            let Some(imp_self_ast) = imp_node.self_ty() else {
                continue;
            };
            let snap = self.table.snapshot();
            let scope = self.impl_scope(iref, &imp_node, false);
            let lowered_self = self.lower_ty(&scope, &imp_self_ast);
            if !self.table.unify_strict(&lowered_self, step) {
                self.table.rollback(snap);
                continue;
            }
            let sig = self.fn_signature(
                mdef,
                Some(step.clone()),
                Some(&scope.params),
                None,
                turbofish,
            );
            return Some(self.normalize_assoc_fn_match(mdef, sig, step, require_self));
        }
        None
    }

    fn find_bound_method(
        &mut self,
        step: &Ty,
        name: &str,
        turbofish: &[Ty],
        require_self: bool,
    ) -> Option<ResolvedAssocFn> {
        for b in step.bounds().to_vec() {
            for tb in self.expand_bound(&b) {
                if let Some(mdef) = find_assoc_fn(
                    self.index,
                    self.index.children_of(tb.trait_def),
                    name,
                    require_self,
                ) {
                    let sig = self.fn_signature(
                        mdef,
                        Some(step.clone()),
                        None,
                        Some((tb.trait_def, tb.args)),
                        turbofish,
                    );
                    return Some(self.normalize_assoc_fn_match(mdef, sig, step, require_self));
                }
            }
        }
        None
    }

    fn normalize_assoc_fn_match(
        &mut self,
        def: DefRef,
        mut sig: FnSig,
        recv: &Ty,
        require_self: bool,
    ) -> ResolvedAssocFn {
        if !require_self && self.index.get_def(def).has_self {
            sig.params.insert(0, recv.clone());
        }
        ResolvedAssocFn {
            def,
            sig: FnSig {
                params: sig.params.iter().map(|p| self.normalize(p, 0)).collect(),
                ret: self.normalize(&sig.ret, 0),
                param_bounds: sig
                    .param_bounds
                    .into_iter()
                    .map(|(s, b)| (self.normalize(&s, 0), b.fold(&mut |t| self.normalize(t, 0))))
                    .collect(),
            },
        }
    }

    pub fn resolve_field_access(
        &mut self,
        receiver_ty: &Ty,
        field_name: &str,
    ) -> Option<(Option<DefRef>, Ty)> {
        for step in self.autoderef_chain(receiver_ty) {
            match step {
                Ty::Tuple(elems) => {
                    if let Ok(idx) = field_name.parse::<usize>()
                        && let Some(et) = elems.get(idx)
                    {
                        return Some((None, et.clone()));
                    }
                }
                Ty::Adt { def, args } => {
                    if let Some(c) = self.index.find_child(def, field_name, Some(DefKind::Field)) {
                        let fty = self.field_type(def, &args, c);
                        return Some((Some(c), self.normalize(&fty, 0)));
                    }
                }
                _ => {}
            }
        }
        None
    }
}

fn is_builtin_marker_trait(index: &mut WorkspaceIndex, trait_def: DefRef) -> bool {
    let Some(tr) = index.def_node::<ast::Trait>(trait_def) else {
        return false;
    };
    tr.auto_token().is_some()
        || (tr
            .assoc_item_list()
            .is_none_or(|l| l.assoc_items().next().is_none())
            && tr.attrs().any(|a| {
                let t = a.syntax().text().to_string();
                t.contains("lang =") || t.contains("rustc_deny_explicit_impl")
            }))
}

fn find_assoc_fn(
    index: &WorkspaceIndex,
    mut items: impl Iterator<Item = DefRef>,
    name: &str,
    require_self: bool,
) -> Option<DefRef> {
    items.find(|&r| {
        let d = index.get_def(r);
        d.name == name
            && ((d.kind == DefKind::Method && (!require_self || d.has_self))
                || (!require_self && d.kind == DefKind::Const))
    })
}

fn impl_assoc_ty_ast(index: &mut WorkspaceIndex, iref: ImplRef, name: &str) -> Option<ast::Type> {
    let r = index.impl_items(iref).find(|&r| {
        let d = index.get_def(r);
        d.kind == DefKind::TypeAlias && d.name == name
    })?;
    index.def_ty_ast(r)
}
