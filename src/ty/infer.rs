use ra_ap_syntax::ast::{self, HasGenericArgs, HasGenericParams, HasName};
use ra_ap_syntax::{AstNode, SyntaxNode, TextRange, TextSize};
use rustc_hash::FxHashMap;

use crate::index::{DefRef, FileId, WorkspaceIndex};
use crate::parse::{DefKind, path_segments, strip_raw_ident};
use crate::resolve::{Namespace, ResolvedItem, core_trait, resolve_path};
use crate::ty::lower::{FnSig, LowerScope, def_generics, type_params_of};
use crate::ty::{Solver, TraitBound, Ty, UnifyTable};

/// Three-map inference result for a function/const/static body:
/// - `types`: expression, pattern, and local-binding `TextRange` -> inferred `Ty`
/// - `resolutions`: method `NAME_REF`, field `NAME_REF`, and value/pat `Path` -> `ResolvedItem`
/// - `local_defs`: local variable usage `TextRange` -> defining binding `NAME` `TextRange`
#[derive(Debug, Default)]
pub struct InferResult {
    pub types: FxHashMap<TextRange, Ty>,
    pub resolutions: FxHashMap<TextRange, ResolvedItem>,
    pub local_defs: FxHashMap<TextRange, TextRange>,
}

pub(crate) struct LocalBinding {
    pub ty: Ty,
    pub def_range: TextRange,
}

pub(crate) struct BodyInferer<'a> {
    pub index: &'a mut WorkspaceIndex,
    pub table: UnifyTable,
    pub lowering: LowerScope,
    pub scopes: Vec<FxHashMap<String, LocalBinding>>,
    pub return_ty: Ty,
    pub loop_break_tys: Vec<Ty>,
    pub cached_traits: Option<Vec<DefRef>>,
    pub range_offset: i32,
    pub result: InferResult,
}

pub fn infer_body(
    index: &mut WorkspaceIndex,
    file_id: FileId,
    target_node: &SyntaxNode,
) -> Option<InferResult> {
    let mod_id = index.enclosing_mod_id(file_id, target_node);
    let (mut enclosing_fn, mut enclosing_const, mut enclosing_static) = (None, None, None);
    let (mut enclosing_impl, mut enclosing_trait) = (None, None);

    for anc in target_node.ancestors() {
        if enclosing_fn.is_none() && enclosing_const.is_none() && enclosing_static.is_none() {
            if let Some(f) = ast::Fn::cast(anc.clone()) {
                enclosing_fn = Some(f);
            } else if let Some(c) = ast::Const::cast(anc.clone()) {
                enclosing_const = Some(c);
            } else if let Some(s) = ast::Static::cast(anc.clone()) {
                enclosing_static = Some(s);
            }
        }
        if enclosing_impl.is_none() {
            enclosing_impl = ast::Impl::cast(anc.clone());
        }
        if enclosing_trait.is_none() {
            enclosing_trait = ast::Trait::cast(anc);
        }
    }

    let mut table = UnifyTable::new();
    let mut lowering = LowerScope::new(mod_id.clone());
    let mut next_rigid = 0u32;
    let mut s = Solver::new(index, &mut table);

    if let Some(imp) = &enclosing_impl {
        s.add_rigid_generics(
            &mut lowering,
            imp.generic_param_list().as_ref(),
            imp.where_clause().as_ref(),
            &mut next_rigid,
        );
        if let Some(sty) = imp.self_ty() {
            lowering.self_ty = Some(s.lower_ty(&lowering, &sty));
        }
    } else if let Some(tr) = &enclosing_trait {
        s.add_rigid_generics(
            &mut lowering,
            tr.generic_param_list().as_ref(),
            tr.where_clause().as_ref(),
            &mut next_rigid,
        );
        if let Some(tdef) = tr.name().and_then(|n| {
            resolve_path(
                s.index,
                &mod_id,
                &[strip_raw_ident(&n.text())],
                Namespace::Type,
            )
            .into_iter()
            .find_map(|r| match r {
                ResolvedItem::Def(d) if s.index.get_def(d).kind == DefKind::Trait => Some(d),
                _ => None,
            })
        }) {
            let trait_args: Vec<Ty> = type_params_of(tr.generic_param_list().as_ref())
                .into_iter()
                .filter_map(|tp| {
                    tp.name()
                        .and_then(|n| lowering.params.get(&strip_raw_ident(&n.text())).cloned())
                })
                .collect();
            let self_id = next_rigid;
            next_rigid += 1;
            lowering.trait_context = Some((tdef, trait_args.clone()));
            lowering.self_ty = Some(Ty::RigidParam {
                id: self_id,
                name: "Self".into(),
                bounds: vec![TraitBound {
                    trait_def: tdef,
                    args: trait_args,
                    assoc_bindings: Vec::new(),
                }],
            });
        }
    }

    if let Some(func) = enclosing_fn {
        s.add_rigid_generics(
            &mut lowering,
            func.generic_param_list().as_ref(),
            func.where_clause().as_ref(),
            &mut next_rigid,
        );
        let ret_ty = func
            .ret_type()
            .and_then(|r| r.ty())
            .map_or_else(Ty::unit, |t| s.lower_ty(&lowering, &t));
        let mut inferer = BodyInferer::new(index, table, lowering, ret_ty);
        if let Some(pl) = func.param_list() {
            if let Some(sp) = pl.self_param() {
                let base = inferer.lowering.self_ty.clone().unwrap_or(Ty::Unknown);
                let sp_ty = if let Some(t) = sp.ty() {
                    inferer.lower_ty(&t)
                } else if sp.amp_token().is_some() {
                    Ty::Ref {
                        mutable: sp.mut_token().is_some(),
                        inner: Box::new(base),
                    }
                } else {
                    base
                };
                let range = sp
                    .name()
                    .map_or_else(|| sp.syntax().text_range(), |n| n.syntax().text_range());
                inferer.bind_local("self".into(), sp_ty, range);
            }
            for param in pl.params() {
                let pty = match param.ty() {
                    Some(t) => inferer.lower_ty(&t),
                    None => inferer.table.new_var(),
                };
                if let Some(pat) = param.pat() {
                    inferer.bind_pat(&pat, &pty);
                }
            }
        }
        if let Some(body) = func.body() {
            let exp = inferer.return_ty.clone();
            inferer.infer_block(&body, Some(&exp));
        }
        inferer.resolve_all_types();
        return Some(inferer.result);
    }

    let const_or_static = enclosing_const
        .map(|c| (c.ty(), c.body()))
        .or_else(|| enclosing_static.map(|s| (s.ty(), s.body())));
    if let Some((ty_node, body)) = const_or_static {
        let expected = match ty_node {
            Some(t) => s.lower_ty(&lowering, &t),
            None => s.table.new_var(),
        };
        let mut inferer = BodyInferer::new(index, table, lowering, expected.clone());
        if let Some(body) = body {
            inferer.infer_expr(&body, Some(&expected));
        }
        inferer.resolve_all_types();
        return Some(inferer.result);
    }
    None
}

impl<'a> BodyInferer<'a> {
    fn new(
        index: &'a mut WorkspaceIndex,
        table: UnifyTable,
        lowering: LowerScope,
        return_ty: Ty,
    ) -> Self {
        Self {
            index,
            table,
            lowering,
            scopes: vec![FxHashMap::default()],
            return_ty,
            loop_break_tys: Vec::new(),
            cached_traits: None,
            range_offset: 0,
            result: InferResult::default(),
        }
    }

    pub(crate) fn solver(&mut self) -> Solver<'_> {
        Solver::new(self.index, &mut self.table)
    }
    pub(crate) fn push_scope(&mut self) {
        self.scopes.push(FxHashMap::default());
    }
    pub(crate) fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    pub(crate) fn lower_ty(&mut self, t: &ast::Type) -> Ty {
        Solver::new(self.index, &mut self.table).lower_ty(&self.lowering, t)
    }

    pub(crate) fn lower_path(&mut self, p: &ast::Path) -> Ty {
        Solver::new(self.index, &mut self.table).lower_path(&self.lowering, p)
    }

    pub(crate) fn normalize(&mut self, ty: &Ty) -> Ty {
        self.solver().normalize(ty, 0)
    }

    pub(crate) fn map_range(&self, r: TextRange) -> TextRange {
        if self.range_offset == 0 {
            return r;
        }
        TextRange::new(
            TextSize::from((u32::from(r.start()) as i32 + self.range_offset) as u32),
            TextSize::from((u32::from(r.end()) as i32 + self.range_offset) as u32),
        )
    }

    pub(crate) fn set_resolution(&mut self, range: TextRange, item: ResolvedItem) {
        self.result.resolutions.insert(self.map_range(range), item);
    }

    pub(crate) fn bind_local(&mut self, name: String, ty: Ty, def_range: TextRange) {
        let mapped = self.map_range(def_range);
        self.result.types.insert(mapped, ty.clone());
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(
                name,
                LocalBinding {
                    ty,
                    def_range: mapped,
                },
            );
        }
    }

    pub(crate) fn lookup_local(&self, name: &str) -> Option<(Ty, TextRange)> {
        self.scopes
            .iter()
            .rev()
            .find_map(|s| s.get(name).map(|b| (b.ty.clone(), b.def_range)))
    }

    pub(crate) fn owner_adt(&self, target_def: DefRef) -> DefRef {
        if self.index.get_def(target_def).kind == DefKind::Variant
            && let Some(p) = self.index.get_def(target_def).parent_def
        {
            DefRef {
                file_id: target_def.file_id,
                def_idx: p,
            }
        } else {
            target_def
        }
    }

    pub(crate) fn fresh_adt_args(&mut self, owner_adt: DefRef, explicit: &[Ty]) -> Vec<Ty> {
        let (gpl, _) = def_generics(self.index, owner_adt);
        (0..type_params_of(gpl.as_ref()).len())
            .map(|i| {
                explicit
                    .get(i)
                    .cloned()
                    .unwrap_or_else(|| self.table.new_var())
            })
            .collect()
    }

    pub(crate) fn resolve_self_member(&self, segs: &[String]) -> Option<DefRef> {
        if segs.first().map(String::as_str) != Some("Self") {
            return None;
        }
        let Ty::Adt { def, .. } = self.lowering.self_ty.as_ref()?.strip_refs() else {
            return None;
        };
        match segs.len() {
            1 => Some(*def),
            2 => self
                .index
                .children_of(*def)
                .into_iter()
                .find(|&c| self.index.get_def(c).name == segs[1]),
            _ => None,
        }
    }

    pub(crate) fn resolve_record_field(
        &mut self,
        target_def: DefRef,
        owner_adt: DefRef,
        adt_args: &[Ty],
        fname: &str,
        name_range: Option<TextRange>,
    ) -> Option<Ty> {
        let fd = self.index.children_of(target_def).into_iter().find(|&c| {
            let d = self.index.get_def(c);
            d.kind == DefKind::Field && d.name == fname
        })?;
        if let Some(nr) = name_range {
            self.set_resolution(nr, ResolvedItem::Def(fd));
        }
        let t = self.solver().field_type(owner_adt, adt_args, fd);
        Some(self.normalize(&t))
    }

    pub(crate) fn bind_pat(&mut self, pat: &ast::Pat, expected: &Ty) {
        let exp = self.normalize(expected);
        let pat_range = pat.syntax().text_range();
        self.result
            .types
            .insert(self.map_range(pat_range), exp.clone());

        match pat {
            ast::Pat::IdentPat(ip) => {
                if let Some(name) = ip.name() {
                    let name_str = strip_raw_ident(&name.text());
                    let is_plain =
                        ip.ref_token().is_none() && ip.mut_token().is_none() && ip.pat().is_none();
                    if is_plain
                        && let Some(ResolvedItem::Def(dref)) =
                            self.resolve_pat_path(&[name_str.clone()], &exp)
                        && matches!(
                            self.index.get_def(dref).kind,
                            DefKind::Variant | DefKind::Const | DefKind::Struct
                        )
                    {
                        self.set_resolution(name.syntax().text_range(), ResolvedItem::Def(dref));
                        return;
                    }
                    let bty = if ip.ref_token().is_some() {
                        Ty::Ref {
                            mutable: ip.mut_token().is_some(),
                            inner: Box::new(exp.clone()),
                        }
                    } else {
                        exp.clone()
                    };
                    self.bind_local(name_str, bty, name.syntax().text_range());
                }
                if let Some(sub) = ip.pat() {
                    self.bind_pat(&sub, &exp);
                }
            }
            ast::Pat::RefPat(rp) => {
                let inner = match &exp {
                    Ty::Ref { inner, .. } => (**inner).clone(),
                    _ => exp,
                };
                if let Some(sub) = rp.pat() {
                    self.bind_pat(&sub, &inner);
                }
            }
            ast::Pat::ParenPat(pp) => {
                if let Some(sub) = pp.pat() {
                    self.bind_pat(&sub, &exp);
                }
            }
            ast::Pat::OrPat(op) => {
                for sub in op.pats() {
                    self.bind_pat(&sub, &exp);
                }
            }
            ast::Pat::TuplePat(tp) => {
                let elems = match exp.strip_refs() {
                    Ty::Tuple(es) => es.clone(),
                    _ => Vec::new(),
                };
                for (i, sub) in tp.fields().enumerate() {
                    let ety = elems
                        .get(i)
                        .cloned()
                        .unwrap_or_else(|| self.table.new_var());
                    self.bind_pat(&sub, &ety);
                }
            }
            ast::Pat::SlicePat(sp) => {
                let elem = match exp.strip_refs() {
                    Ty::Slice(e) | Ty::Array(e) => (**e).clone(),
                    _ => self.table.new_var(),
                };
                for sub in sp.pats() {
                    if !matches!(sub, ast::Pat::RestPat(_)) {
                        self.bind_pat(&sub, &elem);
                    }
                }
            }
            ast::Pat::TupleStructPat(tsp) => self.bind_tuple_struct_pat(tsp, &exp),
            ast::Pat::RecordPat(rp) => self.bind_record_pat(rp, &exp),
            ast::Pat::PathPat(pp) => {
                if let Some(p) = pp.path()
                    && let Some(item) = self.resolve_pat_path(&path_segments(&p), &exp)
                {
                    self.set_resolution(p.syntax().text_range(), item);
                }
            }
            ast::Pat::BoxPat(bp) => {
                let inner = match exp.strip_refs() {
                    Ty::Adt { args, .. } if !args.is_empty() => args[0].clone(),
                    _ => self.table.new_var(),
                };
                if let Some(sub) = bp.pat() {
                    self.bind_pat(&sub, &inner);
                }
            }
            _ => {}
        }
    }

    fn resolve_adt_pat(
        &mut self,
        path: &ast::Path,
        expected: &Ty,
    ) -> Option<(DefRef, DefRef, Vec<Ty>, Option<bool>)> {
        let ResolvedItem::Def(target_def) =
            self.resolve_pat_path(&path_segments(path), expected)?
        else {
            return None;
        };
        self.set_resolution(path.syntax().text_range(), ResolvedItem::Def(target_def));
        let owner = self.owner_adt(target_def);
        let args = if let Ty::Adt { def, args } = expected.strip_refs()
            && *def == owner
        {
            args.clone()
        } else {
            let fresh = self.fresh_adt_args(owner, &[]);
            self.table.unify(
                expected.strip_refs(),
                &Ty::Adt {
                    def: owner,
                    args: fresh.clone(),
                },
            );
            fresh
        };
        let ref_wrap = match expected {
            Ty::Ref { mutable, .. } => Some(*mutable),
            _ => None,
        };
        Some((target_def, owner, args, ref_wrap))
    }

    fn bind_tuple_struct_pat(&mut self, tsp: &ast::TupleStructPat, expected: &Ty) {
        let Some((target, owner, args, ref_wrap)) =
            tsp.path().and_then(|p| self.resolve_adt_pat(&p, expected))
        else {
            for sub in tsp.fields() {
                let v = self.table.new_var();
                self.bind_pat(&sub, &v);
            }
            return;
        };
        let field_tys = self.tuple_field_types(owner, &args, target);
        for (i, sub) in tsp.fields().enumerate() {
            if matches!(sub, ast::Pat::RestPat(_)) {
                continue;
            }
            let mut fty = field_tys
                .get(i)
                .cloned()
                .unwrap_or_else(|| self.table.new_var());
            if let Some(mutable) = ref_wrap {
                fty = Ty::Ref {
                    mutable,
                    inner: Box::new(fty),
                };
            }
            self.bind_pat(&sub, &fty);
        }
    }

    fn bind_record_pat(&mut self, rp: &ast::RecordPat, expected: &Ty) {
        let Some((target, owner, args, ref_wrap)) =
            rp.path().and_then(|p| self.resolve_adt_pat(&p, expected))
        else {
            for f in rp
                .record_pat_field_list()
                .into_iter()
                .flat_map(|fl| fl.fields())
            {
                if let Some(sub) = f.pat() {
                    let v = self.table.new_var();
                    self.bind_pat(&sub, &v);
                }
            }
            return;
        };
        for field in rp
            .record_pat_field_list()
            .into_iter()
            .flat_map(|fl| fl.fields())
        {
            let (fname, nr) = if let Some(nr) = field.name_ref() {
                (strip_raw_ident(&nr.text()), Some(nr.syntax().text_range()))
            } else if let Some(ast::Pat::IdentPat(ip)) = field.pat()
                && let Some(n) = ip.name()
            {
                (strip_raw_ident(&n.text()), Some(n.syntax().text_range()))
            } else {
                continue;
            };
            let mut fty = self
                .resolve_record_field(target, owner, &args, &fname, nr)
                .unwrap_or_else(|| self.table.new_var());
            if let Some(mutable) = ref_wrap {
                fty = Ty::Ref {
                    mutable,
                    inner: Box::new(fty),
                };
            }
            if let Some(sub) = field.pat() {
                self.bind_pat(&sub, &fty);
            }
        }
    }

    pub(crate) fn tuple_field_types(
        &mut self,
        owner_adt: DefRef,
        adt_args: &[Ty],
        target_def: DefRef,
    ) -> Vec<Ty> {
        let fl = match self.index.get_def(target_def).kind {
            DefKind::Variant => self
                .index
                .def_node::<ast::Variant>(target_def)
                .and_then(|v| v.field_list()),
            DefKind::Struct => self
                .index
                .def_node::<ast::Struct>(target_def)
                .and_then(|s| s.field_list()),
            _ => None,
        };
        let Some(ast::FieldList::TupleFieldList(tfl)) = fl else {
            return Vec::new();
        };
        let mut scope = LowerScope::new(self.index.def_mod_id(owner_adt));
        let (gpl, _) = def_generics(self.index, owner_adt);
        scope.bind_generics(&mut self.table, gpl.as_ref(), adt_args);
        tfl.fields()
            .map(|f| {
                let ty = match f.ty() {
                    Some(t) => self.solver().lower_ty(&scope, &t),
                    None => self.table.new_var(),
                };
                self.normalize(&ty)
            })
            .collect()
    }

    pub(crate) fn resolve_pat_path(
        &mut self,
        segs: &[String],
        expected: &Ty,
    ) -> Option<ResolvedItem> {
        if segs.is_empty() {
            return None;
        }
        if let Some(dref) = self.resolve_self_member(segs) {
            return Some(ResolvedItem::Def(dref));
        }
        if segs.len() == 1
            && let Ty::Adt { def, .. } = expected.strip_refs()
            && self.index.get_def(*def).kind == DefKind::Enum
            && let Some(c) = self
                .index
                .children_of(*def)
                .into_iter()
                .find(|&c| self.index.get_def(c).name == segs[0])
        {
            return Some(ResolvedItem::Def(c));
        }
        resolve_path(self.index, &self.lowering.mod_id, segs, Namespace::Value)
            .into_iter()
            .next()
    }

    pub(crate) fn lower_generic_args(&mut self, gal: Option<ast::GenericArgList>) -> Vec<Ty> {
        gal.into_iter()
            .flat_map(|g| g.generic_args())
            .filter_map(|a| match a {
                ast::GenericArg::TypeArg(ta) => ta.ty().map(|t| self.lower_ty(&t)),
                _ => None,
            })
            .collect()
    }

    pub(crate) fn infer_call_args(&mut self, sig: &FnSig, arg_list: Option<ast::ArgList>) {
        for (i, arg_expr) in arg_list.into_iter().flat_map(|al| al.args()).enumerate() {
            let exp_param = sig.params.get(i).map(|t| self.normalize(t));
            let exp_arg = if matches!(arg_expr, ast::Expr::ClosureExpr(_))
                && let Some(ref pty) = exp_param
                && let Some(hint) = self.closure_hint_for_param(pty, &sig.param_bounds)
            {
                Some(hint)
            } else {
                exp_param.clone()
            };
            let arg_ty = self.infer_expr(&arg_expr, exp_arg.as_ref());
            if let Some(pty) = exp_param {
                let norm = self.normalize(&arg_ty);
                self.table.unify(&pty, &norm);
            }
        }
    }

    fn closure_hint_for_param(
        &mut self,
        param_ty: &Ty,
        param_bounds: &[(Ty, TraitBound)],
    ) -> Option<Ty> {
        let fn_traits = [
            core_trait(self.index, "FnOnce"),
            core_trait(self.index, "FnMut"),
            core_trait(self.index, "Fn"),
        ];
        let resolved = self.table.resolve_shallow(param_ty);
        let bound = param_bounds
            .iter()
            .find(|(s, tb)| {
                fn_traits.contains(&Some(tb.trait_def)) && self.table.resolve_shallow(s) == resolved
            })
            .map(|(_, tb)| tb.clone())
            .or_else(|| match &resolved {
                Ty::Opaque { bounds, .. } => bounds
                    .iter()
                    .find(|tb| fn_traits.contains(&Some(tb.trait_def)))
                    .cloned(),
                _ => None,
            })?;
        let (params, ret) = self.fn_sig_from_trait_bound(&bound.args, &bound.assoc_bindings);
        Some(Ty::Fn {
            params,
            ret: Box::new(ret),
            is_closure: true,
        })
    }

    pub(crate) fn fn_sig_from_trait_bound(
        &mut self,
        args: &[Ty],
        assoc_bindings: &[(String, Ty)],
    ) -> (Vec<Ty>, Ty) {
        let params = match args.first().map(|a| self.normalize(a)) {
            Some(Ty::Tuple(es)) => es,
            Some(other) => vec![other],
            None => Vec::new(),
        };
        let ret = match assoc_bindings.iter().find(|(k, _)| k == "Output") {
            Some((_, v)) => self.normalize(v),
            None => self.table.new_var(),
        };
        (params, ret)
    }

    /// Resolve a callable path:
    /// 1. When `path` has a qualifier that lowers to a `Ty` (`Self::m`, `T::m`, `u64::m`,
    ///    `Vec::<u8>::new`, `Alias::new`, `Enum::Variant`, or UFCS `Type::method`), resolve on that `Ty`.
    /// 2. Otherwise resolve as a module or value path (`foo`, `mod::bar`, `Enum::Variant`).
    pub(crate) fn resolve_callable_path(
        &mut self,
        path: &ast::Path,
    ) -> Option<(FnSig, ResolvedItem)> {
        let segs = path_segments(path);
        let turbofish = self.lower_generic_args(path.segment().and_then(|s| s.generic_arg_list()));

        if let (Some(qual), Some(last)) = (path.qualifier(), segs.last()) {
            let recv = self.lower_path(&qual);
            if !recv.is_unknown() {
                if let Ty::Adt { def, .. } = recv.strip_refs()
                    && let Some(c) = self
                        .index
                        .children_of(*def)
                        .into_iter()
                        .find(|&c| self.index.get_def(c).name == *last)
                {
                    return Some((
                        self.tuple_constructor_sig(c, &turbofish),
                        ResolvedItem::Def(c),
                    ));
                }
                let mut cached = self.cached_traits.take();
                let mod_id = self.lowering.mod_id.clone();
                let res = self.solver().resolve_assoc_fn(
                    &mod_id,
                    &recv,
                    last,
                    &turbofish,
                    false,
                    &mut cached,
                );
                self.cached_traits = cached;
                if let Some(mres) = res {
                    return Some((mres.sig, ResolvedItem::Def(mres.def)));
                }
            }
        }

        for item in resolve_path(self.index, &self.lowering.mod_id, &segs, Namespace::Value) {
            if let ResolvedItem::Def(dref) = item {
                match self.index.get_def(dref).kind {
                    DefKind::Function | DefKind::Method => {
                        let self_ty = path
                            .qualifier()
                            .map(|q| self.lower_path(&q))
                            .filter(|t| !t.is_unknown());
                        let sig = self
                            .solver()
                            .fn_signature(dref, self_ty, None, None, &turbofish);
                        return Some((sig, item));
                    }
                    DefKind::Struct | DefKind::Variant => {
                        return Some((self.tuple_constructor_sig(dref, &turbofish), item));
                    }
                    _ => {}
                }
            }
        }
        None
    }

    pub(crate) fn value_type_for_def(&mut self, dref: DefRef, explicit_args: &[Ty]) -> Ty {
        match self.index.get_def(dref).kind {
            DefKind::Const | DefKind::Static => self.solver().const_or_static_type(dref),
            DefKind::Struct | DefKind::Variant => {
                let owner = self.owner_adt(dref);
                Ty::Adt {
                    def: owner,
                    args: self.fresh_adt_args(owner, explicit_args),
                }
            }
            DefKind::Function | DefKind::Method => {
                let sig = self
                    .solver()
                    .fn_signature(dref, None, None, None, explicit_args);
                Ty::Fn {
                    params: sig.params,
                    ret: Box::new(sig.ret),
                    is_closure: false,
                }
            }
            _ => Ty::Unknown,
        }
    }

    pub(crate) fn tuple_constructor_sig(
        &mut self,
        target_def: DefRef,
        explicit_args: &[Ty],
    ) -> FnSig {
        let owner = self.owner_adt(target_def);
        let args = self.fresh_adt_args(owner, explicit_args);
        let params = self.tuple_field_types(owner, &args, target_def);
        FnSig {
            params,
            ret: Ty::Adt { def: owner, args },
            param_bounds: Vec::new(),
        }
    }

    fn resolve_all_types(&mut self) {
        let mut s = Solver::new(self.index, &mut self.table);
        for ty in self.result.types.values_mut() {
            let norm = s.normalize(ty, 0);
            *ty = s.table.resolve_with_defaults(&norm);
        }
    }
}
