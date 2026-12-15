use ra_ap_syntax::ast::{self, HasGenericArgs, HasGenericParams, HasName};
use ra_ap_syntax::{AstNode, SyntaxNode, TextRange, TextSize};
use rustc_hash::FxHashMap;

use crate::index::{DefRef, FileId, WorkspaceIndex};
use crate::parse::{DefKind, path_segments, strip_raw_ident, type_params_of};
use crate::resolve::{Namespace, ResolvedItem, resolve_path};
use crate::ty::lower::{FnSig, LowerScope, def_generic_params};
use crate::ty::solve::ResolvedAssocFn;
use crate::ty::{Solver, TraitBound, Ty, UnifyTable, core_fn_traits};

#[derive(Debug, Default)]
pub struct InferResult {
    pub types: FxHashMap<TextRange, Ty>,
    pub resolutions: FxHashMap<TextRange, ResolvedItem>,
    pub local_defs: FxHashMap<TextRange, TextRange>,
}

pub(crate) struct BodyInferer<'a> {
    pub index: &'a mut WorkspaceIndex,
    pub table: UnifyTable,
    pub lowering: LowerScope,
    pub scopes: Vec<FxHashMap<String, (Ty, TextRange)>>,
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
    let body_owner = target_node
        .ancestors()
        .filter_map(ast::Item::cast)
        .find(|i| {
            matches!(
                i,
                ast::Item::Fn(_) | ast::Item::Const(_) | ast::Item::Static(_)
            )
        })?;
    let container = target_node
        .ancestors()
        .filter_map(ast::Item::cast)
        .find(|i| matches!(i, ast::Item::Impl(_) | ast::Item::Trait(_)));

    let mut table = UnifyTable::default();
    let mut lowering = LowerScope::new(mod_id.clone());
    let mut next_rigid = 0u32;
    let mut s = Solver::new(index, &mut table);

    if let Some(has_gp) = container
        .as_ref()
        .and_then(|c| ast::AnyHasGenericParams::cast(c.syntax().clone()))
    {
        s.add_rigid_generics(
            &mut lowering,
            has_gp.generic_param_list().as_ref(),
            has_gp.where_clause().as_ref(),
            &mut next_rigid,
        );
    }
    match container {
        Some(ast::Item::Impl(imp)) => {
            lowering.self_ty = imp.self_ty().map(|sty| s.lower_ty(&lowering, &sty));
        }
        Some(ast::Item::Trait(tr)) => {
            if let Some(tdef) =
                s.index
                    .def_at_range(file_id, tr.syntax().text_range(), Some(DefKind::Trait))
            {
                let trait_args: Vec<Ty> = type_params_of(tr.generic_param_list().as_ref())
                    .into_iter()
                    .filter_map(|tp| {
                        tp.name()
                            .and_then(|n| lowering.params.get(strip_raw_ident(n.text())).cloned())
                    })
                    .collect();
                let self_id = next_rigid;
                next_rigid += 1;
                lowering.trait_context = Some((tdef, trait_args.clone()));
                lowering.self_ty = Some(Ty::RigidParam {
                    id: self_id,
                    name: "Self".into(),
                    bounds: vec![TraitBound::new(tdef, trait_args)],
                });
            }
        }
        _ => {}
    }

    let mut inferer = match body_owner {
        ast::Item::Fn(func) => {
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
            inferer
        }
        other => {
            let (ty_node, body) = match other {
                ast::Item::Const(c) => (c.ty(), c.body()),
                ast::Item::Static(st) => (st.ty(), st.body()),
                _ => return None,
            };
            let expected = match ty_node {
                Some(t) => s.lower_ty(&lowering, &t),
                None => s.table.new_var(),
            };
            let mut inferer = BodyInferer::new(index, table, lowering, expected.clone());
            if let Some(body) = body {
                inferer.infer_expr(&body, Some(&expected));
            }
            inferer
        }
    };
    let mut s = Solver::new(inferer.index, &mut inferer.table);
    for ty in inferer.result.types.values_mut() {
        let norm = s.normalize(ty, 0);
        *ty = s.table.resolve_with_defaults(&norm);
    }
    Some(inferer.result)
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
    pub(crate) fn in_scope<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        self.scopes.push(FxHashMap::default());
        let out = f(self);
        self.scopes.pop();
        out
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
            scope.insert(name, (ty, mapped));
        }
    }

    pub(crate) fn lookup_local(&self, name: &str) -> Option<(Ty, TextRange)> {
        self.scopes.iter().rev().find_map(|s| s.get(name).cloned())
    }

    pub(crate) fn resolve_assoc_fn(
        &mut self,
        recv: &Ty,
        name: &str,
        turbofish: &[Ty],
        require_self: bool,
    ) -> Option<ResolvedAssocFn> {
        Solver::new(self.index, &mut self.table).resolve_assoc_fn(
            &self.lowering.mod_id,
            recv,
            name,
            turbofish,
            require_self,
            &mut self.cached_traits,
        )
    }

    pub(crate) fn owner_adt(&self, target_def: DefRef) -> DefRef {
        if self.index.get_def(target_def).kind == DefKind::Variant {
            self.index.parent_of(target_def).unwrap_or(target_def)
        } else {
            target_def
        }
    }

    pub(crate) fn fresh_adt_args(&mut self, owner_adt: DefRef, explicit: &[Ty]) -> Vec<Ty> {
        let gpl = def_generic_params(self.index, owner_adt);
        (0..type_params_of(gpl.as_ref()).len())
            .map(|i| {
                explicit
                    .get(i)
                    .cloned()
                    .unwrap_or_else(|| self.table.new_var())
            })
            .collect()
    }

    fn resolve_self_or_variant(&self, segs: &[String], expected: Option<&Ty>) -> Option<DefRef> {
        if segs.first().map(String::as_str) == Some("Self")
            && let Ty::Adt { def, .. } = self.lowering.self_ty.as_ref()?.strip_refs()
        {
            return match segs.len() {
                1 => Some(*def),
                2 => self.index.find_child(*def, &segs[1], None),
                _ => None,
            };
        }
        if segs.len() == 1
            && let Ty::Adt { def, .. } = expected?.strip_refs()
            && self.index.get_def(*def).kind == DefKind::Enum
        {
            return self.index.find_child(*def, &segs[0], None);
        }
        None
    }

    pub(crate) fn resolve_record_field(
        &mut self,
        target_def: DefRef,
        owner_adt: DefRef,
        adt_args: &[Ty],
        fname: &str,
        name_range: TextRange,
    ) -> Option<Ty> {
        let fd = self
            .index
            .find_child(target_def, fname, Some(DefKind::Field))?;
        self.set_resolution(name_range, ResolvedItem::Def(fd));
        let t = self.solver().field_type(owner_adt, adt_args, fd);
        Some(self.normalize(&t))
    }

    pub(crate) fn bind_pat(&mut self, pat: &ast::Pat, expected: &Ty) {
        let exp = self.normalize(expected);
        self.result
            .types
            .insert(self.map_range(pat.syntax().text_range()), exp.clone());

        match pat {
            ast::Pat::IdentPat(ip) => {
                if let Some(name) = ip.name() {
                    let name_str = strip_raw_ident(name.text()).to_string();
                    let is_plain =
                        ip.ref_token().is_none() && ip.mut_token().is_none() && ip.pat().is_none();
                    if is_plain
                        && let Some(ResolvedItem::Def(dref)) =
                            self.resolve_pat_path(std::slice::from_ref(&name_str), &exp)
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
                for sub in sp.pats().filter(|s| !matches!(s, ast::Pat::RestPat(_))) {
                    self.bind_pat(&sub, &elem);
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

    pub(crate) fn resolve_adt_path(
        &mut self,
        path: &ast::Path,
        expected: Option<&Ty>,
    ) -> Option<(DefRef, DefRef, Vec<Ty>)> {
        let segs = path_segments(path);
        let mut target_def = self.resolve_self_or_variant(&segs, expected).or_else(|| {
            resolve_path(self.index, &self.lowering.mod_id, &segs, Namespace::Any)
                .into_iter()
                .find_map(|r| match r {
                    ResolvedItem::Def(d)
                        if matches!(
                            self.index.get_def(d).kind,
                            DefKind::Struct
                                | DefKind::Union
                                | DefKind::Variant
                                | DefKind::TypeAlias
                        ) =>
                    {
                        Some(d)
                    }
                    _ => None,
                })
        })?;
        self.set_resolution(path.syntax().text_range(), ResolvedItem::Def(target_def));
        if self.index.get_def(target_def).kind == DefKind::TypeAlias
            && let Ty::Adt { def, .. } = self.lower_path(path)
        {
            target_def = def;
        }
        let owner = self.owner_adt(target_def);
        let explicit = self.lower_generic_args(path.segment().and_then(|s| s.generic_arg_list()));
        let args = self.fresh_adt_args(owner, &explicit);
        if let Some(exp) = expected {
            self.table.unify(
                exp.strip_refs(),
                &Ty::Adt {
                    def: owner,
                    args: args.clone(),
                },
            );
        }
        Some((target_def, owner, args))
    }

    fn wrap_like(ty: Ty, expected: &Ty) -> Ty {
        match expected {
            Ty::Ref { mutable, .. } => Ty::Ref {
                mutable: *mutable,
                inner: Box::new(ty),
            },
            _ => ty,
        }
    }

    fn bind_tuple_struct_pat(&mut self, tsp: &ast::TupleStructPat, expected: &Ty) {
        let resolved = tsp
            .path()
            .and_then(|p| self.resolve_adt_path(&p, Some(expected)));
        let field_tys = resolved
            .as_ref()
            .map(|&(target, owner, ref args)| self.tuple_field_types(owner, args, target))
            .unwrap_or_default();
        for (i, sub) in tsp.fields().enumerate() {
            if matches!(sub, ast::Pat::RestPat(_)) {
                continue;
            }
            let fty = if resolved.is_some() {
                let base = field_tys
                    .get(i)
                    .cloned()
                    .unwrap_or_else(|| self.table.new_var());
                Self::wrap_like(base, expected)
            } else {
                self.table.new_var()
            };
            self.bind_pat(&sub, &fty);
        }
    }

    fn bind_record_pat(&mut self, rp: &ast::RecordPat, expected: &Ty) {
        let resolved = rp
            .path()
            .and_then(|p| self.resolve_adt_path(&p, Some(expected)));
        for field in rp
            .record_pat_field_list()
            .into_iter()
            .flat_map(|fl| fl.fields())
        {
            let Some(sub) = field.pat() else { continue };
            let fty = if let Some((target, owner, ref args)) = resolved {
                let base = field
                    .field_name()
                    .and_then(|fnm| {
                        let raw = fnm.syntax().text().to_string();
                        self.resolve_record_field(
                            target,
                            owner,
                            args,
                            strip_raw_ident(&raw),
                            fnm.syntax().text_range(),
                        )
                    })
                    .unwrap_or_else(|| self.table.new_var());
                Self::wrap_like(base, expected)
            } else {
                self.table.new_var()
            };
            self.bind_pat(&sub, &fty);
        }
    }

    pub(crate) fn tuple_field_types(
        &mut self,
        owner_adt: DefRef,
        adt_args: &[Ty],
        target_def: DefRef,
    ) -> Vec<Ty> {
        let Some(tfl) = self
            .index
            .syntax_at(target_def.file_id, self.index.get_def(target_def).range)
            .and_then(|n| n.children().find_map(ast::TupleFieldList::cast))
        else {
            return Vec::new();
        };
        let scope = LowerScope::for_def(self.index, &mut self.table, owner_adt, adt_args);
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
        if let Some(dref) = self.resolve_self_or_variant(segs, Some(expected)) {
            return Some(ResolvedItem::Def(dref));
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
        let fn_traits = core_fn_traits(self.index);
        let resolved = self.table.resolve_shallow(param_ty);
        let bound = param_bounds
            .iter()
            .find(|(s, tb)| {
                fn_traits.contains(&Some(tb.trait_def)) && self.table.resolve_shallow(s) == resolved
            })
            .map(|(_, tb)| tb.clone())
            .or_else(|| {
                resolved
                    .bounds()
                    .iter()
                    .find(|tb| fn_traits.contains(&Some(tb.trait_def)))
                    .cloned()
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

    pub(crate) fn resolve_value_path(
        &mut self,
        path: &ast::Path,
    ) -> Option<(DefRef, Option<FnSig>)> {
        let segs = path_segments(path);
        let turbofish = self.lower_generic_args(path.segment().and_then(|s| s.generic_arg_list()));

        if let (Some(qual), Some(last)) = (path.qualifier(), segs.last()) {
            let recv = self.lower_path(&qual);
            if !recv.is_unknown() {
                if let Ty::Adt { def, .. } = recv.strip_refs()
                    && let Some(c) = self.index.find_child(*def, last, None)
                {
                    return Some((c, Some(self.tuple_constructor_sig(c, &turbofish))));
                }
                if let Some(mres) = self.resolve_assoc_fn(&recv, last, &turbofish, false) {
                    let sig =
                        (self.index.get_def(mres.def).kind != DefKind::Const).then_some(mres.sig);
                    return Some((mres.def, sig));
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
                        return Some((dref, Some(sig)));
                    }
                    DefKind::Struct | DefKind::Variant => {
                        return Some((dref, Some(self.tuple_constructor_sig(dref, &turbofish))));
                    }
                    DefKind::Const | DefKind::Static => return Some((dref, None)),
                    _ => {}
                }
            }
        }
        None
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
}
