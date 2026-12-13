use ra_ap_syntax::AstNode;
use ra_ap_syntax::ast::{self, HasGenericArgs, HasGenericParams, HasName, HasTypeBounds};
use rustc_hash::FxHashMap;

use crate::index::{DefRef, ImplRef, ModId, WorkspaceIndex};
use crate::parse::{DefKind, clean_ident, path_segments};
use crate::resolve::{Namespace, ResolvedItem, lang_item, resolve_path};
use crate::ty::{Solver, TraitBound, Ty, UnifyTable};

#[derive(Debug, Clone)]
pub struct FnSig {
    pub params: Vec<Ty>,
    pub ret: Ty,
    pub param_bounds: Vec<(Ty, TraitBound)>,
}

pub enum BoundSubject {
    Param(String),
    Type(ast::Type),
}

pub fn generic_bounds(
    gpl: Option<&ast::GenericParamList>,
    wc: Option<&ast::WhereClause>,
) -> Vec<(BoundSubject, Vec<ast::Type>)> {
    let mut out = Vec::new();
    for tp in type_params_of(gpl) {
        if let Some(n) = tp.name() {
            let bs = bound_types(tp.type_bound_list());
            if !bs.is_empty() {
                out.push((BoundSubject::Param(clean_ident(&n.text())), bs));
            }
        }
    }
    for pred in wc.into_iter().flat_map(|w| w.predicates()) {
        let Some(ty) = pred.ty() else { continue };
        let bs = bound_types(pred.type_bound_list());
        if bs.is_empty() {
            continue;
        }
        if let ast::Type::PathType(pt) = &ty
            && let Some(p) = pt.path()
        {
            let segs = path_segments(&p);
            if segs.len() == 1 {
                out.push((BoundSubject::Param(segs[0].clone()), bs));
                continue;
            }
        }
        out.push((BoundSubject::Type(ty), bs));
    }
    out
}

pub fn type_params_of(gpl: Option<&ast::GenericParamList>) -> Vec<ast::TypeParam> {
    gpl.into_iter()
        .flat_map(|g| g.generic_params())
        .filter_map(|p| match p {
            ast::GenericParam::TypeParam(tp) => Some(tp),
            _ => None,
        })
        .collect()
}

pub fn bound_types(list: Option<ast::TypeBoundList>) -> Vec<ast::Type> {
    list.into_iter()
        .flat_map(|l| l.bounds())
        .filter(|b| b.question_mark_token().is_none())
        .filter_map(|b| b.ty())
        .collect()
}

pub fn def_generics(
    index: &mut WorkspaceIndex,
    dref: DefRef,
) -> (Option<ast::GenericParamList>, Option<ast::WhereClause>) {
    index
        .def_node::<ast::AnyHasGenericParams>(dref)
        .map(|n| (n.generic_param_list(), n.where_clause()))
        .unwrap_or((None, None))
}

#[derive(Debug, Clone)]
pub struct LoweringCtx {
    pub mod_id: ModId,
    pub self_ty: Option<Ty>,
    pub trait_context: Option<(DefRef, Vec<Ty>)>,
    pub params: FxHashMap<String, Ty>,
    pub param_ast_bounds: FxHashMap<String, Vec<ast::Type>>,
}

impl LoweringCtx {
    pub fn new(mod_id: ModId) -> Self {
        Self {
            mod_id,
            self_ty: None,
            trait_context: None,
            params: FxHashMap::default(),
            param_ast_bounds: FxHashMap::default(),
        }
    }

    pub fn with_self_ty(mut self, self_ty: Option<Ty>) -> Self {
        self.self_ty = self_ty;
        self
    }

    pub fn with_trait_context(mut self, trait_ctx: Option<(DefRef, Vec<Ty>)>) -> Self {
        self.trait_context = trait_ctx;
        self
    }

    pub fn bind_generics(
        &mut self,
        table: &mut UnifyTable,
        gpl: Option<&ast::GenericParamList>,
        args: &[Ty],
    ) {
        for (i, tp) in type_params_of(gpl).into_iter().enumerate() {
            if let Some(n) = tp.name() {
                let ty = args.get(i).cloned().unwrap_or_else(|| table.new_var());
                self.params.insert(clean_ident(&n.text()), ty);
            }
        }
    }

    pub fn record_ast_bounds(
        &mut self,
        gpl: Option<&ast::GenericParamList>,
        wc: Option<&ast::WhereClause>,
    ) {
        for (subj, bs) in generic_bounds(gpl, wc) {
            if let BoundSubject::Param(name) = subj {
                self.param_ast_bounds.entry(name).or_default().extend(bs);
            }
        }
    }
}

impl<'a> Solver<'a> {
    pub fn add_rigid_generics(
        &mut self,
        ctx: &mut LoweringCtx,
        gpl: Option<&ast::GenericParamList>,
        wc: Option<&ast::WhereClause>,
        next_rigid: &mut u32,
    ) {
        for tp in type_params_of(gpl) {
            if let Some(n) = tp.name() {
                let name = clean_ident(&n.text());
                let id = *next_rigid;
                *next_rigid += 1;
                ctx.params.insert(
                    name.clone(),
                    Ty::RigidParam {
                        id,
                        name,
                        bounds: Vec::new(),
                    },
                );
            }
        }
        for (subj, bs) in generic_bounds(gpl, wc) {
            if let BoundSubject::Param(name) = subj
                && ctx.params.contains_key(&name)
            {
                let lowered: Vec<TraitBound> = bs
                    .iter()
                    .filter_map(|b| self.lower_trait_bound(ctx, b, 0))
                    .collect();
                if let Some(Ty::RigidParam { bounds, .. }) = ctx.params.get_mut(&name) {
                    bounds.extend(lowered);
                }
            }
        }
    }

    pub fn lower_ty(&mut self, ctx: &LoweringCtx, ty: &ast::Type) -> Ty {
        self.lower_ty_inner(ctx, ty, 0)
    }

    pub fn lower_path(&mut self, ctx: &LoweringCtx, path: &ast::Path) -> Ty {
        self.lower_path_inner(ctx, path, 0)
    }

    fn lower_opt(&mut self, ctx: &LoweringCtx, ty: Option<ast::Type>, depth: u8) -> Ty {
        ty.map_or(Ty::Unknown, |t| self.lower_ty_inner(ctx, &t, depth))
    }

    fn lower_ty_inner(&mut self, ctx: &LoweringCtx, ty: &ast::Type, depth: u8) -> Ty {
        if depth > 16 {
            return Ty::Unknown;
        }
        let d = depth + 1;
        match ty {
            ast::Type::NeverType(_) => Ty::Never,
            ast::Type::InferType(_) => self.table.new_var(),
            ast::Type::ParenType(pt) => self.lower_opt(ctx, pt.ty(), d),
            ast::Type::ForType(ft) => self.lower_opt(ctx, ft.ty(), d),
            ast::Type::RefType(rt) => Ty::Ref {
                mutable: rt.mut_token().is_some(),
                inner: Box::new(self.lower_opt(ctx, rt.ty(), d)),
            },
            ast::Type::PtrType(pt) => Ty::Ptr {
                mutable: pt.mut_token().is_some(),
                inner: Box::new(self.lower_opt(ctx, pt.ty(), d)),
            },
            ast::Type::SliceType(st) => Ty::Slice(Box::new(self.lower_opt(ctx, st.ty(), d))),
            ast::Type::ArrayType(at) => Ty::Array(Box::new(self.lower_opt(ctx, at.ty(), d))),
            ast::Type::TupleType(tt) => Ty::Tuple(
                tt.fields()
                    .map(|f| self.lower_ty_inner(ctx, &f, d))
                    .collect(),
            ),
            ast::Type::FnPtrType(ft) => {
                let params = ft
                    .param_list()
                    .map(|pl| {
                        pl.params()
                            .filter_map(|p| p.ty())
                            .map(|t| self.lower_ty_inner(ctx, &t, d))
                            .collect()
                    })
                    .unwrap_or_default();
                let ret = ft
                    .ret_type()
                    .and_then(|r| r.ty())
                    .map_or_else(Ty::unit, |t| self.lower_ty_inner(ctx, &t, d));
                Ty::Fn {
                    params,
                    ret: Box::new(ret),
                    is_closure: false,
                }
            }
            ast::Type::DynTraitType(dt) => self.lower_opaque(ctx, dt.type_bound_list(), true, d),
            ast::Type::ImplTraitType(it) => self.lower_opaque(ctx, it.type_bound_list(), false, d),
            ast::Type::PathType(pt) => pt
                .path()
                .map_or(Ty::Unknown, |p| self.lower_path_inner(ctx, &p, depth)),
            _ => Ty::Unknown,
        }
    }

    fn lower_opaque(
        &mut self,
        ctx: &LoweringCtx,
        list: Option<ast::TypeBoundList>,
        is_dyn: bool,
        depth: u8,
    ) -> Ty {
        let bounds: Vec<TraitBound> = bound_types(list)
            .into_iter()
            .filter_map(|t| self.lower_trait_bound(ctx, &t, depth))
            .collect();
        if bounds.is_empty() {
            Ty::Unknown
        } else {
            Ty::Opaque { is_dyn, bounds }
        }
    }

    fn lower_path_inner(&mut self, ctx: &LoweringCtx, path: &ast::Path, depth: u8) -> Ty {
        if let Some((self_ast, trait_ast, assoc)) = split_qualified_path(path) {
            let lself = self.lower_ty_inner(ctx, &self_ast, depth + 1);
            let Some(trait_ast) = trait_ast else {
                return self.lower_assoc_on_ty(ctx, &lself, &assoc, false);
            };
            let Some(tb) = self.lower_trait_bound(ctx, &trait_ast, depth + 1) else {
                return Ty::Unknown;
            };
            return Ty::Projection {
                self_ty: Box::new(lself),
                trait_def: tb.trait_def,
                trait_args: tb.args,
                assoc,
            };
        }

        let segs = path_segments(path);
        if segs.is_empty() {
            return Ty::Unknown;
        }
        if segs[0] == "Self" {
            let self_ty = ctx.self_ty.clone().unwrap_or(Ty::Unknown);
            return match segs.len() {
                1 => self_ty,
                2 => self.lower_assoc_on_ty(ctx, &self_ty, &segs[1], true),
                _ => Ty::Unknown,
            };
        }
        if let Some(param_ty) = ctx.params.get(&segs[0]).cloned() {
            if segs.len() == 1 {
                return param_ty;
            }
            if segs.len() == 2 {
                let direct = self.lower_assoc_on_ty(ctx, &param_ty, &segs[1], false);
                if !direct.is_unknown() {
                    return direct;
                }
                for bty in ctx
                    .param_ast_bounds
                    .get(&segs[0])
                    .cloned()
                    .unwrap_or_default()
                {
                    if let Some(tb) = self.lower_trait_bound(ctx, &bty, depth + 1)
                        && let Some(ty) = self.project_from_bound(&param_ty, &tb, &segs[1])
                    {
                        return ty;
                    }
                }
            }
            return Ty::Unknown;
        }

        let (args, assoc_bindings) = path
            .segment()
            .map(|s| self.lower_segment_args(&s, ctx, depth + 1))
            .unwrap_or_default();
        for item in resolve_path(self.index, &ctx.mod_id, &segs, Namespace::Type) {
            match item {
                ResolvedItem::Primitive(p) => return Ty::Primitive(p),
                ResolvedItem::Def(def_ref) => match self.index.get_def(def_ref).kind {
                    DefKind::Struct | DefKind::Enum | DefKind::Union => {
                        let args = self.fill_default_args(def_ref, args, depth + 1);
                        return Ty::Adt { def: def_ref, args };
                    }
                    DefKind::TypeAlias => return self.expand_type_alias(def_ref, &args, depth + 1),
                    DefKind::Trait => {
                        return Ty::Opaque {
                            is_dyn: true,
                            bounds: vec![TraitBound {
                                trait_def: def_ref,
                                args,
                                assoc_bindings,
                            }],
                        };
                    }
                    _ => {}
                },
                ResolvedItem::Module(_) => {}
            }
        }
        Ty::Unknown
    }

    fn lower_segment_args(
        &mut self,
        seg: &ast::PathSegment,
        ctx: &LoweringCtx,
        depth: u8,
    ) -> (Vec<Ty>, Vec<(String, Ty)>) {
        let (mut args, mut assoc) = (Vec::new(), Vec::new());
        for arg in seg
            .generic_arg_list()
            .into_iter()
            .flat_map(|g| g.generic_args())
        {
            match arg {
                ast::GenericArg::TypeArg(ta) => {
                    if let Some(t) = ta.ty() {
                        args.push(self.lower_ty_inner(ctx, &t, depth));
                    }
                }
                ast::GenericArg::AssocTypeArg(a) => {
                    if let (Some(n), Some(t)) = (a.name_ref(), a.ty()) {
                        assoc.push((clean_ident(&n.text()), self.lower_ty_inner(ctx, &t, depth)));
                    }
                }
                _ => {}
            }
        }
        if let Some(ppl) = seg.parenthesized_arg_list() {
            args.push(Ty::Tuple(
                ppl.type_args()
                    .filter_map(|ta| ta.ty())
                    .map(|t| self.lower_ty_inner(ctx, &t, depth))
                    .collect(),
            ));
            let ret = seg
                .ret_type()
                .and_then(|r| r.ty())
                .map_or_else(Ty::unit, |t| self.lower_ty_inner(ctx, &t, depth));
            assoc.push(("Output".into(), ret));
        }
        (args, assoc)
    }

    fn project_from_bound(&mut self, self_ty: &Ty, tb: &TraitBound, assoc: &str) -> Option<Ty> {
        for b in self.expand_bound(tb) {
            if let Some((_, v)) = b.assoc_bindings.iter().find(|(k, _)| k == assoc) {
                return Some(v.clone());
            }
            let has_assoc = self.index.children_of(b.trait_def).into_iter().any(|c| {
                let d = self.index.get_def(c);
                d.kind == DefKind::TypeAlias && d.name == assoc
            });
            if has_assoc {
                return Some(Ty::Projection {
                    self_ty: Box::new(self_ty.clone()),
                    trait_def: b.trait_def,
                    trait_args: b.args,
                    assoc: assoc.into(),
                });
            }
        }
        None
    }

    fn lower_assoc_on_ty(&mut self, ctx: &LoweringCtx, ty: &Ty, assoc: &str, is_self: bool) -> Ty {
        let resolved = self.table.resolve_shallow(ty);
        if is_self && let Some((tdef, targs)) = &ctx.trait_context {
            let root = TraitBound {
                trait_def: *tdef,
                args: targs.clone(),
                assoc_bindings: Vec::new(),
            };
            if let Some(proj) = self.project_from_bound(&resolved, &root, assoc) {
                return proj;
            }
        }
        if let Ty::RigidParam { bounds, .. } | Ty::Opaque { bounds, .. } = &resolved {
            for b in bounds.clone() {
                if let Some(proj) = self.project_from_bound(&resolved, &b, assoc) {
                    return proj;
                }
            }
        }
        Ty::Unknown
    }

    pub fn lower_trait_bound(
        &mut self,
        ctx: &LoweringCtx,
        ty: &ast::Type,
        depth: u8,
    ) -> Option<TraitBound> {
        if depth > 16 {
            return None;
        }
        match ty {
            ast::Type::ParenType(pt) => self.lower_trait_bound(ctx, &pt.ty()?, depth + 1),
            ast::Type::ForType(ft) => self.lower_trait_bound(ctx, &ft.ty()?, depth + 1),
            ast::Type::PathType(pt) => {
                let path = pt.path()?;
                let trait_def = resolve_path(
                    self.index,
                    &ctx.mod_id,
                    &path_segments(&path),
                    Namespace::Type,
                )
                .into_iter()
                .find_map(|r| match r {
                    ResolvedItem::Def(d) if self.index.get_def(d).kind == DefKind::Trait => Some(d),
                    _ => None,
                })?;
                let (args, assoc_bindings) = path
                    .segment()
                    .map(|s| self.lower_segment_args(&s, ctx, depth + 1))
                    .unwrap_or_default();
                Some(TraitBound {
                    trait_def,
                    args,
                    assoc_bindings,
                })
            }
            _ => None,
        }
    }

    fn fill_default_args(&mut self, def_ref: DefRef, mut lowered: Vec<Ty>, depth: u8) -> Vec<Ty> {
        let (gpl, _) = def_generics(self.index, def_ref);
        let tps = type_params_of(gpl.as_ref());
        if lowered.len() >= tps.len() {
            return lowered;
        }
        let mut def_ctx = LoweringCtx::new(self.index.def_mod_id(def_ref));
        for (tp, ty) in tps.iter().zip(lowered.iter()) {
            if let Some(n) = tp.name() {
                def_ctx.params.insert(clean_ident(&n.text()), ty.clone());
            }
        }
        for tp in tps.iter().skip(lowered.len()) {
            let arg_ty = match tp.default_type() {
                Some(dt) => self.lower_ty_inner(&def_ctx, &dt, depth + 1),
                None => self.table.new_var(),
            };
            if let Some(n) = tp.name() {
                def_ctx
                    .params
                    .insert(clean_ident(&n.text()), arg_ty.clone());
            }
            lowered.push(arg_ty);
        }
        lowered
    }

    fn expand_type_alias(&mut self, alias_def: DefRef, explicit_args: &[Ty], depth: u8) -> Ty {
        if depth > 14 {
            return Ty::Unknown;
        }
        let Some(ta) = self.index.def_node::<ast::TypeAlias>(alias_def) else {
            return Ty::Unknown;
        };
        let Some(rhs) = ta.ty() else {
            return Ty::Unknown;
        };
        let mut alias_ctx = LoweringCtx::new(self.index.def_mod_id(alias_def));
        for (i, tp) in type_params_of(ta.generic_param_list().as_ref())
            .into_iter()
            .enumerate()
        {
            let arg_ty = match explicit_args.get(i).cloned() {
                Some(t) => t,
                None => match tp.default_type() {
                    Some(dt) => self.lower_ty_inner(&alias_ctx, &dt, depth + 1),
                    None => self.table.new_var(),
                },
            };
            if let Some(n) = tp.name() {
                alias_ctx.params.insert(clean_ident(&n.text()), arg_ty);
            }
        }
        self.lower_ty_inner(&alias_ctx, &rhs, depth + 1)
    }

    pub fn fn_signature(
        &mut self,
        fn_def: DefRef,
        self_ty: Option<Ty>,
        impl_bindings: Option<&FxHashMap<String, Ty>>,
        trait_context: Option<(DefRef, Vec<Ty>)>,
        explicit_args: &[Ty],
    ) -> FnSig {
        let Some(fn_node) = self.index.def_node::<ast::Fn>(fn_def) else {
            return FnSig {
                params: Vec::new(),
                ret: Ty::Unknown,
                param_bounds: Vec::new(),
            };
        };
        let impl_idx = self.index.get_def(fn_def).impl_idx;
        let mut ctx = LoweringCtx::new(self.index.def_mod_id(fn_def))
            .with_self_ty(self_ty.clone())
            .with_trait_context(trait_context);

        if let Some(bindings) = impl_bindings {
            ctx.params
                .extend(bindings.iter().map(|(k, v)| (k.clone(), v.clone())));
        } else if let Some(impl_idx) = impl_idx
            && let Some(imp) = self.index.impl_node(ImplRef {
                file_id: fn_def.file_id,
                impl_idx,
            })
        {
            ctx.bind_generics(self.table, imp.generic_param_list().as_ref(), &[]);
            if let (Some(sty), Some(imp_self)) = (&self_ty, imp.self_ty()) {
                let ls = self.lower_ty(&ctx, &imp_self);
                self.table.unify(&ls, sty);
            }
        }

        let (gpl, wc) = (fn_node.generic_param_list(), fn_node.where_clause());
        ctx.bind_generics(self.table, gpl.as_ref(), explicit_args);

        let mut param_bounds = Vec::new();
        for (subj, bs) in generic_bounds(gpl.as_ref(), wc.as_ref()) {
            let subj_ty = match subj {
                BoundSubject::Param(name) => match ctx.params.get(&name).cloned() {
                    Some(t) => t,
                    None => continue,
                },
                BoundSubject::Type(ty) => self.lower_ty(&ctx, &ty),
            };
            for b in bs {
                if let Some(tb) = self.lower_trait_bound(&ctx, &b, 0) {
                    param_bounds.push((subj_ty.clone(), tb));
                }
            }
        }

        let params = fn_node
            .param_list()
            .map(|pl| {
                pl.params()
                    .map(|p| p.ty().map_or(Ty::Unknown, |t| self.lower_ty(&ctx, &t)))
                    .collect()
            })
            .unwrap_or_default();
        let mut ret = fn_node
            .ret_type()
            .and_then(|r| r.ty())
            .map_or_else(Ty::unit, |t| self.lower_ty(&ctx, &t));

        if fn_node.async_token().is_some()
            && let Some(future_def) = lang_item(self.index, "Future")
        {
            ret = Ty::Opaque {
                is_dyn: false,
                bounds: vec![TraitBound {
                    trait_def: future_def,
                    args: Vec::new(),
                    assoc_bindings: vec![("Output".into(), ret)],
                }],
            };
        }
        FnSig {
            params,
            ret,
            param_bounds,
        }
    }

    pub fn field_type(&mut self, adt_def: DefRef, adt_args: &[Ty], field_def: DefRef) -> Ty {
        let ast_ty = self
            .index
            .def_node::<ast::RecordField>(field_def)
            .and_then(|f| f.ty())
            .or_else(|| {
                self.index
                    .def_node::<ast::TupleField>(field_def)
                    .and_then(|f| f.ty())
            });
        let Some(ast_ty) = ast_ty else {
            return Ty::Unknown;
        };
        let mut ctx = LoweringCtx::new(self.index.def_mod_id(adt_def));
        let (gpl, _) = def_generics(self.index, adt_def);
        ctx.bind_generics(self.table, gpl.as_ref(), adt_args);
        self.lower_ty(&ctx, &ast_ty)
    }

    pub fn const_or_static_type(&mut self, def_ref: DefRef) -> Ty {
        let ast_ty = self
            .index
            .def_node::<ast::Const>(def_ref)
            .and_then(|c| c.ty())
            .or_else(|| {
                self.index
                    .def_node::<ast::Static>(def_ref)
                    .and_then(|s| s.ty())
            });
        let Some(ast_ty) = ast_ty else {
            return Ty::Unknown;
        };
        let ctx = LoweringCtx::new(self.index.def_mod_id(def_ref));
        self.lower_ty(&ctx, &ast_ty)
    }
}

fn split_qualified_path(path: &ast::Path) -> Option<(ast::Type, Option<ast::Type>, String)> {
    let assoc = path
        .segment()
        .and_then(|s| s.name_ref())
        .map(|n| clean_ident(&n.text()))?;
    let mut cur = path.qualifier();
    while let Some(p) = cur {
        if let Some(ta) = p.segment().and_then(|s| s.type_anchor()) {
            let mut tys = ta.syntax().children().filter_map(ast::Type::cast);
            return Some((tys.next()?, tys.next(), assoc));
        }
        cur = p.qualifier();
    }
    None
}
