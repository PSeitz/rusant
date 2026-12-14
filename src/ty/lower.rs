use ra_ap_syntax::AstNode;
use ra_ap_syntax::ast::{self, HasGenericArgs, HasGenericParams, HasName, HasTypeBounds};
use rustc_hash::FxHashMap;

use crate::index::{DefRef, ImplRef, ModId, WorkspaceIndex};
use crate::parse::{DefKind, path_segments, strip_raw_ident};
use crate::resolve::{Namespace, ResolvedItem, core_trait, resolve_path};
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
                out.push((BoundSubject::Param(strip_raw_ident(&n.text())), bs));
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
pub struct LowerScope {
    pub mod_id: ModId,
    pub self_ty: Option<Ty>,
    pub trait_context: Option<(DefRef, Vec<Ty>)>,
    pub params: FxHashMap<String, Ty>,
    pub param_ast_bounds: FxHashMap<String, Vec<ast::Type>>,
}

impl LowerScope {
    pub fn new(mod_id: ModId) -> Self {
        Self {
            mod_id,
            self_ty: None,
            trait_context: None,
            params: FxHashMap::default(),
            param_ast_bounds: FxHashMap::default(),
        }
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
                self.params.insert(strip_raw_ident(&n.text()), ty);
            }
        }
    }

    pub fn add_param_bounds(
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
        scope: &mut LowerScope,
        gpl: Option<&ast::GenericParamList>,
        wc: Option<&ast::WhereClause>,
        next_rigid: &mut u32,
    ) {
        for tp in type_params_of(gpl) {
            if let Some(n) = tp.name() {
                let name = strip_raw_ident(&n.text());
                let id = *next_rigid;
                *next_rigid += 1;
                scope.params.insert(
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
                && scope.params.contains_key(&name)
            {
                let lowered: Vec<TraitBound> = bs
                    .iter()
                    .filter_map(|b| self.lower_trait_bound(scope, b, 0))
                    .collect();
                if let Some(Ty::RigidParam { bounds, .. }) = scope.params.get_mut(&name) {
                    bounds.extend(lowered);
                }
            }
        }
    }

    pub fn lower_ty(&mut self, scope: &LowerScope, ty: &ast::Type) -> Ty {
        self.lower_ty_inner(scope, ty, 0)
    }

    pub fn lower_path(&mut self, scope: &LowerScope, path: &ast::Path) -> Ty {
        self.lower_path_inner(scope, path, 0)
    }

    fn lower_opt_ty(&mut self, scope: &LowerScope, ty: Option<ast::Type>, depth: u8) -> Ty {
        ty.map_or(Ty::Unknown, |t| self.lower_ty_inner(scope, &t, depth))
    }

    fn lower_ty_inner(&mut self, scope: &LowerScope, ty: &ast::Type, depth: u8) -> Ty {
        if depth > 16 {
            return Ty::Unknown;
        }
        let d = depth + 1;
        match ty {
            ast::Type::NeverType(_) => Ty::Never,
            ast::Type::InferType(_) => self.table.new_var(),
            ast::Type::ParenType(pt) => self.lower_opt_ty(scope, pt.ty(), d),
            ast::Type::ForType(ft) => self.lower_opt_ty(scope, ft.ty(), d),
            ast::Type::RefType(rt) => Ty::Ref {
                mutable: rt.mut_token().is_some(),
                inner: Box::new(self.lower_opt_ty(scope, rt.ty(), d)),
            },
            ast::Type::PtrType(pt) => Ty::Ptr {
                mutable: pt.mut_token().is_some(),
                inner: Box::new(self.lower_opt_ty(scope, pt.ty(), d)),
            },
            ast::Type::SliceType(st) => Ty::Slice(Box::new(self.lower_opt_ty(scope, st.ty(), d))),
            ast::Type::ArrayType(at) => Ty::Array(Box::new(self.lower_opt_ty(scope, at.ty(), d))),
            ast::Type::TupleType(tt) => Ty::Tuple(
                tt.fields()
                    .map(|f| self.lower_ty_inner(scope, &f, d))
                    .collect(),
            ),
            ast::Type::FnPtrType(ft) => {
                let params = ft
                    .param_list()
                    .map(|pl| {
                        pl.params()
                            .filter_map(|p| p.ty())
                            .map(|t| self.lower_ty_inner(scope, &t, d))
                            .collect()
                    })
                    .unwrap_or_default();
                let ret = ft
                    .ret_type()
                    .and_then(|r| r.ty())
                    .map_or_else(Ty::unit, |t| self.lower_ty_inner(scope, &t, d));
                Ty::Fn {
                    params,
                    ret: Box::new(ret),
                    is_closure: false,
                }
            }
            ast::Type::DynTraitType(dt) => {
                self.lower_opaque_ty(scope, dt.type_bound_list(), true, d)
            }
            ast::Type::ImplTraitType(it) => {
                self.lower_opaque_ty(scope, it.type_bound_list(), false, d)
            }
            ast::Type::PathType(pt) => pt
                .path()
                .map_or(Ty::Unknown, |p| self.lower_path_inner(scope, &p, depth)),
            _ => Ty::Unknown,
        }
    }

    fn lower_opaque_ty(
        &mut self,
        scope: &LowerScope,
        list: Option<ast::TypeBoundList>,
        is_dyn: bool,
        depth: u8,
    ) -> Ty {
        let bounds: Vec<TraitBound> = bound_types(list)
            .into_iter()
            .filter_map(|t| self.lower_trait_bound(scope, &t, depth))
            .collect();
        if bounds.is_empty() {
            Ty::Unknown
        } else {
            Ty::Opaque { is_dyn, bounds }
        }
    }

    fn lower_path_inner(&mut self, scope: &LowerScope, path: &ast::Path, depth: u8) -> Ty {
        if let Some((self_ast, trait_ast, assoc)) = split_qualified_path(path) {
            let lself = self.lower_ty_inner(scope, &self_ast, depth + 1);
            let Some(trait_ast) = trait_ast else {
                return self.lower_assoc_on_ty(scope, &lself, &assoc, false);
            };
            let Some(tb) = self.lower_trait_bound(scope, &trait_ast, depth + 1) else {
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
            let self_ty = scope.self_ty.clone().unwrap_or(Ty::Unknown);
            return match segs.len() {
                1 => self_ty,
                2 => self.lower_assoc_on_ty(scope, &self_ty, &segs[1], true),
                _ => Ty::Unknown,
            };
        }
        if let Some(param_ty) = scope.params.get(&segs[0]).cloned() {
            if segs.len() == 1 {
                return param_ty;
            }
            if segs.len() == 2 {
                let direct = self.lower_assoc_on_ty(scope, &param_ty, &segs[1], false);
                if !direct.is_unknown() {
                    return direct;
                }
                for bty in scope
                    .param_ast_bounds
                    .get(&segs[0])
                    .cloned()
                    .unwrap_or_default()
                {
                    if let Some(tb) = self.lower_trait_bound(scope, &bty, depth + 1)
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
            .map(|s| self.lower_segment_args(&s, scope, depth + 1))
            .unwrap_or_default();
        for item in resolve_path(self.index, &scope.mod_id, &segs, Namespace::Type) {
            match item {
                ResolvedItem::Primitive(p) => return Ty::Primitive(p),
                ResolvedItem::Def(def_ref) => match self.index.get_def(def_ref).kind {
                    DefKind::Struct | DefKind::Enum | DefKind::Union => {
                        let (gpl, _) = def_generics(self.index, def_ref);
                        let mut def_scope = LowerScope::new(self.index.def_mod_id(def_ref));
                        let args = self.bind_generics_with_defaults(
                            &mut def_scope,
                            gpl.as_ref(),
                            &args,
                            depth + 1,
                        );
                        return Ty::Adt { def: def_ref, args };
                    }
                    DefKind::TypeAlias => {
                        if depth > 14 {
                            return Ty::Unknown;
                        }
                        let Some(ta) = self.index.def_node::<ast::TypeAlias>(def_ref) else {
                            return Ty::Unknown;
                        };
                        let Some(rhs) = ta.ty() else {
                            return Ty::Unknown;
                        };
                        let mut alias_scope = LowerScope::new(self.index.def_mod_id(def_ref));
                        self.bind_generics_with_defaults(
                            &mut alias_scope,
                            ta.generic_param_list().as_ref(),
                            &args,
                            depth + 1,
                        );
                        return self.lower_ty_inner(&alias_scope, &rhs, depth + 1);
                    }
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
        scope: &LowerScope,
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
                        args.push(self.lower_ty_inner(scope, &t, depth));
                    }
                }
                ast::GenericArg::AssocTypeArg(a) => {
                    if let (Some(n), Some(t)) = (a.name_ref(), a.ty()) {
                        assoc.push((
                            strip_raw_ident(&n.text()),
                            self.lower_ty_inner(scope, &t, depth),
                        ));
                    }
                }
                _ => {}
            }
        }
        if let Some(ppl) = seg.parenthesized_arg_list() {
            args.push(Ty::Tuple(
                ppl.type_args()
                    .filter_map(|ta| ta.ty())
                    .map(|t| self.lower_ty_inner(scope, &t, depth))
                    .collect(),
            ));
            let ret = seg
                .ret_type()
                .and_then(|r| r.ty())
                .map_or_else(Ty::unit, |t| self.lower_ty_inner(scope, &t, depth));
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

    fn lower_assoc_on_ty(&mut self, scope: &LowerScope, ty: &Ty, assoc: &str, is_self: bool) -> Ty {
        let resolved = self.table.resolve_shallow(ty);
        if is_self && let Some((tdef, targs)) = &scope.trait_context {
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
        scope: &LowerScope,
        ty: &ast::Type,
        depth: u8,
    ) -> Option<TraitBound> {
        match self.lower_ty_inner(scope, ty, depth) {
            Ty::Opaque { bounds, .. } => bounds.into_iter().next(),
            _ => None,
        }
    }

    fn bind_generics_with_defaults(
        &mut self,
        scope: &mut LowerScope,
        gpl: Option<&ast::GenericParamList>,
        explicit: &[Ty],
        depth: u8,
    ) -> Vec<Ty> {
        let mut out = Vec::new();
        for (i, tp) in type_params_of(gpl).into_iter().enumerate() {
            let arg_ty = match explicit.get(i).cloned() {
                Some(t) => t,
                None => match tp.default_type() {
                    Some(dt) => self.lower_ty_inner(scope, &dt, depth),
                    None => self.table.new_var(),
                },
            };
            if let Some(n) = tp.name() {
                scope
                    .params
                    .insert(strip_raw_ident(&n.text()), arg_ty.clone());
            }
            out.push(arg_ty);
        }
        out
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
        let mut scope = LowerScope::new(self.index.def_mod_id(fn_def));
        scope.self_ty = self_ty.clone();
        scope.trait_context = trait_context;

        if let Some(bindings) = impl_bindings {
            scope
                .params
                .extend(bindings.iter().map(|(k, v)| (k.clone(), v.clone())));
        } else if let Some(impl_idx) = impl_idx
            && let Some(imp) = self.index.impl_node(ImplRef {
                file_id: fn_def.file_id,
                impl_idx,
            })
        {
            scope.bind_generics(self.table, imp.generic_param_list().as_ref(), &[]);
            if let (Some(sty), Some(imp_self)) = (&self_ty, imp.self_ty()) {
                let ls = self.lower_ty(&scope, &imp_self);
                self.table.unify(&ls, sty);
            }
        }

        let (gpl, wc) = (fn_node.generic_param_list(), fn_node.where_clause());
        scope.bind_generics(self.table, gpl.as_ref(), explicit_args);

        let mut param_bounds = Vec::new();
        for (subj, bs) in generic_bounds(gpl.as_ref(), wc.as_ref()) {
            let subj_ty = match subj {
                BoundSubject::Param(name) => match scope.params.get(&name).cloned() {
                    Some(t) => t,
                    None => continue,
                },
                BoundSubject::Type(ty) => self.lower_ty(&scope, &ty),
            };
            for b in bs {
                if let Some(tb) = self.lower_trait_bound(&scope, &b, 0) {
                    param_bounds.push((subj_ty.clone(), tb));
                }
            }
        }

        let params = fn_node
            .param_list()
            .map(|pl| {
                pl.params()
                    .map(|p| p.ty().map_or(Ty::Unknown, |t| self.lower_ty(&scope, &t)))
                    .collect()
            })
            .unwrap_or_default();
        let mut ret = fn_node
            .ret_type()
            .and_then(|r| r.ty())
            .map_or_else(Ty::unit, |t| self.lower_ty(&scope, &t));

        if fn_node.async_token().is_some()
            && let Some(future_def) = core_trait(self.index, "Future")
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
        let mut scope = LowerScope::new(self.index.def_mod_id(adt_def));
        let (gpl, _) = def_generics(self.index, adt_def);
        scope.bind_generics(self.table, gpl.as_ref(), adt_args);
        self.lower_ty(&scope, &ast_ty)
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
        let scope = LowerScope::new(self.index.def_mod_id(def_ref));
        self.lower_ty(&scope, &ast_ty)
    }
}

fn split_qualified_path(path: &ast::Path) -> Option<(ast::Type, Option<ast::Type>, String)> {
    let assoc = path
        .segment()
        .and_then(|s| s.name_ref())
        .map(|n| strip_raw_ident(&n.text()))?;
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
