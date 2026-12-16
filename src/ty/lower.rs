use ra_ap_syntax::AstNode;
use ra_ap_syntax::ast::{self, HasGenericArgs, HasGenericParams, HasName, HasTypeBounds};
use rustc_hash::FxHashMap;

use crate::index::{DefRef, ImplRef, ModId};
use crate::parse::{DefKind, DefOwner, path_segments, strip_raw_ident, type_params_of};
use crate::resolve::{Namespace, ResolvedItem, core_trait, resolve_path};
use crate::ty::{Solver, TraitBound, Ty};

#[derive(Debug, Clone)]
pub struct FnSig {
    pub params: Vec<Ty>,
    pub ret: Ty,
    pub param_bounds: Vec<(Ty, TraitBound)>,
}

impl FnSig {
    pub fn unknown() -> Self {
        Self {
            params: Vec::new(),
            ret: Ty::Unknown,
            param_bounds: Vec::new(),
        }
    }
}

pub fn bound_types(list: Option<ast::TypeBoundList>) -> Vec<ast::Type> {
    list.into_iter()
        .flat_map(|l| l.bounds())
        .filter(|b| b.question_mark_token().is_none())
        .filter_map(|b| b.ty())
        .collect()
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

    pub fn add_param_bounds(
        &mut self,
        gpl: Option<&ast::GenericParamList>,
        wc: Option<&ast::WhereClause>,
    ) {
        let from_params = type_params_of(gpl).into_iter().filter_map(|tp| {
            Some((
                strip_raw_ident(tp.name()?.text()).to_string(),
                bound_types(tp.type_bound_list()),
            ))
        });
        let from_where = wc.into_iter().flat_map(|w| w.predicates()).filter_map(|p| {
            let ast::Type::PathType(pt) = p.ty()? else {
                return None;
            };
            let nr = pt.path()?.as_single_name_ref()?;
            Some((
                strip_raw_ident(nr.text()).to_string(),
                bound_types(p.type_bound_list()),
            ))
        });
        for (name, bs) in from_params.chain(from_where) {
            if !bs.is_empty() {
                self.param_ast_bounds.entry(name).or_default().extend(bs);
            }
        }
    }
}

impl<'a> Solver<'a> {
    pub fn bind_generics(
        &mut self,
        scope: &mut LowerScope,
        gpl: Option<&ast::GenericParamList>,
        args: &[Ty],
        use_defaults: bool,
        depth: u8,
    ) -> Vec<Ty> {
        type_params_of(gpl)
            .into_iter()
            .enumerate()
            .map(|(i, tp)| {
                let arg_ty = args
                    .get(i)
                    .cloned()
                    .or_else(|| {
                        use_defaults
                            .then(|| tp.default_type())
                            .flatten()
                            .map(|dt| self.lower_ty_inner(scope, &dt, depth))
                    })
                    .unwrap_or_else(|| self.table.new_var());
                if let Some(n) = tp.name() {
                    scope
                        .params
                        .insert(strip_raw_ident(n.text()).to_string(), arg_ty.clone());
                }
                arg_ty
            })
            .collect()
    }

    pub fn def_scope(
        &mut self,
        dref: DefRef,
        args: &[Ty],
        use_defaults: bool,
        depth: u8,
    ) -> (LowerScope, Vec<Ty>) {
        let mut scope = LowerScope::new(self.index.def_mod_id(dref));
        let gpl = self
            .index
            .def_node::<ast::AnyHasGenericParams>(dref)
            .and_then(|n| n.generic_param_list());
        let bound = self.bind_generics(&mut scope, gpl.as_ref(), args, use_defaults, depth);
        (scope, bound)
    }

    pub fn impl_scope(
        &mut self,
        iref: ImplRef,
        bindings: Option<&FxHashMap<String, Ty>>,
        with_bounds: bool,
    ) -> Option<(ast::Impl, LowerScope)> {
        let imp = self.index.impl_node(iref)?;
        let mut scope = LowerScope::new(self.index.impl_mod_id(iref));
        let (gpl, wc) = (imp.generic_param_list(), imp.where_clause());
        match bindings {
            Some(b) => scope.params = b.clone(),
            None => _ = self.bind_generics(&mut scope, gpl.as_ref(), &[], false, 0),
        }
        if with_bounds {
            scope.add_param_bounds(gpl.as_ref(), wc.as_ref());
        }
        Some((imp, scope))
    }

    pub fn add_rigid_generics(
        &mut self,
        scope: &mut LowerScope,
        gpl: Option<&ast::GenericParamList>,
        wc: Option<&ast::WhereClause>,
        next_rigid: &mut u32,
    ) -> Vec<Ty> {
        let mut names = Vec::new();
        for tp in type_params_of(gpl) {
            if let Some(n) = tp.name() {
                let name = strip_raw_ident(n.text()).to_string();
                let id = *next_rigid;
                *next_rigid += 1;
                scope.params.insert(
                    name.clone(),
                    Ty::RigidParam {
                        id,
                        name: name.clone(),
                        bounds: Vec::new(),
                    },
                );
                names.push(name);
            }
        }
        for (subj, tb) in self.lower_generic_bounds(scope, gpl, wc) {
            if let Ty::RigidParam { name, .. } = subj
                && let Some(Ty::RigidParam { bounds, .. }) = scope.params.get_mut(&name)
            {
                bounds.push(tb);
            }
        }
        names
            .iter()
            .filter_map(|n| scope.params.get(n).cloned())
            .collect()
    }

    pub fn lower_generic_bounds(
        &mut self,
        scope: &LowerScope,
        gpl: Option<&ast::GenericParamList>,
        wc: Option<&ast::WhereClause>,
    ) -> Vec<(Ty, TraitBound)> {
        let mut out = Vec::new();
        let mut push = |this: &mut Self, subj: Ty, list: Option<ast::TypeBoundList>| {
            for b in bound_types(list) {
                if let Some(tb) = this.lower_trait_bound(scope, &b, 0) {
                    out.push((subj.clone(), tb));
                }
            }
        };
        for tp in type_params_of(gpl) {
            if let Some(n) = tp.name()
                && let Some(ty) = scope.params.get(strip_raw_ident(n.text())).cloned()
            {
                push(self, ty, tp.type_bound_list());
            }
        }
        for pred in wc.into_iter().flat_map(|w| w.predicates()) {
            if let Some(ty) = pred.ty() {
                let subj = self.lower_ty(scope, &ty);
                push(self, subj, pred.type_bound_list());
            }
        }
        out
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
                    .into_iter()
                    .flat_map(|pl| pl.params())
                    .filter_map(|p| p.ty())
                    .map(|t| self.lower_ty_inner(scope, &t, d))
                    .collect();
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
            ast::Type::DynTraitType(_) | ast::Type::ImplTraitType(_) => {
                let (is_dyn, list) = match ty {
                    ast::Type::DynTraitType(dt) => (true, dt.type_bound_list()),
                    ast::Type::ImplTraitType(it) => (false, it.type_bound_list()),
                    _ => unreachable!(),
                };
                let bounds: Vec<_> = bound_types(list)
                    .into_iter()
                    .filter_map(|t| self.lower_trait_bound(scope, &t, d))
                    .collect();
                if bounds.is_empty() {
                    Ty::Unknown
                } else {
                    Ty::Opaque { is_dyn, bounds }
                }
            }
            ast::Type::PathType(pt) => pt
                .path()
                .map_or(Ty::Unknown, |p| self.lower_path_inner(scope, &p, depth)),
            _ => Ty::Unknown,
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
                        && let bounds = self.expand_bound(&tb)
                        && let Some(ty) = self.project_from_bounds(&param_ty, bounds, &segs[1])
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
                        let (_, args) = self.def_scope(def_ref, &args, true, depth + 1);
                        return Ty::Adt { def: def_ref, args };
                    }
                    DefKind::TypeAlias if depth <= 14 => {
                        let Some(rhs) = self.index.def_ty_ast(def_ref) else {
                            return Ty::Unknown;
                        };
                        let (alias_scope, _) = self.def_scope(def_ref, &args, true, depth + 1);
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
                            strip_raw_ident(n.text()).to_string(),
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

    fn project_from_bounds(
        &self,
        self_ty: &Ty,
        bounds: Vec<TraitBound>,
        assoc: &str,
    ) -> Option<Ty> {
        bounds.into_iter().find_map(|b| {
            if let Some((_, v)) = b.assoc_bindings.iter().find(|(k, _)| k == assoc) {
                return Some(v.clone());
            }
            self.index
                .find_child(b.trait_def, assoc, Some(DefKind::TypeAlias))
                .map(|_| Ty::Projection {
                    self_ty: Box::new(self_ty.clone()),
                    trait_def: b.trait_def,
                    trait_args: b.args,
                    assoc: assoc.into(),
                })
        })
    }

    fn lower_assoc_on_ty(&mut self, scope: &LowerScope, ty: &Ty, assoc: &str, is_self: bool) -> Ty {
        let resolved = self.table.resolve_shallow(ty);
        if is_self
            && let Some((tdef, targs)) = &scope.trait_context
            && let bounds = self.expand_bound(&TraitBound::new(*tdef, targs.clone()))
            && let Some(proj) = self.project_from_bounds(&resolved, bounds, assoc)
        {
            return proj;
        }
        let bounds = self.expanded_bounds(&resolved);
        self.project_from_bounds(&resolved, bounds, assoc)
            .unwrap_or(Ty::Unknown)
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

    pub fn fn_signature(
        &mut self,
        fn_def: DefRef,
        self_ty: Option<Ty>,
        impl_bindings: Option<&FxHashMap<String, Ty>>,
        trait_context: Option<(DefRef, Vec<Ty>)>,
        explicit_args: &[Ty],
    ) -> FnSig {
        let (kind, owner) = {
            let d = self.index.get_def(fn_def);
            (d.kind, d.owner)
        };
        let mut scope = match owner {
            DefOwner::Impl(impl_idx) => {
                let iref = ImplRef {
                    file_id: fn_def.file_id,
                    impl_idx,
                };
                match self.impl_scope(iref, impl_bindings, false) {
                    Some((imp, mut sc)) => {
                        sc.self_ty =
                            self_ty.or_else(|| imp.self_ty().map(|st| self.lower_ty(&sc, &st)));
                        sc
                    }
                    None => LowerScope::new(self.index.def_mod_id(fn_def)),
                }
            }
            _ => {
                let mut sc = match &trait_context {
                    Some((tdef, targs)) => self.def_scope(*tdef, targs, false, 0).0,
                    None => LowerScope::new(self.index.def_mod_id(fn_def)),
                };
                sc.self_ty = self_ty;
                sc
            }
        };
        scope.trait_context = trait_context;

        if kind == DefKind::Const {
            let ret = self
                .index
                .def_ty_ast(fn_def)
                .map_or(Ty::Unknown, |t| self.lower_ty(&scope, &t));
            return FnSig {
                ret,
                ..FnSig::unknown()
            };
        }
        let Some(fn_node) = self.index.def_node::<ast::Fn>(fn_def) else {
            return FnSig::unknown();
        };

        let (gpl, wc) = (fn_node.generic_param_list(), fn_node.where_clause());
        self.bind_generics(&mut scope, gpl.as_ref(), explicit_args, false, 0);
        let param_bounds = self.lower_generic_bounds(&scope, gpl.as_ref(), wc.as_ref());

        let params = fn_node
            .param_list()
            .into_iter()
            .flat_map(|pl| pl.params())
            .map(|p| p.ty().map_or(Ty::Unknown, |t| self.lower_ty(&scope, &t)))
            .collect();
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
        let Some(ast_ty) = self.index.def_ty_ast(field_def) else {
            return Ty::Unknown;
        };
        let (scope, _) = self.def_scope(adt_def, adt_args, false, 0);
        self.lower_ty(&scope, &ast_ty)
    }

    pub fn def_type(&mut self, def_ref: DefRef) -> Ty {
        let Some(ast_ty) = self.index.def_ty_ast(def_ref) else {
            return Ty::Unknown;
        };
        self.lower_ty(&LowerScope::new(self.index.def_mod_id(def_ref)), &ast_ty)
    }
}

fn split_qualified_path(path: &ast::Path) -> Option<(ast::Type, Option<ast::Type>, String)> {
    let assoc = strip_raw_ident(path.segment()?.name_ref()?.text()).to_string();
    let ta = path.qualifiers().find_map(|p| p.segment()?.type_anchor())?;
    let mut tys = ta.syntax().children().filter_map(ast::Type::cast);
    Some((tys.next()?, tys.next(), assoc))
}
