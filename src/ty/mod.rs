pub mod infer;

use ra_ap_syntax::ast::{self, HasAttrs, HasGenericArgs, HasGenericParams, HasName, HasTypeBounds};
use ra_ap_syntax::{AstNode, SmolStr};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::index::{DefRef, ImplRef, ModId, WorkspaceIndex};
use crate::parse::{
    DefKind, DefOwner, PrimTy, TypeHead, extract_derive_paths, path_segments, strip_raw_ident,
    trait_assoc_bound_lists, type_params_of,
};
use crate::resolve::{Namespace, ResolvedItem, core_trait, in_scope_traits, resolve_path};

pub use infer::{InferResult, infer_body};

pub fn core_fn_traits(index: &mut WorkspaceIndex) -> [Option<DefRef>; 3] {
    ["FnOnce", "FnMut", "Fn"].map(|n| core_trait(index, n))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraitBound {
    pub trait_def: DefRef,
    pub args: Vec<Ty>,
    pub assoc_bindings: Vec<(String, Ty)>,
}

impl TraitBound {
    pub fn new(trait_def: DefRef, args: Vec<Ty>) -> Self {
        Self {
            trait_def,
            args,
            assoc_bindings: Vec::new(),
        }
    }

    pub fn for_each_ty_mut(&mut self, f: &mut impl FnMut(&mut Ty)) {
        self.args.iter_mut().for_each(&mut *f);
        self.assoc_bindings.iter_mut().for_each(|(_, v)| f(v));
    }

    pub fn format(&self, index: &WorkspaceIndex) -> String {
        let name = index.get_def(self.trait_def).name.as_str();
        let items: Vec<_> = self
            .args
            .iter()
            .map(|a| a.format(index))
            .chain(
                self.assoc_bindings
                    .iter()
                    .map(|(k, v)| format!("{k} = {}", v.format(index))),
            )
            .collect();
        if items.is_empty() {
            name.to_string()
        } else {
            format!("{name}<{}>", items.join(", "))
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum Ty {
    Adt {
        def: DefRef,
        args: Vec<Ty>,
    },
    Primitive(PrimTy),
    Ref {
        mutable: bool,
        inner: Box<Ty>,
    },
    Ptr {
        mutable: bool,
        inner: Box<Ty>,
    },
    Slice(Box<Ty>),
    Array(Box<Ty>),
    Tuple(Vec<Ty>),
    Fn {
        params: Vec<Ty>,
        ret: Box<Ty>,
        is_closure: bool,
    },
    RigidParam {
        id: u32,
        name: String,
        bounds: Vec<TraitBound>,
    },
    Opaque {
        is_dyn: bool,
        bounds: Vec<TraitBound>,
    },
    Projection {
        self_ty: Box<Ty>,
        trait_def: DefRef,
        trait_args: Vec<Ty>,
        assoc: String,
    },
    Infer(u32),
    Never,
    #[default]
    Unknown,
}

impl Ty {
    pub fn unit() -> Self {
        Ty::Tuple(Vec::new())
    }
    pub fn ref_of(self, mutable: bool) -> Self {
        Ty::Ref {
            mutable,
            inner: Box::new(self),
        }
    }
    pub fn maybe_ref(self, mutable: Option<bool>) -> Self {
        match mutable {
            Some(m) => self.ref_of(m),
            None => self,
        }
    }
    pub fn is_unknown(&self) -> bool {
        matches!(self, Ty::Unknown)
    }
    pub fn is_unresolved(&self) -> bool {
        matches!(self, Ty::Unknown | Ty::Infer(_) | Ty::Never)
    }

    pub fn strip_refs(&self) -> &Ty {
        let mut cur = self;
        while let Ty::Ref { inner, .. } = cur {
            cur = inner;
        }
        cur
    }

    pub fn bounds(&self) -> &[TraitBound] {
        match self {
            Ty::RigidParam { bounds, .. } | Ty::Opaque { bounds, .. } => bounds,
            _ => &[],
        }
    }

    /// Coarse `TypeHead` matching `WorkspaceIndex::impls_by_head` (strips `&` / `&mut`).
    pub fn head(&self, index: &WorkspaceIndex) -> Option<TypeHead> {
        match self {
            Ty::Ref { inner, .. } => inner.head(index),
            Ty::Adt { def, .. } => Some(TypeHead::Named(index.get_def(*def).name.clone())),
            Ty::Primitive(p) => Some(TypeHead::Primitive(*p)),
            Ty::Slice(_) => Some(TypeHead::Slice),
            Ty::Array(_) => Some(TypeHead::Array),
            Ty::Tuple(elems) => Some(TypeHead::Tuple(elems.len())),
            Ty::Ptr { .. } => Some(TypeHead::Ptr),
            Ty::Fn {
                is_closure: false, ..
            } => Some(TypeHead::FnPtr),
            Ty::Opaque { bounds, .. } => bounds
                .first()
                .map(|b| TypeHead::DynTrait(index.get_def(b.trait_def).name.clone())),
            _ => None,
        }
    }

    /// Primary `DefRef` for `textDocument/typeDefinition` (stripping refs/ptrs/slices/arrays).
    pub fn primary_def(&self) -> Option<DefRef> {
        match self {
            Ty::Adt { def, .. } => Some(*def),
            Ty::Ref { inner, .. } | Ty::Ptr { inner, .. } | Ty::Slice(inner) | Ty::Array(inner) => {
                inner.primary_def()
            }
            Ty::Opaque { bounds, .. } => bounds.first().map(|b| b.trait_def),
            _ => None,
        }
    }

    /// Visit immediate child `Ty`s mutably in place.
    pub fn for_each_child_mut(&mut self, f: &mut impl FnMut(&mut Ty)) {
        match self {
            Ty::Adt { args, .. } | Ty::Tuple(args) => args.iter_mut().for_each(f),
            Ty::Ref { inner, .. } | Ty::Ptr { inner, .. } | Ty::Slice(inner) | Ty::Array(inner) => {
                f(inner)
            }
            Ty::Fn { params, ret, .. } => {
                params.iter_mut().for_each(&mut *f);
                f(ret);
            }
            Ty::Opaque { bounds, .. } | Ty::RigidParam { bounds, .. } => {
                bounds.iter_mut().for_each(|b| b.for_each_ty_mut(f));
            }
            Ty::Projection {
                self_ty,
                trait_args,
                ..
            } => {
                f(self_ty);
                trait_args.iter_mut().for_each(f);
            }
            _ => {}
        }
    }

    fn format_list(tys: &[Ty], index: &WorkspaceIndex) -> String {
        tys.iter()
            .map(|t| t.format(index))
            .collect::<Vec<_>>()
            .join(", ")
    }

    pub fn format(&self, index: &WorkspaceIndex) -> String {
        match self {
            Ty::Adt { def, args } => {
                let name = index.get_def(*def).name.as_str();
                if args.is_empty() {
                    name.to_string()
                } else {
                    format!("{name}<{}>", Self::format_list(args, index))
                }
            }
            Ty::Primitive(p) => p.as_str().to_string(),
            Ty::Ref { mutable, inner } => format!(
                "&{}{}",
                if *mutable { "mut " } else { "" },
                inner.format(index)
            ),
            Ty::Ptr { mutable, inner } => format!(
                "*{} {}",
                if *mutable { "mut" } else { "const" },
                inner.format(index)
            ),
            Ty::Slice(i) => format!("[{}]", i.format(index)),
            Ty::Array(i) => format!("[{}; _]", i.format(index)),
            Ty::Tuple(es) if es.len() == 1 => format!("({},)", es[0].format(index)),
            Ty::Tuple(es) => format!("({})", Self::format_list(es, index)),
            Ty::Fn {
                params,
                ret,
                is_closure,
            } => {
                let (p, r) = (Self::format_list(params, index), ret.format(index));
                match (*is_closure, r.as_str()) {
                    (true, _) => format!("impl Fn({p}) -> {r}"),
                    (false, "()") => format!("fn({p})"),
                    (false, _) => format!("fn({p}) -> {r}"),
                }
            }
            Ty::RigidParam { name, .. } => name.clone(),
            Ty::Opaque { is_dyn, bounds } => {
                let kw = if *is_dyn { "dyn" } else { "impl" };
                let bs: Vec<_> = bounds.iter().map(|b| b.format(index)).collect();
                format!("{kw} {}", bs.join(" + "))
            }
            Ty::Projection {
                self_ty,
                trait_def,
                assoc,
                ..
            } => format!(
                "<{} as {}>::{assoc}",
                self_ty.format(index),
                index.get_def(*trait_def).name
            ),
            Ty::Infer(_) | Ty::Unknown => "{unknown}".to_string(),
            Ty::Never => "!".to_string(),
        }
    }
}

#[derive(Debug, Clone)]
enum InferVar {
    General,
    Int,
    Float,
    Bound(Ty),
}

#[derive(Default)]
pub struct UnifyTable {
    vars: Vec<InferVar>,
    undo: Vec<(usize, InferVar)>,
}

impl UnifyTable {
    fn alloc(&mut self, var: InferVar) -> Ty {
        let id = self.vars.len() as u32;
        self.vars.push(var);
        Ty::Infer(id)
    }

    pub fn new_var(&mut self) -> Ty {
        self.alloc(InferVar::General)
    }
    pub fn new_int_var(&mut self) -> Ty {
        self.alloc(InferVar::Int)
    }
    pub fn new_float_var(&mut self) -> Ty {
        self.alloc(InferVar::Float)
    }

    fn bind(&mut self, id: u32, ty: Ty) {
        let idx = id as usize;
        let prev = std::mem::replace(&mut self.vars[idx], InferVar::Bound(ty));
        self.undo.push((idx, prev));
    }

    pub fn is_int_var(&self, ty: &Ty) -> bool {
        matches!(self.resolve_shallow(ty), Ty::Infer(id) if matches!(self.vars.get(id as usize), Some(InferVar::Int)))
    }

    pub fn resolve_shallow(&self, ty: &Ty) -> Ty {
        let mut cur = ty.clone();
        for _ in 0..32 {
            let Ty::Infer(id) = cur else { return cur };
            match self.vars.get(id as usize) {
                Some(InferVar::Bound(next)) => cur = next.clone(),
                _ => return cur,
            }
        }
        cur
    }

    /// Resolve all bound variables in place; replace unbound int -> `i32`, float -> `f64`, general -> `Unknown`.
    pub fn resolve_with_defaults_in_place(&self, ty: &mut Ty, depth: u8) {
        if depth > 24 {
            *ty = Ty::Unknown;
            return;
        }
        if matches!(ty, Ty::Infer(_)) {
            *ty = self.resolve_shallow(ty);
        }
        if let Ty::Infer(id) = *ty {
            *ty = match self.vars.get(id as usize) {
                Some(InferVar::Int) => Ty::Primitive(PrimTy::I32),
                Some(InferVar::Float) => Ty::Primitive(PrimTy::F64),
                _ => Ty::Unknown,
            };
            return;
        }
        ty.for_each_child_mut(&mut |c| self.resolve_with_defaults_in_place(c, depth + 1));
    }

    fn occurs(&self, id: u32, ty: &Ty, depth: u8) -> bool {
        if depth > 24 {
            return true;
        }
        let d = depth + 1;
        match self.resolve_shallow(ty) {
            Ty::Infer(other) => other == id,
            Ty::Adt { args, .. } | Ty::Tuple(args) => args.iter().any(|c| self.occurs(id, c, d)),
            Ty::Ref { inner, .. } | Ty::Ptr { inner, .. } | Ty::Slice(inner) | Ty::Array(inner) => {
                self.occurs(id, &inner, d)
            }
            Ty::Fn { params, ret, .. } => {
                params.iter().any(|c| self.occurs(id, c, d)) || self.occurs(id, &ret, d)
            }
            Ty::Opaque { bounds, .. } | Ty::RigidParam { bounds, .. } => bounds.iter().any(|b| {
                b.args.iter().any(|c| self.occurs(id, c, d))
                    || b.assoc_bindings.iter().any(|(_, v)| self.occurs(id, v, d))
            }),
            Ty::Projection {
                self_ty,
                trait_args,
                ..
            } => self.occurs(id, &self_ty, d) || trait_args.iter().any(|c| self.occurs(id, c, d)),
            _ => false,
        }
    }

    /// Lenient unification for local type inference (`Unknown` and `Never` unify with any type).
    pub fn unify(&mut self, a: &Ty, b: &Ty) -> bool {
        self.unify_inner(a, b, false, 0)
    }

    /// Strict unification for trait and inherent impl matching (requires concrete structure).
    fn unify_strict(&mut self, a: &Ty, b: &Ty) -> bool {
        self.unify_inner(a, b, true, 0)
    }

    fn unify_strict_all(&mut self, a: &[Ty], b: &[Ty]) -> bool {
        self.unify_slice(a, b, true, 0)
    }

    fn unify_slice(&mut self, a: &[Ty], b: &[Ty], strict: bool, depth: u8) -> bool {
        a.iter()
            .zip(b)
            .all(|(x, y)| self.unify_inner(x, y, strict, depth))
    }

    fn unify_var(&mut self, id: u32, other: Ty) -> bool {
        let v1 = self.vars.get(id as usize);
        if let Ty::Infer(id2) = other {
            match (v1, self.vars.get(id2 as usize)) {
                (_, Some(InferVar::General)) => self.bind(id2, Ty::Infer(id)),
                (Some(InferVar::General), _)
                | (Some(InferVar::Int), Some(InferVar::Int))
                | (Some(InferVar::Float), Some(InferVar::Float)) => self.bind(id, other),
                _ => return false,
            }
            return true;
        }
        let ok = match v1 {
            Some(InferVar::Int) => matches!(other, Ty::Primitive(p) if p.is_integer()),
            Some(InferVar::Float) => matches!(other, Ty::Primitive(p) if p.is_float()),
            _ => true,
        };
        if ok && !self.occurs(id, &other, 0) {
            self.bind(id, other);
        }
        ok
    }

    fn unify_inner(&mut self, a: &Ty, b: &Ty, strict: bool, depth: u8) -> bool {
        if depth > 24 {
            return false;
        }
        let (a, b) = (self.resolve_shallow(a), self.resolve_shallow(b));
        if a == b {
            return true;
        }
        let d = depth + 1;
        match (&a, &b) {
            (Ty::Unknown | Ty::Never, _) | (_, Ty::Unknown | Ty::Never) => !strict,
            (Ty::Infer(id), _) => self.unify_var(*id, b),
            (_, Ty::Infer(id)) => self.unify_var(*id, a),
            (Ty::Adt { def: d1, args: a1 }, Ty::Adt { def: d2, args: a2 }) if d1 == d2 => {
                self.unify_slice(a1, a2, strict, d)
            }
            (
                Ty::Ref {
                    mutable: m1,
                    inner: i1,
                },
                Ty::Ref {
                    mutable: m2,
                    inner: i2,
                },
            ) => (!strict || m1 == m2) && self.unify_inner(i1, i2, strict, d),
            (Ty::Ptr { inner: i1, .. }, Ty::Ptr { inner: i2, .. })
            | (Ty::Slice(i1), Ty::Slice(i2))
            | (Ty::Array(i1), Ty::Array(i2)) => self.unify_inner(i1, i2, strict, d),
            (Ty::Tuple(e1), Ty::Tuple(e2)) if e1.len() == e2.len() => {
                self.unify_slice(e1, e2, strict, d)
            }
            (
                Ty::Fn {
                    params: p1,
                    ret: r1,
                    is_closure: c1,
                },
                Ty::Fn {
                    params: p2,
                    ret: r2,
                    is_closure: c2,
                },
            ) if c1 == c2 && p1.len() == p2.len() => {
                self.unify_slice(p1, p2, strict, d) && self.unify_inner(r1, r2, strict, d)
            }
            (Ty::RigidParam { id: i1, .. }, Ty::RigidParam { id: i2, .. }) => i1 == i2,
            (
                Ty::Opaque {
                    is_dyn: d1,
                    bounds: b1,
                },
                Ty::Opaque {
                    is_dyn: d2,
                    bounds: b2,
                },
            ) if d1 == d2 => b1.first().zip(b2.first()).is_some_and(|(x, y)| {
                x.trait_def == y.trait_def && self.unify_slice(&x.args, &y.args, strict, d)
            }),
            _ => false,
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct FnSig {
    pub params: Vec<Ty>,
    pub ret: Ty,
    pub param_bounds: Vec<(Ty, TraitBound)>,
}

#[derive(Debug, Clone, Default)]
pub struct MatchedImpl {
    pub impl_ref: Option<ImplRef>,
    pub trait_args: Vec<Ty>,
    pub impl_bindings: FxHashMap<String, Ty>,
    pub assoc_bindings: Vec<(String, Ty)>,
}

#[derive(Debug, Clone)]
pub struct LowerScope {
    pub mod_id: ModId,
    pub self_ty: Option<Ty>,
    pub trait_context: Option<(DefRef, Vec<Ty>)>,
    pub params: FxHashMap<String, Ty>,
    impl_node: Option<ast::Impl>,
}

impl LowerScope {
    pub fn new(mod_id: ModId) -> Self {
        Self {
            mod_id,
            self_ty: None,
            trait_context: None,
            params: FxHashMap::default(),
            impl_node: None,
        }
    }
}

pub struct Solver<'a> {
    pub index: &'a mut WorkspaceIndex,
    pub table: UnifyTable,
    active_assoc_traits: FxHashSet<DefRef>,
    cached_traits: Option<(ModId, Vec<DefRef>)>,
}

impl<'a> Solver<'a> {
    pub fn new(index: &'a mut WorkspaceIndex) -> Self {
        Self {
            index,
            table: UnifyTable::default(),
            active_assoc_traits: FxHashSet::default(),
            cached_traits: None,
        }
    }

    fn try_scoped<R>(&mut self, f: impl FnOnce(&mut Self) -> Option<R>) -> Option<R> {
        let (undo_len, vars_len) = (self.table.undo.len(), self.table.vars.len());
        let res = f(self);
        if res.is_none() {
            while self.table.undo.len() > undo_len {
                let (idx, prev) = self.table.undo.pop().unwrap();
                self.table.vars[idx] = prev;
            }
            self.table.vars.truncate(vars_len);
        }
        res
    }

    // ---- Scope & generic parameter binding ----

    fn bind_generics(
        &mut self,
        scope: &mut LowerScope,
        node: &impl HasGenericParams,
        args: &[Ty],
        use_defaults: bool,
        depth: u8,
    ) -> Vec<Ty> {
        type_params_of(node)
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
        let bound = self
            .index
            .def_node::<ast::AnyHasGenericParams>(dref)
            .map(|n| self.bind_generics(&mut scope, &n, args, use_defaults, depth))
            .unwrap_or_default();
        (scope, bound)
    }

    fn impl_scope(
        &mut self,
        iref: ImplRef,
        bindings: Option<&FxHashMap<String, Ty>>,
    ) -> Option<(ast::Impl, LowerScope)> {
        let imp = self.index.impl_node(iref)?;
        let mut scope = LowerScope::new(self.index.impl_mod_id(iref));
        match bindings {
            Some(b) => scope.params = b.clone(),
            None => _ = self.bind_generics(&mut scope, &imp, &[], false, 0),
        }
        scope.impl_node = Some(imp.clone());
        Some((imp, scope))
    }

    fn match_trait_impl_header(
        &mut self,
        iref: ImplRef,
        trait_def: DefRef,
    ) -> Option<(ast::Impl, LowerScope, TraitBound)> {
        let (imp, scope) = self.impl_scope(iref, None)?;
        let bound = self
            .lower_trait_bound(&scope, &imp.trait_()?, 0)
            .filter(|b| b.trait_def == trait_def)?;
        Some((imp, scope, bound))
    }

    pub fn add_rigid_generics(
        &mut self,
        scope: &mut LowerScope,
        node: &impl HasGenericParams,
        next_rigid: &mut u32,
    ) -> Vec<Ty> {
        let mut names = Vec::new();
        for tp in type_params_of(node) {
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
        for (subj, tb) in self.lower_generic_bounds(scope, node) {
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

    fn lower_generic_bounds(
        &mut self,
        scope: &LowerScope,
        node: &impl HasGenericParams,
    ) -> Vec<(Ty, TraitBound)> {
        let mut out = Vec::new();
        let mut push = |this: &mut Self, subj: Ty, list: Option<ast::TypeBoundList>| {
            for b in bound_types(list) {
                if let Some(tb) = this.lower_trait_bound(scope, &b, 0) {
                    out.push((subj.clone(), tb));
                }
            }
        };
        for tp in type_params_of(node) {
            if let Some(n) = tp.name()
                && let Some(ty) = scope.params.get(strip_raw_ident(n.text())).cloned()
            {
                push(self, ty, tp.type_bound_list());
            }
        }
        for pred in node.where_clause().into_iter().flat_map(|w| w.predicates()) {
            if let Some(ty) = pred.ty() {
                let subj = self.lower_ty(scope, &ty);
                push(self, subj, pred.type_bound_list());
            }
        }
        out
    }

    // ---- Type & signature lowering ----

    pub fn lower_ty(&mut self, scope: &LowerScope, ty: &ast::Type) -> Ty {
        self.lower_ty_inner(scope, ty, 0)
    }

    pub fn lower_path(&mut self, scope: &LowerScope, path: &ast::Path) -> Ty {
        self.lower_path_inner(scope, path, 0)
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

    pub fn lower_generic_args(
        &mut self,
        scope: &LowerScope,
        gal: Option<ast::GenericArgList>,
        depth: u8,
    ) -> (Vec<Ty>, Vec<(String, Ty)>) {
        let (mut args, mut assoc) = (Vec::new(), Vec::new());
        for arg in gal.into_iter().flat_map(|g| g.generic_args()) {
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
        (args, assoc)
    }

    fn lower_opt_ty(&mut self, scope: &LowerScope, ty: Option<ast::Type>, depth: u8) -> Ty {
        ty.map_or(Ty::Unknown, |t| self.lower_ty_inner(scope, &t, depth))
    }

    pub fn lower_ret_ty(&mut self, scope: &LowerScope, ret: Option<ast::RetType>, depth: u8) -> Ty {
        ret.and_then(|r| r.ty())
            .map_or_else(Ty::unit, |t| self.lower_ty_inner(scope, &t, depth))
    }

    fn lower_def_ty(&mut self, scope: &LowerScope, dref: DefRef) -> Ty {
        self.index
            .def_ty_ast(dref)
            .map_or(Ty::Unknown, |t| self.lower_ty(scope, &t))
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
            ast::Type::RefType(rt) => self
                .lower_opt_ty(scope, rt.ty(), d)
                .ref_of(rt.mut_token().is_some()),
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
            ast::Type::FnPtrType(ft) => Ty::Fn {
                params: ft
                    .param_list()
                    .into_iter()
                    .flat_map(|pl| pl.params())
                    .filter_map(|p| Some(self.lower_ty_inner(scope, &p.ty()?, d)))
                    .collect(),
                ret: Box::new(self.lower_ret_ty(scope, ft.ret_type(), d)),
                is_closure: false,
            },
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
            return match trait_ast {
                None => self.lower_assoc_on_ty(scope, &lself, &assoc, false),
                Some(tr) => {
                    self.lower_trait_bound(scope, &tr, depth + 1)
                        .map_or(Ty::Unknown, |tb| Ty::Projection {
                            self_ty: Box::new(lself),
                            trait_def: tb.trait_def,
                            trait_args: tb.args,
                            assoc,
                        })
                }
            };
        }

        let segs = path_segments(path);
        if segs.is_empty() {
            return Ty::Unknown;
        }
        let base = if segs[0] == "Self" {
            Some((scope.self_ty.clone().unwrap_or(Ty::Unknown), true))
        } else {
            scope.params.get(&segs[0]).cloned().map(|t| (t, false))
        };
        if let Some((ty, is_self)) = base {
            return match segs.as_slice() {
                [_] => ty,
                [_, assoc] => self.lower_assoc_on_ty(scope, &ty, assoc, is_self),
                _ => Ty::Unknown,
            };
        }

        let (mut args, mut assoc_bindings) = (Vec::new(), Vec::new());
        if let Some(seg) = path.segment() {
            (args, assoc_bindings) =
                self.lower_generic_args(scope, seg.generic_arg_list(), depth + 1);
            if let Some(ppl) = seg.parenthesized_arg_list() {
                args.push(Ty::Tuple(
                    ppl.type_args()
                        .filter_map(|ta| Some(self.lower_ty_inner(scope, &ta.ty()?, depth + 1)))
                        .collect(),
                ));
                assoc_bindings.push((
                    "Output".into(),
                    self.lower_ret_ty(scope, seg.ret_type(), depth + 1),
                ));
            }
        }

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
        is_self
            .then_some(scope.trait_context.as_ref())
            .flatten()
            .and_then(|(tdef, targs)| {
                let bounds = self.expand_bound(&TraitBound::new(*tdef, targs.clone()));
                self.project_from_bounds(&resolved, bounds, assoc)
            })
            .or_else(|| {
                let bounds = self.expanded_bounds(&resolved);
                self.project_from_bounds(&resolved, bounds, assoc)
            })
            .or_else(|| {
                let imp = scope.impl_node.clone()?;
                let mut flat = scope.clone();
                flat.impl_node = None;
                let impl_bounds: Vec<_> = self
                    .lower_generic_bounds(&flat, &imp)
                    .into_iter()
                    .flat_map(|(subj, tb)| {
                        (self.table.resolve_shallow(&subj) == resolved)
                            .then(|| self.expand_bound(&tb))
                            .into_iter()
                            .flatten()
                    })
                    .collect();
                self.project_from_bounds(&resolved, impl_bounds, assoc)
            })
            .unwrap_or(Ty::Unknown)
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
        let mut scope = match (owner, &trait_context) {
            (DefOwner::Impl(impl_idx), _) => self
                .impl_scope(
                    ImplRef {
                        file_id: fn_def.file_id,
                        impl_idx,
                    },
                    impl_bindings,
                )
                .map(|(imp, mut sc)| {
                    sc.self_ty = self_ty
                        .clone()
                        .or_else(|| imp.self_ty().map(|st| self.lower_ty(&sc, &st)));
                    sc
                }),
            (_, Some((tdef, targs))) => Some(self.def_scope(*tdef, targs, false, 0).0),
            _ => None,
        }
        .unwrap_or_else(|| LowerScope::new(self.index.def_mod_id(fn_def)));
        if scope.self_ty.is_none() {
            scope.self_ty = self_ty;
        }
        scope.trait_context = trait_context;

        if kind == DefKind::Const {
            return FnSig {
                ret: self.lower_def_ty(&scope, fn_def),
                ..FnSig::default()
            };
        }
        let Some(fn_node) = self.index.def_node::<ast::Fn>(fn_def) else {
            return FnSig::default();
        };

        self.bind_generics(&mut scope, &fn_node, explicit_args, false, 0);
        let param_bounds = self.lower_generic_bounds(&scope, &fn_node);
        let params = fn_node
            .param_list()
            .into_iter()
            .flat_map(|pl| pl.params())
            .map(|p| self.lower_opt_ty(&scope, p.ty(), 0))
            .collect();
        let mut ret = self.lower_ret_ty(&scope, fn_node.ret_type(), 0);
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
        let (scope, _) = self.def_scope(adt_def, adt_args, false, 0);
        self.lower_def_ty(&scope, field_def)
    }

    pub fn def_type(&mut self, def_ref: DefRef) -> Ty {
        self.lower_def_ty(&LowerScope::new(self.index.def_mod_id(def_ref)), def_ref)
    }

    // ---- Trait, projection & method solving ----

    fn expanded_bounds(&mut self, ty: &Ty) -> Vec<TraitBound> {
        ty.bounds()
            .to_vec()
            .into_iter()
            .flat_map(|b| self.expand_bound(&b))
            .collect()
    }

    fn expand_bound(&mut self, root: &TraitBound) -> Vec<TraitBound> {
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
            let (scope, _) = self.def_scope(cur_def, &cur_args, false, 0);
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
            Ty::Primitive(_) | Ty::Ptr { .. } => _ = self.index.ensure_external_crate("core"),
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

        for cand in self.expanded_bounds(&self_ty) {
            if cand.trait_def == trait_def
                && let Some(m) = self.try_scoped(|s| {
                    s.table
                        .unify_strict_all(trait_args, &cand.args)
                        .then(|| MatchedImpl {
                            trait_args: cand.args,
                            assoc_bindings: cand.assoc_bindings,
                            ..Default::default()
                        })
                })
            {
                return Some(m);
            }
        }

        if let Ty::Fn { params, ret, .. } = &self_ty
            && core_fn_traits(self.index).contains(&Some(trait_def))
            && let Some(m) = self.try_scoped(|s| {
                let tuple = Ty::Tuple(params.clone());
                trait_args
                    .first()
                    .is_none_or(|w| s.table.unify_strict(w, &tuple))
                    .then(|| MatchedImpl {
                        trait_args: vec![tuple],
                        assoc_bindings: vec![("Output".into(), (**ret).clone())],
                        ..Default::default()
                    })
            })
        {
            return Some(m);
        }

        if let Ty::Adt { def, .. } = &self_ty
            && self.matches_derive(*def, trait_def)
        {
            return Some(MatchedImpl {
                trait_args: trait_args.to_vec(),
                ..Default::default()
            });
        }

        let trait_name = self.index.get_def(trait_def).name.clone();
        let impls: Vec<_> = [self_ty.head(self.index), Some(TypeHead::Blanket)]
            .into_iter()
            .flatten()
            .flat_map(|h| {
                self.index
                    .impls_by_head
                    .get(&h)
                    .into_iter()
                    .flatten()
                    .copied()
            })
            .collect();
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
            if let Some(m) = self.try_scoped(|s| {
                let (imp, scope, bound) = s.match_trait_impl_header(iref, trait_def)?;
                let lowered_self = s.lower_ty(&scope, &imp.self_ty()?);
                (s.table.unify_strict(&lowered_self, &self_ty)
                    && s.table.unify_strict_all(trait_args, &bound.args)
                    && s.check_impl_bounds(&scope, &imp, depth + 1))
                .then_some(MatchedImpl {
                    impl_ref: Some(iref),
                    trait_args: bound.args,
                    impl_bindings: scope.params,
                    assoc_bindings: bound.assoc_bindings,
                })
            }) {
                return Some(m);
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

    fn check_impl_bounds(&mut self, scope: &LowerScope, imp: &ast::Impl, depth: u8) -> bool {
        if depth > 8 {
            return true;
        }
        for (subject, tb) in self.lower_generic_bounds(scope, imp) {
            let resolved = self.table.resolve_shallow(&subject);
            if matches!(resolved, Ty::Infer(_) | Ty::Unknown)
                || is_builtin_marker_trait(self.index, tb.trait_def)
            {
                continue;
            }
            let mut norm_args = tb.args.clone();
            norm_args
                .iter_mut()
                .for_each(|t| self.normalize_in_place(t, depth + 1));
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
            for iref in self
                .index
                .trait_impls(&self.index.get_def(owner_trait).name)
            {
                let Some(assoc_ast) = impl_assoc_ty_ast(self.index, iref, &assoc_name) else {
                    continue;
                };
                if want_name
                    .as_ref()
                    .is_some_and(|wn| !assoc_ast.syntax().text().to_string().contains(wn.as_str()))
                {
                    continue;
                }
                if let Some(m) = self.try_scoped(|s| {
                    let (imp, imp_scope, imp_tb) = s.match_trait_impl_header(iref, owner_trait)?;
                    let la = s.lower_ty(&imp_scope, &assoc_ast);
                    if !s.table.unify_strict(&la, self_ty) {
                        return None;
                    }
                    let tr_node = s.index.def_node::<ast::Trait>(owner_trait)?;
                    let (mut tr_scope, _) = s.def_scope(owner_trait, &imp_tb.args, false, 0);
                    tr_scope.self_ty = Some(s.lower_ty(&imp_scope, &imp.self_ty()?));
                    tr_scope.trait_context = Some((owner_trait, imp_tb.args));
                    let mut resolved = trait_assoc_bound_lists(&tr_node)
                        .into_iter()
                        .filter(|(n, _)| n == &assoc_name)
                        .flat_map(|(_, bl)| bound_types(Some(bl)))
                        .filter_map(|t| s.lower_trait_bound(&tr_scope, &t, 0))
                        .find(|b| b.trait_def == trait_def)?;
                    resolved.for_each_ty_mut(&mut |t| s.normalize_in_place(t, depth + 1));
                    s.table
                        .unify_strict_all(trait_args, &resolved.args)
                        .then_some(MatchedImpl {
                            trait_args: resolved.args,
                            assoc_bindings: resolved.assoc_bindings,
                            ..Default::default()
                        })
                }) {
                    return Some(m);
                }
            }
        }
        None
    }

    pub fn normalize(&mut self, ty: &Ty, depth: u8) -> Ty {
        let mut out = ty.clone();
        self.normalize_in_place(&mut out, depth);
        out
    }

    pub fn normalize_in_place(&mut self, ty: &mut Ty, depth: u8) {
        if matches!(ty, Ty::Infer(_)) {
            *ty = self.table.resolve_shallow(ty);
        }
        if depth > 10 {
            return;
        }
        if let Ty::Projection {
            self_ty,
            trait_def,
            trait_args,
            assoc,
        } = ty
        {
            self.normalize_in_place(self_ty, depth + 1);
            trait_args
                .iter_mut()
                .for_each(|t| self.normalize_in_place(t, depth + 1));
            let (td, asc) = (*trait_def, assoc.clone());
            if let Some(matched) = self.find_trait_impl(self_ty, td, trait_args, depth + 1) {
                if let Some((_, v)) = matched.assoc_bindings.iter().find(|(k, _)| k == &asc) {
                    *ty = v.clone();
                    self.normalize_in_place(ty, depth + 1);
                    return;
                }
                if let Some(iref) = matched.impl_ref
                    && let Some(rhs_ast) = impl_assoc_ty_ast(self.index, iref, &asc)
                    && let Some((_, mut scope)) =
                        self.impl_scope(iref, Some(&matched.impl_bindings))
                {
                    scope.self_ty = Some((**self_ty).clone());
                    *ty = self.lower_ty(&scope, &rhs_ast);
                    self.normalize_in_place(ty, depth + 1);
                    return;
                }
            }
            return;
        }
        ty.for_each_child_mut(&mut |child| self.normalize_in_place(child, depth));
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
            if !target.is_unresolved() {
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
    ) -> Option<(DefRef, FnSig)> {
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
            if let Some(r) = self.find_inherent_method(step, name, turbofish, require_self) {
                return Some(r);
            }
            for tb in self.expanded_bounds(step) {
                if let Some(mdef) = find_assoc_fn(
                    self.index,
                    self.index.children_of(tb.trait_def),
                    name,
                    require_self,
                ) {
                    return Some(self.build_assoc_fn(
                        mdef,
                        step,
                        None,
                        Some((tb.trait_def, tb.args)),
                        turbofish,
                        require_self,
                    ));
                }
            }
        }

        if self
            .cached_traits
            .as_ref()
            .is_none_or(|(m, _)| m != cur_mod)
        {
            let mut seen = FxHashSet::default();
            let traits = in_scope_traits(self.index, cur_mod)
                .into_iter()
                .flat_map(|tdef| self.expand_bound(&TraitBound::new(tdef, Vec::new())))
                .map(|b| b.trait_def)
                .filter(|&d| seen.insert(d))
                .collect();
            self.cached_traits = Some((cur_mod.clone(), traits));
        }
        let matching: Vec<(DefRef, DefRef)> = self
            .cached_traits
            .as_ref()
            .unwrap()
            .1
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
        let mods: &[Option<bool>] = if require_self {
            &[None, Some(false), Some(true)]
        } else {
            &[None]
        };
        for step in &steps {
            for &m in mods {
                let recv = step.clone().maybe_ref(m);
                for &(trait_def, trait_method) in &matching {
                    let Some(matched) = self.find_trait_impl(&recv, trait_def, &[], 0) else {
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
                    return Some(self.build_assoc_fn(
                        resolved_def,
                        &recv,
                        (resolved_def != trait_method).then_some(&matched.impl_bindings),
                        Some((trait_def, matched.trait_args)),
                        turbofish,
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
    ) -> Option<(DefRef, FnSig)> {
        if matches!(step, Ty::Ref { .. }) {
            return None;
        }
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
            if let Some(res) = self.try_scoped(|s| {
                let (imp, scope) = s.impl_scope(iref, None)?;
                let lowered_self = s.lower_ty(&scope, &imp.self_ty()?);
                s.table.unify_strict(&lowered_self, step).then(|| {
                    s.build_assoc_fn(
                        mdef,
                        step,
                        Some(&scope.params),
                        None,
                        turbofish,
                        require_self,
                    )
                })
            }) {
                return Some(res);
            }
        }
        None
    }

    fn build_assoc_fn(
        &mut self,
        def: DefRef,
        recv: &Ty,
        impl_bindings: Option<&FxHashMap<String, Ty>>,
        trait_context: Option<(DefRef, Vec<Ty>)>,
        turbofish: &[Ty],
        require_self: bool,
    ) -> (DefRef, FnSig) {
        let mut sig = self.fn_signature(
            def,
            Some(recv.clone()),
            impl_bindings,
            trait_context,
            turbofish,
        );
        if !require_self && self.index.get_def(def).has_self {
            sig.params.insert(0, recv.clone());
        }
        sig.params
            .iter_mut()
            .for_each(|t| self.normalize_in_place(t, 0));
        self.normalize_in_place(&mut sig.ret, 0);
        for (s, b) in &mut sig.param_bounds {
            self.normalize_in_place(s, 0);
            b.for_each_ty_mut(&mut |t| self.normalize_in_place(t, 0));
        }
        (def, sig)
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

fn bound_types(list: Option<ast::TypeBoundList>) -> Vec<ast::Type> {
    list.into_iter()
        .flat_map(|l| l.bounds())
        .filter(|b| b.question_mark_token().is_none())
        .filter_map(|b| b.ty())
        .collect()
}

fn split_qualified_path(path: &ast::Path) -> Option<(ast::Type, Option<ast::Type>, String)> {
    let assoc = strip_raw_ident(path.segment()?.name_ref()?.text()).to_string();
    let ta = path.qualifiers().find_map(|p| p.segment()?.type_anchor())?;
    let mut tys = ta.syntax().children().filter_map(ast::Type::cast);
    Some((tys.next()?, tys.next(), assoc))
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
