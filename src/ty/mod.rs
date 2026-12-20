pub mod infer;

use ra_ap_syntax::ast::{self, HasAttrs, HasGenericArgs, HasGenericParams, HasName, HasTypeBounds};
use ra_ap_syntax::{AstNode, SmolStr, SyntaxKind};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::index::{DefRef, ImplRef, ModId, WorkspaceIndex};
use crate::parse::{
    DefKind, DefOwner, ImplTarget, PrimitiveType, extract_derive_paths, path_segments,
    strip_raw_prefix, trait_associated_type_bounds, type_params_of,
};
use crate::resolve::{
    BlockScope, Namespace, ResolvedItem, block_scopes_at, core_trait, in_scope_traits, resolve_path,
};

pub use infer::{BodyTypes, infer_body};

pub fn core_fn_traits(index: &mut WorkspaceIndex) -> [Option<DefRef>; 3] {
    ["FnOnce", "FnMut", "Fn"].map(|n| core_trait(index, n))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraitBound {
    pub trait_def: DefRef,
    pub args: Vec<Type>,
    pub associated_type_bindings: Vec<(String, Type)>,
}

impl TraitBound {
    pub fn new(trait_def: DefRef, args: Vec<Type>) -> Self {
        Self {
            trait_def,
            args,
            associated_type_bindings: Vec::new(),
        }
    }

    pub fn visit_types_mut(&mut self, f: &mut impl FnMut(&mut Type)) {
        self.args.iter_mut().for_each(&mut *f);
        self.associated_type_bindings
            .iter_mut()
            .for_each(|(_, v)| f(v));
    }

    pub fn format(&self, index: &WorkspaceIndex) -> String {
        let name = index.get_def(self.trait_def).name.as_str();
        let items: Vec<_> = self
            .args
            .iter()
            .map(|a| a.format(index))
            .chain(
                self.associated_type_bindings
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
pub enum Type {
    Named {
        def: DefRef,
        args: Vec<Type>,
    },
    Primitive(PrimitiveType),
    Ref {
        mutable: bool,
        inner: Box<Type>,
    },
    Ptr {
        mutable: bool,
        inner: Box<Type>,
    },
    Slice(Box<Type>),
    Array(Box<Type>),
    Tuple(Vec<Type>),
    Fn {
        params: Vec<Type>,
        ret: Box<Type>,
        is_closure: bool,
    },
    GenericParam {
        id: u32,
        name: String,
        bounds: Vec<TraitBound>,
    },
    TraitBounds {
        is_dyn: bool,
        bounds: Vec<TraitBound>,
    },
    Associated {
        self_type: Box<Type>,
        trait_def: DefRef,
        trait_args: Vec<Type>,
        name: String,
        args: Vec<Type>,
    },
    InferVar(u32),
    Never,
    #[default]
    Unknown,
}

impl Type {
    pub fn unit() -> Self {
        Type::Tuple(Vec::new())
    }
    pub fn wrap_ref(self, mutable: bool) -> Self {
        Type::Ref {
            mutable,
            inner: Box::new(self),
        }
    }
    pub fn wrap_opt_ref(self, mutable: Option<bool>) -> Self {
        match mutable {
            Some(m) => self.wrap_ref(m),
            None => self,
        }
    }
    pub fn is_unknown(&self) -> bool {
        matches!(self, Type::Unknown)
    }
    pub fn is_unresolved(&self) -> bool {
        matches!(self, Type::Unknown | Type::InferVar(_) | Type::Never)
    }

    pub fn strip_refs(&self) -> &Type {
        let mut cur = self;
        while let Type::Ref { inner, .. } = cur {
            cur = inner;
        }
        cur
    }

    pub fn bounds(&self) -> &[TraitBound] {
        match self {
            Type::GenericParam { bounds, .. } | Type::TraitBounds { bounds, .. } => bounds,
            _ => &[],
        }
    }

    /// Outermost `ImplTarget` key matching `WorkspaceIndex::impls_by_target`, stripping `&` and `&mut`.
    pub fn impl_target(&self, index: &WorkspaceIndex) -> Option<ImplTarget> {
        match self {
            Type::Ref { inner, .. } => inner.impl_target(index),
            Type::Named { def, .. } => Some(ImplTarget::Named(index.get_def(*def).name.clone())),
            Type::Primitive(p) => Some(ImplTarget::Primitive(*p)),
            Type::Slice(_) => Some(ImplTarget::Slice),
            Type::Array(_) => Some(ImplTarget::Array),
            Type::Tuple(elems) => Some(ImplTarget::Tuple(elems.len())),
            Type::Ptr { .. } => Some(ImplTarget::Ptr),
            Type::Fn {
                is_closure: false, ..
            } => Some(ImplTarget::FnPtr),
            Type::TraitBounds { bounds, .. } => bounds
                .first()
                .map(|b| ImplTarget::DynTrait(index.get_def(b.trait_def).name.clone())),
            _ => None,
        }
    }

    /// Definition backing this type for `textDocument/typeDefinition`, unwrapping references, pointers, slices, and arrays.
    pub fn definition(&self) -> Option<DefRef> {
        match self {
            Type::Named { def, .. } => Some(*def),
            Type::Ref { inner, .. }
            | Type::Ptr { inner, .. }
            | Type::Slice(inner)
            | Type::Array(inner) => inner.definition(),
            Type::TraitBounds { bounds, .. } => bounds.first().map(|b| b.trait_def),
            _ => None,
        }
    }

    /// Return `true` if `f` returns `true` for any direct child `Type` inside `self`.
    fn any_nested_type(&self, f: &mut impl FnMut(&Type) -> bool) -> bool {
        match self {
            Type::Named { args, .. } | Type::Tuple(args) => args.iter().any(f),
            Type::Ref { inner, .. }
            | Type::Ptr { inner, .. }
            | Type::Slice(inner)
            | Type::Array(inner) => f(inner),
            Type::Fn { params, ret, .. } => params.iter().any(&mut *f) || f(ret),
            Type::TraitBounds { bounds, .. } | Type::GenericParam { bounds, .. } => {
                bounds.iter().any(|b| {
                    b.args.iter().any(&mut *f)
                        || b.associated_type_bindings.iter().any(|(_, v)| f(v))
                })
            }
            Type::Associated {
                self_type,
                trait_args,
                args,
                ..
            } => f(self_type) || trait_args.iter().any(&mut *f) || args.iter().any(f),
            _ => false,
        }
    }

    /// Call `f` on each direct child `Type` inside `self`.
    pub fn visit_nested_types_mut(&mut self, f: &mut impl FnMut(&mut Type)) {
        match self {
            Type::Named { args, .. } | Type::Tuple(args) => args.iter_mut().for_each(f),
            Type::Ref { inner, .. }
            | Type::Ptr { inner, .. }
            | Type::Slice(inner)
            | Type::Array(inner) => f(inner),
            Type::Fn { params, ret, .. } => {
                params.iter_mut().for_each(&mut *f);
                f(ret);
            }
            Type::TraitBounds { bounds, .. } | Type::GenericParam { bounds, .. } => {
                bounds.iter_mut().for_each(|b| b.visit_types_mut(f));
            }
            Type::Associated {
                self_type,
                trait_args,
                args,
                ..
            } => {
                f(self_type);
                trait_args.iter_mut().for_each(&mut *f);
                args.iter_mut().for_each(f);
            }
            _ => {}
        }
    }

    fn format_list(tys: &[Type], index: &WorkspaceIndex) -> String {
        tys.iter()
            .map(|t| t.format(index))
            .collect::<Vec<_>>()
            .join(", ")
    }

    pub fn format(&self, index: &WorkspaceIndex) -> String {
        match self {
            Type::Named { def, args } => {
                let name = index.get_def(*def).name.as_str();
                if args.is_empty() {
                    name.to_string()
                } else {
                    format!("{name}<{}>", Self::format_list(args, index))
                }
            }
            Type::Primitive(p) => p.as_str().to_string(),
            Type::Ref { mutable, inner } => format!(
                "&{}{}",
                if *mutable { "mut " } else { "" },
                inner.format(index)
            ),
            Type::Ptr { mutable, inner } => format!(
                "*{} {}",
                if *mutable { "mut" } else { "const" },
                inner.format(index)
            ),
            Type::Slice(i) => format!("[{}]", i.format(index)),
            Type::Array(i) => format!("[{}; _]", i.format(index)),
            Type::Tuple(es) if es.len() == 1 => format!("({},)", es[0].format(index)),
            Type::Tuple(es) => format!("({})", Self::format_list(es, index)),
            Type::Fn {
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
            Type::GenericParam { name, .. } => name.clone(),
            Type::TraitBounds { is_dyn, bounds } => {
                let kw = if *is_dyn { "dyn" } else { "impl" };
                let bs: Vec<_> = bounds.iter().map(|b| b.format(index)).collect();
                format!("{kw} {}", bs.join(" + "))
            }
            Type::Associated {
                self_type,
                trait_def,
                name,
                args,
                ..
            } => {
                let suffix = if args.is_empty() {
                    String::new()
                } else {
                    format!("<{}>", Self::format_list(args, index))
                };
                format!(
                    "<{} as {}>::{name}{suffix}",
                    self_type.format(index),
                    index.get_def(*trait_def).name
                )
            }
            Type::InferVar(_) | Type::Unknown => "{unknown}".to_string(),
            Type::Never => "!".to_string(),
        }
    }
}

#[derive(Debug, Clone)]
enum VarBinding {
    Unbound,
    Int,
    Float,
    Bound(Type),
}

#[derive(Default)]
pub struct UnifyTable {
    vars: Vec<VarBinding>,
    undo: Vec<(usize, VarBinding)>,
}

impl UnifyTable {
    fn alloc(&mut self, var: VarBinding) -> Type {
        let id = self.vars.len() as u32;
        self.vars.push(var);
        Type::InferVar(id)
    }

    pub fn new_var(&mut self) -> Type {
        self.alloc(VarBinding::Unbound)
    }
    pub fn new_int_var(&mut self) -> Type {
        self.alloc(VarBinding::Int)
    }
    pub fn new_float_var(&mut self) -> Type {
        self.alloc(VarBinding::Float)
    }

    fn bind(&mut self, id: u32, ty: Type) {
        let idx = id as usize;
        let prev = std::mem::replace(&mut self.vars[idx], VarBinding::Bound(ty));
        self.undo.push((idx, prev));
    }

    pub fn is_int_var(&self, ty: &Type) -> bool {
        matches!(self.follow_bindings_ref(ty), Type::InferVar(id) if matches!(self.vars.get(*id as usize), Some(VarBinding::Int)))
    }

    pub fn is_numeric(&self, ty: &Type) -> bool {
        match self.follow_bindings_ref(ty) {
            Type::Primitive(_) => true,
            Type::InferVar(id) => matches!(
                self.vars.get(*id as usize),
                Some(VarBinding::Int | VarBinding::Float)
            ),
            _ => false,
        }
    }

    pub fn follow_bindings_ref<'a>(&'a self, mut cur: &'a Type) -> &'a Type {
        for _ in 0..32 {
            let Type::InferVar(id) = cur else { return cur };
            match self.vars.get(*id as usize) {
                Some(VarBinding::Bound(next)) => cur = next,
                _ => return cur,
            }
        }
        cur
    }

    pub fn follow_bindings(&self, ty: &Type) -> Type {
        self.follow_bindings_ref(ty).clone()
    }

    /// Replace bound inference variables in place. Unbound integer variables default to `i32`, float variables to `f64`, and unconstrained variables to `Unknown`.
    pub fn replace_vars_with_defaults(&self, ty: &mut Type, depth: u8) {
        if depth > 24 {
            *ty = Type::Unknown;
            return;
        }
        if matches!(ty, Type::InferVar(_)) {
            *ty = self.follow_bindings(ty);
        }
        if let Type::InferVar(id) = *ty {
            *ty = match self.vars.get(id as usize) {
                Some(VarBinding::Int) => Type::Primitive(PrimitiveType::I32),
                Some(VarBinding::Float) => Type::Primitive(PrimitiveType::F64),
                _ => Type::Unknown,
            };
            return;
        }
        ty.visit_nested_types_mut(&mut |c| self.replace_vars_with_defaults(c, depth + 1));
    }

    fn occurs(&self, id: u32, ty: &Type, depth: u8) -> bool {
        if depth > 24 {
            return true;
        }
        match self.follow_bindings_ref(ty) {
            Type::InferVar(other) => *other == id,
            other => other.any_nested_type(&mut |c| self.occurs(id, c, depth + 1)),
        }
    }

    /// Unify two types for local type inference. `Unknown` and `Never` unify with any type.
    pub fn unify(&mut self, a: &Type, b: &Type) -> bool {
        self.unify_inner(a, b, false, 0)
    }

    /// Match two types for impl selection, requiring concrete structure and matching reference mutability.
    fn match_concrete(&mut self, a: &Type, b: &Type) -> bool {
        self.unify_inner(a, b, true, 0)
    }

    fn match_concrete_slice(&mut self, a: &[Type], b: &[Type]) -> bool {
        self.unify_slice(a, b, true, 0)
    }

    fn unify_slice(
        &mut self,
        a: &[Type],
        b: &[Type],
        require_exact_match: bool,
        depth: u8,
    ) -> bool {
        a.iter()
            .zip(b)
            .all(|(x, y)| self.unify_inner(x, y, require_exact_match, depth))
    }

    fn unify_var(&mut self, id: u32, other: Type) -> bool {
        let v1 = self.vars.get(id as usize);
        if let Type::InferVar(id2) = other {
            match (v1, self.vars.get(id2 as usize)) {
                (_, Some(VarBinding::Unbound)) => self.bind(id2, Type::InferVar(id)),
                (Some(VarBinding::Unbound), _)
                | (Some(VarBinding::Int), Some(VarBinding::Int))
                | (Some(VarBinding::Float), Some(VarBinding::Float)) => self.bind(id, other),
                _ => return false,
            }
            return true;
        }
        let ok = match v1 {
            Some(VarBinding::Int) => matches!(other, Type::Primitive(p) if p.is_integer()),
            Some(VarBinding::Float) => matches!(other, Type::Primitive(p) if p.is_float()),
            _ => true,
        };
        if ok && !self.occurs(id, &other, 0) {
            self.bind(id, other);
        }
        ok
    }

    fn unify_inner(&mut self, a: &Type, b: &Type, require_exact_match: bool, depth: u8) -> bool {
        if depth > 24 {
            return false;
        }
        let (a, b) = (self.follow_bindings(a), self.follow_bindings(b));
        if a == b {
            return true;
        }
        let d = depth + 1;
        match (&a, &b) {
            (Type::Unknown | Type::Never, _) | (_, Type::Unknown | Type::Never) => {
                !require_exact_match
            }
            (Type::InferVar(id), _) => self.unify_var(*id, b),
            (_, Type::InferVar(id)) => self.unify_var(*id, a),
            (Type::Named { def: d1, args: a1 }, Type::Named { def: d2, args: a2 }) if d1 == d2 => {
                self.unify_slice(a1, a2, require_exact_match, d)
            }
            (
                Type::Ref {
                    mutable: m1,
                    inner: i1,
                },
                Type::Ref {
                    mutable: m2,
                    inner: i2,
                },
            ) => {
                (!require_exact_match || m1 == m2)
                    && self.unify_inner(i1, i2, require_exact_match, d)
            }
            (Type::Ptr { inner: i1, .. }, Type::Ptr { inner: i2, .. })
            | (Type::Slice(i1), Type::Slice(i2))
            | (Type::Array(i1), Type::Array(i2)) => {
                self.unify_inner(i1, i2, require_exact_match, d)
            }
            (Type::Tuple(e1), Type::Tuple(e2)) if e1.len() == e2.len() => {
                self.unify_slice(e1, e2, require_exact_match, d)
            }
            (
                Type::Fn {
                    params: p1,
                    ret: r1,
                    is_closure: c1,
                },
                Type::Fn {
                    params: p2,
                    ret: r2,
                    is_closure: c2,
                },
            ) if c1 == c2 && p1.len() == p2.len() => {
                self.unify_slice(p1, p2, require_exact_match, d)
                    && self.unify_inner(r1, r2, require_exact_match, d)
            }
            (Type::GenericParam { id: i1, .. }, Type::GenericParam { id: i2, .. }) => i1 == i2,
            (
                Type::TraitBounds {
                    is_dyn: d1,
                    bounds: b1,
                },
                Type::TraitBounds {
                    is_dyn: d2,
                    bounds: b2,
                },
            ) if d1 == d2 => b1.first().zip(b2.first()).is_some_and(|(x, y)| {
                x.trait_def == y.trait_def
                    && self.unify_slice(&x.args, &y.args, require_exact_match, d)
                    && x.associated_type_bindings.iter().all(|(k, v1)| {
                        y.associated_type_bindings
                            .iter()
                            .find(|(ky, _)| ky == k)
                            .is_none_or(|(_, v2)| self.unify_inner(v1, v2, require_exact_match, d))
                    })
            }),
            (
                Type::Associated {
                    self_type: s1,
                    trait_def: t1,
                    trait_args: ta1,
                    name: n1,
                    args: a1,
                },
                Type::Associated {
                    self_type: s2,
                    trait_def: t2,
                    trait_args: ta2,
                    name: n2,
                    args: a2,
                },
            ) if t1 == t2 && n1 == n2 => {
                self.unify_inner(s1, s2, require_exact_match, d)
                    && self.unify_slice(ta1, ta2, require_exact_match, d)
                    && self.unify_slice(a1, a2, require_exact_match, d)
            }
            _ => false,
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct FnSignature {
    pub params: Vec<Type>,
    pub ret: Type,
    pub param_bounds: Vec<(Type, TraitBound)>,
}

#[derive(Debug, Clone, Default)]
pub struct MatchedImpl {
    pub impl_ref: Option<ImplRef>,
    pub trait_args: Vec<Type>,
    pub impl_bindings: FxHashMap<String, Type>,
    pub associated_type_bindings: Vec<(String, Type)>,
}

#[derive(Debug, Clone)]
pub enum AssociatedFnLookup {
    Resolved(DefRef, FnSignature),
    /// A generic trait or multiple trait bounds may apply; re-call with `call_hint`
    /// (`(arg_types, expected_return)`) so the trait's type arguments can be inferred first.
    NeedsCallHint,
}

#[derive(Debug, Clone)]
pub struct TypeScope {
    pub mod_id: ModId,
    pub self_type: Option<Type>,
    pub trait_context: Option<(DefRef, Vec<Type>)>,
    pub params: FxHashMap<String, Type>,
    pub param_bounds: Vec<(Type, TraitBound)>,
    pub local_scopes: Vec<BlockScope>,
    impl_node: Option<ast::Impl>,
}

impl TypeScope {
    pub fn new(mod_id: ModId) -> Self {
        Self {
            mod_id,
            self_type: None,
            trait_context: None,
            params: FxHashMap::default(),
            param_bounds: Vec::new(),
            local_scopes: Vec::new(),
            impl_node: None,
        }
    }
}

pub struct Solver<'a> {
    pub index: &'a mut WorkspaceIndex,
    pub table: UnifyTable,
    resolving_associated_type_traits: FxHashSet<DefRef>,
    in_scope_traits_cache: Option<(ModId, Vec<DefRef>)>,
    trait_search_depth: u32,
    trait_search_budget: u32,
}

impl<'a> Solver<'a> {
    pub fn new(index: &'a mut WorkspaceIndex) -> Self {
        Self {
            index,
            table: UnifyTable::default(),
            resolving_associated_type_traits: FxHashSet::default(),
            in_scope_traits_cache: None,
            trait_search_depth: 0,
            trait_search_budget: 256,
        }
    }

    fn snapshot(&self) -> (usize, usize) {
        (self.table.undo.len(), self.table.vars.len())
    }

    fn rollback(&mut self, undo_len: usize, vars_len: usize) {
        while self.table.undo.len() > undo_len {
            let (idx, prev) = self.table.undo.pop().unwrap();
            self.table.vars[idx] = prev;
        }
        self.table.vars.truncate(vars_len);
    }

    fn with_rollback<R>(&mut self, f: impl FnOnce(&mut Self) -> Option<R>) -> Option<R> {
        let (undo_len, vars_len) = self.snapshot();
        let res = f(self);
        if res.is_none() {
            self.rollback(undo_len, vars_len);
        }
        res
    }

    /// Unify `expected` and `actual`, falling back to deref / array-to-slice coercion
    /// (`&String -> &str`, `&Vec<T> -> &[T]`, `&[T; N] -> &[T]`, `&SmartPtr<T> -> &T`, `&&T -> &T`).
    pub fn coerce_unify(&mut self, expected: &Type, actual: &Type) -> bool {
        if self.table.unify(expected, actual) {
            return true;
        }
        let exp = self.table.follow_bindings(expected);
        let act = self.table.follow_bindings(actual);
        if let (
            Type::Ref {
                inner: exp_inner, ..
            },
            Type::Ref {
                inner: act_inner, ..
            },
        ) = (exp, act)
        {
            for step in self.autoderef_chain(&act_inner).into_iter().skip(1) {
                if self.table.unify(&exp_inner, &step) {
                    return true;
                }
            }
        }
        false
    }

    // ---- Scope & generic parameter binding ----

    fn bind_generics(
        &mut self,
        scope: &mut TypeScope,
        node: &impl HasGenericParams,
        args: &[Type],
        use_defaults: bool,
        depth: u8,
    ) -> Vec<Type> {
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
                            .map(|dt| self.type_from_syntax_inner(scope, &dt, depth))
                    })
                    .unwrap_or_else(|| self.table.new_var());
                if let Some(n) = tp.name() {
                    scope
                        .params
                        .insert(strip_raw_prefix(n.text()).to_string(), arg_ty.clone());
                }
                arg_ty
            })
            .collect()
    }

    pub fn def_scope(
        &mut self,
        dref: DefRef,
        args: &[Type],
        use_defaults: bool,
        depth: u8,
    ) -> (TypeScope, Vec<Type>) {
        let mut scope = TypeScope::new(self.index.def_mod_id(dref));
        if self.index.get_def(dref).owner == DefOwner::Local
            && let Some(node) = self
                .index
                .syntax_at(dref.file_id, self.index.get_def(dref).range)
        {
            scope.local_scopes = block_scopes_at(self.index, dref.file_id, &node);
        }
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
        bindings: Option<&FxHashMap<String, Type>>,
    ) -> Option<(ast::Impl, TypeScope)> {
        let imp = self.index.impl_node(iref)?;
        let mut scope = TypeScope::new(self.index.impl_mod_id(iref));
        if imp
            .syntax()
            .parent()
            .is_some_and(|p| p.kind() == SyntaxKind::STMT_LIST)
        {
            scope.local_scopes = block_scopes_at(self.index, iref.file_id, imp.syntax());
        }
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
    ) -> Option<(ast::Impl, TypeScope, TraitBound)> {
        let (imp, scope) = self.impl_scope(iref, None)?;
        let bound = self
            .trait_bound_from_syntax(&scope, &imp.trait_()?, 0)
            .filter(|b| b.trait_def == trait_def)?;
        Some((imp, scope, bound))
    }

    pub fn add_generic_params(
        &mut self,
        scope: &mut TypeScope,
        node: &impl HasGenericParams,
        next_rigid: &mut u32,
    ) -> Vec<Type> {
        let mut names = Vec::new();
        for tp in type_params_of(node) {
            if let Some(n) = tp.name() {
                let name = strip_raw_prefix(n.text()).to_string();
                let id = *next_rigid;
                *next_rigid += 1;
                scope.params.insert(
                    name.clone(),
                    Type::GenericParam {
                        id,
                        name: name.clone(),
                        bounds: Vec::new(),
                    },
                );
                names.push(name);
            }
        }
        for (subj, tb) in self.generic_bounds_from_syntax(scope, node) {
            if let Type::GenericParam { name, .. } = subj
                && let Some(Type::GenericParam { bounds, .. }) = scope.params.get_mut(&name)
            {
                bounds.push(tb);
            }
        }
        names
            .iter()
            .filter_map(|n| scope.params.get(n).cloned())
            .collect()
    }

    fn generic_bounds_from_syntax(
        &mut self,
        scope: &TypeScope,
        node: &impl HasGenericParams,
    ) -> Vec<(Type, TraitBound)> {
        let mut out = Vec::new();
        let mut push = |this: &mut Self, subj: Type, list: Option<ast::TypeBoundList>| {
            for b in bound_types(list) {
                if let Some(tb) = this.trait_bound_from_syntax(scope, &b, 0) {
                    out.push((subj.clone(), tb));
                }
            }
        };
        for tp in type_params_of(node) {
            if let Some(n) = tp.name()
                && let Some(ty) = scope.params.get(strip_raw_prefix(n.text())).cloned()
            {
                push(self, ty, tp.type_bound_list());
            }
        }
        for pred in node.where_clause().into_iter().flat_map(|w| w.predicates()) {
            if let Some(ty) = pred.ty() {
                let subj = self.type_from_syntax(scope, &ty);
                push(self, subj, pred.type_bound_list());
            }
        }
        out
    }

    // ---- Syntax type & signature resolution ----

    pub fn type_from_syntax(&mut self, scope: &TypeScope, ty: &ast::Type) -> Type {
        self.type_from_syntax_inner(scope, ty, 0)
    }

    pub fn path_type_from_syntax(&mut self, scope: &TypeScope, path: &ast::Path) -> Type {
        self.path_type_from_syntax_inner(scope, path, 0)
    }

    pub fn trait_bound_from_syntax(
        &mut self,
        scope: &TypeScope,
        ty: &ast::Type,
        depth: u8,
    ) -> Option<TraitBound> {
        match self.type_from_syntax_inner(scope, ty, depth) {
            Type::TraitBounds { bounds, .. } => bounds.into_iter().next(),
            _ => None,
        }
    }

    pub fn generic_args_from_syntax(
        &mut self,
        scope: &TypeScope,
        gal: Option<ast::GenericArgList>,
        depth: u8,
    ) -> (Vec<Type>, Vec<(String, Type)>) {
        let (mut args, mut associated) = (Vec::new(), Vec::new());
        for arg in gal.into_iter().flat_map(|g| g.generic_args()) {
            match arg {
                ast::GenericArg::TypeArg(ta) => {
                    if let Some(t) = ta.ty() {
                        args.push(self.type_from_syntax_inner(scope, &t, depth));
                    }
                }
                ast::GenericArg::AssocTypeArg(a) => {
                    if let (Some(n), Some(t)) = (a.name_ref(), a.ty()) {
                        associated.push((
                            strip_raw_prefix(n.text()).to_string(),
                            self.type_from_syntax_inner(scope, &t, depth),
                        ));
                    }
                }
                _ => {}
            }
        }
        (args, associated)
    }

    fn opt_type_from_syntax(
        &mut self,
        scope: &TypeScope,
        ty: Option<ast::Type>,
        depth: u8,
    ) -> Type {
        ty.map_or(Type::Unknown, |t| {
            self.type_from_syntax_inner(scope, &t, depth)
        })
    }

    pub fn return_type_from_syntax(
        &mut self,
        scope: &TypeScope,
        ret: Option<ast::RetType>,
        depth: u8,
    ) -> Type {
        ret.and_then(|r| r.ty()).map_or_else(Type::unit, |t| {
            self.type_from_syntax_inner(scope, &t, depth)
        })
    }

    fn def_type_in_scope(&mut self, scope: &TypeScope, dref: DefRef) -> Type {
        self.index
            .def_type_syntax(dref)
            .map_or(Type::Unknown, |t| self.type_from_syntax(scope, &t))
    }

    fn type_from_syntax_inner(&mut self, scope: &TypeScope, ty: &ast::Type, depth: u8) -> Type {
        if depth > 16 {
            return Type::Unknown;
        }
        let d = depth + 1;
        match ty {
            ast::Type::NeverType(_) => Type::Never,
            ast::Type::InferType(_) => self.table.new_var(),
            ast::Type::ParenType(pt) => self.opt_type_from_syntax(scope, pt.ty(), d),
            ast::Type::ForType(ft) => self.opt_type_from_syntax(scope, ft.ty(), d),
            ast::Type::RefType(rt) => self
                .opt_type_from_syntax(scope, rt.ty(), d)
                .wrap_ref(rt.mut_token().is_some()),
            ast::Type::PtrType(pt) => Type::Ptr {
                mutable: pt.mut_token().is_some(),
                inner: Box::new(self.opt_type_from_syntax(scope, pt.ty(), d)),
            },
            ast::Type::SliceType(st) => {
                Type::Slice(Box::new(self.opt_type_from_syntax(scope, st.ty(), d)))
            }
            ast::Type::ArrayType(at) => {
                Type::Array(Box::new(self.opt_type_from_syntax(scope, at.ty(), d)))
            }
            ast::Type::TupleType(tt) => Type::Tuple(
                tt.fields()
                    .map(|f| self.type_from_syntax_inner(scope, &f, d))
                    .collect(),
            ),
            ast::Type::FnPtrType(ft) => Type::Fn {
                params: ft
                    .param_list()
                    .into_iter()
                    .flat_map(|pl| pl.params())
                    .filter_map(|p| Some(self.type_from_syntax_inner(scope, &p.ty()?, d)))
                    .collect(),
                ret: Box::new(self.return_type_from_syntax(scope, ft.ret_type(), d)),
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
                    .filter_map(|t| self.trait_bound_from_syntax(scope, &t, d))
                    .collect();
                if bounds.is_empty() {
                    Type::Unknown
                } else {
                    Type::TraitBounds { is_dyn, bounds }
                }
            }
            ast::Type::PathType(pt) => pt.path().map_or(Type::Unknown, |p| {
                self.path_type_from_syntax_inner(scope, &p, depth)
            }),
            _ => Type::Unknown,
        }
    }

    fn path_type_from_syntax_inner(
        &mut self,
        scope: &TypeScope,
        path: &ast::Path,
        depth: u8,
    ) -> Type {
        if let Some((self_syntax, trait_syntax, name)) = split_qualified_path(path) {
            let self_type = self.type_from_syntax_inner(scope, &self_syntax, depth + 1);
            let assoc_args = path
                .segment()
                .map(|s| {
                    self.generic_args_from_syntax(scope, s.generic_arg_list(), depth + 1)
                        .0
                })
                .unwrap_or_default();
            return match trait_syntax {
                None => self.associated_type_on(scope, &self_type, &name, assoc_args, false),
                Some(tr) => self.trait_bound_from_syntax(scope, &tr, depth + 1).map_or(
                    Type::Unknown,
                    |tb| Type::Associated {
                        self_type: Box::new(self_type),
                        trait_def: tb.trait_def,
                        trait_args: tb.args,
                        name,
                        args: assoc_args,
                    },
                ),
            };
        }

        let segs = path_segments(path);
        if segs.is_empty() {
            return Type::Unknown;
        }
        let base = if segs[0] == "Self" {
            Some((scope.self_type.clone().unwrap_or(Type::Unknown), true))
        } else {
            scope.params.get(&segs[0]).cloned().map(|t| (t, false))
        };
        if let Some((mut ty, mut is_self)) = base {
            if segs.len() == 1 {
                return ty;
            }
            let mut seg_nodes = Vec::new();
            let mut cur_path = Some(path.clone());
            while let Some(p) = cur_path {
                if let Some(s) = p.segment() {
                    seg_nodes.push(s);
                }
                cur_path = p.qualifier();
            }
            seg_nodes.reverse();
            for (idx, seg_name) in segs.iter().enumerate().skip(1) {
                let assoc_args = seg_nodes
                    .get(idx)
                    .map(|s| {
                        self.generic_args_from_syntax(scope, s.generic_arg_list(), depth + 1)
                            .0
                    })
                    .unwrap_or_default();
                ty = self.associated_type_on(scope, &ty, seg_name, assoc_args, is_self);
                is_self = false;
                if ty.is_unknown() {
                    return Type::Unknown;
                }
                if idx + 1 < segs.len() {
                    self.resolve_type_in_place(&mut ty, depth + 1);
                }
            }
            return ty;
        }

        let (mut args, mut associated_type_bindings) = (Vec::new(), Vec::new());
        if let Some(seg) = path.segment() {
            (args, associated_type_bindings) =
                self.generic_args_from_syntax(scope, seg.generic_arg_list(), depth + 1);
            if let Some(ppl) = seg.parenthesized_arg_list() {
                args.push(Type::Tuple(
                    ppl.type_args()
                        .filter_map(|ta| {
                            Some(self.type_from_syntax_inner(scope, &ta.ty()?, depth + 1))
                        })
                        .collect(),
                ));
                associated_type_bindings.push((
                    "Output".into(),
                    self.return_type_from_syntax(scope, seg.ret_type(), depth + 1),
                ));
            }
        }

        for item in resolve_path(
            self.index,
            &scope.mod_id,
            &scope.local_scopes,
            &segs,
            Namespace::Type,
        ) {
            match item {
                ResolvedItem::Primitive(p) => return Type::Primitive(p),
                ResolvedItem::Def(def_ref) => match self.index.get_def(def_ref).kind {
                    DefKind::Struct | DefKind::Enum | DefKind::Union => {
                        let (_, args) = self.def_scope(def_ref, &args, true, depth + 1);
                        return Type::Named { def: def_ref, args };
                    }
                    DefKind::TypeAlias if depth <= 14 => {
                        let Some(rhs) = self.index.def_type_syntax(def_ref) else {
                            return Type::Unknown;
                        };
                        let (alias_scope, _) = self.def_scope(def_ref, &args, true, depth + 1);
                        return self.type_from_syntax_inner(&alias_scope, &rhs, depth + 1);
                    }
                    DefKind::Trait => {
                        return Type::TraitBounds {
                            is_dyn: true,
                            bounds: vec![TraitBound {
                                trait_def: def_ref,
                                args,
                                associated_type_bindings,
                            }],
                        };
                    }
                    _ => {}
                },
                ResolvedItem::Module(_) => {}
            }
        }
        Type::Unknown
    }

    fn associated_type_from_bounds(
        &self,
        self_type: &Type,
        bounds: Vec<TraitBound>,
        name: &str,
        args: &[Type],
    ) -> Option<Type> {
        bounds.into_iter().find_map(|b| {
            if args.is_empty()
                && let Some((_, v)) = b.associated_type_bindings.iter().find(|(k, _)| k == name)
            {
                return Some(v.clone());
            }
            self.index
                .find_child(b.trait_def, name, Some(DefKind::TypeAlias))
                .map(|_| Type::Associated {
                    self_type: Box::new(self_type.clone()),
                    trait_def: b.trait_def,
                    trait_args: b.args,
                    name: name.into(),
                    args: args.to_vec(),
                })
        })
    }

    fn trait_assoc_type_bounds(
        &mut self,
        trait_def: DefRef,
        trait_args: &[Type],
        self_type: Type,
        assoc_name: &str,
        depth: u8,
    ) -> Vec<TraitBound> {
        if depth > 8 {
            return Vec::new();
        }
        let Some(tr_node) = self.index.def_node::<ast::Trait>(trait_def) else {
            return Vec::new();
        };
        let (mut tr_scope, _) = self.def_scope(trait_def, trait_args, false, depth + 1);
        tr_scope.self_type = Some(self_type);
        tr_scope.trait_context = Some((trait_def, trait_args.to_vec()));
        trait_associated_type_bounds(&tr_node)
            .into_iter()
            .filter(|(n, _)| n == assoc_name)
            .flat_map(|(_, bl)| bound_types(Some(bl)))
            .filter_map(|t| self.trait_bound_from_syntax(&tr_scope, &t, depth + 1))
            .collect()
    }

    fn associated_type_on(
        &mut self,
        scope: &TypeScope,
        ty: &Type,
        name: &str,
        args: Vec<Type>,
        is_self: bool,
    ) -> Type {
        let resolved = self.table.follow_bindings(ty);
        let mut raw_bounds = Vec::new();
        if is_self && let Some((tdef, targs)) = &scope.trait_context {
            raw_bounds.push(TraitBound::new(*tdef, targs.clone()));
        }
        let try_bounds = |this: &mut Self, raw: Vec<TraitBound>| -> Option<Type> {
            let expanded: Vec<_> = raw.iter().flat_map(|b| this.expand_bound(b)).collect();
            this.associated_type_from_bounds(&resolved, expanded, name, &args)
        };
        if let Some(found) = try_bounds(self, raw_bounds) {
            return found;
        }
        let direct = self.expanded_bounds(&resolved);
        if let Some(found) = self.associated_type_from_bounds(&resolved, direct, name, &args) {
            return found;
        }
        let param_bounds: Vec<_> = scope
            .param_bounds
            .iter()
            .filter(|(subj, _)| self.table.follow_bindings_ref(subj) == &resolved)
            .map(|(_, tb)| tb.clone())
            .collect();
        if let Some(found) = try_bounds(self, param_bounds) {
            return found;
        }
        if let Some(imp) = scope.impl_node.clone() {
            let mut flat = scope.clone();
            flat.impl_node = None;
            let impl_bounds: Vec<_> = self
                .generic_bounds_from_syntax(&flat, &imp)
                .into_iter()
                .filter(|(subj, _)| self.table.follow_bindings_ref(subj) == &resolved)
                .map(|(_, tb)| tb)
                .collect();
            if let Some(found) = try_bounds(self, impl_bounds) {
                return found;
            }
        }
        Type::Unknown
    }

    pub fn wrap_future(&mut self, output: Type) -> Type {
        let Some(future_def) = core_trait(self.index, "Future") else {
            return output;
        };
        Type::TraitBounds {
            is_dyn: false,
            bounds: vec![TraitBound {
                trait_def: future_def,
                args: Vec::new(),
                associated_type_bindings: vec![("Output".into(), output)],
            }],
        }
    }

    pub fn fn_signature(
        &mut self,
        fn_def: DefRef,
        self_type: Option<Type>,
        impl_bindings: Option<&FxHashMap<String, Type>>,
        trait_context: Option<(DefRef, Vec<Type>)>,
        explicit_args: &[Type],
    ) -> FnSignature {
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
                    sc.self_type = self_type
                        .clone()
                        .or_else(|| imp.self_ty().map(|st| self.type_from_syntax(&sc, &st)));
                    sc
                }),
            (_, Some((tdef, targs))) => Some(self.def_scope(*tdef, targs, false, 0).0),
            _ => None,
        }
        .unwrap_or_else(|| TypeScope::new(self.index.def_mod_id(fn_def)));
        if scope.self_type.is_none() {
            scope.self_type = self_type;
        }
        scope.trait_context = trait_context;

        if kind == DefKind::Const {
            return FnSignature {
                ret: self.def_type_in_scope(&scope, fn_def),
                ..FnSignature::default()
            };
        }
        let Some(fn_node) = self.index.def_node::<ast::Fn>(fn_def) else {
            return FnSignature::default();
        };

        self.bind_generics(&mut scope, &fn_node, explicit_args, false, 0);
        let param_bounds = self.generic_bounds_from_syntax(&scope, &fn_node);
        scope.param_bounds = param_bounds.clone();
        let params = fn_node
            .param_list()
            .into_iter()
            .flat_map(|pl| pl.params())
            .map(|p| self.opt_type_from_syntax(&scope, p.ty(), 0))
            .collect();
        let mut ret = self.return_type_from_syntax(&scope, fn_node.ret_type(), 0);
        if fn_node.async_token().is_some() {
            ret = self.wrap_future(ret);
        }
        FnSignature {
            params,
            ret,
            param_bounds,
        }
    }

    pub fn field_type(&mut self, type_def: DefRef, type_args: &[Type], field_def: DefRef) -> Type {
        let (scope, _) = self.def_scope(type_def, type_args, false, 0);
        self.def_type_in_scope(&scope, field_def)
    }

    pub fn def_type(&mut self, def_ref: DefRef) -> Type {
        self.def_type_in_scope(&TypeScope::new(self.index.def_mod_id(def_ref)), def_ref)
    }

    // ---- Trait, associated type & method solving ----

    fn expanded_bounds(&mut self, ty: &Type) -> Vec<TraitBound> {
        let raw = match ty {
            Type::Associated {
                self_type,
                trait_def,
                trait_args,
                name,
                ..
            } => {
                self.trait_assoc_type_bounds(*trait_def, trait_args, (**self_type).clone(), name, 0)
            }
            _ => ty.bounds().to_vec(),
        };
        raw.into_iter()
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
                if let Some(tb) = self.trait_bound_from_syntax(&scope, st, 0)
                    && visited.insert(tb.trait_def)
                {
                    queue.push((tb.trait_def, tb.args.clone()));
                    out.push(tb);
                }
            }
        }
        out
    }

    fn load_builtin_crates(&mut self, ty: &Type) {
        match ty.strip_refs() {
            Type::Slice(_) | Type::Array(_) | Type::Primitive(PrimitiveType::STR) => {
                self.index.load_external_crate("core");
                self.index.load_external_crate("alloc");
            }
            Type::Primitive(_) | Type::Ptr { .. } => _ = self.index.load_external_crate("core"),
            _ => {}
        }
    }

    pub fn find_trait_impl(
        &mut self,
        self_type: &Type,
        trait_def: DefRef,
        trait_args: &[Type],
        depth: u8,
    ) -> Option<MatchedImpl> {
        // Track nesting on Solver directly so indirect recursion via type_from_syntax or
        // associated_type_on cannot reset the depth cap or refill the step budget.
        if self.trait_search_depth == 0 {
            self.trait_search_budget = 256;
        }
        if depth > 6 || self.trait_search_depth > 6 || self.trait_search_budget == 0 {
            return None;
        }
        self.trait_search_budget -= 1;
        self.trait_search_depth += 1;
        let res = self.find_trait_impl_inner(self_type, trait_def, trait_args, depth);
        self.trait_search_depth -= 1;
        res
    }

    fn find_trait_impl_inner(
        &mut self,
        self_type: &Type,
        trait_def: DefRef,
        trait_args: &[Type],
        depth: u8,
    ) -> Option<MatchedImpl> {
        let self_type = self.table.follow_bindings(self_type);
        if self_type.is_unresolved() {
            return None;
        }
        self.load_builtin_crates(&self_type);

        for cand in self.expanded_bounds(&self_type) {
            if cand.trait_def == trait_def
                && let Some(m) = self.with_rollback(|s| {
                    s.table
                        .match_concrete_slice(trait_args, &cand.args)
                        .then(|| MatchedImpl {
                            trait_args: cand.args,
                            associated_type_bindings: cand.associated_type_bindings,
                            ..Default::default()
                        })
                })
            {
                return Some(m);
            }
        }
        if let Type::Fn { params, ret, .. } = &self_type
            && core_fn_traits(self.index).contains(&Some(trait_def))
            && let Some(m) = self.with_rollback(|s| {
                let tuple = Type::Tuple(params.clone());
                trait_args
                    .first()
                    .is_none_or(|w| s.table.match_concrete(w, &tuple))
                    .then(|| MatchedImpl {
                        trait_args: vec![tuple],
                        associated_type_bindings: vec![("Output".into(), (**ret).clone())],
                        ..Default::default()
                    })
            })
        {
            return Some(m);
        }
        if let Type::Named { def, .. } = &self_type
            && self.matches_derive(*def, trait_def)
        {
            return Some(MatchedImpl {
                trait_args: trait_args.to_vec(),
                ..Default::default()
            });
        }

        // Sort candidate impls most-specific first (concrete > generic > blanket; fewer type params,
        // more bounds) using pure syntax before evaluating bounds.
        let trait_name = self.index.get_def(trait_def).name.clone();
        let trait_names = self.index.alias_names(&[trait_name], true);
        let mut candidates: Vec<(bool, ImplRef)> =
            [self_type.impl_target(self.index), Some(ImplTarget::Blanket)]
                .into_iter()
                .flatten()
                .flat_map(|h| {
                    let is_blanket = matches!(h, ImplTarget::Blanket);
                    self.index
                        .impls_for_target(&h)
                        .into_iter()
                        .map(move |iref| (is_blanket, iref))
                })
                .filter(|(_, iref)| {
                    self.index
                        .get_impl(*iref)
                        .trait_name
                        .as_ref()
                        .is_some_and(|tn| trait_names.contains(tn))
                })
                .collect();
        if candidates.len() > 1 {
            let mut ranked: Vec<_> = candidates
                .into_iter()
                .map(|(is_blanket, iref)| {
                    let (tparams, bounds) =
                        self.index.impl_node(iref).map_or((usize::MAX, 0), |imp| {
                            (type_params_of(&imp).len(), impl_bound_count(&imp))
                        });
                    ((is_blanket, tparams, std::cmp::Reverse(bounds)), iref)
                })
                .collect();
            ranked.sort_by_key(|(rank, _)| *rank);
            candidates = ranked
                .into_iter()
                .map(|((is_blanket, _, _), iref)| (is_blanket, iref))
                .collect();
        }

        for (_, iref) in candidates {
            if let Some(m) = self.with_rollback(|s| {
                let (imp, scope, bound) = s.match_trait_impl_header(iref, trait_def)?;
                let impl_self_type = s.type_from_syntax(&scope, &imp.self_ty()?);
                (s.table.match_concrete(&impl_self_type, &self_type)
                    && s.table.match_concrete_slice(trait_args, &bound.args)
                    && s.check_impl_bounds(&scope, &imp, depth + 1))
                .then_some(MatchedImpl {
                    impl_ref: Some(iref),
                    trait_args: bound.args,
                    impl_bindings: scope.params,
                    associated_type_bindings: bound.associated_type_bindings,
                })
            }) {
                return Some(m);
            }
        }

        if self.resolving_associated_type_traits.insert(trait_def) {
            let res = self.find_impl_via_associated_type_bounds(
                &self_type,
                trait_def,
                trait_args,
                depth + 1,
            );
            self.resolving_associated_type_traits.remove(&trait_def);
            return res;
        }
        None
    }

    fn matches_derive(&mut self, type_def: DefRef, trait_def: DefRef) -> bool {
        let Some(attrs) = self.index.def_node::<ast::AnyHasAttrs>(type_def) else {
            return false;
        };
        let trait_name = self.index.get_def(trait_def).name.clone();
        let trait_crate = self.index.get_file(trait_def.file_id).crate_id;
        let type_mod = self.index.def_mod_id(type_def);
        extract_derive_paths(attrs.attrs())
            .into_iter()
            .filter(|p| p.last().map(String::as_str) == Some(trait_name.as_str()))
            .any(|path| {
                resolve_path(self.index, &type_mod, &[], &path, Namespace::Type)
                    .contains(&ResolvedItem::Def(trait_def))
                    || resolve_path(self.index, &type_mod, &[], &path, Namespace::Macro)
                        .into_iter()
                        .any(|r| matches!(r, ResolvedItem::Def(d) if self.index.get_file(d.file_id).crate_id == trait_crate))
            })
    }

    fn check_impl_bounds(&mut self, scope: &TypeScope, imp: &ast::Impl, depth: u8) -> bool {
        if depth > 8 {
            return true;
        }
        for (subject, tb) in self.generic_bounds_from_syntax(scope, imp) {
            let resolved = self.table.follow_bindings(&subject);
            if matches!(resolved, Type::InferVar(_) | Type::Unknown)
                || is_builtin_marker_trait(self.index, tb.trait_def)
            {
                continue;
            }
            let mut norm_args = tb.args.clone();
            norm_args
                .iter_mut()
                .for_each(|t| self.resolve_type_in_place(t, depth + 1));
            let Some(matched) = self.find_trait_impl(&resolved, tb.trait_def, &norm_args, depth)
            else {
                return false;
            };
            for (k, want) in &tb.associated_type_bindings {
                if let Some((_, got)) = matched
                    .associated_type_bindings
                    .iter()
                    .find(|(ak, _)| ak == k)
                {
                    self.table.unify(want, got);
                }
            }
        }
        true
    }

    fn find_impl_via_associated_type_bounds(
        &mut self,
        self_type: &Type,
        trait_def: DefRef,
        trait_args: &[Type],
        depth: u8,
    ) -> Option<MatchedImpl> {
        let trait_name = self.index.get_def(trait_def).name.clone();
        let bounded_associated_types = self.index.associated_type_bounds(&trait_name);
        if bounded_associated_types.is_empty() {
            return None;
        }
        let want_names = self_type.impl_target(self.index).and_then(|h| match h {
            ImplTarget::Named(n) => Some(self.index.alias_names(&[n], true)),
            ImplTarget::Primitive(p) => Some(vec![SmolStr::new_static(p.as_str())]),
            _ => None,
        });

        for (owner_trait, assoc_name) in bounded_associated_types {
            for iref in self
                .index
                .trait_impls(&self.index.get_def(owner_trait).name)
            {
                let Some((_, assoc_syntax)) =
                    associated_type_in_impl(self.index, iref, &assoc_name)
                else {
                    continue;
                };
                if let Some(ref wns) = want_names {
                    let text = assoc_syntax.syntax().text().to_string();
                    if !wns.iter().any(|wn| text.contains(wn.as_str())) {
                        continue;
                    }
                }
                if let Some(m) = self.with_rollback(|s| {
                    let (imp, imp_scope, imp_tb) = s.match_trait_impl_header(iref, owner_trait)?;
                    let resolved_assoc = s.type_from_syntax(&imp_scope, &assoc_syntax);
                    if resolved_assoc.is_unresolved()
                        || !s.table.match_concrete(&resolved_assoc, self_type)
                        || !s.check_impl_bounds(&imp_scope, &imp, depth + 1)
                    {
                        return None;
                    }
                    let impl_self = s.type_from_syntax(&imp_scope, &imp.self_ty()?);
                    let mut resolved = s
                        .trait_assoc_type_bounds(
                            owner_trait,
                            &imp_tb.args,
                            impl_self,
                            &assoc_name,
                            0,
                        )
                        .into_iter()
                        .find(|b| b.trait_def == trait_def)?;
                    resolved.visit_types_mut(&mut |t| s.resolve_type_in_place(t, depth + 1));
                    s.table
                        .match_concrete_slice(trait_args, &resolved.args)
                        .then_some(MatchedImpl {
                            trait_args: resolved.args,
                            associated_type_bindings: resolved.associated_type_bindings,
                            ..Default::default()
                        })
                }) {
                    return Some(m);
                }
            }
        }
        None
    }

    pub fn resolve_type(&mut self, ty: &Type, depth: u8) -> Type {
        let mut out = ty.clone();
        self.resolve_type_in_place(&mut out, depth);
        out
    }

    pub fn resolve_type_in_place(&mut self, ty: &mut Type, depth: u8) {
        if matches!(ty, Type::InferVar(_)) {
            *ty = self.table.follow_bindings(ty);
        }
        if depth > 10 {
            return;
        }
        if let Type::Associated {
            self_type,
            trait_def,
            trait_args,
            name,
            args,
        } = ty
        {
            self.resolve_type_in_place(self_type, depth + 1);
            trait_args
                .iter_mut()
                .for_each(|t| self.resolve_type_in_place(t, depth + 1));
            args.iter_mut()
                .for_each(|t| self.resolve_type_in_place(t, depth + 1));
            let (td, assoc_name, gat_args) = (*trait_def, name.clone(), args.clone());
            if let Some(matched) = self.find_trait_impl(self_type, td, trait_args, depth + 1) {
                if gat_args.is_empty()
                    && let Some((_, v)) = matched
                        .associated_type_bindings
                        .iter()
                        .find(|(k, _)| k == &assoc_name)
                {
                    *ty = v.clone();
                    self.resolve_type_in_place(ty, depth + 1);
                    return;
                }
                if let Some(iref) = matched.impl_ref
                    && let Some((assoc_def, rhs_syntax)) =
                        associated_type_in_impl(self.index, iref, &assoc_name)
                    && let Some((_, mut scope)) =
                        self.impl_scope(iref, Some(&matched.impl_bindings))
                {
                    scope.self_type = Some((**self_type).clone());
                    if !gat_args.is_empty()
                        && let Some(ta) = self.index.def_node::<ast::TypeAlias>(assoc_def)
                    {
                        self.bind_generics(&mut scope, &ta, &gat_args, false, depth + 1);
                    }
                    *ty = self.type_from_syntax(&scope, &rhs_syntax);
                    self.resolve_type_in_place(ty, depth + 1);
                    return;
                }
            }
            return;
        }
        ty.visit_nested_types_mut(&mut |child| self.resolve_type_in_place(child, depth));
    }

    pub fn core_trait_associated_type(
        &mut self,
        self_type: Type,
        trait_name: &str,
        trait_args: Vec<Type>,
        name: &str,
    ) -> Type {
        let Some(trait_def) = core_trait(self.index, trait_name) else {
            return Type::Unknown;
        };
        let norm = self.resolve_type(
            &Type::Associated {
                self_type: Box::new(self_type),
                trait_def,
                trait_args,
                name: name.into(),
                args: Vec::new(),
            },
            0,
        );
        if matches!(norm, Type::Associated { .. }) {
            Type::Unknown
        } else {
            norm
        }
    }

    pub fn autoderef_chain(&mut self, ty: &Type) -> Vec<Type> {
        let mut chain = Vec::new();
        let mut cur = self.resolve_type(ty, 0);
        for _ in 0..8 {
            if cur.is_unresolved() || chain.contains(&cur) {
                break;
            }
            chain.push(cur.clone());
            if let Type::Ref { inner, .. } = &cur {
                cur = self.resolve_type(inner, 0);
                continue;
            }
            let target =
                self.core_trait_associated_type(cur.clone(), "Deref", Vec::new(), "Target");
            if !target.is_unresolved() {
                cur = target;
                continue;
            }
            if let Type::Array(elem) = cur {
                let slice = Type::Slice(elem);
                if !chain.contains(&slice) {
                    chain.push(slice);
                }
            }
            break;
        }
        chain
    }

    fn in_scope_traits_expanded(
        &mut self,
        cur_mod: &ModId,
        local_scopes: &[BlockScope],
    ) -> Vec<DefRef> {
        let expand = |this: &mut Self, scopes: &[BlockScope]| {
            let mut seen = FxHashSet::default();
            in_scope_traits(this.index, cur_mod, scopes)
                .into_iter()
                .flat_map(|d| this.expand_bound(&TraitBound::new(d, Vec::new())))
                .map(|b| b.trait_def)
                .filter(|&d| seen.insert(d))
                .collect::<Vec<_>>()
        };
        if !local_scopes.is_empty() {
            return expand(self, local_scopes);
        }
        if self
            .in_scope_traits_cache
            .as_ref()
            .is_none_or(|(m, _)| m != cur_mod)
        {
            self.in_scope_traits_cache = Some((cur_mod.clone(), expand(self, &[])));
        }
        self.in_scope_traits_cache.as_ref().unwrap().1.clone()
    }

    #[allow(clippy::too_many_arguments)]
    pub fn resolve_associated_fn(
        &mut self,
        cur_mod: &ModId,
        local_scopes: &[BlockScope],
        receiver_ty: &Type,
        name: &str,
        turbofish: &[Type],
        require_self: bool,
        call_hint: Option<(&[Option<Type>], Option<&Type>)>,
    ) -> Option<AssociatedFnLookup> {
        let steps = if require_self {
            self.autoderef_chain(receiver_ty)
        } else {
            let norm = self.resolve_type(receiver_ty, 0);
            if norm.is_unresolved() {
                return None;
            }
            vec![norm]
        };

        for step in &steps {
            self.load_builtin_crates(step);
            if let Some((def, sig)) = self.find_inherent_method(step, name, turbofish, require_self)
            {
                return Some(AssociatedFnLookup::Resolved(def, sig));
            }
        }

        // Candidate traits: bounds directly on receiver steps first (even if not imported),
        // then traits in scope. `find_trait_impl` handles both bounds and impls.
        let mut seen = FxHashSet::default();
        let bound_traits: Vec<DefRef> = steps
            .iter()
            .flat_map(|step| self.expanded_bounds(step))
            .map(|tb| tb.trait_def)
            .collect();
        let in_scope = self.in_scope_traits_expanded(cur_mod, local_scopes);
        let matching: Vec<(DefRef, DefRef)> = bound_traits
            .into_iter()
            .chain(in_scope)
            .filter(|&tdef| seen.insert(tdef))
            .filter_map(|tdef| {
                Some((
                    tdef,
                    find_associated_item(
                        self.index,
                        self.index.children_of(tdef),
                        name,
                        require_self,
                    )?,
                ))
            })
            .collect();
        if matching.is_empty() {
            return None;
        }
        if call_hint.is_none()
            && matching.iter().any(|&(tdef, _)| {
                self.index
                    .def_node::<ast::Trait>(tdef)
                    .is_some_and(|t| !type_params_of(&t).is_empty())
            })
        {
            return Some(AssociatedFnLookup::NeedsCallHint);
        }

        let mods: &[Option<bool>] = if require_self {
            &[None, Some(false), Some(true)]
        } else {
            &[None]
        };
        for step in &steps {
            for &m in mods {
                let recv = step.clone().wrap_opt_ref(m);
                for &(trait_def, trait_method) in &matching {
                    let Some(matched) = self.with_rollback(|s| {
                        let trait_args = s.infer_trait_args_from_call(
                            trait_def,
                            trait_method,
                            &recv,
                            turbofish,
                            require_self,
                            call_hint,
                        );
                        s.find_trait_impl(&recv, trait_def, &trait_args, 0)
                    }) else {
                        continue;
                    };
                    let resolved_def = matched
                        .impl_ref
                        .and_then(|iref| {
                            find_associated_item(
                                self.index,
                                self.index.impl_items(iref),
                                name,
                                require_self,
                            )
                        })
                        .unwrap_or(trait_method);
                    let (def, sig) = self.resolved_fn_signature(
                        resolved_def,
                        &recv,
                        (resolved_def != trait_method).then_some(&matched.impl_bindings),
                        Some((trait_def, matched.trait_args)),
                        turbofish,
                        require_self,
                    );
                    return Some(AssociatedFnLookup::Resolved(def, sig));
                }
            }
        }
        None
    }

    /// Infer a generic trait's type arguments from the trait method's signature and call-site
    /// argument / expected return types (e.g. `Handler<M>`, `From<T>`, `AsRef<T>`, `Into<T>`).
    fn infer_trait_args_from_call(
        &mut self,
        trait_def: DefRef,
        trait_method: DefRef,
        recv: &Type,
        turbofish: &[Type],
        require_self: bool,
        call_hint: Option<(&[Option<Type>], Option<&Type>)>,
    ) -> Vec<Type> {
        let Some((arg_hints, exp_ret)) = call_hint else {
            return Vec::new();
        };
        let param_count = self
            .index
            .def_node::<ast::Trait>(trait_def)
            .map_or(0, |t| type_params_of(&t).len());
        if param_count == 0 {
            return Vec::new();
        }
        let trait_args: Vec<Type> = (0..param_count).map(|_| self.table.new_var()).collect();
        let mut sig = self.fn_signature(
            trait_method,
            Some(recv.clone()),
            None,
            Some((trait_def, trait_args.clone())),
            turbofish,
        );
        if !require_self && self.index.get_def(trait_method).has_self {
            sig.params.insert(0, recv.clone());
        }
        if arg_hints.len() == sig.params.len() {
            for (pty, aty) in sig.params.iter().zip(arg_hints) {
                if let Some(aty) = aty {
                    self.coerce_unify(pty, aty);
                }
            }
        }
        if let Some(exp) = exp_ret {
            self.coerce_unify(exp, &sig.ret);
        }
        trait_args
    }

    fn find_inherent_method(
        &mut self,
        step: &Type,
        name: &str,
        turbofish: &[Type],
        require_self: bool,
    ) -> Option<(DefRef, FnSignature)> {
        if matches!(step, Type::Ref { .. }) {
            return None;
        }
        for iref in self.index.impls_for_target(&step.impl_target(self.index)?) {
            if self.index.get_impl(iref).trait_name.is_some() {
                continue;
            }
            let Some(mdef) =
                find_associated_item(self.index, self.index.impl_items(iref), name, require_self)
            else {
                continue;
            };
            if let Some(res) = self.with_rollback(|s| {
                let (imp, scope) = s.impl_scope(iref, None)?;
                let impl_self_type = s.type_from_syntax(&scope, &imp.self_ty()?);
                (s.table.match_concrete(&impl_self_type, step)
                    && s.check_impl_bounds(&scope, &imp, 0))
                .then(|| {
                    s.resolved_fn_signature(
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

    fn resolved_fn_signature(
        &mut self,
        def: DefRef,
        recv: &Type,
        impl_bindings: Option<&FxHashMap<String, Type>>,
        trait_context: Option<(DefRef, Vec<Type>)>,
        turbofish: &[Type],
        require_self: bool,
    ) -> (DefRef, FnSignature) {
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
            .for_each(|t| self.resolve_type_in_place(t, 0));
        self.resolve_type_in_place(&mut sig.ret, 0);
        for (s, b) in &mut sig.param_bounds {
            self.resolve_type_in_place(s, 0);
            b.visit_types_mut(&mut |t| self.resolve_type_in_place(t, 0));
        }
        (def, sig)
    }

    pub fn resolve_field_access(
        &mut self,
        receiver_ty: &Type,
        field_name: &str,
    ) -> Option<(Option<DefRef>, Type)> {
        for step in self.autoderef_chain(receiver_ty) {
            match step {
                Type::Tuple(elems) => {
                    if let Ok(idx) = field_name.parse::<usize>()
                        && let Some(et) = elems.get(idx)
                    {
                        return Some((None, et.clone()));
                    }
                }
                Type::Named { def, args } => {
                    if let Some(c) = self.index.find_child(def, field_name, Some(DefKind::Field)) {
                        let fty = self.field_type(def, &args, c);
                        return Some((Some(c), self.resolve_type(&fty, 0)));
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
    let assoc = strip_raw_prefix(path.segment()?.name_ref()?.text()).to_string();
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

fn find_associated_item(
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

fn impl_bound_count(imp: &ast::Impl) -> usize {
    let inline: usize = type_params_of(imp)
        .into_iter()
        .filter_map(|tp| tp.type_bound_list())
        .map(|bl| bl.bounds().count())
        .sum();
    let where_bounds: usize = imp
        .where_clause()
        .into_iter()
        .flat_map(|wc| wc.predicates())
        .filter_map(|p| p.type_bound_list())
        .map(|bl| bl.bounds().count())
        .sum();
    inline + where_bounds
}

fn associated_type_in_impl(
    index: &mut WorkspaceIndex,
    iref: ImplRef,
    name: &str,
) -> Option<(DefRef, ast::Type)> {
    let r = index.impl_items(iref).find(|&r| {
        let d = index.get_def(r);
        d.kind == DefKind::TypeAlias && d.name == name
    })?;
    Some((r, index.def_type_syntax(r)?))
}
