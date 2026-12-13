pub mod infer;
mod infer_expr;
pub mod lower;
pub mod solve;

use crate::index::{DefRef, WorkspaceIndex};
use crate::parse::{PrimTy, TypeHead};

pub use infer::{InferResult, infer_body};
pub use lower::{
    FnSig, LoweringCtx, const_or_static_type, field_type, fn_signature, lower_ast_type,
    lower_syntax_type,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraitBound {
    pub trait_def: DefRef,
    pub args: Vec<Ty>,
    pub assoc_bindings: Vec<(String, Ty)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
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
    FnPtr {
        params: Vec<Ty>,
        ret: Box<Ty>,
    },
    Closure {
        params: Vec<Ty>,
        ret: Box<Ty>,
    },
    /// In-scope generic parameter of the item being analyzed (does not unify with arbitrary types).
    RigidParam {
        id: u32,
        name: String,
        bounds: Vec<TraitBound>,
    },
    DynTrait(Vec<TraitBound>),
    ImplTrait(Vec<TraitBound>),
    Projection {
        self_ty: Box<Ty>,
        trait_def: DefRef,
        trait_args: Vec<Ty>,
        assoc: String,
    },
    Infer(u32),
    IntVar(u32),
    FloatVar(u32),
    Never,
    Unknown,
}

impl Ty {
    pub fn unit() -> Self {
        Ty::Tuple(Vec::new())
    }

    pub fn is_unknown(&self) -> bool {
        matches!(self, Ty::Unknown)
    }

    pub fn strip_refs(&self) -> &Ty {
        let mut cur = self;
        while let Ty::Ref { inner, .. } = cur {
            cur = inner;
        }
        cur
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
            Ty::FnPtr { .. } => Some(TypeHead::FnPtr),
            Ty::DynTrait(bounds) | Ty::ImplTrait(bounds) => bounds
                .first()
                .map(|b| TypeHead::DynTrait(index.get_def(b.trait_def).name.clone())),
            _ => None,
        }
    }

    /// Primary `DefRef` for `textDocument/typeDefinition` (stripping refs/ptrs/slices/arrays).
    pub fn primary_def(&self) -> Option<DefRef> {
        match self {
            Ty::Adt { def, .. } => Some(*def),
            Ty::Ref { inner, .. }
            | Ty::Ptr { inner, .. }
            | Ty::Slice(inner)
            | Ty::Array(inner) => inner.primary_def(),
            Ty::DynTrait(bounds) | Ty::ImplTrait(bounds) => bounds.first().map(|b| b.trait_def),
            _ => None,
        }
    }

    pub fn format(&self, index: &WorkspaceIndex) -> String {
        match self {
            Ty::Adt { def, args } => {
                let name = &index.get_def(*def).name;
                if args.is_empty() {
                    name.clone()
                } else {
                    let rendered: Vec<String> = args.iter().map(|a| a.format(index)).collect();
                    format!("{name}<{}>", rendered.join(", "))
                }
            }
            Ty::Primitive(p) => p.as_str().to_string(),
            Ty::Ref { mutable: false, inner } => format!("&{}", inner.format(index)),
            Ty::Ref { mutable: true, inner } => format!("&mut {}", inner.format(index)),
            Ty::Ptr { mutable: false, inner } => format!("*const {}", inner.format(index)),
            Ty::Ptr { mutable: true, inner } => format!("*mut {}", inner.format(index)),
            Ty::Slice(inner) => format!("[{}]", inner.format(index)),
            Ty::Array(inner) => format!("[{}; _]", inner.format(index)),
            Ty::Tuple(elems) => {
                if elems.is_empty() {
                    "()".to_string()
                } else {
                    let rendered: Vec<String> = elems.iter().map(|e| e.format(index)).collect();
                    if elems.len() == 1 {
                        format!("({},)", rendered[0])
                    } else {
                        format!("({})", rendered.join(", "))
                    }
                }
            }
            Ty::FnPtr { params, ret } => {
                let p: Vec<String> = params.iter().map(|t| t.format(index)).collect();
                let r = ret.format(index);
                if r == "()" {
                    format!("fn({})", p.join(", "))
                } else {
                    format!("fn({}) -> {r}", p.join(", "))
                }
            }
            Ty::Closure { params, ret } => {
                let p: Vec<String> = params.iter().map(|t| t.format(index)).collect();
                format!("impl Fn({}) -> {}", p.join(", "), ret.format(index))
            }
            Ty::RigidParam { name, .. } => name.clone(),
            Ty::DynTrait(bounds) => format!("dyn {}", format_bounds(bounds, index)),
            Ty::ImplTrait(bounds) => format!("impl {}", format_bounds(bounds, index)),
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
            Ty::IntVar(_) => "{integer}".to_string(),
            Ty::FloatVar(_) => "{float}".to_string(),
            Ty::Infer(_) | Ty::Unknown => "{unknown}".to_string(),
            Ty::Never => "!".to_string(),
        }
    }
}

fn format_bounds(bounds: &[TraitBound], index: &WorkspaceIndex) -> String {
    let parts: Vec<String> = bounds
        .iter()
        .map(|b| {
            let name = &index.get_def(b.trait_def).name;
            let mut items: Vec<String> = b.args.iter().map(|a| a.format(index)).collect();
            for (k, v) in &b.assoc_bindings {
                items.push(format!("{k} = {}", v.format(index)));
            }
            if items.is_empty() {
                name.clone()
            } else {
                format!("{name}<{}>", items.join(", "))
            }
        })
        .collect();
    parts.join(" + ")
}

#[derive(Debug, Clone)]
enum VarState {
    Unbound,
    IntUnbound,
    FloatUnbound,
    Bound(Ty),
}

pub struct Snapshot {
    undo_len: usize,
    vars_len: usize,
}

#[derive(Default)]
pub struct UnifyTable {
    vars: Vec<VarState>,
    undo: Vec<(usize, VarState)>,
}

impl UnifyTable {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn new_var(&mut self) -> Ty {
        let id = self.vars.len() as u32;
        self.vars.push(VarState::Unbound);
        Ty::Infer(id)
    }

    pub fn new_int_var(&mut self) -> Ty {
        let id = self.vars.len() as u32;
        self.vars.push(VarState::IntUnbound);
        Ty::IntVar(id)
    }

    pub fn new_float_var(&mut self) -> Ty {
        let id = self.vars.len() as u32;
        self.vars.push(VarState::FloatUnbound);
        Ty::FloatVar(id)
    }

    pub fn snapshot(&self) -> Snapshot {
        Snapshot {
            undo_len: self.undo.len(),
            vars_len: self.vars.len(),
        }
    }

    pub fn rollback(&mut self, snap: Snapshot) {
        while self.undo.len() > snap.undo_len {
            let (idx, prev) = self.undo.pop().unwrap();
            if idx < self.vars.len() {
                self.vars[idx] = prev;
            }
        }
        self.vars.truncate(snap.vars_len);
    }

    fn bind(&mut self, id: u32, ty: Ty) {
        let idx = id as usize;
        if idx >= self.vars.len() {
            return;
        }
        let prev = std::mem::replace(&mut self.vars[idx], VarState::Bound(ty));
        self.undo.push((idx, prev));
    }

    pub fn resolve_shallow(&self, ty: &Ty) -> Ty {
        let mut cur = ty.clone();
        for _ in 0..32 {
            let id = match cur {
                Ty::Infer(id) | Ty::IntVar(id) | Ty::FloatVar(id) => id,
                _ => return cur,
            };
            match self.vars.get(id as usize) {
                Some(VarState::Bound(next)) => cur = next.clone(),
                _ => return cur,
            }
        }
        cur
    }

    pub fn resolve_deep(&self, ty: &Ty) -> Ty {
        self.resolve_deep_inner(ty, false, 0)
    }

    /// Resolve all bound variables; default remaining `IntVar` -> `i32`, `FloatVar` -> `f64`,
    /// and unbound `Infer` -> `Unknown`.
    pub fn finalize(&self, ty: &Ty) -> Ty {
        self.resolve_deep_inner(ty, true, 0)
    }

    fn resolve_deep_inner(&self, ty: &Ty, default_vars: bool, depth: u8) -> Ty {
        if depth > 24 {
            return Ty::Unknown;
        }
        let shallow = self.resolve_shallow(ty);
        match shallow {
            Ty::Adt { def, args } => Ty::Adt {
                def,
                args: args
                    .iter()
                    .map(|a| self.resolve_deep_inner(a, default_vars, depth + 1))
                    .collect(),
            },
            Ty::Ref { mutable, inner } => Ty::Ref {
                mutable,
                inner: Box::new(self.resolve_deep_inner(&inner, default_vars, depth + 1)),
            },
            Ty::Ptr { mutable, inner } => Ty::Ptr {
                mutable,
                inner: Box::new(self.resolve_deep_inner(&inner, default_vars, depth + 1)),
            },
            Ty::Slice(inner) => {
                Ty::Slice(Box::new(self.resolve_deep_inner(&inner, default_vars, depth + 1)))
            }
            Ty::Array(inner) => {
                Ty::Array(Box::new(self.resolve_deep_inner(&inner, default_vars, depth + 1)))
            }
            Ty::Tuple(elems) => Ty::Tuple(
                elems
                    .iter()
                    .map(|e| self.resolve_deep_inner(e, default_vars, depth + 1))
                    .collect(),
            ),
            Ty::FnPtr { params, ret } => Ty::FnPtr {
                params: params
                    .iter()
                    .map(|p| self.resolve_deep_inner(p, default_vars, depth + 1))
                    .collect(),
                ret: Box::new(self.resolve_deep_inner(&ret, default_vars, depth + 1)),
            },
            Ty::Closure { params, ret } => Ty::Closure {
                params: params
                    .iter()
                    .map(|p| self.resolve_deep_inner(p, default_vars, depth + 1))
                    .collect(),
                ret: Box::new(self.resolve_deep_inner(&ret, default_vars, depth + 1)),
            },
            Ty::DynTrait(bounds) => Ty::DynTrait(
                bounds
                    .iter()
                    .map(|b| self.resolve_bound(b, default_vars, depth + 1))
                    .collect(),
            ),
            Ty::ImplTrait(bounds) => Ty::ImplTrait(
                bounds
                    .iter()
                    .map(|b| self.resolve_bound(b, default_vars, depth + 1))
                    .collect(),
            ),
            Ty::RigidParam { id, name, bounds } => Ty::RigidParam {
                id,
                name,
                bounds: bounds
                    .iter()
                    .map(|b| self.resolve_bound(b, default_vars, depth + 1))
                    .collect(),
            },
            Ty::Projection {
                self_ty,
                trait_def,
                trait_args,
                assoc,
            } => Ty::Projection {
                self_ty: Box::new(self.resolve_deep_inner(&self_ty, default_vars, depth + 1)),
                trait_def,
                trait_args: trait_args
                    .iter()
                    .map(|a| self.resolve_deep_inner(a, default_vars, depth + 1))
                    .collect(),
                assoc,
            },
            Ty::IntVar(id) => {
                if default_vars {
                    Ty::Primitive(PrimTy::I32)
                } else {
                    Ty::IntVar(id)
                }
            }
            Ty::FloatVar(id) => {
                if default_vars {
                    Ty::Primitive(PrimTy::F64)
                } else {
                    Ty::FloatVar(id)
                }
            }
            Ty::Infer(id) => {
                if default_vars {
                    Ty::Unknown
                } else {
                    Ty::Infer(id)
                }
            }
            other => other,
        }
    }

    fn resolve_bound(&self, b: &TraitBound, default_vars: bool, depth: u8) -> TraitBound {
        TraitBound {
            trait_def: b.trait_def,
            args: b
                .args
                .iter()
                .map(|a| self.resolve_deep_inner(a, default_vars, depth + 1))
                .collect(),
            assoc_bindings: b
                .assoc_bindings
                .iter()
                .map(|(k, v)| (k.clone(), self.resolve_deep_inner(v, default_vars, depth + 1)))
                .collect(),
        }
    }

    fn occurs(&self, var_id: u32, ty: &Ty, depth: u8) -> bool {
        if depth > 24 {
            return true;
        }
        match self.resolve_shallow(ty) {
            Ty::Infer(id) | Ty::IntVar(id) | Ty::FloatVar(id) => id == var_id,
            Ty::Adt { args, .. } => args.iter().any(|a| self.occurs(var_id, a, depth + 1)),
            Ty::Ref { inner, .. }
            | Ty::Ptr { inner, .. }
            | Ty::Slice(inner)
            | Ty::Array(inner) => self.occurs(var_id, &inner, depth + 1),
            Ty::Tuple(elems) => elems.iter().any(|e| self.occurs(var_id, e, depth + 1)),
            Ty::FnPtr { params, ret } | Ty::Closure { params, ret } => {
                params.iter().any(|p| self.occurs(var_id, p, depth + 1))
                    || self.occurs(var_id, &ret, depth + 1)
            }
            Ty::Projection {
                self_ty,
                trait_args,
                ..
            } => {
                self.occurs(var_id, &self_ty, depth + 1)
                    || trait_args.iter().any(|a| self.occurs(var_id, a, depth + 1))
            }
            _ => false,
        }
    }

    /// Permissive unification used during local inference (`Unknown` and `Never` unify with anything).
    pub fn unify(&mut self, a: &Ty, b: &Ty) -> bool {
        self.unify_inner(a, b, false, 0)
    }

    /// Strict unification used for impl header matching (`Unknown` does not match concrete types).
    pub fn unify_strict(&mut self, a: &Ty, b: &Ty) -> bool {
        self.unify_inner(a, b, true, 0)
    }

    fn unify_inner(&mut self, a: &Ty, b: &Ty, strict: bool, depth: u8) -> bool {
        if depth > 24 {
            return false;
        }
        let a = self.resolve_shallow(a);
        let b = self.resolve_shallow(b);
        if a == b {
            return true;
        }

        match (&a, &b) {
            (Ty::Unknown, _) | (_, Ty::Unknown) => !strict,
            (Ty::Never, _) | (_, Ty::Never) => !strict,

            (Ty::Infer(id), _) => {
                if !self.occurs(*id, &b, 0) {
                    self.bind(*id, b);
                }
                true
            }
            (_, Ty::Infer(id)) => {
                if !self.occurs(*id, &a, 0) {
                    self.bind(*id, a);
                }
                true
            }

            (Ty::IntVar(id), Ty::Primitive(p)) if p.is_integer() => {
                self.bind(*id, b);
                true
            }
            (Ty::Primitive(p), Ty::IntVar(id)) if p.is_integer() => {
                self.bind(*id, a);
                true
            }
            (Ty::IntVar(id1), Ty::IntVar(_)) => {
                self.bind(*id1, b);
                true
            }

            (Ty::FloatVar(id), Ty::Primitive(p)) if p.is_float() => {
                self.bind(*id, b);
                true
            }
            (Ty::Primitive(p), Ty::FloatVar(id)) if p.is_float() => {
                self.bind(*id, a);
                true
            }
            (Ty::FloatVar(id1), Ty::FloatVar(_)) => {
                self.bind(*id1, b);
                true
            }

            (Ty::Adt { def: d1, args: a1 }, Ty::Adt { def: d2, args: a2 }) => {
                if d1 != d2 {
                    return false;
                }
                let n = a1.len().min(a2.len());
                for i in 0..n {
                    if !self.unify_inner(&a1[i], &a2[i], strict, depth + 1) {
                        return false;
                    }
                }
                true
            }
            (Ty::Primitive(p1), Ty::Primitive(p2)) => p1 == p2,
            (
                Ty::Ref {
                    mutable: m1,
                    inner: i1,
                },
                Ty::Ref {
                    mutable: m2,
                    inner: i2,
                },
            ) => {
                // In strict impl matching (`&mut T` vs `&T`), require mutability equality unless
                // coercing during local inference (where `&mut T` coerces to `&T`).
                if strict && m1 != m2 {
                    return false;
                }
                self.unify_inner(i1, i2, strict, depth + 1)
            }
            (Ty::Ptr { inner: i1, .. }, Ty::Ptr { inner: i2, .. }) => {
                self.unify_inner(i1, i2, strict, depth + 1)
            }
            (Ty::Slice(i1), Ty::Slice(i2)) | (Ty::Array(i1), Ty::Array(i2)) => {
                self.unify_inner(i1, i2, strict, depth + 1)
            }
            (Ty::Tuple(e1), Ty::Tuple(e2)) => {
                if e1.len() != e2.len() {
                    return false;
                }
                e1.iter()
                    .zip(e2.iter())
                    .all(|(x, y)| self.unify_inner(x, y, strict, depth + 1))
            }
            (
                Ty::FnPtr {
                    params: p1,
                    ret: r1,
                },
                Ty::FnPtr {
                    params: p2,
                    ret: r2,
                },
            )
            | (
                Ty::Closure {
                    params: p1,
                    ret: r1,
                },
                Ty::Closure {
                    params: p2,
                    ret: r2,
                },
            ) => {
                if p1.len() != p2.len() {
                    return false;
                }
                p1.iter()
                    .zip(p2.iter())
                    .all(|(x, y)| self.unify_inner(x, y, strict, depth + 1))
                    && self.unify_inner(r1, r2, strict, depth + 1)
            }
            (Ty::RigidParam { id: i1, .. }, Ty::RigidParam { id: i2, .. }) => i1 == i2,
            (Ty::DynTrait(b1), Ty::DynTrait(b2)) | (Ty::ImplTrait(b1), Ty::ImplTrait(b2)) => {
                match (b1.first(), b2.first()) {
                    (Some(x), Some(y)) if x.trait_def == y.trait_def => {
                        let n = x.args.len().min(y.args.len());
                        (0..n).all(|i| self.unify_inner(&x.args[i], &y.args[i], strict, depth + 1))
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }
}
