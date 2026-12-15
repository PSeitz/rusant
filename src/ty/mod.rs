pub mod infer;
mod infer_expr;
pub mod lower;
pub mod solve;

use rustc_hash::FxHashSet;

use crate::index::{DefRef, WorkspaceIndex};
use crate::parse::{PrimTy, TypeHead};
use crate::resolve::core_trait;

pub use infer::{InferResult, infer_body};
pub use lower::FnSig;

pub struct Solver<'a> {
    pub index: &'a mut WorkspaceIndex,
    pub table: &'a mut UnifyTable,
    pub(crate) active_assoc_traits: FxHashSet<DefRef>,
}

impl<'a> Solver<'a> {
    pub fn new(index: &'a mut WorkspaceIndex, table: &'a mut UnifyTable) -> Self {
        Self {
            index,
            table,
            active_assoc_traits: FxHashSet::default(),
        }
    }
}

pub fn core_fn_traits(index: &mut WorkspaceIndex) -> [Option<DefRef>; 3] {
    [
        core_trait(index, "FnOnce"),
        core_trait(index, "FnMut"),
        core_trait(index, "Fn"),
    ]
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

    pub fn fold(&self, f: &mut impl FnMut(&Ty) -> Ty) -> Self {
        Self {
            trait_def: self.trait_def,
            args: self.args.iter().map(&mut *f).collect(),
            assoc_bindings: self
                .assoc_bindings
                .iter()
                .map(|(k, v)| (k.clone(), f(v)))
                .collect(),
        }
    }

    pub fn any_ty(&self, f: &mut impl FnMut(&Ty) -> bool) -> bool {
        self.args.iter().any(&mut *f) || self.assoc_bindings.iter().any(|(_, v)| f(v))
    }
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
    Unknown,
}

impl Ty {
    pub fn unit() -> Self {
        Ty::Tuple(Vec::new())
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

    /// Map immediate child `Ty`s through `f`.
    pub fn fold(&self, f: &mut impl FnMut(&Ty) -> Ty) -> Ty {
        match self {
            Ty::Adt { def, args } => Ty::Adt {
                def: *def,
                args: args.iter().map(f).collect(),
            },
            Ty::Ref { mutable, inner } => Ty::Ref {
                mutable: *mutable,
                inner: Box::new(f(inner)),
            },
            Ty::Ptr { mutable, inner } => Ty::Ptr {
                mutable: *mutable,
                inner: Box::new(f(inner)),
            },
            Ty::Slice(inner) => Ty::Slice(Box::new(f(inner))),
            Ty::Array(inner) => Ty::Array(Box::new(f(inner))),
            Ty::Tuple(elems) => Ty::Tuple(elems.iter().map(f).collect()),
            Ty::Fn {
                params,
                ret,
                is_closure,
            } => Ty::Fn {
                params: params.iter().map(&mut *f).collect(),
                ret: Box::new(f(ret)),
                is_closure: *is_closure,
            },
            Ty::Opaque { is_dyn, bounds } => Ty::Opaque {
                is_dyn: *is_dyn,
                bounds: bounds.iter().map(|b| b.fold(f)).collect(),
            },
            Ty::RigidParam { id, name, bounds } => Ty::RigidParam {
                id: *id,
                name: name.clone(),
                bounds: bounds.iter().map(|b| b.fold(f)).collect(),
            },
            Ty::Projection {
                self_ty,
                trait_def,
                trait_args,
                assoc,
            } => Ty::Projection {
                self_ty: Box::new(f(self_ty)),
                trait_def: *trait_def,
                trait_args: trait_args.iter().map(f).collect(),
                assoc: assoc.clone(),
            },
            leaf => leaf.clone(),
        }
    }

    /// True if `f` returns true for any immediate child `Ty`.
    pub fn any_child(&self, f: &mut impl FnMut(&Ty) -> bool) -> bool {
        match self {
            Ty::Adt { args, .. } | Ty::Tuple(args) => args.iter().any(f),
            Ty::Ref { inner, .. } | Ty::Ptr { inner, .. } | Ty::Slice(inner) | Ty::Array(inner) => {
                f(inner)
            }
            Ty::Fn { params, ret, .. } => params.iter().any(&mut *f) || f(ret),
            Ty::Opaque { bounds, .. } | Ty::RigidParam { bounds, .. } => {
                bounds.iter().any(|b| b.any_ty(f))
            }
            Ty::Projection {
                self_ty,
                trait_args,
                ..
            } => f(self_ty) || trait_args.iter().any(f),
            _ => false,
        }
    }

    pub fn format(&self, index: &WorkspaceIndex) -> String {
        match self {
            Ty::Adt { def, args } => {
                let name = index.get_def(*def).name.as_str();
                if args.is_empty() {
                    name.to_string()
                } else {
                    format!("{name}<{}>", join_tys(args, index))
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
            Ty::Slice(inner) => format!("[{}]", inner.format(index)),
            Ty::Array(inner) => format!("[{}; _]", inner.format(index)),
            Ty::Tuple(es) if es.is_empty() => "()".to_string(),
            Ty::Tuple(es) if es.len() == 1 => format!("({},)", es[0].format(index)),
            Ty::Tuple(es) => format!("({})", join_tys(es, index)),
            Ty::Fn {
                params,
                ret,
                is_closure,
            } => {
                let (p, r) = (join_tys(params, index), ret.format(index));
                if *is_closure {
                    format!("impl Fn({p}) -> {r}")
                } else if r == "()" {
                    format!("fn({p})")
                } else {
                    format!("fn({p}) -> {r}")
                }
            }
            Ty::RigidParam { name, .. } => name.clone(),
            Ty::Opaque { is_dyn, bounds } => {
                format!(
                    "{} {}",
                    if *is_dyn { "dyn" } else { "impl" },
                    format_bounds(bounds, index)
                )
            }
            Ty::Projection {
                self_ty,
                trait_def,
                assoc,
                ..
            } => {
                format!(
                    "<{} as {}>::{assoc}",
                    self_ty.format(index),
                    index.get_def(*trait_def).name
                )
            }
            Ty::Infer(_) | Ty::Unknown => "{unknown}".to_string(),
            Ty::Never => "!".to_string(),
        }
    }
}

fn join_tys(tys: &[Ty], index: &WorkspaceIndex) -> String {
    tys.iter()
        .map(|t| t.format(index))
        .collect::<Vec<_>>()
        .join(", ")
}

fn format_bounds(bounds: &[TraitBound], index: &WorkspaceIndex) -> String {
    bounds
        .iter()
        .map(|b| {
            let name = index.get_def(b.trait_def).name.as_str();
            let mut items: Vec<String> = b.args.iter().map(|a| a.format(index)).collect();
            items.extend(
                b.assoc_bindings
                    .iter()
                    .map(|(k, v)| format!("{k} = {}", v.format(index))),
            );
            if items.is_empty() {
                name.to_string()
            } else {
                format!("{name}<{}>", items.join(", "))
            }
        })
        .collect::<Vec<_>>()
        .join(" + ")
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum InferVarKind {
    General,
    Int,
    Float,
}

#[derive(Debug, Clone)]
enum InferVar {
    Unbound(InferVarKind),
    Bound(Ty),
}

pub struct Snapshot {
    undo_len: usize,
    vars_len: usize,
}

#[derive(Default)]
pub struct UnifyTable {
    vars: Vec<InferVar>,
    undo: Vec<(usize, InferVar)>,
}

impl UnifyTable {
    fn alloc(&mut self, kind: InferVarKind) -> Ty {
        let id = self.vars.len() as u32;
        self.vars.push(InferVar::Unbound(kind));
        Ty::Infer(id)
    }

    pub fn new_var(&mut self) -> Ty {
        self.alloc(InferVarKind::General)
    }
    pub fn new_int_var(&mut self) -> Ty {
        self.alloc(InferVarKind::Int)
    }
    pub fn new_float_var(&mut self) -> Ty {
        self.alloc(InferVarKind::Float)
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
            self.vars[idx] = prev;
        }
        self.vars.truncate(snap.vars_len);
    }

    fn bind(&mut self, id: u32, ty: Ty) {
        let idx = id as usize;
        let prev = std::mem::replace(&mut self.vars[idx], InferVar::Bound(ty));
        self.undo.push((idx, prev));
    }

    fn var_kind(&self, id: u32) -> InferVarKind {
        match self.vars.get(id as usize) {
            Some(InferVar::Unbound(k)) => *k,
            _ => InferVarKind::General,
        }
    }

    pub fn is_int_var(&self, ty: &Ty) -> bool {
        matches!(self.resolve_shallow(ty), Ty::Infer(id) if self.var_kind(id) == InferVarKind::Int)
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

    /// Resolve all bound variables; replace unbound int -> `i32`, float -> `f64`, general -> `Unknown`.
    pub fn resolve_with_defaults(&self, ty: &Ty) -> Ty {
        self.resolve_with_defaults_inner(ty, 0)
    }

    fn resolve_with_defaults_inner(&self, ty: &Ty, depth: u8) -> Ty {
        if depth > 24 {
            return Ty::Unknown;
        }
        let shallow = self.resolve_shallow(ty);
        if let Ty::Infer(id) = shallow {
            return match self.var_kind(id) {
                InferVarKind::Int => Ty::Primitive(PrimTy::I32),
                InferVarKind::Float => Ty::Primitive(PrimTy::F64),
                InferVarKind::General => Ty::Unknown,
            };
        }
        shallow.fold(&mut |child| self.resolve_with_defaults_inner(child, depth + 1))
    }

    fn occurs(&self, id: u32, ty: &Ty, depth: u8) -> bool {
        if depth > 24 {
            return true;
        }
        let t = self.resolve_shallow(ty);
        match t {
            Ty::Infer(other) => other == id,
            _ => t.any_child(&mut |child| self.occurs(id, child, depth + 1)),
        }
    }

    /// Lenient unification for local type inference (`Unknown` and `Never` unify with any type).
    pub fn unify(&mut self, a: &Ty, b: &Ty) -> bool {
        self.unify_inner(a, b, false, 0)
    }

    /// Strict unification for trait and inherent impl matching (requires concrete structure).
    pub fn unify_strict(&mut self, a: &Ty, b: &Ty) -> bool {
        self.unify_inner(a, b, true, 0)
    }

    pub fn unify_strict_all(&mut self, a: &[Ty], b: &[Ty]) -> bool {
        self.unify_slice(a, b, true, 0)
    }

    fn unify_slice(&mut self, a: &[Ty], b: &[Ty], strict: bool, depth: u8) -> bool {
        a.iter()
            .zip(b)
            .all(|(x, y)| self.unify_inner(x, y, strict, depth))
    }

    fn unify_var(&mut self, id: u32, other: Ty) -> bool {
        let k1 = self.var_kind(id);
        if let Ty::Infer(id2) = other {
            let k2 = self.var_kind(id2);
            return match (k1, k2) {
                (_, InferVarKind::General) => {
                    self.bind(id2, Ty::Infer(id));
                    true
                }
                (InferVarKind::General, _) => {
                    self.bind(id, other);
                    true
                }
                _ if k1 == k2 => {
                    self.bind(id, other);
                    true
                }
                _ => false,
            };
        }
        let ok = match k1 {
            InferVarKind::General => true,
            InferVarKind::Int => matches!(other, Ty::Primitive(p) if p.is_integer()),
            InferVarKind::Float => matches!(other, Ty::Primitive(p) if p.is_float()),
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
            ) if d1 == d2 => {
                matches!((b1.first(), b2.first()), (Some(x), Some(y)) if x.trait_def == y.trait_def
                    && self.unify_slice(&x.args, &y.args, strict, d))
            }
            _ => false,
        }
    }
}
