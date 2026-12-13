use ra_ap_syntax::ast;
use rustc_hash::FxHashMap;

use crate::index::{DefRef, ImplRef, ModId, WorkspaceIndex};
use crate::parse::{DefKind, GenericsDef, SyntaxType, extract_syntax_type};
use crate::resolve::{Namespace, ResolvedItem, ensure_lang_items, resolve_path};
use crate::ty::solve::trait_supertraits;
use crate::ty::{TraitBound, Ty, UnifyTable};

#[derive(Debug, Clone)]
pub struct FnSig {
    pub params: Vec<Ty>,
    pub ret: Ty,
    /// Trait bounds on generic parameters referenced in `params` (e.g. `F: FnMut(Self::Item) -> B`),
    /// used to propagate closure parameter/return types at call sites.
    pub param_bounds: Vec<(Ty, TraitBound)>,
}

#[derive(Debug, Clone)]
pub struct LoweringCtx {
    pub mod_id: ModId,
    pub self_ty: Option<Ty>,
    /// Enclosing trait (when lowering a trait method signature), so `Self::Assoc` lowers to
    /// `<Self as Trait>::Assoc`.
    pub trait_context: Option<(DefRef, Vec<Ty>)>,
    pub params: FxHashMap<String, Ty>,
    /// Raw syntax bounds per generic param name (from an `impl` header's generics/`where`),
    /// allowing `T::Assoc` in `where` clauses or assoc type RHS to lower to `<T as Trait>::Assoc`.
    pub param_syntax_bounds: FxHashMap<String, Vec<SyntaxType>>,
    /// Extra trait bounds gathered from `where` clauses (e.g. `where T::Item: Foo`).
    pub extra_bounds: Vec<(Ty, TraitBound)>,
}

impl LoweringCtx {
    pub fn new(mod_id: ModId) -> Self {
        Self {
            mod_id,
            self_ty: None,
            trait_context: None,
            params: FxHashMap::default(),
            param_syntax_bounds: FxHashMap::default(),
            extra_bounds: Vec::new(),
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

    /// Record syntax bounds from `generics` so `T::Assoc` lowers cleanly even when `T` is
    /// already instantiated to a concrete type or inference variable.
    pub fn record_syntax_bounds(&mut self, generics: &GenericsDef) {
        for p in &generics.params {
            if !p.bounds.is_empty() {
                self.param_syntax_bounds
                    .entry(p.name.clone())
                    .or_default()
                    .extend(p.bounds.iter().cloned());
            }
        }
        for wb in &generics.where_bounds {
            if let SyntaxType::Path { segments, .. } = &wb.ty
                && segments.len() == 1
                && !wb.bounds.is_empty()
            {
                self.param_syntax_bounds
                    .entry(segments[0].clone())
                    .or_default()
                    .extend(wb.bounds.iter().cloned());
            }
        }
    }

    /// Populate rigid generic parameters (with their bounds and `where` bounds) for an item
    /// body being analyzed (function, method, impl block).
    pub fn add_rigid_generics(
        &mut self,
        index: &mut WorkspaceIndex,
        table: &mut UnifyTable,
        generics: &GenericsDef,
        next_rigid_id: &mut u32,
    ) {
        // First pass: register all rigid param identities so bounds can reference sibling params.
        let mut ids = Vec::with_capacity(generics.params.len());
        for p in &generics.params {
            let id = *next_rigid_id;
            *next_rigid_id += 1;
            self.params.insert(
                p.name.clone(),
                Ty::RigidParam {
                    id,
                    name: p.name.clone(),
                    bounds: Vec::new(),
                },
            );
            ids.push((p.name.clone(), id));
        }

        // Second pass: lower inline bounds `T: Trait + Other`.
        for (p, (name, id)) in generics.params.iter().zip(ids.iter()) {
            let mut lowered_bounds = Vec::new();
            for b in &p.bounds {
                if let Some(tb) = lower_trait_bound(index, table, self, b, 0) {
                    lowered_bounds.push(tb);
                }
            }
            if !lowered_bounds.is_empty() {
                self.params.insert(
                    name.clone(),
                    Ty::RigidParam {
                        id: *id,
                        name: name.clone(),
                        bounds: lowered_bounds,
                    },
                );
            }
        }

        // Third pass: lower `where` clause bounds and attach them to matching rigid params.
        for wb in &generics.where_bounds {
            let mut bounds = Vec::new();
            for b in &wb.bounds {
                if let Some(tb) = lower_trait_bound(index, table, self, b, 0) {
                    bounds.push(tb);
                }
            }
            if bounds.is_empty() {
                continue;
            }
            if let SyntaxType::Path { segments, .. } = &wb.ty
                && segments.len() == 1
                && let Some(Ty::RigidParam {
                    id,
                    name,
                    bounds: existing,
                }) = self.params.get_mut(&segments[0])
            {
                let _ = (id, name);
                existing.extend(bounds);
                continue;
            }
            let subject = lower_syntax_type(index, table, self, &wb.ty, 0);
            for tb in bounds {
                self.extra_bounds.push((subject.clone(), tb));
            }
        }
    }
}

pub fn lower_ast_type(
    index: &mut WorkspaceIndex,
    table: &mut UnifyTable,
    ctx: &LoweringCtx,
    ast_ty: &ast::Type,
) -> Ty {
    let Some(st) = extract_syntax_type(ast_ty) else {
        return Ty::Unknown;
    };
    lower_syntax_type(index, table, ctx, &st, 0)
}

pub fn lower_syntax_type(
    index: &mut WorkspaceIndex,
    table: &mut UnifyTable,
    ctx: &LoweringCtx,
    st: &SyntaxType,
    depth: u8,
) -> Ty {
    if depth > 16 {
        return Ty::Unknown;
    }
    match st {
        SyntaxType::Never => Ty::Never,
        SyntaxType::Infer => table.new_var(),
        SyntaxType::Ref { mutable, inner } => Ty::Ref {
            mutable: *mutable,
            inner: Box::new(lower_syntax_type(index, table, ctx, inner, depth + 1)),
        },
        SyntaxType::Ptr { mutable, inner } => Ty::Ptr {
            mutable: *mutable,
            inner: Box::new(lower_syntax_type(index, table, ctx, inner, depth + 1)),
        },
        SyntaxType::Slice(inner) => {
            Ty::Slice(Box::new(lower_syntax_type(index, table, ctx, inner, depth + 1)))
        }
        SyntaxType::Array(inner) => {
            Ty::Array(Box::new(lower_syntax_type(index, table, ctx, inner, depth + 1)))
        }
        SyntaxType::Tuple(elems) => Ty::Tuple(
            elems
                .iter()
                .map(|e| lower_syntax_type(index, table, ctx, e, depth + 1))
                .collect(),
        ),
        SyntaxType::FnPtr { params, ret } => Ty::FnPtr {
            params: params
                .iter()
                .map(|p| lower_syntax_type(index, table, ctx, p, depth + 1))
                .collect(),
            ret: Box::new(
                ret.as_ref()
                    .map(|r| lower_syntax_type(index, table, ctx, r, depth + 1))
                    .unwrap_or_else(Ty::unit),
            ),
        },
        SyntaxType::DynTrait(bounds) => {
            let lowered: Vec<TraitBound> = bounds
                .iter()
                .filter_map(|b| lower_trait_bound(index, table, ctx, b, depth + 1))
                .collect();
            if lowered.is_empty() {
                Ty::Unknown
            } else {
                Ty::DynTrait(lowered)
            }
        }
        SyntaxType::ImplTrait(bounds) => {
            let lowered: Vec<TraitBound> = bounds
                .iter()
                .filter_map(|b| lower_trait_bound(index, table, ctx, b, depth + 1))
                .collect();
            if lowered.is_empty() {
                Ty::Unknown
            } else {
                Ty::ImplTrait(lowered)
            }
        }
        SyntaxType::QualifiedPath {
            self_ty,
            trait_segments,
            trait_args,
            assoc,
        } => {
            let lowered_self = lower_syntax_type(index, table, ctx, self_ty, depth + 1);
            if trait_segments.is_empty() {
                return lower_assoc_on_ty(index, table, ctx, &lowered_self, assoc, false);
            }
            let trait_def = resolve_path(index, &ctx.mod_id, trait_segments, Namespace::Type)
                .into_iter()
                .find_map(|r| match r {
                    ResolvedItem::Def(d) if index.get_def(d).kind == DefKind::Trait => Some(d),
                    _ => None,
                });
            let Some(trait_def) = trait_def else {
                return Ty::Unknown;
            };
            let lowered_args = trait_args
                .iter()
                .map(|a| lower_syntax_type(index, table, ctx, a, depth + 1))
                .collect();
            Ty::Projection {
                self_ty: Box::new(lowered_self),
                trait_def,
                trait_args: lowered_args,
                assoc: assoc.clone(),
            }
        }
        SyntaxType::Path {
            segments,
            args,
            assoc_bindings,
        } => lower_path_type(index, table, ctx, segments, args, assoc_bindings, depth),
    }
}

fn lower_path_type(
    index: &mut WorkspaceIndex,
    table: &mut UnifyTable,
    ctx: &LoweringCtx,
    segments: &[String],
    args: &[SyntaxType],
    assoc_bindings: &[(String, SyntaxType)],
    depth: u8,
) -> Ty {
    if segments.is_empty() {
        return Ty::Unknown;
    }

    // `Self` or `Self::Assoc`.
    if segments[0] == "Self" {
        let self_ty = ctx.self_ty.clone().unwrap_or(Ty::Unknown);
        if segments.len() == 1 {
            return self_ty;
        }
        if segments.len() == 2 {
            return lower_assoc_on_ty(index, table, ctx, &self_ty, &segments[1], true);
        }
    }

    // In-scope generic parameter `T` or `T::Assoc`.
    if let Some(param_ty) = ctx.params.get(&segments[0]).cloned() {
        if segments.len() == 1 {
            return param_ty;
        }
        if segments.len() == 2 {
            let direct = lower_assoc_on_ty(index, table, ctx, &param_ty, &segments[1], false);
            if !direct.is_unknown() {
                return direct;
            }
            if let Some(st_bounds) = ctx.param_syntax_bounds.get(&segments[0]).cloned() {
                for st_b in st_bounds {
                    if let Some(tb) = lower_trait_bound(index, table, ctx, &st_b, depth + 1) {
                        let all = std::iter::once(tb.clone()).chain(trait_supertraits(
                            index,
                            table,
                            tb.trait_def,
                            &tb.args,
                        ));
                        for b in all {
                            for (k, v) in &b.assoc_bindings {
                                if k == &segments[1] {
                                    return v.clone();
                                }
                            }
                            if trait_declares_assoc(index, b.trait_def, &segments[1]) {
                                return Ty::Projection {
                                    self_ty: Box::new(param_ty),
                                    trait_def: b.trait_def,
                                    trait_args: b.args,
                                    assoc: segments[1].clone(),
                                };
                            }
                        }
                    }
                }
            }
            return Ty::Unknown;
        }
    }

    let resolved = resolve_path(index, &ctx.mod_id, segments, Namespace::Type);
    for item in resolved {
        match item {
            ResolvedItem::Primitive(p) => return Ty::Primitive(p),
            ResolvedItem::Def(def_ref) => {
                let kind = index.get_def(def_ref).kind;
                match kind {
                    DefKind::Struct | DefKind::Enum | DefKind::Union => {
                        let lowered_args =
                            lower_generic_args_for_def(index, table, ctx, def_ref, args, depth + 1);
                        return Ty::Adt {
                            def: def_ref,
                            args: lowered_args,
                        };
                    }
                    DefKind::TypeAlias => {
                        return expand_type_alias(index, table, ctx, def_ref, args, depth + 1);
                    }
                    DefKind::Trait => {
                        let lowered_args = args
                            .iter()
                            .map(|a| lower_syntax_type(index, table, ctx, a, depth + 1))
                            .collect();
                        let lowered_assoc = assoc_bindings
                            .iter()
                            .map(|(k, v)| {
                                (k.clone(), lower_syntax_type(index, table, ctx, v, depth + 1))
                            })
                            .collect();
                        return Ty::DynTrait(vec![TraitBound {
                            trait_def: def_ref,
                            args: lowered_args,
                            assoc_bindings: lowered_assoc,
                        }]);
                    }
                    _ => {}
                }
            }
            ResolvedItem::Module(_) => {}
        }
    }
    Ty::Unknown
}

fn lower_assoc_on_ty(
    index: &mut WorkspaceIndex,
    table: &mut UnifyTable,
    ctx: &LoweringCtx,
    ty: &Ty,
    assoc: &str,
    is_self: bool,
) -> Ty {
    let resolved = table.resolve_shallow(ty);

    // Inside a trait definition/method, `Self::Assoc` projects from the enclosing trait (or supertrait).
    if is_self && let Some((trait_def, trait_args)) = &ctx.trait_context {
        let root = TraitBound {
            trait_def: *trait_def,
            args: trait_args.clone(),
            assoc_bindings: Vec::new(),
        };
        let all = std::iter::once(root).chain(trait_supertraits(index, table, *trait_def, trait_args));
        for tb in all {
            if trait_declares_assoc(index, tb.trait_def, assoc) {
                return Ty::Projection {
                    self_ty: Box::new(resolved),
                    trait_def: tb.trait_def,
                    trait_args: tb.args,
                    assoc: assoc.to_string(),
                };
            }
        }
    }

    let bounds: Vec<TraitBound> = match &resolved {
        Ty::RigidParam { bounds, .. } | Ty::DynTrait(bounds) | Ty::ImplTrait(bounds) => {
            bounds.clone()
        }
        _ => Vec::new(),
    };

    for b in &bounds {
        for (k, v) in &b.assoc_bindings {
            if k == assoc {
                return v.clone();
            }
        }
        let all_traits = std::iter::once(b.clone())
            .chain(trait_supertraits(index, table, b.trait_def, &b.args));
        for tb in all_traits {
            for (k, v) in &tb.assoc_bindings {
                if k == assoc {
                    return v.clone();
                }
            }
            if trait_declares_assoc(index, tb.trait_def, assoc) {
                return Ty::Projection {
                    self_ty: Box::new(resolved),
                    trait_def: tb.trait_def,
                    trait_args: tb.args,
                    assoc: assoc.to_string(),
                };
            }
        }
    }

    Ty::Unknown
}

pub fn trait_declares_assoc(index: &WorkspaceIndex, trait_def: DefRef, assoc: &str) -> bool {
    index
        .children_by_parent
        .get(&trait_def)
        .is_some_and(|children| {
            children.iter().any(|&c| {
                let d = index.get_def(c);
                d.kind == DefKind::TypeAlias && d.name == assoc
            })
        })
}

pub fn lower_trait_bound(
    index: &mut WorkspaceIndex,
    table: &mut UnifyTable,
    ctx: &LoweringCtx,
    st: &SyntaxType,
    depth: u8,
) -> Option<TraitBound> {
    if depth > 16 {
        return None;
    }
    let SyntaxType::Path {
        segments,
        args,
        assoc_bindings,
    } = st
    else {
        return None;
    };
    let resolved = resolve_path(index, &ctx.mod_id, segments, Namespace::Type);
    let trait_def = resolved.into_iter().find_map(|r| match r {
        ResolvedItem::Def(d) if index.get_def(d).kind == DefKind::Trait => Some(d),
        _ => None,
    })?;
    let lowered_args = args
        .iter()
        .map(|a| lower_syntax_type(index, table, ctx, a, depth + 1))
        .collect();
    let lowered_assoc = assoc_bindings
        .iter()
        .map(|(k, v)| (k.clone(), lower_syntax_type(index, table, ctx, v, depth + 1)))
        .collect();
    Some(TraitBound {
        trait_def,
        args: lowered_args,
        assoc_bindings: lowered_assoc,
    })
}

fn lower_generic_args_for_def(
    index: &mut WorkspaceIndex,
    table: &mut UnifyTable,
    caller_ctx: &LoweringCtx,
    def_ref: DefRef,
    explicit_args: &[SyntaxType],
    depth: u8,
) -> Vec<Ty> {
    let mut lowered: Vec<Ty> = explicit_args
        .iter()
        .map(|a| lower_syntax_type(index, table, caller_ctx, a, depth + 1))
        .collect();

    let generics = index.get_def(def_ref).generics.clone();
    let Some(generics) = generics else {
        return lowered;
    };
    if lowered.len() >= generics.params.len() {
        return lowered;
    }

    // Fill omitted type parameters using default type arguments (e.g. `Vec<T, A = Global>`),
    // or fresh inference variables when no default is declared.
    let mut def_ctx = LoweringCtx::new(index.def_mod_id(def_ref));
    for (p, ty) in generics.params.iter().zip(lowered.iter()) {
        def_ctx.params.insert(p.name.clone(), ty.clone());
    }
    for p in generics.params.iter().skip(lowered.len()) {
        let arg_ty = if let Some(default_st) = &p.default {
            lower_syntax_type(index, table, &def_ctx, default_st, depth + 1)
        } else {
            table.new_var()
        };
        def_ctx.params.insert(p.name.clone(), arg_ty.clone());
        lowered.push(arg_ty);
    }
    lowered
}

fn expand_type_alias(
    index: &mut WorkspaceIndex,
    table: &mut UnifyTable,
    caller_ctx: &LoweringCtx,
    alias_def: DefRef,
    explicit_args: &[SyntaxType],
    depth: u8,
) -> Ty {
    if depth > 14 {
        return Ty::Unknown;
    }
    let Some(rhs) = index.get_def(alias_def).return_type.clone() else {
        return Ty::Unknown;
    };
    let generics = index.get_def(alias_def).generics.clone();
    let mut alias_ctx = LoweringCtx::new(index.def_mod_id(alias_def));
    if let Some(g) = generics {
        for (i, p) in g.params.iter().enumerate() {
            let arg_ty = if let Some(st) = explicit_args.get(i) {
                lower_syntax_type(index, table, caller_ctx, st, depth + 1)
            } else if let Some(default_st) = &p.default {
                lower_syntax_type(index, table, &alias_ctx, default_st, depth + 1)
            } else {
                table.new_var()
            };
            alias_ctx.params.insert(p.name.clone(), arg_ty);
        }
    }
    lower_syntax_type(index, table, &alias_ctx, &rhs, depth + 1)
}

/// Lower a function or method signature with optional `self_ty`, impl generic bindings,
/// enclosing trait context, and explicit turbofish generic arguments.
pub fn fn_signature(
    index: &mut WorkspaceIndex,
    table: &mut UnifyTable,
    fn_def: DefRef,
    self_ty: Option<Ty>,
    impl_bindings: Option<&FxHashMap<String, Ty>>,
    trait_context: Option<(DefRef, Vec<Ty>)>,
    explicit_args: &[Ty],
) -> FnSig {
    let def = index.get_def(fn_def).clone();
    let mod_id = index.def_mod_id(fn_def);
    let mut ctx = LoweringCtx::new(mod_id)
        .with_self_ty(self_ty.clone())
        .with_trait_context(trait_context);

    if let Some(bindings) = impl_bindings {
        for (k, v) in bindings {
            ctx.params.insert(k.clone(), v.clone());
        }
    } else if let Some(impl_idx) = def.impl_idx {
        let iref = ImplRef {
            file_id: fn_def.file_id,
            impl_idx,
        };
        let imp = index.get_impl(iref).clone();
        if let Some(g) = &imp.generics {
            for p in &g.params {
                ctx.params.insert(p.name.clone(), table.new_var());
            }
        }
        if let Some(sty) = &self_ty {
            let imp_self = lower_syntax_type(index, table, &ctx, &imp.self_ty, 0);
            table.unify(&imp_self, sty);
        }
    }

    // Bind function's own generic params to `explicit_args` or fresh inference vars.
    if let Some(g) = &def.generics {
        for (i, p) in g.params.iter().enumerate() {
            let ty = explicit_args
                .get(i)
                .cloned()
                .unwrap_or_else(|| table.new_var());
            ctx.params.insert(p.name.clone(), ty);
        }
    }

    // Collect generic parameter bounds (inline + `where`) so call sites can infer closure args.
    let mut param_bounds = Vec::new();
    if let Some(g) = &def.generics {
        for p in &g.params {
            if let Some(pty) = ctx.params.get(&p.name).cloned() {
                for b in &p.bounds {
                    if let Some(tb) = lower_trait_bound(index, table, &ctx, b, 0) {
                        param_bounds.push((pty.clone(), tb));
                    }
                }
            }
        }
        for wb in &g.where_bounds {
            let subject = lower_syntax_type(index, table, &ctx, &wb.ty, 0);
            for b in &wb.bounds {
                if let Some(tb) = lower_trait_bound(index, table, &ctx, b, 0) {
                    param_bounds.push((subject.clone(), tb));
                }
            }
        }
    }

    let params: Vec<Ty> = def
        .params
        .iter()
        .map(|p| lower_syntax_type(index, table, &ctx, p, 0))
        .collect();

    let mut ret = def
        .return_type
        .as_ref()
        .map(|r| lower_syntax_type(index, table, &ctx, r, 0))
        .unwrap_or_else(Ty::unit);

    // `async fn f() -> T` returns `impl Future<Output = T>`.
    if def.is_async {
        ensure_lang_items(index);
        if let Some(future_def) = index.lang_items.future {
            ret = Ty::ImplTrait(vec![TraitBound {
                trait_def: future_def,
                args: Vec::new(),
                assoc_bindings: vec![("Output".to_string(), ret)],
            }]);
        }
    }

    FnSig {
        params,
        ret,
        param_bounds,
    }
}

/// Lower a struct/union/variant field type given the owner ADT's generic arguments.
pub fn field_type(
    index: &mut WorkspaceIndex,
    table: &mut UnifyTable,
    adt_def: DefRef,
    adt_args: &[Ty],
    field_def: DefRef,
) -> Ty {
    let Some(st) = index.get_def(field_def).field_type.clone() else {
        return Ty::Unknown;
    };
    let mut ctx = LoweringCtx::new(index.def_mod_id(adt_def));
    if let Some(g) = index.get_def(adt_def).generics.clone() {
        for (i, p) in g.params.iter().enumerate() {
            let ty = adt_args
                .get(i)
                .cloned()
                .unwrap_or_else(|| table.new_var());
            ctx.params.insert(p.name.clone(), ty);
        }
    }
    lower_syntax_type(index, table, &ctx, &st, 0)
}

pub fn const_or_static_type(
    index: &mut WorkspaceIndex,
    table: &mut UnifyTable,
    def_ref: DefRef,
) -> Ty {
    let Some(st) = index.get_def(def_ref).return_type.clone() else {
        return Ty::Unknown;
    };
    let ctx = LoweringCtx::new(index.def_mod_id(def_ref));
    lower_syntax_type(index, table, &ctx, &st, 0)
}
