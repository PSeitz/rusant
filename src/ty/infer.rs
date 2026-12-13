use ra_ap_syntax::ast::{self, HasGenericArgs, HasGenericParams, HasName};
use ra_ap_syntax::{AstNode, SyntaxNode, TextRange, TextSize};
use rustc_hash::FxHashMap;

use crate::index::{DefRef, FileId, ModId, WorkspaceIndex};
use crate::parse::{
    DefKind, clean_ident, extract_generics, extract_segment_args, path_segments,
};
use crate::resolve::{Namespace, ResolvedItem, ensure_lang_items, resolve_path};
use crate::ty::lower::{
    FnSig, LoweringCtx, const_or_static_type, field_type, fn_signature, lower_ast_type,
    lower_syntax_type,
};
use crate::ty::solve::{normalize_ty, resolve_method_call};
use crate::ty::{PrimTy, TraitBound, Ty, UnifyTable};

#[derive(Debug, Default)]
pub struct InferResult {
    pub expr_types: FxHashMap<TextRange, Ty>,
    pub pat_types: FxHashMap<TextRange, Ty>,
    pub method_resolutions: FxHashMap<TextRange, DefRef>,
    pub field_resolutions: FxHashMap<TextRange, DefRef>,
    pub path_resolutions: FxHashMap<TextRange, ResolvedItem>,
    pub local_defs: FxHashMap<TextRange, TextRange>,
    pub local_types: FxHashMap<TextRange, Ty>,
    pub self_ty: Option<Ty>,
}

pub(crate) struct LocalBinding {
    pub ty: Ty,
    pub def_range: TextRange,
}

pub(crate) struct InferCtx<'a> {
    pub index: &'a mut WorkspaceIndex,
    pub table: UnifyTable,
    pub lowering: LoweringCtx,
    pub scopes: Vec<FxHashMap<String, LocalBinding>>,
    pub return_ty: Ty,
    pub loop_break_tys: Vec<Ty>,
    pub cached_traits: Option<Vec<DefRef>>,
    pub range_offset: i32,
    pub result: InferResult,
}

/// Infer types and resolutions for the enclosing function, const, or static body containing
/// `target_node`.
pub fn infer_body(
    index: &mut WorkspaceIndex,
    file_id: FileId,
    target_node: &SyntaxNode,
) -> Option<InferResult> {
    let mod_id = enclosing_mod_id(index, file_id, target_node);

    // Find enclosing `Fn`, `Const`, or `Static` body.
    let mut enclosing_fn: Option<ast::Fn> = None;
    let mut enclosing_const: Option<ast::Const> = None;
    let mut enclosing_static: Option<ast::Static> = None;
    let mut enclosing_impl: Option<ast::Impl> = None;
    let mut enclosing_trait: Option<ast::Trait> = None;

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
        if enclosing_impl.is_none()
            && let Some(imp) = ast::Impl::cast(anc.clone())
        {
            enclosing_impl = Some(imp);
        }
        if enclosing_trait.is_none()
            && let Some(tr) = ast::Trait::cast(anc)
        {
            enclosing_trait = Some(tr);
        }
    }

    let mut table = UnifyTable::new();
    let mut lowering = LoweringCtx::new(mod_id.clone());
    let mut next_rigid_id = 0u32;

    if let Some(imp) = &enclosing_impl {
        if let Some(g) = extract_generics(imp.generic_param_list(), imp.where_clause()) {
            lowering.add_rigid_generics(index, &mut table, &g, &mut next_rigid_id);
        }
        if let Some(sty) = imp.self_ty() {
            let lowered = lower_ast_type(index, &mut table, &lowering, &sty);
            lowering.self_ty = Some(lowered);
        }
    } else if let Some(tr) = &enclosing_trait {
        if let Some(g) = extract_generics(tr.generic_param_list(), tr.where_clause()) {
            lowering.add_rigid_generics(index, &mut table, &g, &mut next_rigid_id);
        }
        if let Some(name) = tr.name() {
            let tname = clean_ident(&name.text());
            let trait_def = resolve_path(index, &mod_id, &[tname], Namespace::Type)
                .into_iter()
                .find_map(|r| match r {
                    ResolvedItem::Def(d) if index.get_def(d).kind == DefKind::Trait => Some(d),
                    _ => None,
                });
            if let Some(tdef) = trait_def {
                let trait_args: Vec<Ty> = tr
                    .generic_param_list()
                    .into_iter()
                    .flat_map(|gl| gl.generic_params())
                    .filter_map(|gp| {
                        if let ast::GenericParam::TypeParam(tp) = gp {
                            tp.name()
                                .and_then(|n| lowering.params.get(&clean_ident(&n.text())).cloned())
                        } else {
                            None
                        }
                    })
                    .collect();
                let self_id = next_rigid_id;
                next_rigid_id += 1;
                lowering.trait_context = Some((tdef, trait_args.clone()));
                lowering.self_ty = Some(Ty::RigidParam {
                    id: self_id,
                    name: "Self".to_string(),
                    bounds: vec![TraitBound {
                        trait_def: tdef,
                        args: trait_args,
                        assoc_bindings: Vec::new(),
                    }],
                });
            }
        }
    }

    if let Some(func) = enclosing_fn {
        if let Some(g) = extract_generics(func.generic_param_list(), func.where_clause()) {
            lowering.add_rigid_generics(index, &mut table, &g, &mut next_rigid_id);
        }

        let ret_ty = func
            .ret_type()
            .and_then(|r| r.ty())
            .map(|t| lower_ast_type(index, &mut table, &lowering, &t))
            .unwrap_or_else(Ty::unit);

        let self_ty = lowering.self_ty.clone();
        let mut ctx = InferCtx {
            index,
            table,
            lowering,
            scopes: vec![FxHashMap::default()],
            return_ty: ret_ty.clone(),
            loop_break_tys: Vec::new(),
            cached_traits: None,
            range_offset: 0,
            result: InferResult {
                self_ty,
                ..Default::default()
            },
        };

        if let Some(pl) = func.param_list() {
            if let Some(sp) = pl.self_param() {
                let self_base = ctx.lowering.self_ty.clone().unwrap_or(Ty::Unknown);
                let sp_ty = if let Some(explicit_ty) = sp.ty() {
                    lower_ast_type(ctx.index, &mut ctx.table, &ctx.lowering, &explicit_ty)
                } else if sp.amp_token().is_some() {
                    Ty::Ref {
                        mutable: sp.mut_token().is_some(),
                        inner: Box::new(self_base),
                    }
                } else {
                    self_base
                };
                let range = sp
                    .name()
                    .map(|n| n.syntax().text_range())
                    .unwrap_or_else(|| sp.syntax().text_range());
                ctx.bind_local("self".to_string(), sp_ty, range);
            }

            for param in pl.params() {
                let pty = param
                    .ty()
                    .map(|t| lower_ast_type(ctx.index, &mut ctx.table, &ctx.lowering, &t))
                    .unwrap_or_else(|| ctx.table.new_var());
                if let Some(pat) = param.pat() {
                    ctx.bind_pat(&pat, &pty);
                }
            }
        }

        if let Some(body) = func.body() {
            let expected = ctx.return_ty.clone();
            ctx.infer_block(&body, Some(&expected));
        }

        ctx.finalize_result();
        return Some(ctx.result);
    }

    if let Some(c) = enclosing_const {
        let expected = c
            .ty()
            .map(|t| lower_ast_type(index, &mut table, &lowering, &t))
            .unwrap_or_else(|| table.new_var());
        let mut ctx = InferCtx {
            index,
            table,
            lowering,
            scopes: vec![FxHashMap::default()],
            return_ty: expected.clone(),
            loop_break_tys: Vec::new(),
            cached_traits: None,
            range_offset: 0,
            result: InferResult::default(),
        };
        if let Some(body) = c.body() {
            ctx.infer_expr(&body, Some(&expected));
        }
        ctx.finalize_result();
        return Some(ctx.result);
    }

    if let Some(s) = enclosing_static {
        let expected = s
            .ty()
            .map(|t| lower_ast_type(index, &mut table, &lowering, &t))
            .unwrap_or_else(|| table.new_var());
        let mut ctx = InferCtx {
            index,
            table,
            lowering,
            scopes: vec![FxHashMap::default()],
            return_ty: expected.clone(),
            loop_break_tys: Vec::new(),
            cached_traits: None,
            range_offset: 0,
            result: InferResult::default(),
        };
        if let Some(body) = s.body() {
            ctx.infer_expr(&body, Some(&expected));
        }
        ctx.finalize_result();
        return Some(ctx.result);
    }

    None
}

fn enclosing_mod_id(index: &WorkspaceIndex, file_id: FileId, node: &SyntaxNode) -> ModId {
    let mut mod_id = index.file_mod_id(file_id);
    let mut inline_mods = Vec::new();
    for anc in node.ancestors() {
        if let Some(m) = ast::Module::cast(anc)
            && m.item_list().is_some()
            && let Some(name) = m.name()
        {
            inline_mods.push(clean_ident(&name.text()));
        }
    }
    inline_mods.reverse();
    mod_id.path.extend(inline_mods);
    mod_id
}

impl<'a> InferCtx<'a> {
    pub(crate) fn push_scope(&mut self) {
        self.scopes.push(FxHashMap::default());
    }

    pub(crate) fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    pub(crate) fn map_range(&self, r: TextRange) -> TextRange {
        if self.range_offset == 0 {
            return r;
        }
        let start = (u32::from(r.start()) as i64 + self.range_offset as i64).max(0) as u32;
        let end = (u32::from(r.end()) as i64 + self.range_offset as i64).max(start as i64) as u32;
        TextRange::new(TextSize::from(start), TextSize::from(end))
    }

    pub(crate) fn bind_local(&mut self, name: String, ty: Ty, def_range: TextRange) {
        let mapped = self.map_range(def_range);
        self.result.local_types.insert(mapped, ty.clone());
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name, LocalBinding { ty, def_range: mapped });
        }
    }

    pub(crate) fn lookup_local(&self, name: &str) -> Option<(Ty, TextRange)> {
        for scope in self.scopes.iter().rev() {
            if let Some(b) = scope.get(name) {
                return Some((b.ty.clone(), b.def_range));
            }
        }
        None
    }

    pub(crate) fn normalize(&mut self, ty: &Ty) -> Ty {
        normalize_ty(self.index, &mut self.table, ty, 0)
    }

    pub(crate) fn record_expr(&mut self, expr: &ast::Expr, ty: Ty) -> Ty {
        let r = self.map_range(expr.syntax().text_range());
        self.result.expr_types.insert(r, ty.clone());
        ty
    }

    pub(crate) fn bind_pat(&mut self, pat: &ast::Pat, ty: &Ty) {
        let norm = self.normalize(ty);
        let pat_range = self.map_range(pat.syntax().text_range());
        self.result.pat_types.insert(pat_range, norm.clone());

        match pat {
            ast::Pat::IdentPat(ip) => {
                if let Some(name) = ip.name() {
                    let n = clean_ident(&name.text());
                    let range = name.syntax().text_range();
                    // Check if a bare identifier pattern is actually a unit enum variant or const.
                    let is_ref_or_mut = ip.ref_token().is_some() || ip.mut_token().is_some();
                    if !is_ref_or_mut
                        && ip.pat().is_none()
                        && n.starts_with(|c: char| c.is_uppercase())
                    {
                        let hits = resolve_path(
                            self.index,
                            &self.lowering.mod_id,
                            std::slice::from_ref(&n),
                            Namespace::Value,
                        );
                        if let Some(ResolvedItem::Def(dref)) = hits.first()
                            && matches!(
                                self.index.get_def(*dref).kind,
                                DefKind::Variant | DefKind::Struct | DefKind::Const
                            )
                        {
                            self.result
                                .path_resolutions
                                .insert(pat_range, ResolvedItem::Def(*dref));
                            return;
                        }
                    }
                    let binding_ty = if ip.ref_token().is_some() {
                        Ty::Ref {
                            mutable: ip.mut_token().is_some(),
                            inner: Box::new(norm.clone()),
                        }
                    } else {
                        norm.clone()
                    };
                    self.bind_local(n, binding_ty, range);
                }
                if let Some(sub) = ip.pat() {
                    self.bind_pat(&sub, &norm);
                }
            }
            ast::Pat::TuplePat(tp) => {
                let inner = norm.strip_refs().clone();
                let elems: Vec<Ty> = match &inner {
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
            ast::Pat::RefPat(rp) => {
                let inner = match &norm {
                    Ty::Ref { inner, .. } => (**inner).clone(),
                    _ => self.table.new_var(),
                };
                if let Some(sub) = rp.pat() {
                    self.bind_pat(&sub, &inner);
                }
            }
            ast::Pat::ParenPat(pp) => {
                if let Some(sub) = pp.pat() {
                    self.bind_pat(&sub, &norm);
                }
            }
            ast::Pat::BoxPat(bp) => {
                if let Some(sub) = bp.pat() {
                    let inner = self.table.new_var();
                    self.bind_pat(&sub, &inner);
                }
            }
            ast::Pat::OrPat(op) => {
                for sub in op.pats() {
                    self.bind_pat(&sub, &norm);
                }
            }
            ast::Pat::SlicePat(sp) => {
                let stripped = norm.strip_refs().clone();
                let elem = match &stripped {
                    Ty::Slice(e) | Ty::Array(e) => (**e).clone(),
                    _ => self.table.new_var(),
                };
                let elem_ty = match &norm {
                    Ty::Ref { mutable, .. } => Ty::Ref {
                        mutable: *mutable,
                        inner: Box::new(elem),
                    },
                    _ => elem,
                };
                for sub in sp.pats() {
                    self.bind_pat(&sub, &elem_ty);
                }
            }
            ast::Pat::TupleStructPat(tsp) => {
                self.bind_tuple_struct_pat(tsp, &norm);
            }
            ast::Pat::RecordPat(rp) => {
                self.bind_record_pat(rp, &norm);
            }
            ast::Pat::PathPat(pp) => {
                if let Some(path) = pp.path() {
                    let segs = path_segments(&path);
                    if let Some(item) = self.resolve_pat_path(&segs, &norm) {
                        let pr = self.map_range(path.syntax().text_range());
                        self.result.path_resolutions.insert(pr, item);
                    }
                }
            }
            _ => {}
        }
    }

    fn bind_tuple_struct_pat(&mut self, tsp: &ast::TupleStructPat, expected: &Ty) {
        let Some(path) = tsp.path() else { return };
        let segs = path_segments(&path);
        let Some(ResolvedItem::Def(target_def)) = self.resolve_pat_path(&segs, expected) else {
            for sub in tsp.fields() {
                let v = self.table.new_var();
                self.bind_pat(&sub, &v);
            }
            return;
        };
        let pr = self.map_range(path.syntax().text_range());
        self.result
            .path_resolutions
            .insert(pr, ResolvedItem::Def(target_def));

        let (owner_adt, adt_args, field_owner) = self.extract_adt_for_pat(target_def, expected);
        let field_tys = self.tuple_field_types(owner_adt, &adt_args, field_owner);

        let ref_wrap = match expected {
            Ty::Ref { mutable, .. } => Some(*mutable),
            _ => None,
        };

        for (i, sub) in tsp.fields().enumerate() {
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

    fn tuple_field_types(
        &mut self,
        owner_adt: DefRef,
        adt_args: &[Ty],
        field_owner: DefRef,
    ) -> Vec<Ty> {
        let param_sts = self.index.get_def(field_owner).params.clone();
        if !param_sts.is_empty() {
            let mut ctx = LoweringCtx::new(self.index.def_mod_id(owner_adt));
            if let Some(g) = self.index.get_def(owner_adt).generics.clone() {
                for (i, p) in g.params.iter().enumerate() {
                    let ty = adt_args
                        .get(i)
                        .cloned()
                        .unwrap_or_else(|| self.table.new_var());
                    ctx.params.insert(p.name.clone(), ty);
                }
            }
            return param_sts
                .iter()
                .map(|st| {
                    let raw = lower_syntax_type(self.index, &mut self.table, &ctx, st, 0);
                    self.normalize(&raw)
                })
                .collect();
        }
        let fields = self
            .index
            .children_by_parent
            .get(&field_owner)
            .cloned()
            .unwrap_or_default();
        let mut out = Vec::new();
        for f in fields {
            if self.index.get_def(f).kind == DefKind::Field {
                let raw = field_type(self.index, &mut self.table, owner_adt, adt_args, f);
                out.push(self.normalize(&raw));
            }
        }
        out
    }

    fn bind_record_pat(&mut self, rp: &ast::RecordPat, expected: &Ty) {
        let Some(path) = rp.path() else { return };
        let segs = path_segments(&path);
        let Some(ResolvedItem::Def(target_def)) = self.resolve_pat_path(&segs, expected) else {
            return;
        };
        let pr = self.map_range(path.syntax().text_range());
        self.result
            .path_resolutions
            .insert(pr, ResolvedItem::Def(target_def));

        let (owner_adt, adt_args, field_owner) = self.extract_adt_for_pat(target_def, expected);
        let fields: Vec<DefRef> = self
            .index
            .children_by_parent
            .get(&field_owner)
            .cloned()
            .unwrap_or_default();

        let ref_wrap = match expected {
            Ty::Ref { mutable, .. } => Some(*mutable),
            _ => None,
        };

        let Some(field_list) = rp.record_pat_field_list() else {
            return;
        };
        for rf in field_list.fields() {
            let fname = rf
                .name_ref()
                .map(|nr| clean_ident(&nr.text()))
                .or_else(|| {
                    rf.pat().and_then(|p| match p {
                        ast::Pat::IdentPat(ip) => ip.name().map(|n| clean_ident(&n.text())),
                        _ => None,
                    })
                });
            let Some(fname) = fname else { continue };
            let fdef = fields.iter().copied().find(|&f| {
                let d = self.index.get_def(f);
                d.kind == DefKind::Field && d.name == fname
            });
            if let Some(fd) = fdef {
                if let Some(nr) = rf.name_ref() {
                    let fr = self.map_range(nr.syntax().text_range());
                    self.result.field_resolutions.insert(fr, fd);
                }
            }
            let mut fty = if let Some(fd) = fdef {
                let raw = field_type(self.index, &mut self.table, owner_adt, &adt_args, fd);
                self.normalize(&raw)
            } else {
                self.table.new_var()
            };
            if let Some(mutable) = ref_wrap {
                fty = Ty::Ref {
                    mutable,
                    inner: Box::new(fty),
                };
            }
            if let Some(sub) = rf.pat() {
                self.bind_pat(&sub, &fty);
            }
        }
    }

    fn extract_adt_for_pat(&mut self, target_def: DefRef, expected: &Ty) -> (DefRef, Vec<Ty>, DefRef) {
        let def = self.index.get_def(target_def);
        let owner_adt = if def.kind == DefKind::Variant {
            def.parent_def
                .map(|pidx| DefRef {
                    file_id: target_def.file_id,
                    def_idx: pidx,
                })
                .unwrap_or(target_def)
        } else {
            target_def
        };

        let stripped = expected.strip_refs().clone();
        let adt_args = if let Ty::Adt { def: edef, args } = stripped
            && edef == owner_adt
        {
            args
        } else {
            let n = self
                .index
                .get_def(owner_adt)
                .generics
                .as_ref()
                .map(|g| g.params.len())
                .unwrap_or(0);
            let fresh: Vec<Ty> = (0..n).map(|_| self.table.new_var()).collect();
            let adt_ty = Ty::Adt {
                def: owner_adt,
                args: fresh.clone(),
            };
            self.table.unify(expected.strip_refs(), &adt_ty);
            fresh
        };

        (owner_adt, adt_args, target_def)
    }

    pub(crate) fn resolve_pat_path(&mut self, segs: &[String], expected: &Ty) -> Option<ResolvedItem> {
        if segs.is_empty() {
            return None;
        }
        // `Self::Variant` or `Self` in pattern position.
        if segs[0] == "Self"
            && let Some(self_ty) = self.lowering.self_ty.clone()
            && let Ty::Adt { def, .. } = self_ty.strip_refs()
        {
            if segs.len() == 1 {
                return Some(ResolvedItem::Def(*def));
            }
            if segs.len() == 2
                && let Some(children) = self.index.children_by_parent.get(def)
            {
                for &c in children {
                    if self.index.get_def(c).name == segs[1] {
                        return Some(ResolvedItem::Def(c));
                    }
                }
            }
        }
        let hits = resolve_path(self.index, &self.lowering.mod_id, segs, Namespace::Value);
        if let Some(first) = hits.into_iter().next() {
            return Some(first);
        }
        // Fallback: bare variant matching expected enum type (if brought into scope or unindexed).
        if segs.len() == 1
            && let Ty::Adt { def, .. } = expected.strip_refs()
            && let Some(children) = self.index.children_by_parent.get(def)
        {
            for &c in children {
                if self.index.get_def(c).name == segs[0] {
                    return Some(ResolvedItem::Def(c));
                }
            }
        }
        None
    }

    pub(crate) fn lower_turbofish(&mut self, path: &ast::Path) -> Vec<Ty> {
        let Some(seg) = path.segment() else {
            return Vec::new();
        };
        let (args, _) = extract_segment_args(&seg);
        args.iter()
            .map(|st| lower_syntax_type(self.index, &mut self.table, &self.lowering, st, 0))
            .collect()
    }

    pub(crate) fn lower_method_turbofish(&mut self, mc: &ast::MethodCallExpr) -> Vec<Ty> {
        let Some(gal) = mc.generic_arg_list() else {
            return Vec::new();
        };
        gal.generic_args()
            .filter_map(|arg| {
                if let ast::GenericArg::TypeArg(ta) = arg {
                    ta.ty()
                        .map(|t| lower_ast_type(self.index, &mut self.table, &self.lowering, &t))
                } else {
                    None
                }
            })
            .collect()
    }

    /// Infer call arguments against a lowered `FnSig`, propagating expected closure parameter
    /// and return types from both direct `FnPtr`/`ImplTrait(Fn*)` params and generic `where F: Fn*` bounds.
    pub(crate) fn infer_call_args(&mut self, sig: &FnSig, arg_list: Option<ast::ArgList>) {
        let Some(arg_list) = arg_list else { return };
        for (i, arg_expr) in arg_list.args().enumerate() {
            let expected_param = sig.params.get(i).map(|t| self.normalize(t));

            // If this argument is a closure and the parameter has an `Fn*` bound in `sig.param_bounds`,
            // synthesize a concrete `Ty::Closure` expected type from that bound.
            let expected_for_arg = if matches!(arg_expr, ast::Expr::ClosureExpr(_))
                && let Some(ref pty) = expected_param
                && let Some(fn_hint) = self.fn_hint_for_param(pty, &sig.param_bounds)
            {
                Some(fn_hint)
            } else {
                expected_param.clone()
            };

            let arg_ty = self.infer_expr(&arg_expr, expected_for_arg.as_ref());
            if let Some(pty) = expected_param {
                let norm_arg = self.normalize(&arg_ty);
                self.table.unify(&pty, &norm_arg);
            }
        }
    }

    fn fn_hint_for_param(&mut self, param_ty: &Ty, param_bounds: &[(Ty, TraitBound)]) -> Option<Ty> {
        ensure_lang_items(self.index);
        let fn_traits = [
            self.index.lang_items.fn_once,
            self.index.lang_items.fn_mut,
            self.index.lang_items.fn_trait,
        ];
        let resolved_param = self.table.resolve_shallow(param_ty);

        // Check `param_bounds` matching this parameter's inference var (or type).
        for (subj, tb) in param_bounds {
            if !fn_traits.contains(&Some(tb.trait_def)) {
                continue;
            }
            if self.table.resolve_shallow(subj) == resolved_param {
                return Some(self.closure_ty_from_fn_bound(tb));
            }
        }
        // Check `impl Fn(...) -> R` or `dyn Fn(...) -> R` directly in parameter position.
        if let Ty::ImplTrait(bounds) | Ty::DynTrait(bounds) = &resolved_param {
            for tb in bounds {
                if fn_traits.contains(&Some(tb.trait_def)) {
                    return Some(self.closure_ty_from_fn_bound(tb));
                }
            }
        }
        None
    }

    fn closure_ty_from_fn_bound(&mut self, tb: &TraitBound) -> Ty {
        let params = match tb.args.first().map(|a| self.normalize(a)) {
            Some(Ty::Tuple(elems)) => elems,
            Some(other) => vec![other],
            None => Vec::new(),
        };
        let ret = tb
            .assoc_bindings
            .iter()
            .find(|(k, _)| k == "Output")
            .map(|(_, v)| self.normalize(v))
            .unwrap_or_else(|| self.table.new_var());
        Ty::Closure {
            params,
            ret: Box::new(ret),
        }
    }

    /// Resolve `fn_def` or callable value `Path` and return `(FnSig, Option<DefRef>)`.
    pub(crate) fn resolve_callable_path(&mut self, path: &ast::Path) -> Option<(FnSig, ResolvedItem)> {
        let segs = path_segments(path);
        let turbofish = self.lower_turbofish(path);

        // Handle `Self::method`, `T::assoc_fn`, or primitive `u32::deserialize`.
        if segs.len() == 2 {
            let receiver_opt = if segs[0] == "Self" {
                self.lowering.self_ty.clone()
            } else if let Some(p) = PrimTy::from_name(&segs[0]) {
                Some(Ty::Primitive(p))
            } else {
                self.lowering.params.get(&segs[0]).cloned()
            };
            if let Some(recv) = receiver_opt {
                if let Some(sig_and_def) =
                    self.resolve_assoc_fn_on_ty(&recv, &segs[1], &turbofish)
                {
                    return Some(sig_and_def);
                }
            }
        }

        // Check `Self::Variant` or `Enum::Variant` or `Struct::assoc_fn` or free `fn`.
        let hits = resolve_path(self.index, &self.lowering.mod_id, &segs, Namespace::Value);
        for item in hits {
            if let ResolvedItem::Def(dref) = item {
                let kind = self.index.get_def(dref).kind;
                match kind {
                    DefKind::Function | DefKind::Method => {
                        let self_ty = self.assoc_fn_self_ty(path, dref);
                        let sig = fn_signature(
                            self.index,
                            &mut self.table,
                            dref,
                            self_ty,
                            None,
                            None,
                            &turbofish,
                        );
                        return Some((sig, item));
                    }
                    DefKind::Struct | DefKind::Variant => {
                        let sig = self.tuple_constructor_sig(dref, &turbofish);
                        return Some((sig, item));
                    }
                    _ => {}
                }
            }
        }
        None
    }

    fn assoc_fn_self_ty(&mut self, path: &ast::Path, fn_def: DefRef) -> Option<Ty> {
        let qual = path.qualifier()?;
        let st = crate::parse::extract_path_syntax_type(&qual)?;
        let ty = lower_syntax_type(self.index, &mut self.table, &self.lowering, &st, 0);
        if matches!(ty, Ty::Unknown) {
            let _ = fn_def;
            None
        } else {
            Some(ty)
        }
    }

    fn resolve_assoc_fn_on_ty(
        &mut self,
        ty: &Ty,
        name: &str,
        turbofish: &[Ty],
    ) -> Option<(FnSig, ResolvedItem)> {
        let norm = self.normalize(ty);
        if let Ty::Adt { def, .. } = norm.strip_refs() {
            // Check enum variant constructor `Self::Variant(...)`.
            if let Some(children) = self.index.children_by_parent.get(def) {
                for &c in children {
                    if self.index.get_def(c).name == name {
                        let sig = self.tuple_constructor_sig(c, turbofish);
                        return Some((sig, ResolvedItem::Def(c)));
                    }
                }
            }
            // Check associated functions on `def`.
            let adt_name = self.index.get_def(*def).name.clone();
            let head = crate::parse::TypeHead::Named(adt_name);
            if let Some(impls) = self.index.impls_by_head.get(&head).cloned() {
                for iref in impls {
                    let items = self.index.get_impl(iref).items.clone();
                    for idx in items {
                        let mref = DefRef {
                            file_id: iref.file_id,
                            def_idx: idx,
                        };
                        if self.index.get_def(mref).name == name {
                            let sig = fn_signature(
                                self.index,
                                &mut self.table,
                                mref,
                                Some(norm.clone()),
                                None,
                                None,
                                turbofish,
                            );
                            return Some((sig, ResolvedItem::Def(mref)));
                        }
                    }
                }
            }
        }
        // Fallback: method call lookup on `ty` (e.g. `T::default()` via `RigidParam` bounds).
        if let Some(mres) = resolve_method_call(
            self.index,
            &mut self.table,
            &self.lowering.mod_id,
            &norm,
            name,
            turbofish,
            &mut self.cached_traits,
        ) {
            return Some((mres.sig, ResolvedItem::Def(mres.def)));
        }
        // Associated fn without `self` on a `RigidParam`'s trait bounds (e.g. `T::default()`).
        if let Ty::RigidParam { bounds, .. } = &norm {
            for b in bounds.clone() {
                if let Some(children) = self.index.children_by_parent.get(&b.trait_def).cloned() {
                    for c in children {
                        let cd = self.index.get_def(c);
                        if matches!(cd.kind, DefKind::Method | DefKind::Function) && cd.name == name {
                            let sig = fn_signature(
                                self.index,
                                &mut self.table,
                                c,
                                Some(norm.clone()),
                                None,
                                Some((b.trait_def, b.args.clone())),
                                turbofish,
                            );
                            return Some((sig, ResolvedItem::Def(c)));
                        }
                    }
                }
            }
        }
        None
    }

    pub(crate) fn tuple_constructor_sig(&mut self, target_def: DefRef, explicit_args: &[Ty]) -> FnSig {
        let def = self.index.get_def(target_def);
        let owner_adt = if def.kind == DefKind::Variant {
            def.parent_def
                .map(|pidx| DefRef {
                    file_id: target_def.file_id,
                    def_idx: pidx,
                })
                .unwrap_or(target_def)
        } else {
            target_def
        };

        let n_params = self
            .index
            .get_def(owner_adt)
            .generics
            .as_ref()
            .map(|g| g.params.len())
            .unwrap_or(0);
        let mut adt_args = Vec::with_capacity(n_params);
        for i in 0..n_params {
            adt_args.push(
                explicit_args
                    .get(i)
                    .cloned()
                    .unwrap_or_else(|| self.table.new_var()),
            );
        }

        let params = self.tuple_field_types(owner_adt, &adt_args, target_def);

        FnSig {
            params,
            ret: Ty::Adt {
                def: owner_adt,
                args: adt_args,
            },
            param_bounds: Vec::new(),
        }
    }

    pub(crate) fn value_type_for_def(&mut self, dref: DefRef, explicit_args: &[Ty]) -> Ty {
        let kind = self.index.get_def(dref).kind;
        match kind {
            DefKind::Const | DefKind::Static => {
                let ty = const_or_static_type(self.index, &mut self.table, dref);
                self.normalize(&ty)
            }
            DefKind::Struct | DefKind::Variant => {
                let sig = self.tuple_constructor_sig(dref, explicit_args);
                if sig.params.is_empty() {
                    sig.ret
                } else {
                    Ty::FnPtr {
                        params: sig.params,
                        ret: Box::new(sig.ret),
                    }
                }
            }
            DefKind::Function | DefKind::Method => {
                let sig = fn_signature(self.index, &mut self.table, dref, None, None, None, explicit_args);
                Ty::FnPtr {
                    params: sig.params,
                    ret: Box::new(sig.ret),
                }
            }
            _ => Ty::Unknown,
        }
    }

    fn finalize_result(&mut self) {
        let keys: Vec<TextRange> = self.result.expr_types.keys().copied().collect();
        for k in keys {
            if let Some(ty) = self.result.expr_types.get(&k).cloned() {
                let norm = self.normalize(&ty);
                self.result.expr_types.insert(k, self.table.finalize(&norm));
            }
        }
        let pkeys: Vec<TextRange> = self.result.pat_types.keys().copied().collect();
        for k in pkeys {
            if let Some(ty) = self.result.pat_types.get(&k).cloned() {
                let norm = self.normalize(&ty);
                self.result.pat_types.insert(k, self.table.finalize(&norm));
            }
        }
        let lkeys: Vec<TextRange> = self.result.local_types.keys().copied().collect();
        for k in lkeys {
            if let Some(ty) = self.result.local_types.get(&k).cloned() {
                let norm = self.normalize(&ty);
                self.result.local_types.insert(k, self.table.finalize(&norm));
            }
        }
        if let Some(st) = self.result.self_ty.clone() {
            let norm = self.normalize(&st);
            self.result.self_ty = Some(self.table.finalize(&norm));
        }
    }
}
