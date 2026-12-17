use ra_ap_syntax::ast::{self, HasArgList, HasGenericArgs, HasLoopBody, HasName, RangeItem};
use ra_ap_syntax::{AstNode, SyntaxNode, TextRange, TextSize};
use rustc_hash::FxHashMap;

use crate::index::{DefRef, FileId, WorkspaceIndex};
use crate::parse::{DefKind, PrimTy, parse_expr_snippet, path_segments, strip_raw_ident};
use crate::resolve::{Namespace, ResolvedItem, resolve_core_item, resolve_path};
use crate::ty::{FnSig, LowerScope, Solver, TraitBound, Ty, core_fn_traits};

#[derive(Debug, Default)]
pub struct InferResult {
    pub types: FxHashMap<TextRange, Ty>,
    pub resolutions: FxHashMap<TextRange, ResolvedItem>,
    pub local_defs: FxHashMap<TextRange, TextRange>,
}

struct BodyInferer<'a> {
    solver: Solver<'a>,
    lowering: LowerScope,
    scopes: Vec<FxHashMap<String, (Ty, TextRange)>>,
    return_ty: Ty,
    loop_break_tys: Vec<Ty>,
    range_offset: i32,
    result: InferResult,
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
    let container = body_owner
        .syntax()
        .ancestors()
        .skip(1)
        .filter_map(ast::Item::cast)
        .find(|i| matches!(i, ast::Item::Impl(_) | ast::Item::Trait(_)));

    let (mut inf, mut next_rigid) = (
        BodyInferer {
            solver: Solver::new(index),
            lowering: LowerScope::new(mod_id),
            scopes: vec![FxHashMap::default()],
            return_ty: Ty::Unknown,
            loop_break_tys: Vec::new(),
            range_offset: 0,
            result: InferResult::default(),
        },
        0u32,
    );
    let cparams = container
        .as_ref()
        .and_then(|c| ast::AnyHasGenericParams::cast(c.syntax().clone()))
        .map(|gp| {
            inf.solver
                .add_rigid_generics(&mut inf.lowering, &gp, &mut next_rigid)
        })
        .unwrap_or_default();
    match container {
        Some(ast::Item::Impl(imp)) => {
            inf.lowering.self_ty = imp.self_ty().map(|sty| inf.lower_ty(&sty));
        }
        Some(ast::Item::Trait(tr)) => {
            if let Some(tdef) = inf.solver.index.def_at_range(
                file_id,
                tr.syntax().text_range(),
                Some(DefKind::Trait),
            ) {
                let id = next_rigid;
                next_rigid += 1;
                inf.lowering.trait_context = Some((tdef, cparams.clone()));
                inf.lowering.self_ty = Some(Ty::RigidParam {
                    id,
                    name: "Self".into(),
                    bounds: vec![TraitBound::new(tdef, cparams)],
                });
            }
        }
        _ => {}
    }

    match body_owner {
        ast::Item::Fn(func) => {
            inf.solver
                .add_rigid_generics(&mut inf.lowering, &func, &mut next_rigid);
            let ret = inf.solver.lower_ret_ty(&inf.lowering, func.ret_type(), 0);
            inf.return_ty = ret.clone();
            if let Some(pl) = func.param_list() {
                if let Some(sp) = pl.self_param() {
                    let sp_ty = sp.ty().map(|t| inf.lower_ty(&t)).unwrap_or_else(|| {
                        inf.lowering
                            .self_ty
                            .clone()
                            .unwrap_or(Ty::Unknown)
                            .maybe_ref(sp.amp_token().map(|_| sp.mut_token().is_some()))
                    });
                    let range = sp
                        .name()
                        .map_or_else(|| sp.syntax().text_range(), |n| n.syntax().text_range());
                    inf.bind_local("self".into(), sp_ty, range);
                }
                for param in pl.params() {
                    let pty = param
                        .ty()
                        .map(|t| inf.lower_ty(&t))
                        .unwrap_or_else(|| inf.var());
                    inf.bind_opt_pat(param.pat(), &pty);
                }
            }
            inf.infer_opt_block(func.body(), Some(&ret));
        }
        other => {
            let (ty, body) = match other {
                ast::Item::Const(c) => (c.ty(), c.body()),
                ast::Item::Static(st) => (st.ty(), st.body()),
                _ => return None,
            };
            let exp = ty.map(|t| inf.lower_ty(&t)).unwrap_or_else(|| inf.var());
            inf.return_ty = exp.clone();
            inf.infer_opt_expr(body, Some(&exp));
        }
    }
    for ty in inf.result.types.values_mut() {
        inf.solver.normalize_in_place(ty, 0);
        inf.solver.table.resolve_with_defaults_in_place(ty, 0);
    }
    Some(inf.result)
}

impl<'a> BodyInferer<'a> {
    fn in_scope<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        self.scopes.push(FxHashMap::default());
        let out = f(self);
        self.scopes.pop();
        out
    }
    fn lower_ty(&mut self, t: &ast::Type) -> Ty {
        self.solver.lower_ty(&self.lowering, t)
    }
    fn norm(&mut self, ty: &Ty) -> Ty {
        self.solver.normalize(ty, 0)
    }
    fn expected_shallow(&self, expected: Option<&Ty>) -> Option<Ty> {
        expected.map(|t| self.solver.table.resolve_shallow(t))
    }
    fn var(&mut self) -> Ty {
        self.solver.table.new_var()
    }
    fn unify(&mut self, a: &Ty, b: &Ty) {
        self.solver.table.unify(a, b);
    }
    fn bind_opt_pat(&mut self, pat: Option<ast::Pat>, ty: &Ty) {
        if let Some(p) = pat {
            self.bind_pat(&p, ty);
        }
    }

    fn map_range(&self, r: TextRange) -> TextRange {
        if self.range_offset == 0 {
            return r;
        }
        TextRange::new(
            TextSize::from((u32::from(r.start()) as i32 + self.range_offset) as u32),
            TextSize::from((u32::from(r.end()) as i32 + self.range_offset) as u32),
        )
    }

    fn set_resolution(&mut self, range: TextRange, item: ResolvedItem) {
        self.result.resolutions.insert(self.map_range(range), item);
    }

    fn bind_local(&mut self, name: String, ty: Ty, def_range: TextRange) {
        let mapped = self.map_range(def_range);
        self.result.types.insert(mapped, ty.clone());
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name, (ty, mapped));
        }
    }

    fn lookup_local(&self, name: &str) -> Option<(Ty, TextRange)> {
        self.scopes.iter().rev().find_map(|s| s.get(name).cloned())
    }

    fn owner_adt(&self, d: DefRef) -> DefRef {
        (self.solver.index.get_def(d).kind == DefKind::Variant)
            .then(|| self.solver.index.parent_of(d))
            .flatten()
            .unwrap_or(d)
    }

    fn resolve_self_or_variant(&self, segs: &[String], expected: Option<&Ty>) -> Option<DefRef> {
        if segs.first().map(String::as_str) == Some("Self")
            && let Ty::Adt { def, .. } = self.lowering.self_ty.as_ref()?.strip_refs()
        {
            return match segs.len() {
                1 => Some(*def),
                2 => self.solver.index.find_child(*def, &segs[1], None),
                _ => None,
            };
        }
        if segs.len() == 1
            && let Ty::Adt { def, .. } = expected?.strip_refs()
            && self.solver.index.get_def(*def).kind == DefKind::Enum
        {
            return self.solver.index.find_child(*def, &segs[0], None);
        }
        None
    }

    fn resolve_record_field(
        &mut self,
        resolved: Option<&(DefRef, DefRef, Vec<Ty>)>,
        field_node: Option<&SyntaxNode>,
    ) -> Option<Ty> {
        let (&(target, owner, ref args), node) = (resolved?, field_node?);
        let raw = node.text().to_string();
        let fd =
            self.solver
                .index
                .find_child(target, strip_raw_ident(&raw), Some(DefKind::Field))?;
        self.set_resolution(node.text_range(), ResolvedItem::Def(fd));
        let t = self.solver.field_type(owner, args, fd);
        Some(self.norm(&t))
    }

    fn resolve_pat_path(&mut self, segs: &[String], expected: &Ty) -> Option<ResolvedItem> {
        self.resolve_self_or_variant(segs, Some(expected))
            .map(ResolvedItem::Def)
            .or_else(|| {
                resolve_path(
                    self.solver.index,
                    &self.lowering.mod_id,
                    segs,
                    Namespace::Value,
                )
                .into_iter()
                .next()
            })
    }

    fn path_type_args(&mut self, path: &ast::Path) -> Vec<Ty> {
        self.solver
            .lower_generic_args(
                &self.lowering,
                path.segment().and_then(|s| s.generic_arg_list()),
                0,
            )
            .0
    }

    fn resolve_adt_path(
        &mut self,
        path: &ast::Path,
        expected: Option<&Ty>,
    ) -> Option<(DefRef, DefRef, Vec<Ty>)> {
        let segs = path_segments(path);
        let mut target = self.resolve_self_or_variant(&segs, expected).or_else(|| {
            resolve_path(
                self.solver.index,
                &self.lowering.mod_id,
                &segs,
                Namespace::Any,
            )
            .iter()
            .filter_map(ResolvedItem::as_def)
            .find(|&d| {
                matches!(
                    self.solver.index.get_def(d).kind,
                    DefKind::Struct | DefKind::Union | DefKind::Variant | DefKind::TypeAlias
                )
            })
        })?;
        self.set_resolution(path.syntax().text_range(), ResolvedItem::Def(target));
        if self.solver.index.get_def(target).kind == DefKind::TypeAlias
            && let Ty::Adt { def, .. } = self.solver.lower_path(&self.lowering, path)
        {
            target = def;
        }
        let owner = self.owner_adt(target);
        let explicit = self.path_type_args(path);
        let (_, args) = self.solver.def_scope(owner, &explicit, false, 0);
        if let Some(exp) = expected {
            self.unify(
                exp.strip_refs(),
                &Ty::Adt {
                    def: owner,
                    args: args.clone(),
                },
            );
        }
        Some((target, owner, args))
    }

    fn bind_indexed_pats(
        &mut self,
        pats: impl Iterator<Item = ast::Pat>,
        tys: &[Ty],
        ref_mut: Option<bool>,
    ) {
        for (i, sub) in pats.enumerate() {
            let ty = tys
                .get(i)
                .cloned()
                .map(|t| t.maybe_ref(ref_mut))
                .unwrap_or_else(|| self.var());
            self.bind_pat(&sub, &ty);
        }
    }

    fn bind_pat(&mut self, pat: &ast::Pat, expected: &Ty) {
        let exp = self.norm(expected);
        self.result
            .types
            .insert(self.map_range(pat.syntax().text_range()), exp.clone());
        let ref_mut = match &exp {
            Ty::Ref { mutable, .. } => Some(*mutable),
            _ => None,
        };

        match pat {
            ast::Pat::IdentPat(ip) => {
                if let Some(name) = ip.name() {
                    let s = strip_raw_ident(name.text()).to_string();
                    let plain =
                        ip.ref_token().is_none() && ip.mut_token().is_none() && ip.pat().is_none();
                    if plain
                        && let Some(ResolvedItem::Def(d)) =
                            self.resolve_pat_path(std::slice::from_ref(&s), &exp)
                        && matches!(
                            self.solver.index.get_def(d).kind,
                            DefKind::Variant | DefKind::Const | DefKind::Struct
                        )
                    {
                        self.set_resolution(name.syntax().text_range(), ResolvedItem::Def(d));
                        return;
                    }
                    let bty = exp
                        .clone()
                        .maybe_ref(ip.ref_token().map(|_| ip.mut_token().is_some()));
                    self.bind_local(s, bty, name.syntax().text_range());
                }
                self.bind_opt_pat(ip.pat(), &exp);
            }
            ast::Pat::RefPat(rp) => {
                let inner = match &exp {
                    Ty::Ref { inner, .. } => (**inner).clone(),
                    _ => exp,
                };
                self.bind_opt_pat(rp.pat(), &inner);
            }
            ast::Pat::ParenPat(pp) => self.bind_opt_pat(pp.pat(), &exp),
            ast::Pat::OrPat(op) => op.pats().for_each(|sub| self.bind_pat(&sub, &exp)),
            ast::Pat::TuplePat(tp) => {
                let elems = match exp.strip_refs() {
                    Ty::Tuple(es) => es.as_slice(),
                    _ => &[],
                };
                self.bind_indexed_pats(tp.fields(), elems, None);
            }
            ast::Pat::SlicePat(sp) => {
                let elem = match exp.strip_refs() {
                    Ty::Slice(e) | Ty::Array(e) => (**e).clone(),
                    _ => self.var(),
                };
                sp.pats().for_each(|sub| self.bind_pat(&sub, &elem));
            }
            ast::Pat::TupleStructPat(tsp) => {
                let ftys = tsp
                    .path()
                    .and_then(|p| self.resolve_adt_path(&p, Some(&exp)))
                    .map(|(t, o, args)| self.tuple_field_types(o, &args, t))
                    .unwrap_or_default();
                self.bind_indexed_pats(tsp.fields(), &ftys, ref_mut);
            }
            ast::Pat::RecordPat(rp) => {
                let resolved = rp
                    .path()
                    .and_then(|p| self.resolve_adt_path(&p, Some(&exp)));
                for field in rp
                    .record_pat_field_list()
                    .into_iter()
                    .flat_map(|fl| fl.fields())
                {
                    let Some(sub) = field.pat() else { continue };
                    let fty = self
                        .resolve_record_field(
                            resolved.as_ref(),
                            field.field_name().as_ref().map(AstNode::syntax),
                        )
                        .map(|t| t.maybe_ref(ref_mut))
                        .unwrap_or_else(|| self.var());
                    self.bind_pat(&sub, &fty);
                }
            }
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
                    _ => self.var(),
                };
                self.bind_opt_pat(bp.pat(), &inner);
            }
            _ => {}
        }
    }

    fn tuple_field_types(&mut self, owner: DefRef, args: &[Ty], target: DefRef) -> Vec<Ty> {
        let range = self.solver.index.get_def(target).range;
        let Some(tfl) = self
            .solver
            .index
            .syntax_at(target.file_id, range)
            .and_then(|n| n.children().find_map(ast::TupleFieldList::cast))
        else {
            return Vec::new();
        };
        let (scope, _) = self.solver.def_scope(owner, args, false, 0);
        tfl.fields()
            .map(|f| {
                let ty = f
                    .ty()
                    .map(|t| self.solver.lower_ty(&scope, &t))
                    .unwrap_or_else(|| self.var());
                self.norm(&ty)
            })
            .collect()
    }

    fn fn_sig_from_trait_bound(
        &mut self,
        args: &[Ty],
        assoc_bindings: &[(String, Ty)],
    ) -> (Vec<Ty>, Ty) {
        let params = match args.first().map(|a| self.norm(a)) {
            Some(Ty::Tuple(es)) => es,
            Some(other) => vec![other],
            None => Vec::new(),
        };
        let ret = assoc_bindings
            .iter()
            .find(|(k, _)| k == "Output")
            .map(|(_, v)| self.norm(v))
            .unwrap_or_else(|| self.var());
        (params, ret)
    }

    fn closure_hint_for_param(
        &mut self,
        param_ty: &Ty,
        param_bounds: &[(Ty, TraitBound)],
    ) -> Option<Ty> {
        let fn_traits = core_fn_traits(self.solver.index);
        let resolved = self.solver.table.resolve_shallow(param_ty);
        let bound = param_bounds
            .iter()
            .find(|(s, tb)| {
                fn_traits.contains(&Some(tb.trait_def))
                    && self.solver.table.resolve_shallow(s) == resolved
            })
            .map(|(_, tb)| tb)
            .or_else(|| {
                resolved
                    .bounds()
                    .iter()
                    .find(|tb| fn_traits.contains(&Some(tb.trait_def)))
            })?
            .clone();
        let (params, ret) = self.fn_sig_from_trait_bound(&bound.args, &bound.assoc_bindings);
        Some(Ty::Fn {
            params,
            ret: Box::new(ret),
            is_closure: true,
        })
    }

    fn resolve_value_path(&mut self, path: &ast::Path) -> Option<(DefRef, Option<FnSig>)> {
        let (segs, tf) = (path_segments(path), self.path_type_args(path));
        let tuple_ctor = |this: &mut Self, target: DefRef| {
            let owner = this.owner_adt(target);
            let (_, args) = this.solver.def_scope(owner, &tf, false, 0);
            FnSig {
                params: this.tuple_field_types(owner, &args, target),
                ret: Ty::Adt { def: owner, args },
                param_bounds: Vec::new(),
            }
        };

        if let (Some(qual), Some(last)) = (path.qualifier(), segs.last()) {
            let recv = self.solver.lower_path(&self.lowering, &qual);
            if !recv.is_unknown() {
                if let Ty::Adt { def, .. } = recv.strip_refs()
                    && let Some(c) = self.solver.index.find_child(*def, last, None)
                {
                    return Some((c, Some(tuple_ctor(self, c))));
                }
                if let Some((def, sig)) =
                    self.solver
                        .resolve_assoc_fn(&self.lowering.mod_id, &recv, last, &tf, false)
                {
                    return Some((def, Some(sig)));
                }
            }
        }

        for dref in resolve_path(
            self.solver.index,
            &self.lowering.mod_id,
            &segs,
            Namespace::Value,
        )
        .iter()
        .filter_map(ResolvedItem::as_def)
        {
            match self.solver.index.get_def(dref).kind {
                DefKind::Function | DefKind::Method => {
                    return Some((
                        dref,
                        Some(self.solver.fn_signature(dref, None, None, None, &tf)),
                    ));
                }
                DefKind::Struct | DefKind::Variant => {
                    return Some((dref, Some(tuple_ctor(self, dref))));
                }
                DefKind::Const | DefKind::Static => return Some((dref, None)),
                _ => {}
            }
        }
        None
    }

    fn infer_block(&mut self, block: &ast::BlockExpr, expected: Option<&Ty>) -> Ty {
        self.in_scope(|this| {
            let mut last = Ty::unit();
            if let Some(sl) = block.stmt_list() {
                for stmt in sl.statements() {
                    match stmt {
                        ast::Stmt::LetStmt(ls) => {
                            let ann = ls.ty().map(|t| this.lower_ty(&t));
                            let init = ls.initializer().map(|e| this.infer_expr(&e, ann.as_ref()));
                            this.infer_opt_block(
                                ls.let_else().and_then(|le| le.block_expr()),
                                None,
                            );
                            let final_ty = ann
                                .or(init)
                                .map(|t| this.norm(&t))
                                .unwrap_or_else(|| this.var());
                            this.bind_opt_pat(ls.pat(), &final_ty);
                        }
                        ast::Stmt::ExprStmt(es) => _ = this.infer_opt_expr(es.expr(), None),
                        ast::Stmt::Item(ast::Item::MacroCall(mc)) => _ = this.infer_macro_call(&mc),
                        ast::Stmt::Item(_) => {}
                    }
                }
                if let Some(tail) = sl.tail_expr() {
                    last = this.infer_expr(&tail, expected);
                }
            }
            last
        })
    }

    fn infer_opt_block(&mut self, block: Option<ast::BlockExpr>, expected: Option<&Ty>) -> Ty {
        block.map_or_else(Ty::unit, |b| self.infer_block(&b, expected))
    }

    fn infer_opt_expr(&mut self, expr: Option<ast::Expr>, expected: Option<&Ty>) -> Ty {
        expr.map_or(Ty::Unknown, |e| self.infer_expr(&e, expected))
    }

    fn infer_expr(&mut self, expr: &ast::Expr, expected: Option<&Ty>) -> Ty {
        let bool_ty = Ty::Primitive(PrimTy::BOOL);
        let ty = match expr {
            ast::Expr::Literal(lit) => self.infer_literal(lit),
            ast::Expr::PathExpr(pe) => self.infer_path_expr(pe),
            ast::Expr::CallExpr(ce) => self.infer_call_expr(ce),
            ast::Expr::MethodCallExpr(mc) => self.infer_method_call(mc),
            ast::Expr::FieldExpr(fe) => {
                let recv = self.infer_opt_expr(fe.expr(), None);
                fe.name_ref()
                    .and_then(|nr| {
                        let (def, ty) = self
                            .solver
                            .resolve_field_access(&recv, strip_raw_ident(nr.text()))?;
                        if let Some(fd) = def {
                            self.set_resolution(nr.syntax().text_range(), ResolvedItem::Def(fd));
                        }
                        Some(ty)
                    })
                    .unwrap_or(Ty::Unknown)
            }
            ast::Expr::RecordExpr(re) => self.infer_record_expr(re, expected),
            ast::Expr::TupleExpr(te) => {
                let exp = match self.expected_shallow(expected) {
                    Some(Ty::Tuple(es)) => es,
                    _ => Vec::new(),
                };
                Ty::Tuple(
                    te.fields()
                        .enumerate()
                        .map(|(i, f)| self.infer_expr(&f, exp.get(i)))
                        .collect(),
                )
            }
            ast::Expr::ArrayExpr(ae) => self.infer_array_expr(ae, expected),
            ast::Expr::RefExpr(re) => {
                let exp = match self.expected_shallow(expected) {
                    Some(Ty::Ref { inner, .. }) => Some(*inner),
                    _ => None,
                };
                self.infer_opt_expr(re.expr(), exp.as_ref())
                    .ref_of(re.mut_token().is_some())
            }
            ast::Expr::PrefixExpr(pe) => match (pe.op_kind(), pe.expr()) {
                (_, None) => Ty::Unknown,
                (Some(ast::UnaryOp::Deref), Some(e)) => match self.infer_expr(&e, None) {
                    Ty::Ref { inner, .. } | Ty::Ptr { inner, .. } => *inner,
                    other => self
                        .solver
                        .project_core_trait(other, "Deref", Vec::new(), "Target"),
                },
                (Some(ast::UnaryOp::Not | ast::UnaryOp::Neg), Some(e)) => {
                    self.infer_expr(&e, expected)
                }
                (None, Some(e)) => self.infer_expr(&e, None),
            },
            ast::Expr::BinExpr(be) => self.infer_bin_expr(be, expected),
            ast::Expr::CastExpr(ce) => {
                self.infer_opt_expr(ce.expr(), None);
                ce.ty().map_or(Ty::Unknown, |t| self.lower_ty(&t))
            }
            ast::Expr::ParenExpr(pe) => self.infer_opt_expr(pe.expr(), expected),
            ast::Expr::BlockExpr(be) => self.infer_block(be, expected),
            ast::Expr::IfExpr(ie) => self.infer_if_expr(ie, expected),
            ast::Expr::MatchExpr(me) => self.infer_match_expr(me, expected),
            ast::Expr::LoopExpr(le) => {
                let bty = self.var();
                self.loop_break_tys.push(bty.clone());
                self.infer_opt_block(le.loop_body(), None);
                self.loop_break_tys.pop();
                match self.solver.table.resolve_shallow(&bty) {
                    Ty::Infer(_) => Ty::Never,
                    other => other,
                }
            }
            ast::Expr::WhileExpr(we) => self.in_scope(|this| {
                this.infer_opt_expr(we.condition(), Some(&bool_ty));
                this.infer_opt_block(we.loop_body(), None);
                Ty::unit()
            }),
            ast::Expr::ForExpr(fe) => {
                let iter_ty = self.infer_opt_expr(fe.iterable(), None);
                let item_ty =
                    self.solver
                        .project_core_trait(iter_ty, "IntoIterator", Vec::new(), "Item");
                self.in_scope(|this| {
                    this.bind_opt_pat(fe.pat(), &item_ty);
                    this.infer_opt_block(fe.loop_body(), None);
                    Ty::unit()
                })
            }
            ast::Expr::TryExpr(te) => {
                let t = self.infer_opt_expr(te.expr(), None);
                self.solver
                    .project_core_trait(t, "Try", Vec::new(), "Output")
            }
            ast::Expr::AwaitExpr(ae) => {
                let t = self.infer_opt_expr(ae.expr(), None);
                self.solver
                    .project_core_trait(t, "Future", Vec::new(), "Output")
            }
            ast::Expr::IndexExpr(ie) => self.infer_index_expr(ie),
            ast::Expr::RangeExpr(re) => self.infer_range_expr(re),
            ast::Expr::ClosureExpr(ce) => self.infer_closure_expr(ce, expected),
            ast::Expr::ReturnExpr(re) => {
                let r = self.return_ty.clone();
                self.infer_opt_expr(re.expr(), Some(&r));
                Ty::Never
            }
            ast::Expr::BreakExpr(be) => {
                let bt = self.loop_break_tys.last().cloned();
                self.infer_opt_expr(be.expr(), bt.as_ref());
                Ty::Never
            }
            ast::Expr::ContinueExpr(_) => Ty::Never,
            ast::Expr::LetExpr(le) => {
                let rhs = self.infer_opt_expr(le.expr(), None);
                self.bind_opt_pat(le.pat(), &rhs);
                bool_ty
            }
            ast::Expr::MacroExpr(me) => me
                .macro_call()
                .map_or(Ty::Unknown, |mc| self.infer_macro_call(&mc)),
            _ => Ty::Unknown,
        };
        if let Some(exp) = expected {
            self.unify(&ty, exp);
        }
        let norm = self.norm(&ty);
        self.result
            .types
            .insert(self.map_range(expr.syntax().text_range()), norm.clone());
        norm
    }

    fn infer_macro_call(&mut self, mc: &ast::MacroCall) -> Ty {
        let Some(tt) = mc.token_tree() else {
            return Ty::Unknown;
        };
        let raw = tt.syntax().text().to_string();
        if raw.len() < 2 {
            return Ty::Unknown;
        }
        let mname_nr = mc.path().and_then(|p| p.segment()?.name_ref());
        let mname = mname_nr.as_ref().map(|n| strip_raw_ident(n.text()));
        let is_vec = mname == Some("vec");
        let (prefix, suffix) = if is_vec { ("[", "]") } else { ("_m(", ")") };
        let saved = self.range_offset;
        self.range_offset =
            saved + u32::from(tt.syntax().text_range().start()) as i32 + 1 - prefix.len() as i32;
        let snippet_ty = parse_expr_snippet(&format!("{prefix}{}{suffix}", &raw[1..raw.len() - 1]))
            .and_then(|e| match e {
                _ if is_vec => Some(match self.infer_expr(&e, None) {
                    Ty::Array(el) => *el,
                    _ => self.var(),
                }),
                ast::Expr::CallExpr(c) => c
                    .arg_list()?
                    .args()
                    .map(|a| self.infer_expr(&a, None))
                    .collect::<Vec<_>>()
                    .into_iter()
                    .next(),
                _ => None,
            });
        self.range_offset = saved;

        let adt = |this: &mut Self, name: &str, args: Vec<Ty>| {
            resolve_path(
                this.solver.index,
                &this.lowering.mod_id,
                &[name],
                Namespace::Type,
            )
            .iter()
            .find_map(ResolvedItem::as_def)
            .map_or(Ty::Unknown, |def| Ty::Adt { def, args })
        };
        match mname {
            Some("vec") => {
                let elem = snippet_ty.unwrap_or_else(|| self.var());
                adt(self, "Vec", vec![elem])
            }
            Some("format") => adt(self, "String", Vec::new()),
            Some("dbg") => snippet_ty.unwrap_or(Ty::Unknown),
            Some("matches") => Ty::Primitive(PrimTy::BOOL),
            Some("panic" | "unreachable" | "unimplemented" | "todo") => Ty::Never,
            Some(
                "println" | "eprintln" | "print" | "eprint" | "assert" | "assert_eq" | "assert_ne"
                | "debug_assert" | "debug_assert_eq" | "debug_assert_ne",
            ) => Ty::unit(),
            _ => Ty::Unknown,
        }
    }

    fn infer_literal(&mut self, lit: &ast::Literal) -> Ty {
        match lit.kind() {
            ast::LiteralKind::Bool(_) => Ty::Primitive(PrimTy::BOOL),
            ast::LiteralKind::Char(_) => Ty::Primitive(PrimTy::CHAR),
            ast::LiteralKind::Byte(_) => Ty::Primitive(PrimTy::U8),
            ast::LiteralKind::String(_) => Ty::Primitive(PrimTy::STR).ref_of(false),
            ast::LiteralKind::ByteString(_) => {
                Ty::Slice(Box::new(Ty::Primitive(PrimTy::U8))).ref_of(false)
            }
            ast::LiteralKind::IntNumber(n) => n
                .suffix()
                .and_then(PrimTy::from_name)
                .map_or_else(|| self.solver.table.new_int_var(), Ty::Primitive),
            ast::LiteralKind::FloatNumber(n) => n
                .suffix()
                .and_then(PrimTy::from_name)
                .map_or_else(|| self.solver.table.new_float_var(), Ty::Primitive),
            ast::LiteralKind::CString(_) => Ty::Unknown,
        }
    }

    fn infer_path_expr(&mut self, pe: &ast::PathExpr) -> Ty {
        let Some(path) = pe.path() else {
            return Ty::Unknown;
        };
        let pr = path.syntax().text_range();
        if let Some(nr) = path.as_single_name_ref()
            && let Some((ty, dr)) = self.lookup_local(strip_raw_ident(nr.text()))
        {
            self.result.local_defs.insert(self.map_range(pr), dr);
            return ty;
        }
        let Some((d, sig)) = self.resolve_value_path(&path) else {
            return Ty::Unknown;
        };
        self.set_resolution(pr, ResolvedItem::Def(d));
        match sig {
            Some(sig)
                if !sig.params.is_empty()
                    || matches!(
                        self.solver.index.get_def(d).kind,
                        DefKind::Function | DefKind::Method
                    ) =>
            {
                Ty::Fn {
                    params: sig.params,
                    ret: Box::new(sig.ret),
                    is_closure: false,
                }
            }
            Some(sig) => sig.ret,
            None => self.solver.def_type(d),
        }
    }

    fn finish_call(&mut self, sig: &FnSig, arg_list: Option<ast::ArgList>) -> Ty {
        for (i, arg_expr) in arg_list.into_iter().flat_map(|al| al.args()).enumerate() {
            let exp_param = sig.params.get(i).map(|t| self.norm(t));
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
                self.unify(&pty, &arg_ty);
            }
        }
        self.norm(&sig.ret)
    }

    fn infer_call_expr(&mut self, ce: &ast::CallExpr) -> Ty {
        let Some(callee) = ce.expr() else {
            return Ty::Unknown;
        };
        if let ast::Expr::PathExpr(pe) = &callee
            && let Some(path) = pe.path()
            && !path
                .as_single_name_ref()
                .is_some_and(|nr| self.lookup_local(strip_raw_ident(nr.text())).is_some())
            && let Some((d, Some(sig))) = self.resolve_value_path(&path)
        {
            self.set_resolution(path.syntax().text_range(), ResolvedItem::Def(d));
            return self.finish_call(&sig, ce.arg_list());
        }
        let norm_callee = self.infer_expr(&callee, None);
        let (params, ret) = match &norm_callee {
            Ty::Fn { params, ret, .. } => (params.clone(), (**ret).clone()),
            _ => core_fn_traits(self.solver.index)
                .into_iter()
                .flatten()
                .find_map(|ft| {
                    let m = self.solver.find_trait_impl(&norm_callee, ft, &[], 0)?;
                    Some(self.fn_sig_from_trait_bound(&m.trait_args, &m.assoc_bindings))
                })
                .unwrap_or((Vec::new(), Ty::Unknown)),
        };
        self.finish_call(
            &FnSig {
                params,
                ret,
                ..FnSig::default()
            },
            ce.arg_list(),
        )
    }

    fn infer_method_call(&mut self, mc: &ast::MethodCallExpr) -> Ty {
        let recv = self.infer_opt_expr(mc.receiver(), None);
        let Some(nr) = mc.name_ref() else {
            return Ty::Unknown;
        };
        let tf = self
            .solver
            .lower_generic_args(&self.lowering, mc.generic_arg_list(), 0)
            .0;
        let sig = match self.solver.resolve_assoc_fn(
            &self.lowering.mod_id,
            &recv,
            strip_raw_ident(nr.text()),
            &tf,
            true,
        ) {
            Some((def, sig)) => {
                self.set_resolution(nr.syntax().text_range(), ResolvedItem::Def(def));
                sig
            }
            None => FnSig::default(),
        };
        self.finish_call(&sig, mc.arg_list())
    }

    fn infer_record_expr(&mut self, re: &ast::RecordExpr, expected: Option<&Ty>) -> Ty {
        let resolved = re.path().and_then(|p| self.resolve_adt_path(&p, expected));
        let adt_ty = resolved
            .as_ref()
            .map_or(Ty::Unknown, |&(_, owner, ref args)| Ty::Adt {
                def: owner,
                args: args.clone(),
            });
        if let Some(fl) = re.record_expr_field_list() {
            for field in fl.fields() {
                let fty = self.resolve_record_field(
                    resolved.as_ref(),
                    field.field_name().as_ref().map(AstNode::syntax),
                );
                self.infer_opt_expr(field.expr(), fty.as_ref());
            }
            self.infer_opt_expr(fl.spread(), (!adt_ty.is_unknown()).then_some(&adt_ty));
        }
        adt_ty
    }

    fn infer_array_expr(&mut self, ae: &ast::ArrayExpr, expected: Option<&Ty>) -> Ty {
        let elem = match self.expected_shallow(expected) {
            Some(Ty::Array(e) | Ty::Slice(e)) => *e,
            _ => self.var(),
        };
        let is_repeat = ae.semicolon_token().is_some();
        for (i, e) in ae.exprs().enumerate() {
            let exp = if is_repeat && i == 1 {
                Ty::Primitive(PrimTy::USIZE)
            } else {
                elem.clone()
            };
            self.infer_expr(&e, Some(&exp));
        }
        Ty::Array(Box::new(self.norm(&elem)))
    }

    fn infer_bin_expr(&mut self, be: &ast::BinExpr, expected: Option<&Ty>) -> Ty {
        let bool_ty = Ty::Primitive(PrimTy::BOOL);
        let op = be.op_kind();
        if matches!(op, Some(ast::BinaryOp::LogicOp(_))) {
            self.infer_opt_expr(be.lhs(), Some(&bool_ty));
            self.infer_opt_expr(be.rhs(), Some(&bool_ty));
            return bool_ty;
        }
        let is_cmp = matches!(op, Some(ast::BinaryOp::CmpOp(_)));
        let is_assign = matches!(op, Some(ast::BinaryOp::Assignment { .. }));
        let lhs = self.infer_opt_expr(
            be.lhs(),
            (!is_cmp && !is_assign).then_some(expected).flatten(),
        );
        self.infer_opt_expr(be.rhs(), Some(&lhs));
        if is_cmp {
            bool_ty
        } else if is_assign {
            Ty::unit()
        } else {
            lhs
        }
    }

    fn infer_if_expr(&mut self, ie: &ast::IfExpr, expected: Option<&Ty>) -> Ty {
        let then_ty = self.in_scope(|this| {
            this.infer_opt_expr(ie.condition(), Some(&Ty::Primitive(PrimTy::BOOL)));
            this.infer_opt_block(ie.then_branch(), expected)
        });
        let Some(eb) = ie.else_branch() else {
            return Ty::unit();
        };
        let exp = expected.or(Some(&then_ty));
        let else_ty = match eb {
            ast::ElseBranch::Block(b) => self.infer_block(&b, exp),
            ast::ElseBranch::IfExpr(n) => self.infer_if_expr(&n, exp),
        };
        self.unify(&then_ty, &else_ty);
        if matches!(then_ty, Ty::Never) {
            else_ty
        } else {
            then_ty
        }
    }

    fn infer_match_expr(&mut self, me: &ast::MatchExpr, expected: Option<&Ty>) -> Ty {
        let scrut = self.infer_opt_expr(me.expr(), None);
        let res = expected.cloned().unwrap_or_else(|| self.var());
        for arm in me.match_arm_list().into_iter().flat_map(|al| al.arms()) {
            self.in_scope(|this| {
                this.bind_opt_pat(arm.pat(), &scrut);
                this.infer_opt_expr(
                    arm.guard().and_then(|g| g.condition()),
                    Some(&Ty::Primitive(PrimTy::BOOL)),
                );
                this.infer_opt_expr(arm.expr(), Some(&res));
            });
        }
        res
    }

    fn infer_index_expr(&mut self, ie: &ast::IndexExpr) -> Ty {
        let base_ty = self.infer_opt_expr(ie.base(), None);
        let idx_ty = self.infer_opt_expr(ie.index(), None);
        if self.solver.table.is_int_var(&idx_ty) {
            self.unify(&idx_ty, &Ty::Primitive(PrimTy::USIZE));
        }
        let norm_idx = self.norm(&idx_ty);
        self.solver
            .autoderef_chain(&base_ty)
            .into_iter()
            .map(|step| {
                self.solver
                    .project_core_trait(step, "Index", vec![norm_idx.clone()], "Output")
            })
            .find(|out| !out.is_unknown())
            .unwrap_or(Ty::Unknown)
    }

    fn infer_range_expr(&mut self, re: &ast::RangeExpr) -> Ty {
        let start = re.start().map(|e| self.infer_expr(&e, None));
        let end = re.end().map(|e| self.infer_expr(&e, start.as_ref()));
        let rname = match (start.is_some(), end.is_some(), re.op_kind()) {
            (true, true, Some(ast::RangeOp::Inclusive)) => "RangeInclusive",
            (true, true, _) => "Range",
            (true, false, _) => "RangeFrom",
            (false, true, Some(ast::RangeOp::Inclusive)) => "RangeToInclusive",
            (false, true, _) => "RangeTo",
            (false, false, _) => "RangeFull",
        };
        resolve_core_item(self.solver.index, &["ops", rname]).map_or(Ty::Unknown, |def| Ty::Adt {
            def,
            args: start.or(end).into_iter().collect(),
        })
    }

    fn infer_closure_expr(&mut self, ce: &ast::ClosureExpr, expected: Option<&Ty>) -> Ty {
        let (exp_params, exp_ret) = match expected.map(|t| self.norm(t)) {
            Some(Ty::Fn { params, ret, .. }) => (params, Some(*ret)),
            _ => (Vec::new(), None),
        };
        self.in_scope(|this| {
            let param_tys = ce
                .param_list()
                .into_iter()
                .flat_map(|pl| pl.params())
                .enumerate()
                .map(|(i, p)| {
                    let pty = p
                        .ty()
                        .map(|t| this.lower_ty(&t))
                        .or_else(|| exp_params.get(i).cloned())
                        .unwrap_or_else(|| this.var());
                    this.bind_opt_pat(p.pat(), &pty);
                    pty
                })
                .collect();
            let explicit_ret = ce
                .ret_type()
                .and_then(|r| r.ty())
                .map(|t| this.lower_ty(&t));
            let body_ty = ce.body().map_or_else(Ty::unit, |b| {
                this.infer_expr(&b, explicit_ret.as_ref().or(exp_ret.as_ref()))
            });
            Ty::Fn {
                params: param_tys,
                ret: Box::new(explicit_ret.unwrap_or(body_ty)),
                is_closure: true,
            }
        })
    }
}
