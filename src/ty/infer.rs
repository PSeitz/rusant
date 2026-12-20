use ra_ap_syntax::ast::{self, HasArgList, HasGenericArgs, HasLoopBody, HasName, RangeItem};
use ra_ap_syntax::{AstNode, SyntaxNode, TextRange, TextSize};
use rustc_hash::FxHashMap;

use crate::index::{DefRef, FileId, WorkspaceIndex};
use crate::parse::{DefKind, PrimitiveType, parse_expr_snippet, path_segments, strip_raw_prefix};
use crate::resolve::{
    Namespace, ResolvedItem, block_scope_from_stmt_list, block_scopes_at, resolve_core_item,
    resolve_path,
};
use crate::ty::{FnSignature, Solver, TraitBound, Type, TypeScope, core_fn_traits};

#[derive(Debug, Default)]
pub struct BodyTypes {
    pub types: FxHashMap<TextRange, Type>,
    pub resolutions: FxHashMap<TextRange, ResolvedItem>,
    pub local_defs: FxHashMap<TextRange, TextRange>,
}

struct BodyInferer<'a> {
    file_id: FileId,
    solver: Solver<'a>,
    scope: TypeScope,
    local_scopes: Vec<FxHashMap<String, (Type, TextRange)>>,
    return_type: Type,
    loop_break_types: Vec<Type>,
    macro_range_offset: i32,
    result: BodyTypes,
}

pub fn infer_body(
    index: &mut WorkspaceIndex,
    file_id: FileId,
    target_node: &SyntaxNode,
) -> Option<BodyTypes> {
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

    let outer_local_scopes = block_scopes_at(index, file_id, body_owner.syntax());
    let (mut inf, mut next_rigid) = (
        BodyInferer {
            file_id,
            solver: Solver::new(index),
            scope: {
                let mut ts = TypeScope::new(mod_id);
                ts.local_scopes = outer_local_scopes;
                ts
            },
            local_scopes: vec![FxHashMap::default()],
            return_type: Type::Unknown,
            loop_break_types: Vec::new(),
            macro_range_offset: 0,
            result: BodyTypes::default(),
        },
        0u32,
    );
    let cparams = container
        .as_ref()
        .and_then(|c| ast::AnyHasGenericParams::cast(c.syntax().clone()))
        .map(|gp| {
            inf.solver
                .add_generic_params(&mut inf.scope, &gp, &mut next_rigid)
        })
        .unwrap_or_default();
    match container {
        Some(ast::Item::Impl(imp)) => {
            inf.scope.self_type = imp.self_ty().map(|sty| inf.type_from_syntax(&sty));
        }
        Some(ast::Item::Trait(tr)) => {
            if let Some(tdef) = inf.solver.index.def_at_range(
                file_id,
                tr.syntax().text_range(),
                Some(DefKind::Trait),
            ) {
                let id = next_rigid;
                next_rigid += 1;
                inf.scope.trait_context = Some((tdef, cparams.clone()));
                inf.scope.self_type = Some(Type::GenericParam {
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
                .add_generic_params(&mut inf.scope, &func, &mut next_rigid);
            let ret = inf
                .solver
                .return_type_from_syntax(&inf.scope, func.ret_type(), 0);
            inf.return_type = ret.clone();
            if let Some(pl) = func.param_list() {
                if let Some(sp) = pl.self_param() {
                    let sp_ty = sp
                        .ty()
                        .map(|t| inf.type_from_syntax(&t))
                        .unwrap_or_else(|| {
                            inf.scope
                                .self_type
                                .clone()
                                .unwrap_or(Type::Unknown)
                                .wrap_opt_ref(sp.amp_token().map(|_| sp.mut_token().is_some()))
                        });
                    let range = sp
                        .name()
                        .map_or_else(|| sp.syntax().text_range(), |n| n.syntax().text_range());
                    inf.bind_local("self".into(), sp_ty, range);
                }
                for param in pl.params() {
                    let pty = param
                        .ty()
                        .map(|t| inf.type_from_syntax(&t))
                        .unwrap_or_else(|| inf.new_var());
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
            let exp = ty
                .map(|t| inf.type_from_syntax(&t))
                .unwrap_or_else(|| inf.new_var());
            inf.return_type = exp.clone();
            inf.infer_opt_expr(body, Some(&exp));
        }
    }
    for ty in inf.result.types.values_mut() {
        inf.solver.resolve_type_in_place(ty, 0);
        inf.solver.table.replace_vars_with_defaults(ty, 0);
    }
    Some(inf.result)
}

impl<'a> BodyInferer<'a> {
    fn with_local_scope<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        self.local_scopes.push(FxHashMap::default());
        let out = f(self);
        self.local_scopes.pop();
        out
    }
    fn type_from_syntax(&mut self, t: &ast::Type) -> Type {
        self.solver.type_from_syntax(&self.scope, t)
    }
    fn resolve_type(&mut self, ty: &Type) -> Type {
        self.solver.resolve_type(ty, 0)
    }
    fn resolve_expected(&self, expected: Option<&Type>) -> Option<Type> {
        expected.map(|t| self.solver.table.follow_bindings(t))
    }
    fn new_var(&mut self) -> Type {
        self.solver.table.new_var()
    }
    fn unify(&mut self, a: &Type, b: &Type) {
        self.solver.table.unify(a, b);
    }
    /// Unify `expected` and `actual`, falling back to deref / array-to-slice coercion
    /// (`&String -> &str`, `&Vec<T> -> &[T]`, `&[T; N] -> &[T]`, `&SmartPtr<T> -> &T`, `&&T -> &T`).
    fn coerce_unify(&mut self, expected: &Type, actual: &Type) -> bool {
        if self.solver.table.unify(expected, actual) {
            return true;
        }
        let exp = self.solver.table.follow_bindings(expected);
        let act = self.solver.table.follow_bindings(actual);
        if let (
            Type::Ref {
                inner: exp_inner, ..
            },
            Type::Ref {
                inner: act_inner, ..
            },
        ) = (exp, act)
        {
            for step in self.solver.autoderef_chain(&act_inner).into_iter().skip(1) {
                if self.solver.table.unify(&exp_inner, &step) {
                    return true;
                }
            }
        }
        false
    }
    fn future_output(&mut self, ty: Option<&Type>) -> Option<Type> {
        let out = self.solver.core_trait_associated_type(
            self.resolve_expected(ty)?,
            "Future",
            Vec::new(),
            "Output",
        );
        (!out.is_unknown()).then_some(out)
    }
    fn bind_opt_pat(&mut self, pat: Option<ast::Pat>, ty: &Type) {
        if let Some(p) = pat {
            self.bind_pat(&p, ty);
        }
    }

    fn file_range(&self, r: TextRange) -> TextRange {
        if self.macro_range_offset == 0 {
            return r;
        }
        TextRange::new(
            TextSize::from((u32::from(r.start()) as i32 + self.macro_range_offset) as u32),
            TextSize::from((u32::from(r.end()) as i32 + self.macro_range_offset) as u32),
        )
    }

    fn set_resolution(&mut self, range: TextRange, item: ResolvedItem) {
        self.result.resolutions.insert(self.file_range(range), item);
    }

    fn bind_local(&mut self, name: String, ty: Type, def_range: TextRange) {
        let mapped = self.file_range(def_range);
        self.result.types.insert(mapped, ty.clone());
        if let Some(scope) = self.local_scopes.last_mut() {
            scope.insert(name, (ty, mapped));
        }
    }

    fn lookup_local(&self, name: &str) -> Option<(Type, TextRange)> {
        self.local_scopes
            .iter()
            .rev()
            .find_map(|s| s.get(name).cloned())
    }

    fn owning_type_def(&self, d: DefRef) -> DefRef {
        (self.solver.index.get_def(d).kind == DefKind::Variant)
            .then(|| self.solver.index.parent_of(d))
            .flatten()
            .unwrap_or(d)
    }

    fn resolve_self_or_variant(&self, segs: &[String], expected: Option<&Type>) -> Option<DefRef> {
        if segs.first().map(String::as_str) == Some("Self")
            && let Type::Named { def, .. } = self.scope.self_type.as_ref()?.strip_refs()
        {
            return match segs.len() {
                1 => Some(*def),
                2 => self.solver.index.find_child(*def, &segs[1], None),
                _ => None,
            };
        }
        if segs.len() == 1
            && let Type::Named { def, .. } = expected?.strip_refs()
            && self.solver.index.get_def(*def).kind == DefKind::Enum
        {
            return self.solver.index.find_child(*def, &segs[0], None);
        }
        None
    }

    fn resolve_record_field(
        &mut self,
        resolved: Option<&(DefRef, DefRef, Vec<Type>)>,
        field_node: Option<&SyntaxNode>,
    ) -> Option<Type> {
        let (&(target, owner, ref args), node) = (resolved?, field_node?);
        let raw = node.text().to_string();
        let fd =
            self.solver
                .index
                .find_child(target, strip_raw_prefix(&raw), Some(DefKind::Field))?;
        self.set_resolution(node.text_range(), ResolvedItem::Def(fd));
        let t = self.solver.field_type(owner, args, fd);
        Some(self.resolve_type(&t))
    }

    fn resolve_pat_path(&mut self, segs: &[String], expected: &Type) -> Option<ResolvedItem> {
        self.resolve_self_or_variant(segs, Some(expected))
            .map(ResolvedItem::Def)
            .or_else(|| {
                resolve_path(
                    self.solver.index,
                    &self.scope.mod_id,
                    &self.scope.local_scopes,
                    segs,
                    Namespace::Value,
                )
                .into_iter()
                .next()
            })
    }

    fn path_type_args(&mut self, path: &ast::Path) -> Vec<Type> {
        self.solver
            .generic_args_from_syntax(
                &self.scope,
                path.segment().and_then(|s| s.generic_arg_list()),
                0,
            )
            .0
    }

    fn resolve_type_or_variant_path(
        &mut self,
        path: &ast::Path,
        expected: Option<&Type>,
    ) -> Option<(DefRef, DefRef, Vec<Type>)> {
        let segs = path_segments(path);
        let mut target = self.resolve_self_or_variant(&segs, expected).or_else(|| {
            resolve_path(
                self.solver.index,
                &self.scope.mod_id,
                &self.scope.local_scopes,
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
            && let Type::Named { def, .. } = self.solver.path_type_from_syntax(&self.scope, path)
        {
            target = def;
        }
        let owner = self.owning_type_def(target);
        let explicit = self.path_type_args(path);
        let (_, args) = self.solver.def_scope(owner, &explicit, false, 0);
        if let Some(exp) = expected {
            self.unify(
                exp.strip_refs(),
                &Type::Named {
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
        tys: &[Type],
        ref_mut: Option<bool>,
    ) {
        for (i, sub) in pats.enumerate() {
            let ty = tys
                .get(i)
                .cloned()
                .map(|t| t.wrap_opt_ref(ref_mut))
                .unwrap_or_else(|| self.new_var());
            self.bind_pat(&sub, &ty);
        }
    }

    fn bind_pat(&mut self, pat: &ast::Pat, expected: &Type) {
        let exp = self.resolve_type(expected);
        self.result
            .types
            .insert(self.file_range(pat.syntax().text_range()), exp.clone());
        let ref_mut = match &exp {
            Type::Ref { mutable, .. } => Some(*mutable),
            _ => None,
        };

        match pat {
            ast::Pat::IdentPat(ip) => {
                if let Some(name) = ip.name() {
                    let s = strip_raw_prefix(name.text()).to_string();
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
                        .wrap_opt_ref(ip.ref_token().map(|_| ip.mut_token().is_some()));
                    self.bind_local(s, bty, name.syntax().text_range());
                }
                self.bind_opt_pat(ip.pat(), &exp);
            }
            ast::Pat::RefPat(rp) => {
                let inner = match &exp {
                    Type::Ref { inner, .. } => (**inner).clone(),
                    _ => exp,
                };
                self.bind_opt_pat(rp.pat(), &inner);
            }
            ast::Pat::ParenPat(pp) => self.bind_opt_pat(pp.pat(), &exp),
            ast::Pat::OrPat(op) => op.pats().for_each(|sub| self.bind_pat(&sub, &exp)),
            ast::Pat::TuplePat(tp) => {
                let elems = match exp.strip_refs() {
                    Type::Tuple(es) => es.as_slice(),
                    _ => &[],
                };
                self.bind_indexed_pats(tp.fields(), elems, None);
            }
            ast::Pat::SlicePat(sp) => {
                let elem = match exp.strip_refs() {
                    Type::Slice(e) | Type::Array(e) => (**e).clone(),
                    _ => self.new_var(),
                };
                sp.pats().for_each(|sub| self.bind_pat(&sub, &elem));
            }
            ast::Pat::TupleStructPat(tsp) => {
                let ftys = tsp
                    .path()
                    .and_then(|p| self.resolve_type_or_variant_path(&p, Some(&exp)))
                    .map(|(t, o, args)| self.tuple_field_types(o, &args, t))
                    .unwrap_or_default();
                self.bind_indexed_pats(tsp.fields(), &ftys, ref_mut);
            }
            ast::Pat::RecordPat(rp) => {
                let resolved = rp
                    .path()
                    .and_then(|p| self.resolve_type_or_variant_path(&p, Some(&exp)));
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
                        .map(|t| t.wrap_opt_ref(ref_mut))
                        .unwrap_or_else(|| self.new_var());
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
                    Type::Named { args, .. } if !args.is_empty() => args[0].clone(),
                    _ => self.new_var(),
                };
                self.bind_opt_pat(bp.pat(), &inner);
            }
            _ => {}
        }
    }

    fn tuple_field_types(&mut self, owner: DefRef, args: &[Type], target: DefRef) -> Vec<Type> {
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
                    .map(|t| self.solver.type_from_syntax(&scope, &t))
                    .unwrap_or_else(|| self.new_var());
                self.resolve_type(&ty)
            })
            .collect()
    }

    fn fn_signature_from_trait_bound(
        &mut self,
        args: &[Type],
        associated_type_bindings: &[(String, Type)],
    ) -> (Vec<Type>, Type) {
        let params = match args.first().map(|a| self.resolve_type(a)) {
            Some(Type::Tuple(es)) => es,
            Some(other) => vec![other],
            None => Vec::new(),
        };
        let ret = associated_type_bindings
            .iter()
            .find(|(k, _)| k == "Output")
            .map(|(_, v)| self.resolve_type(v))
            .unwrap_or_else(|| self.new_var());
        (params, ret)
    }

    fn expected_closure_type(
        &mut self,
        param_ty: &Type,
        param_bounds: &[(Type, TraitBound)],
    ) -> Option<Type> {
        let fn_traits = core_fn_traits(self.solver.index);
        let resolved = self.solver.table.follow_bindings(param_ty);
        let bound = param_bounds
            .iter()
            .find(|(s, tb)| {
                fn_traits.contains(&Some(tb.trait_def))
                    && self.solver.table.follow_bindings(s) == resolved
            })
            .map(|(_, tb)| tb)
            .or_else(|| {
                resolved
                    .bounds()
                    .iter()
                    .find(|tb| fn_traits.contains(&Some(tb.trait_def)))
            })?
            .clone();
        let (params, ret) =
            self.fn_signature_from_trait_bound(&bound.args, &bound.associated_type_bindings);
        Some(Type::Fn {
            params,
            ret: Box::new(ret),
            is_closure: true,
        })
    }

    fn resolve_value_path(&mut self, path: &ast::Path) -> Option<(DefRef, Option<FnSignature>)> {
        self.resolve_value_path_candidates(path).into_iter().next()
    }

    fn resolve_value_path_candidates(
        &mut self,
        path: &ast::Path,
    ) -> Vec<(DefRef, Option<FnSignature>)> {
        let (segs, tf) = (path_segments(path), self.path_type_args(path));
        let tuple_ctor = |this: &mut Self, target: DefRef| {
            let owner = this.owning_type_def(target);
            let (_, args) = this.solver.def_scope(owner, &tf, false, 0);
            FnSignature {
                params: this.tuple_field_types(owner, &args, target),
                ret: Type::Named { def: owner, args },
                param_bounds: Vec::new(),
            }
        };

        if let (Some(qual), Some(last)) = (path.qualifier(), segs.last()) {
            let recv = self.solver.path_type_from_syntax(&self.scope, &qual);
            if !recv.is_unknown() {
                if let Type::Named { def, .. } = recv.strip_refs()
                    && let Some(c) = self.solver.index.find_child(*def, last, None)
                {
                    return vec![(c, Some(tuple_ctor(self, c)))];
                }
                let cands = self.solver.resolve_associated_fn_candidates(
                    &self.scope.mod_id,
                    &self.scope.local_scopes,
                    &recv,
                    last,
                    &tf,
                    false,
                );
                if !cands.is_empty() {
                    return cands.into_iter().map(|(d, s)| (d, Some(s))).collect();
                }
            }
        }

        for dref in resolve_path(
            self.solver.index,
            &self.scope.mod_id,
            &self.scope.local_scopes,
            &segs,
            Namespace::Value,
        )
        .iter()
        .filter_map(ResolvedItem::as_def)
        {
            match self.solver.index.get_def(dref).kind {
                DefKind::Function | DefKind::Method => {
                    return vec![(
                        dref,
                        Some(self.solver.fn_signature(dref, None, None, None, &tf)),
                    )];
                }
                DefKind::Struct | DefKind::Variant => {
                    return vec![(dref, Some(tuple_ctor(self, dref)))];
                }
                DefKind::Const | DefKind::Static => return vec![(dref, None)],
                _ => {}
            }
        }
        Vec::new()
    }

    fn infer_block(&mut self, block: &ast::BlockExpr, expected: Option<&Type>) -> Type {
        let is_async = block.async_token().is_some();
        let inner_expected = if is_async {
            self.future_output(expected)
        } else {
            expected.cloned()
        };
        let saved_return = is_async.then(|| {
            let next_ret = inner_expected.clone().unwrap_or_else(|| self.new_var());
            std::mem::replace(&mut self.return_type, next_ret)
        });
        let last = self.with_local_scope(|this| {
            let mut last = Type::unit();
            if let Some(sl) = block.stmt_list() {
                let bscope = block_scope_from_stmt_list(this.solver.index, this.file_id, &sl);
                let pushed = !bscope.defs.is_empty() || !bscope.uses.is_empty();
                if pushed {
                    this.scope.local_scopes.push(bscope);
                }
                for stmt in sl.statements() {
                    match stmt {
                        ast::Stmt::LetStmt(ls) => {
                            let ann = ls.ty().map(|t| this.type_from_syntax(&t));
                            let init = ls.initializer().map(|e| this.infer_expr(&e, ann.as_ref()));
                            this.infer_opt_block(
                                ls.let_else().and_then(|le| le.block_expr()),
                                None,
                            );
                            let final_ty = ann
                                .or(init)
                                .map(|t| this.resolve_type(&t))
                                .unwrap_or_else(|| this.new_var());
                            this.bind_opt_pat(ls.pat(), &final_ty);
                        }
                        ast::Stmt::ExprStmt(es) => _ = this.infer_opt_expr(es.expr(), None),
                        ast::Stmt::Item(ast::Item::MacroCall(mc)) => _ = this.infer_macro_call(&mc),
                        ast::Stmt::Item(_) => {}
                    }
                }
                if let Some(tail) = sl.tail_expr() {
                    last = this.infer_expr(&tail, inner_expected.as_ref());
                }
                if pushed {
                    this.scope.local_scopes.pop();
                }
            }
            last
        });
        if let Some(saved) = saved_return {
            let async_ret = std::mem::replace(&mut self.return_type, saved);
            self.coerce_unify(&async_ret, &last);
            let output = self.resolve_type(&async_ret);
            self.solver
                .wrap_future(if output.is_unresolved() { last } else { output })
        } else {
            last
        }
    }

    fn infer_opt_block(&mut self, block: Option<ast::BlockExpr>, expected: Option<&Type>) -> Type {
        block.map_or_else(Type::unit, |b| self.infer_block(&b, expected))
    }

    fn infer_opt_expr(&mut self, expr: Option<ast::Expr>, expected: Option<&Type>) -> Type {
        expr.map_or(Type::Unknown, |e| self.infer_expr(&e, expected))
    }

    fn infer_expr(&mut self, expr: &ast::Expr, expected: Option<&Type>) -> Type {
        let bool_ty = Type::Primitive(PrimitiveType::BOOL);
        let ty = match expr {
            ast::Expr::Literal(lit) => self.infer_literal(lit),
            ast::Expr::PathExpr(pe) => self.infer_path_expr(pe),
            ast::Expr::CallExpr(ce) => self.infer_call_expr(ce, expected),
            ast::Expr::MethodCallExpr(mc) => self.infer_method_call(mc, expected),
            ast::Expr::FieldExpr(fe) => {
                let recv = self.infer_opt_expr(fe.expr(), None);
                fe.name_ref()
                    .and_then(|nr| {
                        let (def, ty) = self
                            .solver
                            .resolve_field_access(&recv, strip_raw_prefix(nr.text()))?;
                        if let Some(fd) = def {
                            self.set_resolution(nr.syntax().text_range(), ResolvedItem::Def(fd));
                        }
                        Some(ty)
                    })
                    .unwrap_or(Type::Unknown)
            }
            ast::Expr::RecordExpr(re) => self.infer_record_expr(re, expected),
            ast::Expr::TupleExpr(te) => {
                let exp = match self.resolve_expected(expected) {
                    Some(Type::Tuple(es)) => es,
                    _ => Vec::new(),
                };
                Type::Tuple(
                    te.fields()
                        .enumerate()
                        .map(|(i, f)| self.infer_expr(&f, exp.get(i)))
                        .collect(),
                )
            }
            ast::Expr::ArrayExpr(ae) => self.infer_array_expr(ae, expected),
            ast::Expr::RefExpr(re) => {
                let exp = match self.resolve_expected(expected) {
                    Some(Type::Ref { inner, .. }) => Some(*inner),
                    _ => None,
                };
                self.infer_opt_expr(re.expr(), exp.as_ref())
                    .wrap_ref(re.mut_token().is_some())
            }
            ast::Expr::PrefixExpr(pe) => match (pe.op_kind(), pe.expr()) {
                (_, None) => Type::Unknown,
                (Some(ast::UnaryOp::Deref), Some(e)) => match self.infer_expr(&e, None) {
                    Type::Ref { inner, .. } | Type::Ptr { inner, .. } => *inner,
                    other => {
                        self.solver
                            .core_trait_associated_type(other, "Deref", Vec::new(), "Target")
                    }
                },
                (Some(op @ (ast::UnaryOp::Not | ast::UnaryOp::Neg)), Some(e)) => {
                    let t = self.infer_expr(&e, None);
                    let resolved = self.solver.table.follow_bindings(&t);
                    if matches!(resolved, Type::Primitive(_))
                        || self.solver.table.is_int_var(&resolved)
                        || self.solver.table.is_float_var(&resolved)
                    {
                        if let Some(exp) = expected {
                            self.unify(exp, &t);
                        }
                        t
                    } else {
                        let trait_name = match op {
                            ast::UnaryOp::Neg => "Neg",
                            _ => "Not",
                        };
                        let out = self.solver.core_trait_associated_type(
                            resolved,
                            trait_name,
                            Vec::new(),
                            "Output",
                        );
                        if out.is_unknown() { t } else { out }
                    }
                }
                (None, Some(e)) => self.infer_expr(&e, None),
            },
            ast::Expr::BinExpr(be) => self.infer_bin_expr(be, expected),
            ast::Expr::CastExpr(ce) => {
                self.infer_opt_expr(ce.expr(), None);
                ce.ty().map_or(Type::Unknown, |t| self.type_from_syntax(&t))
            }
            ast::Expr::ParenExpr(pe) => self.infer_opt_expr(pe.expr(), expected),
            ast::Expr::BlockExpr(be) => self.infer_block(be, expected),
            ast::Expr::IfExpr(ie) => self.infer_if_expr(ie, expected),
            ast::Expr::MatchExpr(me) => self.infer_match_expr(me, expected),
            ast::Expr::LoopExpr(le) => {
                let bty = self.new_var();
                self.loop_break_types.push(bty.clone());
                self.infer_opt_block(le.loop_body(), None);
                self.loop_break_types.pop();
                match self.solver.table.follow_bindings(&bty) {
                    Type::InferVar(_) => Type::Never,
                    other => other,
                }
            }
            ast::Expr::WhileExpr(we) => self.with_local_scope(|this| {
                this.infer_opt_expr(we.condition(), Some(&bool_ty));
                this.infer_opt_block(we.loop_body(), None);
                Type::unit()
            }),
            ast::Expr::ForExpr(fe) => {
                let iter_ty = self.infer_opt_expr(fe.iterable(), None);
                let item_ty = self.solver.core_trait_associated_type(
                    iter_ty,
                    "IntoIterator",
                    Vec::new(),
                    "Item",
                );
                self.with_local_scope(|this| {
                    this.bind_opt_pat(fe.pat(), &item_ty);
                    this.infer_opt_block(fe.loop_body(), None);
                    Type::unit()
                })
            }
            ast::Expr::TryExpr(te) => {
                let t = self.infer_opt_expr(te.expr(), None);
                self.solver
                    .core_trait_associated_type(t, "Try", Vec::new(), "Output")
            }
            ast::Expr::AwaitExpr(ae) => {
                let t = self.infer_opt_expr(ae.expr(), None);
                self.solver
                    .core_trait_associated_type(t, "Future", Vec::new(), "Output")
            }
            ast::Expr::IndexExpr(ie) => self.infer_index_expr(ie),
            ast::Expr::RangeExpr(re) => self.infer_range_expr(re),
            ast::Expr::ClosureExpr(ce) => self.infer_closure_expr(ce, expected),
            ast::Expr::ReturnExpr(re) => {
                let r = self.return_type.clone();
                self.infer_opt_expr(re.expr(), Some(&r));
                Type::Never
            }
            ast::Expr::BreakExpr(be) => {
                let bt = self.loop_break_types.last().cloned();
                self.infer_opt_expr(be.expr(), bt.as_ref());
                Type::Never
            }
            ast::Expr::ContinueExpr(_) => Type::Never,
            ast::Expr::LetExpr(le) => {
                let rhs = self.infer_opt_expr(le.expr(), None);
                self.bind_opt_pat(le.pat(), &rhs);
                bool_ty
            }
            ast::Expr::MacroExpr(me) => me
                .macro_call()
                .map_or(Type::Unknown, |mc| self.infer_macro_call(&mc)),
            _ => Type::Unknown,
        };
        if let Some(exp) = expected {
            self.coerce_unify(exp, &ty);
        }
        let resolve_type = self.resolve_type(&ty);
        self.result.types.insert(
            self.file_range(expr.syntax().text_range()),
            resolve_type.clone(),
        );
        resolve_type
    }

    fn infer_macro_call(&mut self, mc: &ast::MacroCall) -> Type {
        let Some(tt) = mc.token_tree() else {
            return Type::Unknown;
        };
        let raw = tt.syntax().text().to_string();
        let Some(inner) = raw
            .len()
            .checked_sub(1)
            .and_then(|end| raw.get(1..end))
            .filter(|_| raw.ends_with([')', ']', '}']))
        else {
            return Type::Unknown;
        };
        let mname_nr = mc.path().and_then(|p| p.segment()?.name_ref());
        let mname = mname_nr.as_ref().map(|n| strip_raw_prefix(n.text()));
        let is_vec = mname == Some("vec");
        let (prefix, suffix) = if is_vec { ("[", "]") } else { ("_m(", ")") };
        let saved = self.macro_range_offset;
        self.macro_range_offset =
            saved + u32::from(tt.syntax().text_range().start()) as i32 + 1 - prefix.len() as i32;
        let snippet_ty =
            parse_expr_snippet(&format!("{prefix}{inner}{suffix}")).and_then(|e| match e {
                _ if is_vec => Some(match self.infer_expr(&e, None) {
                    Type::Array(el) => *el,
                    _ => self.new_var(),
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
        self.macro_range_offset = saved;

        let adt = |this: &mut Self, name: &str, args: Vec<Type>| {
            resolve_path(
                this.solver.index,
                &this.scope.mod_id,
                &this.scope.local_scopes,
                &[name],
                Namespace::Type,
            )
            .iter()
            .find_map(ResolvedItem::as_def)
            .map_or(Type::Unknown, |def| Type::Named { def, args })
        };
        match mname {
            Some("vec") => {
                let elem = snippet_ty.unwrap_or_else(|| self.new_var());
                adt(self, "Vec", vec![elem])
            }
            Some("format") => adt(self, "String", Vec::new()),
            Some("dbg") => snippet_ty.unwrap_or(Type::Unknown),
            Some("matches") => Type::Primitive(PrimitiveType::BOOL),
            Some("panic" | "unreachable" | "unimplemented" | "todo") => Type::Never,
            Some(
                "println" | "eprintln" | "print" | "eprint" | "assert" | "assert_eq" | "assert_ne"
                | "debug_assert" | "debug_assert_eq" | "debug_assert_ne",
            ) => Type::unit(),
            _ => Type::Unknown,
        }
    }

    fn infer_literal(&mut self, lit: &ast::Literal) -> Type {
        match lit.kind() {
            ast::LiteralKind::Bool(_) => Type::Primitive(PrimitiveType::BOOL),
            ast::LiteralKind::Char(_) => Type::Primitive(PrimitiveType::CHAR),
            ast::LiteralKind::Byte(_) => Type::Primitive(PrimitiveType::U8),
            ast::LiteralKind::String(_) => Type::Primitive(PrimitiveType::STR).wrap_ref(false),
            ast::LiteralKind::ByteString(_) => {
                Type::Slice(Box::new(Type::Primitive(PrimitiveType::U8))).wrap_ref(false)
            }
            ast::LiteralKind::IntNumber(n) => n
                .suffix()
                .and_then(PrimitiveType::from_name)
                .map_or_else(|| self.solver.table.new_int_var(), Type::Primitive),
            ast::LiteralKind::FloatNumber(n) => n
                .suffix()
                .and_then(PrimitiveType::from_name)
                .map_or_else(|| self.solver.table.new_float_var(), Type::Primitive),
            ast::LiteralKind::CString(_) => Type::Unknown,
        }
    }

    fn infer_path_expr(&mut self, pe: &ast::PathExpr) -> Type {
        let Some(path) = pe.path() else {
            return Type::Unknown;
        };
        let pr = path.syntax().text_range();
        if let Some(nr) = path.as_single_name_ref()
            && let Some((ty, dr)) = self.lookup_local(strip_raw_prefix(nr.text()))
        {
            self.result.local_defs.insert(self.file_range(pr), dr);
            return ty;
        }
        let Some((d, sig)) = self.resolve_value_path(&path) else {
            return Type::Unknown;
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
                Type::Fn {
                    params: sig.params,
                    ret: Box::new(sig.ret),
                    is_closure: false,
                }
            }
            Some(sig) => sig.ret,
            None => self.solver.def_type(d),
        }
    }

    fn infer_call_args(&mut self, sig: &FnSignature, arg_list: Option<ast::ArgList>) -> Type {
        for (i, arg_expr) in arg_list.into_iter().flat_map(|al| al.args()).enumerate() {
            let exp_param = sig.params.get(i).map(|t| self.resolve_type(t));
            let exp_arg = if matches!(arg_expr, ast::Expr::ClosureExpr(_))
                && let Some(ref pty) = exp_param
                && let Some(closure_ty) = self.expected_closure_type(pty, &sig.param_bounds)
            {
                Some(closure_ty)
            } else {
                exp_param.clone()
            };
            let arg_ty = self.infer_expr(&arg_expr, exp_arg.as_ref());
            if let Some(pty) = exp_param {
                self.coerce_unify(&pty, &arg_ty);
            }
        }
        self.resolve_type(&sig.ret)
    }

    /// Select the matching candidate when a generic trait has multiple impls on the same `Self`
    /// type (e.g. `Handler<MsgA>` vs `Handler<MsgB>`, `From<A>` vs `From<B>`, `AsRef<str>` vs `AsRef<[u8]>`).
    fn finish_call_candidates(
        &mut self,
        candidates: Vec<(DefRef, FnSignature)>,
        arg_list: Option<ast::ArgList>,
        expected: Option<&Type>,
    ) -> (DefRef, Type) {
        if candidates.len() == 1 {
            let (def, sig) = candidates.into_iter().next().unwrap();
            let ret = self.infer_call_args(&sig, arg_list);
            return (def, ret);
        }
        let arg_tys: Vec<Type> = arg_list
            .into_iter()
            .flat_map(|al| al.args())
            .map(|a| self.infer_expr(&a, None))
            .collect();
        let exp_ret = self.resolve_expected(expected);
        let chosen = candidates
            .iter()
            .position(|(_, sig)| {
                if sig.params.len() != arg_tys.len() {
                    return false;
                }
                let (undo_len, vars_len) = self.solver.snapshot();
                let mut ok = true;
                for (pty, aty) in sig.params.iter().zip(&arg_tys) {
                    let p = self.resolve_type(pty);
                    let a = self.resolve_type(aty);
                    if !a.is_unresolved() && !self.coerce_unify(&p, &a) {
                        ok = false;
                        break;
                    }
                }
                if ok && let Some(ref exp) = exp_ret {
                    let r = self.resolve_type(&sig.ret);
                    if !self.coerce_unify(exp, &r) {
                        ok = false;
                    }
                }
                self.solver.rollback(undo_len, vars_len);
                ok
            })
            .unwrap_or(0);
        let (def, sig) = candidates.into_iter().nth(chosen).unwrap();
        for (pty, aty) in sig.params.iter().zip(&arg_tys) {
            let p = self.resolve_type(pty);
            self.coerce_unify(&p, aty);
        }
        (def, self.resolve_type(&sig.ret))
    }

    fn infer_call_expr(&mut self, ce: &ast::CallExpr, expected: Option<&Type>) -> Type {
        let Some(callee) = ce.expr() else {
            return Type::Unknown;
        };
        if let ast::Expr::PathExpr(pe) = &callee
            && let Some(path) = pe.path()
            && !path
                .as_single_name_ref()
                .is_some_and(|nr| self.lookup_local(strip_raw_prefix(nr.text())).is_some())
        {
            let cands: Vec<(DefRef, FnSignature)> = self
                .resolve_value_path_candidates(&path)
                .into_iter()
                .filter_map(|(d, s)| Some((d, s?)))
                .collect();
            if !cands.is_empty() {
                let (d, ret) = self.finish_call_candidates(cands, ce.arg_list(), expected);
                self.set_resolution(path.syntax().text_range(), ResolvedItem::Def(d));
                return ret;
            }
        }
        let norm_callee = self.infer_expr(&callee, None);
        let (params, ret) =
            match &norm_callee {
                Type::Fn { params, ret, .. } => (params.clone(), (**ret).clone()),
                _ => core_fn_traits(self.solver.index)
                    .into_iter()
                    .flatten()
                    .find_map(|ft| {
                        let m = self.solver.find_trait_impl(&norm_callee, ft, &[], 0)?;
                        Some(self.fn_signature_from_trait_bound(
                            &m.trait_args,
                            &m.associated_type_bindings,
                        ))
                    })
                    .unwrap_or((Vec::new(), Type::Unknown)),
            };
        self.infer_call_args(
            &FnSignature {
                params,
                ret,
                ..FnSignature::default()
            },
            ce.arg_list(),
        )
    }

    fn infer_method_call(&mut self, mc: &ast::MethodCallExpr, expected: Option<&Type>) -> Type {
        let recv = self.infer_opt_expr(mc.receiver(), None);
        let Some(nr) = mc.name_ref() else {
            return Type::Unknown;
        };
        let tf = self
            .solver
            .generic_args_from_syntax(&self.scope, mc.generic_arg_list(), 0)
            .0;
        let cands = self.solver.resolve_associated_fn_candidates(
            &self.scope.mod_id,
            &self.scope.local_scopes,
            &recv,
            strip_raw_prefix(nr.text()),
            &tf,
            true,
        );
        if !cands.is_empty() {
            let (def, ret) = self.finish_call_candidates(cands, mc.arg_list(), expected);
            self.set_resolution(nr.syntax().text_range(), ResolvedItem::Def(def));
            return ret;
        }
        self.infer_call_args(&FnSignature::default(), mc.arg_list())
    }

    fn infer_record_expr(&mut self, re: &ast::RecordExpr, expected: Option<&Type>) -> Type {
        let resolved = re
            .path()
            .and_then(|p| self.resolve_type_or_variant_path(&p, expected));
        let adt_ty = resolved
            .as_ref()
            .map_or(Type::Unknown, |&(_, owner, ref args)| Type::Named {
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

    fn infer_array_expr(&mut self, ae: &ast::ArrayExpr, expected: Option<&Type>) -> Type {
        let elem = match self.resolve_expected(expected) {
            Some(Type::Array(e) | Type::Slice(e)) => *e,
            _ => self.new_var(),
        };
        let is_repeat = ae.semicolon_token().is_some();
        for (i, e) in ae.exprs().enumerate() {
            let exp = if is_repeat && i == 1 {
                Type::Primitive(PrimitiveType::USIZE)
            } else {
                elem.clone()
            };
            self.infer_expr(&e, Some(&exp));
        }
        Type::Array(Box::new(self.resolve_type(&elem)))
    }

    fn infer_bin_expr(&mut self, be: &ast::BinExpr, expected: Option<&Type>) -> Type {
        let bool_ty = Type::Primitive(PrimitiveType::BOOL);
        let op = be.op_kind();
        if matches!(op, Some(ast::BinaryOp::LogicOp(_))) {
            self.infer_opt_expr(be.lhs(), Some(&bool_ty));
            self.infer_opt_expr(be.rhs(), Some(&bool_ty));
            return bool_ty;
        }
        let is_cmp = matches!(op, Some(ast::BinaryOp::CmpOp(_)));
        let is_assign = matches!(op, Some(ast::BinaryOp::Assignment { .. }));
        if is_cmp || is_assign {
            let lhs = self.infer_opt_expr(be.lhs(), None);
            let rhs_exp = matches!(
                op,
                Some(ast::BinaryOp::Assignment {
                    op: None
                        | Some(
                            ast::ArithOp::Add
                                | ast::ArithOp::Sub
                                | ast::ArithOp::Mul
                                | ast::ArithOp::Div
                                | ast::ArithOp::Rem
                                | ast::ArithOp::BitAnd
                                | ast::ArithOp::BitOr
                                | ast::ArithOp::BitXor
                        )
                }) | Some(ast::BinaryOp::CmpOp(_))
            )
            .then_some(&lhs);
            self.infer_opt_expr(be.rhs(), rhs_exp);
            return if is_cmp { bool_ty } else { Type::unit() };
        }
        let arith = match op {
            Some(ast::BinaryOp::ArithOp(a)) => Some(a),
            _ => None,
        };
        let is_shift = matches!(arith, Some(ast::ArithOp::Shl | ast::ArithOp::Shr));
        let lhs = self.infer_opt_expr(be.lhs(), None);
        let lhs_resolved = self.solver.table.follow_bindings(&lhs);
        let is_numeric = matches!(lhs_resolved, Type::Primitive(_))
            || self.solver.table.is_int_var(&lhs_resolved)
            || self.solver.table.is_float_var(&lhs_resolved);
        if is_numeric {
            if let Some(exp) = expected {
                self.unify(exp, &lhs);
            }
            self.infer_opt_expr(be.rhs(), (!is_shift).then_some(&lhs));
            return lhs;
        }
        let rhs = self.infer_opt_expr(be.rhs(), None);
        if let Some(a) = arith {
            let trait_name = match a {
                ast::ArithOp::Add => "Add",
                ast::ArithOp::Sub => "Sub",
                ast::ArithOp::Mul => "Mul",
                ast::ArithOp::Div => "Div",
                ast::ArithOp::Rem => "Rem",
                ast::ArithOp::BitAnd => "BitAnd",
                ast::ArithOp::BitOr => "BitOr",
                ast::ArithOp::BitXor => "BitXor",
                ast::ArithOp::Shl => "Shl",
                ast::ArithOp::Shr => "Shr",
            };
            let rhs_resolved = self.resolve_type(&rhs);
            let out = self.solver.core_trait_associated_type(
                lhs_resolved,
                trait_name,
                vec![rhs_resolved],
                "Output",
            );
            if !out.is_unknown() {
                return out;
            }
        }
        if !is_shift {
            self.unify(&lhs, &rhs);
        }
        lhs
    }

    fn infer_if_expr(&mut self, ie: &ast::IfExpr, expected: Option<&Type>) -> Type {
        let then_ty = self.with_local_scope(|this| {
            this.infer_opt_expr(ie.condition(), Some(&Type::Primitive(PrimitiveType::BOOL)));
            this.infer_opt_block(ie.then_branch(), expected)
        });
        let Some(eb) = ie.else_branch() else {
            return Type::unit();
        };
        let exp = expected.or(Some(&then_ty));
        let else_ty = match eb {
            ast::ElseBranch::Block(b) => self.infer_block(&b, exp),
            ast::ElseBranch::IfExpr(n) => self.infer_if_expr(&n, exp),
        };
        self.unify(&then_ty, &else_ty);
        if matches!(then_ty, Type::Never) {
            else_ty
        } else {
            then_ty
        }
    }

    fn infer_match_expr(&mut self, me: &ast::MatchExpr, expected: Option<&Type>) -> Type {
        let scrut = self.infer_opt_expr(me.expr(), None);
        let res = expected.cloned().unwrap_or_else(|| self.new_var());
        for arm in me.match_arm_list().into_iter().flat_map(|al| al.arms()) {
            self.with_local_scope(|this| {
                this.bind_opt_pat(arm.pat(), &scrut);
                this.infer_opt_expr(
                    arm.guard().and_then(|g| g.condition()),
                    Some(&Type::Primitive(PrimitiveType::BOOL)),
                );
                this.infer_opt_expr(arm.expr(), Some(&res));
            });
        }
        res
    }

    fn infer_index_expr(&mut self, ie: &ast::IndexExpr) -> Type {
        let base_ty = self.infer_opt_expr(ie.base(), None);
        let idx_ty = self.infer_opt_expr(ie.index(), None);
        if self.solver.table.is_int_var(&idx_ty) {
            self.unify(&idx_ty, &Type::Primitive(PrimitiveType::USIZE));
        }
        let norm_idx = self.resolve_type(&idx_ty);
        self.solver
            .autoderef_chain(&base_ty)
            .into_iter()
            .map(|step| {
                self.solver.core_trait_associated_type(
                    step,
                    "Index",
                    vec![norm_idx.clone()],
                    "Output",
                )
            })
            .find(|out| !out.is_unknown())
            .unwrap_or(Type::Unknown)
    }

    fn infer_range_expr(&mut self, re: &ast::RangeExpr) -> Type {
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
        resolve_core_item(self.solver.index, &["ops", rname]).map_or(Type::Unknown, |def| {
            Type::Named {
                def,
                args: start.or(end).into_iter().collect(),
            }
        })
    }

    fn infer_closure_expr(&mut self, ce: &ast::ClosureExpr, expected: Option<&Type>) -> Type {
        let (exp_params, exp_ret) = match expected.map(|t| self.resolve_type(t)) {
            Some(Type::Fn { params, ret, .. }) => (params, Some(*ret)),
            _ => (Vec::new(), None),
        };
        self.with_local_scope(|this| {
            let param_tys = ce
                .param_list()
                .into_iter()
                .flat_map(|pl| pl.params())
                .enumerate()
                .map(|(i, p)| {
                    let pty = p
                        .ty()
                        .map(|t| this.type_from_syntax(&t))
                        .or_else(|| exp_params.get(i).cloned())
                        .unwrap_or_else(|| this.new_var());
                    this.bind_opt_pat(p.pat(), &pty);
                    pty
                })
                .collect();
            let explicit_ret = ce
                .ret_type()
                .and_then(|r| r.ty())
                .map(|t| this.type_from_syntax(&t));
            let is_async = ce.async_token().is_some();
            let inner_exp_ret = if is_async {
                this.future_output(exp_ret.as_ref())
            } else {
                exp_ret
            };
            let body_ty = ce.body().map_or_else(Type::unit, |b| {
                this.infer_expr(&b, explicit_ret.as_ref().or(inner_exp_ret.as_ref()))
            });
            let ret = explicit_ret.unwrap_or(body_ty);
            let ret = if is_async {
                this.solver.wrap_future(ret)
            } else {
                ret
            };
            Type::Fn {
                params: param_tys,
                ret: Box::new(ret),
                is_closure: true,
            }
        })
    }
}
