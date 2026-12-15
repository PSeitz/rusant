use ra_ap_syntax::ast::{self, HasArgList, HasGenericArgs, HasLoopBody, RangeItem};
use ra_ap_syntax::{AstNode, SourceFile};

use crate::index::DefRef;
use crate::parse::{DefKind, PrimTy, parse_source_file, strip_raw_ident};
use crate::resolve::{Namespace, ResolvedItem, resolve_core_item, resolve_path};
use crate::ty::infer::BodyInferer;
use crate::ty::{FnSig, Ty, core_fn_traits};

impl<'a> BodyInferer<'a> {
    pub(crate) fn infer_block(&mut self, block: &ast::BlockExpr, expected: Option<&Ty>) -> Ty {
        self.in_scope(|this| {
            let mut last = Ty::unit();
            if let Some(sl) = block.stmt_list() {
                for stmt in sl.statements() {
                    this.infer_stmt(&stmt);
                }
                if let Some(tail) = sl.tail_expr() {
                    last = this.infer_expr(&tail, expected);
                }
            }
            last
        })
    }

    fn infer_stmt(&mut self, stmt: &ast::Stmt) {
        match stmt {
            ast::Stmt::LetStmt(ls) => {
                let ann = ls.ty().map(|t| self.lower_ty(&t));
                let init = ls.initializer().map(|e| self.infer_expr(&e, ann.as_ref()));
                if let Some(b) = ls.let_else().and_then(|le| le.block_expr()) {
                    self.infer_block(&b, None);
                }
                let final_ty = match (ann, init) {
                    (Some(a), Some(i)) => {
                        self.table.unify(&a, &i);
                        self.normalize(&a)
                    }
                    (Some(a), None) => a,
                    (None, Some(i)) => self.normalize(&i),
                    (None, None) => self.table.new_var(),
                };
                if let Some(pat) = ls.pat() {
                    self.bind_pat(&pat, &final_ty);
                }
            }
            ast::Stmt::ExprStmt(es) => {
                if let Some(e) = es.expr() {
                    self.infer_expr(&e, None);
                }
            }
            ast::Stmt::Item(ast::Item::MacroCall(mc)) => {
                self.infer_macro_call(mc, None);
            }
            ast::Stmt::Item(_) => {}
        }
    }

    fn infer_opt_expr(&mut self, expr: Option<ast::Expr>, expected: Option<&Ty>) -> Ty {
        expr.map_or(Ty::Unknown, |e| self.infer_expr(&e, expected))
    }

    pub(crate) fn infer_expr(&mut self, expr: &ast::Expr, expected: Option<&Ty>) -> Ty {
        let ty = match expr {
            ast::Expr::Literal(lit) => self.infer_literal(lit, expected),
            ast::Expr::PathExpr(pe) => self.infer_path_expr(pe),
            ast::Expr::CallExpr(ce) => self.infer_call_expr(ce, expected),
            ast::Expr::MethodCallExpr(mc) => self.infer_method_call(mc, expected),
            ast::Expr::FieldExpr(fe) => self.infer_field_expr(fe),
            ast::Expr::RecordExpr(re) => self.infer_record_expr(re, expected),
            ast::Expr::TupleExpr(te) => {
                let exp = expected.and_then(|t| match self.table.resolve_shallow(t) {
                    Ty::Tuple(es) => Some(es),
                    _ => None,
                });
                Ty::Tuple(
                    te.fields()
                        .enumerate()
                        .map(|(i, f)| self.infer_expr(&f, exp.as_ref().and_then(|es| es.get(i))))
                        .collect(),
                )
            }
            ast::Expr::ArrayExpr(ae) => self.infer_array_expr(ae, expected),
            ast::Expr::RefExpr(re) => {
                let exp = expected.and_then(|t| match self.table.resolve_shallow(t) {
                    Ty::Ref { inner, .. } => Some((*inner).clone()),
                    _ => None,
                });
                Ty::Ref {
                    mutable: re.mut_token().is_some(),
                    inner: Box::new(self.infer_opt_expr(re.expr(), exp.as_ref())),
                }
            }
            ast::Expr::PrefixExpr(pe) => self.infer_prefix_expr(pe, expected),
            ast::Expr::BinExpr(be) => self.infer_bin_expr(be, expected),
            ast::Expr::CastExpr(ce) => {
                if let Some(e) = ce.expr() {
                    self.infer_expr(&e, None);
                }
                ce.ty().map_or(Ty::Unknown, |t| self.lower_ty(&t))
            }
            ast::Expr::ParenExpr(pe) => self.infer_opt_expr(pe.expr(), expected),
            ast::Expr::BlockExpr(be) => self.infer_block(be, expected),
            ast::Expr::IfExpr(ie) => self.infer_if_expr(ie, expected),
            ast::Expr::MatchExpr(me) => self.infer_match_expr(me, expected),
            ast::Expr::LoopExpr(le) => {
                let bty = self.table.new_var();
                self.loop_break_tys.push(bty.clone());
                if let Some(b) = le.loop_body() {
                    self.infer_block(&b, None);
                }
                self.loop_break_tys.pop();
                match self.table.resolve_shallow(&bty) {
                    Ty::Infer(_) => Ty::Never,
                    other => other,
                }
            }
            ast::Expr::WhileExpr(we) => self.in_scope(|this| {
                if let Some(c) = we.condition() {
                    this.infer_expr(&c, Some(&Ty::Primitive(PrimTy::BOOL)));
                }
                if let Some(b) = we.loop_body() {
                    this.infer_block(&b, None);
                }
                Ty::unit()
            }),
            ast::Expr::ForExpr(fe) => {
                let iter_ty = self.infer_opt_expr(fe.iterable(), None);
                let item_ty =
                    self.solver()
                        .project_core_trait(iter_ty, "IntoIterator", Vec::new(), "Item");
                self.in_scope(|this| {
                    if let Some(p) = fe.pat() {
                        this.bind_pat(&p, &item_ty);
                    }
                    if let Some(b) = fe.loop_body() {
                        this.infer_block(&b, None);
                    }
                    Ty::unit()
                })
            }
            ast::Expr::TryExpr(te) => {
                let norm = self.infer_opt_expr(te.expr(), None);
                self.solver()
                    .project_core_trait(norm, "Try", Vec::new(), "Output")
            }
            ast::Expr::AwaitExpr(ae) => {
                let norm = self.infer_opt_expr(ae.expr(), None);
                self.solver()
                    .project_core_trait(norm, "Future", Vec::new(), "Output")
            }
            ast::Expr::IndexExpr(ie) => self.infer_index_expr(ie),
            ast::Expr::RangeExpr(re) => self.infer_range_expr(re),
            ast::Expr::ClosureExpr(ce) => self.infer_closure_expr(ce, expected),
            ast::Expr::ReturnExpr(re) => {
                if let Some(e) = re.expr() {
                    let r = self.return_ty.clone();
                    self.infer_expr(&e, Some(&r));
                }
                Ty::Never
            }
            ast::Expr::BreakExpr(be) => {
                if let Some(e) = be.expr() {
                    let bty = self.loop_break_tys.last().cloned();
                    let ty = self.infer_expr(&e, bty.as_ref());
                    if let Some(bt) = bty {
                        self.table.unify(&bt, &ty);
                    }
                }
                Ty::Never
            }
            ast::Expr::ContinueExpr(_) => Ty::Never,
            ast::Expr::LetExpr(le) => {
                let rhs = self.infer_opt_expr(le.expr(), None);
                if let Some(p) = le.pat() {
                    self.bind_pat(&p, &rhs);
                }
                Ty::Primitive(PrimTy::BOOL)
            }
            ast::Expr::MacroExpr(me) => me
                .macro_call()
                .map_or(Ty::Unknown, |mc| self.infer_macro_call(&mc, expected)),
            _ => Ty::Unknown,
        };
        let norm = self.normalize(&ty);
        self.result
            .types
            .insert(self.map_range(expr.syntax().text_range()), norm.clone());
        norm
    }

    fn resolve_type_def(&mut self, name: &str) -> Option<DefRef> {
        resolve_path(self.index, &self.lowering.mod_id, &[name], Namespace::Type)
            .into_iter()
            .find_map(|r| match r {
                ResolvedItem::Def(d) => Some(d),
                _ => None,
            })
    }

    fn parse_macro_snippet<R>(
        &mut self,
        prefix: &str,
        inner: &str,
        suffix: &str,
        start: u32,
        f: impl FnOnce(&mut Self, &SourceFile) -> R,
    ) -> R {
        let sf = parse_source_file(&format!("{prefix}{inner}{suffix}"));
        let saved = self.range_offset;
        self.range_offset = saved + start as i32 - prefix.len() as i32;
        let out = f(self, &sf);
        self.range_offset = saved;
        out
    }

    fn infer_macro_call(&mut self, mc: &ast::MacroCall, expected: Option<&Ty>) -> Ty {
        let Some(tt) = mc.token_tree() else {
            return Ty::Unknown;
        };
        let raw = tt.syntax().text().to_string();
        if raw.len() < 2 {
            return Ty::Unknown;
        }
        let inner = &raw[1..raw.len() - 1];
        let start = u32::from(tt.syntax().text_range().start()) + 1;
        let mname = mc
            .path()
            .and_then(|p| p.segment())
            .and_then(|s| s.name_ref())
            .map(|n| strip_raw_ident(n.text()).to_string());

        if mname.as_deref() == Some("vec") {
            let elem_ty =
                self.parse_macro_snippet("fn _(){let _=[", inner, "];}", start, |this, sf| {
                    sf.syntax()
                        .descendants()
                        .find_map(ast::ArrayExpr::cast)
                        .and_then(
                            |arr| match this.infer_expr(&ast::Expr::ArrayExpr(arr), None) {
                                Ty::Array(e) => Some(*e),
                                _ => None,
                            },
                        )
                        .unwrap_or_else(|| this.table.new_var())
                });
            return self.resolve_type_def("Vec").map_or(Ty::Unknown, |def| {
                let res = Ty::Adt {
                    def,
                    args: vec![elem_ty],
                };
                if let Some(exp) = expected {
                    self.table.unify(&res, exp);
                }
                res
            });
        }

        let arg_tys = self.parse_macro_snippet("fn _(){_m(", inner, ");}", start, |this, sf| {
            sf.syntax()
                .descendants()
                .find_map(ast::CallExpr::cast)
                .and_then(|c| c.arg_list())
                .map(|al| {
                    al.args()
                        .map(|a| this.infer_expr(&a, None))
                        .collect::<Vec<_>>()
                })
                .unwrap_or_default()
        });
        match mname.as_deref() {
            Some("format") => self
                .resolve_type_def("String")
                .map_or(Ty::Unknown, |def| Ty::Adt {
                    def,
                    args: Vec::new(),
                }),
            Some("dbg") => arg_tys.into_iter().next().unwrap_or(Ty::Unknown),
            Some("matches") => Ty::Primitive(PrimTy::BOOL),
            Some("panic" | "unreachable" | "unimplemented" | "todo") => Ty::Never,
            Some(
                "println" | "eprintln" | "print" | "eprint" | "assert" | "assert_eq" | "assert_ne"
                | "debug_assert" | "debug_assert_eq" | "debug_assert_ne",
            ) => Ty::unit(),
            _ => Ty::Unknown,
        }
    }

    fn infer_literal(&mut self, lit: &ast::Literal, expected: Option<&Ty>) -> Ty {
        let ty = match lit.kind() {
            ast::LiteralKind::Bool(_) => Ty::Primitive(PrimTy::BOOL),
            ast::LiteralKind::Char(_) => Ty::Primitive(PrimTy::CHAR),
            ast::LiteralKind::Byte(_) => Ty::Primitive(PrimTy::U8),
            ast::LiteralKind::String(_) => Ty::Ref {
                mutable: false,
                inner: Box::new(Ty::Primitive(PrimTy::STR)),
            },
            ast::LiteralKind::ByteString(_) => Ty::Ref {
                mutable: false,
                inner: Box::new(Ty::Slice(Box::new(Ty::Primitive(PrimTy::U8)))),
            },
            ast::LiteralKind::IntNumber(n) => n
                .suffix()
                .and_then(PrimTy::from_name)
                .map_or_else(|| self.table.new_int_var(), Ty::Primitive),
            ast::LiteralKind::FloatNumber(n) => n
                .suffix()
                .and_then(PrimTy::from_name)
                .map_or_else(|| self.table.new_float_var(), Ty::Primitive),
            ast::LiteralKind::CString(_) => Ty::Unknown,
        };
        if let Some(exp) = expected {
            self.table.unify(&ty, exp);
        }
        ty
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
        if let Some((d, sig)) = self.resolve_value_path(&path) {
            self.set_resolution(pr, ResolvedItem::Def(d));
            return match sig {
                Some(sig)
                    if matches!(
                        self.index.get_def(d).kind,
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
                None => self.solver().def_type(d),
            };
        }
        Ty::Unknown
    }

    fn finish_call(
        &mut self,
        sig: &FnSig,
        arg_list: Option<ast::ArgList>,
        expected: Option<&Ty>,
    ) -> Ty {
        self.infer_call_args(sig, arg_list);
        let ret = self.normalize(&sig.ret);
        if let Some(exp) = expected {
            self.table.unify(&ret, exp);
        }
        self.normalize(&ret)
    }

    fn infer_call_expr(&mut self, ce: &ast::CallExpr, expected: Option<&Ty>) -> Ty {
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
            return self.finish_call(&sig, ce.arg_list(), expected);
        }
        let norm_callee = self.infer_expr(&callee, None);
        let (params, ret) = match &norm_callee {
            Ty::Fn { params, ret, .. } => (params.clone(), (**ret).clone()),
            _ => core_fn_traits(self.index)
                .into_iter()
                .flatten()
                .find_map(|ft| {
                    let m = self.solver().find_trait_impl(&norm_callee, ft, &[], 0)?;
                    Some(self.fn_sig_from_trait_bound(&m.trait_args, &m.assoc_bindings))
                })
                .unwrap_or((Vec::new(), Ty::Unknown)),
        };
        let sig = FnSig {
            params,
            ret,
            param_bounds: Vec::new(),
        };
        self.finish_call(&sig, ce.arg_list(), expected)
    }

    fn infer_method_call(&mut self, mc: &ast::MethodCallExpr, expected: Option<&Ty>) -> Ty {
        let norm_recv = self.infer_opt_expr(mc.receiver(), None);
        let Some(nr) = mc.name_ref() else {
            return Ty::Unknown;
        };
        let turbofish = self.lower_generic_args(mc.generic_arg_list());
        let Some(mres) =
            self.resolve_assoc_fn(&norm_recv, strip_raw_ident(nr.text()), &turbofish, true)
        else {
            for arg in mc.arg_list().into_iter().flat_map(|al| al.args()) {
                self.infer_expr(&arg, None);
            }
            return Ty::Unknown;
        };
        self.set_resolution(nr.syntax().text_range(), ResolvedItem::Def(mres.def));
        self.finish_call(&mres.sig, mc.arg_list(), expected)
    }

    fn infer_field_expr(&mut self, fe: &ast::FieldExpr) -> Ty {
        let norm_recv = self.infer_opt_expr(fe.expr(), None);
        let Some(nr) = fe.name_ref() else {
            return Ty::Unknown;
        };
        let Some((def, ty)) = self
            .solver()
            .resolve_field_access(&norm_recv, strip_raw_ident(nr.text()))
        else {
            return Ty::Unknown;
        };
        if let Some(fd) = def {
            self.set_resolution(nr.syntax().text_range(), ResolvedItem::Def(fd));
        }
        ty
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
                let fty = resolved.as_ref().zip(field.field_name()).and_then(
                    |(&(target, owner, ref args), nr)| {
                        self.resolve_record_field(
                            target,
                            owner,
                            args,
                            strip_raw_ident(nr.text()),
                            nr.syntax().text_range(),
                        )
                    },
                );
                if let Some(expr) = field.expr() {
                    let ety = self.infer_expr(&expr, fty.as_ref());
                    if let Some(ft) = fty {
                        self.table.unify(&ft, &ety);
                    }
                }
            }
            if let Some(spread) = fl.spread() {
                self.infer_expr(&spread, (!adt_ty.is_unknown()).then_some(&adt_ty));
            }
        }
        self.normalize(&adt_ty)
    }

    fn infer_prefix_expr(&mut self, pe: &ast::PrefixExpr, expected: Option<&Ty>) -> Ty {
        let Some(inner) = pe.expr() else {
            return Ty::Unknown;
        };
        match pe.op_kind() {
            Some(ast::UnaryOp::Deref) => match self.infer_expr(&inner, None) {
                Ty::Ref { inner, .. } | Ty::Ptr { inner, .. } => *inner,
                other => self
                    .solver()
                    .project_core_trait(other, "Deref", Vec::new(), "Target"),
            },
            Some(ast::UnaryOp::Not | ast::UnaryOp::Neg) => self.infer_expr(&inner, expected),
            None => self.infer_expr(&inner, None),
        }
    }

    fn infer_bin_expr(&mut self, be: &ast::BinExpr, expected: Option<&Ty>) -> Ty {
        let bool_ty = Ty::Primitive(PrimTy::BOOL);
        match be.op_kind() {
            Some(ast::BinaryOp::LogicOp(_)) => {
                self.infer_opt_expr(be.lhs(), Some(&bool_ty));
                self.infer_opt_expr(be.rhs(), Some(&bool_ty));
                bool_ty
            }
            op => {
                let is_cmp = matches!(op, Some(ast::BinaryOp::CmpOp(_)));
                let is_assign = matches!(op, Some(ast::BinaryOp::Assignment { .. }));
                let lhs_exp = (!is_cmp && !is_assign).then_some(expected).flatten();
                let lhs_ty = self.infer_opt_expr(be.lhs(), lhs_exp);
                if let Some(rhs) = be.rhs() {
                    let rhs_ty = self.infer_expr(&rhs, Some(&lhs_ty));
                    self.table.unify(&lhs_ty, &rhs_ty);
                }
                if is_cmp {
                    bool_ty
                } else if is_assign {
                    Ty::unit()
                } else {
                    lhs_ty
                }
            }
        }
    }

    fn infer_array_expr(&mut self, ae: &ast::ArrayExpr, expected: Option<&Ty>) -> Ty {
        let elem = expected
            .and_then(|t| match self.table.resolve_shallow(t) {
                Ty::Array(e) | Ty::Slice(e) => Some((*e).clone()),
                _ => None,
            })
            .unwrap_or_else(|| self.table.new_var());
        let is_repeat = ae.semicolon_token().is_some();
        for (i, e) in ae.exprs().enumerate() {
            if is_repeat && i == 1 {
                self.infer_expr(&e, Some(&Ty::Primitive(PrimTy::USIZE)));
            } else {
                let et = self.infer_expr(&e, Some(&elem));
                self.table.unify(&elem, &et);
            }
        }
        Ty::Array(Box::new(self.normalize(&elem)))
    }

    fn infer_if_expr(&mut self, ie: &ast::IfExpr, expected: Option<&Ty>) -> Ty {
        let then_ty = self.in_scope(|this| {
            if let Some(c) = ie.condition() {
                this.infer_expr(&c, Some(&Ty::Primitive(PrimTy::BOOL)));
            }
            ie.then_branch()
                .map_or_else(Ty::unit, |b| this.infer_block(&b, expected))
        });
        match ie.else_branch() {
            Some(eb) => {
                let exp = expected.or(Some(&then_ty));
                let else_ty = match eb {
                    ast::ElseBranch::Block(b) => self.infer_block(&b, exp),
                    ast::ElseBranch::IfExpr(n) => self.infer_if_expr(&n, exp),
                };
                self.table.unify(&then_ty, &else_ty);
                if matches!(then_ty, Ty::Never) {
                    else_ty
                } else {
                    then_ty
                }
            }
            None => Ty::unit(),
        }
    }

    fn infer_match_expr(&mut self, me: &ast::MatchExpr, expected: Option<&Ty>) -> Ty {
        let scrut = self.infer_opt_expr(me.expr(), None);
        let res = expected.cloned().unwrap_or_else(|| self.table.new_var());
        for arm in me.match_arm_list().into_iter().flat_map(|al| al.arms()) {
            self.in_scope(|this| {
                if let Some(p) = arm.pat() {
                    this.bind_pat(&p, &scrut);
                }
                if let Some(c) = arm.guard().and_then(|g| g.condition()) {
                    this.infer_expr(&c, Some(&Ty::Primitive(PrimTy::BOOL)));
                }
                if let Some(b) = arm.expr() {
                    let at = this.infer_expr(&b, Some(&res));
                    this.table.unify(&res, &at);
                }
            });
        }
        self.normalize(&res)
    }

    fn infer_index_expr(&mut self, ie: &ast::IndexExpr) -> Ty {
        let base_ty = self.infer_opt_expr(ie.base(), None);
        let idx_ty = self.infer_opt_expr(ie.index(), None);
        if self.table.is_int_var(&idx_ty) {
            self.table.unify(&idx_ty, &Ty::Primitive(PrimTy::USIZE));
        }
        let norm_idx = self.normalize(&idx_ty);
        for step in self.solver().autoderef_chain(&base_ty) {
            let out =
                self.solver()
                    .project_core_trait(step, "Index", vec![norm_idx.clone()], "Output");
            if !out.is_unknown() {
                return out;
            }
        }
        Ty::Unknown
    }

    fn infer_range_expr(&mut self, re: &ast::RangeExpr) -> Ty {
        let start = re.start().map(|e| self.infer_expr(&e, None));
        let end = re.end().map(|e| self.infer_expr(&e, start.as_ref()));
        let rname = match (re.start().is_some(), re.end().is_some(), re.op_kind()) {
            (true, true, Some(ast::RangeOp::Inclusive)) => "RangeInclusive",
            (true, true, _) => "Range",
            (true, false, _) => "RangeFrom",
            (false, true, Some(ast::RangeOp::Inclusive)) => "RangeToInclusive",
            (false, true, _) => "RangeTo",
            (false, false, _) => "RangeFull",
        };
        resolve_core_item(self.index, &["ops", rname]).map_or(Ty::Unknown, |def| Ty::Adt {
            def,
            args: start.or(end).into_iter().collect(),
        })
    }

    fn infer_closure_expr(&mut self, ce: &ast::ClosureExpr, expected: Option<&Ty>) -> Ty {
        let (exp_params, exp_ret) = expected
            .and_then(|t| match self.normalize(t) {
                Ty::Fn { params, ret, .. } => Some((Some(params), Some(*ret))),
                _ => None,
            })
            .unwrap_or((None, None));
        self.in_scope(|this| {
            let mut param_tys = Vec::new();
            for (i, p) in ce
                .param_list()
                .into_iter()
                .flat_map(|pl| pl.params())
                .enumerate()
            {
                let pty = p
                    .ty()
                    .map(|t| this.lower_ty(&t))
                    .or_else(|| exp_params.as_ref().and_then(|ps| ps.get(i).cloned()))
                    .unwrap_or_else(|| this.table.new_var());
                if let Some(pat) = p.pat() {
                    this.bind_pat(&pat, &pty);
                }
                param_tys.push(pty);
            }
            let explicit_ret = ce
                .ret_type()
                .and_then(|r| r.ty())
                .map(|t| this.lower_ty(&t));
            let body_ty = ce.body().map_or_else(Ty::unit, |b| {
                this.infer_expr(&b, explicit_ret.as_ref().or(exp_ret.as_ref()))
            });
            let ret_ty = explicit_ret.unwrap_or(body_ty);
            if let Some(er) = &exp_ret {
                this.table.unify(er, &ret_ty);
            }
            Ty::Fn {
                params: param_tys,
                ret: Box::new(this.normalize(&ret_ty)),
                is_closure: true,
            }
        })
    }
}
