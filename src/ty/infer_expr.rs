use ra_ap_syntax::ast::{self, HasArgList, HasGenericArgs, HasLoopBody, RangeItem};
use ra_ap_syntax::{AstNode, Edition, SourceFile};

use crate::index::{DefRef, ModId};
use crate::parse::{DefKind, PrimTy, clean_ident, path_segments};
use crate::resolve::{Namespace, ResolvedItem, lang_item, resolve_path, resolve_path_no_prelude};
use crate::ty::infer::InferCtx;
use crate::ty::{FnSig, Ty};

impl<'a> InferCtx<'a> {
    pub(crate) fn infer_block(&mut self, block: &ast::BlockExpr, expected: Option<&Ty>) -> Ty {
        self.push_scope();
        let mut last = Ty::unit();
        if let Some(sl) = block.stmt_list() {
            for stmt in sl.statements() {
                self.infer_stmt(&stmt);
            }
            if let Some(tail) = sl.tail_expr() {
                last = self.infer_expr(&tail, expected);
            }
        }
        self.pop_scope();
        last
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
                    inner: Box::new(
                        re.expr()
                            .map_or(Ty::Unknown, |e| self.infer_expr(&e, exp.as_ref())),
                    ),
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
            ast::Expr::ParenExpr(pe) => pe
                .expr()
                .map_or(Ty::Unknown, |e| self.infer_expr(&e, expected)),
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
            ast::Expr::WhileExpr(we) => {
                self.push_scope();
                if let Some(c) = we.condition() {
                    self.infer_expr(&c, Some(&Ty::Primitive(PrimTy::BOOL)));
                }
                if let Some(b) = we.loop_body() {
                    self.infer_block(&b, None);
                }
                self.pop_scope();
                Ty::unit()
            }
            ast::Expr::ForExpr(fe) => {
                let iter_ty = fe
                    .iterable()
                    .map_or(Ty::Unknown, |e| self.infer_expr(&e, None));
                let item_ty = self.project_lang(iter_ty, "IntoIterator", Vec::new(), "Item");
                self.push_scope();
                if let Some(p) = fe.pat() {
                    self.bind_pat(&p, &item_ty);
                }
                if let Some(b) = fe.loop_body() {
                    self.infer_block(&b, None);
                }
                self.pop_scope();
                Ty::unit()
            }
            ast::Expr::TryExpr(te) => {
                let norm = te.expr().map_or(Ty::Unknown, |e| self.infer_expr(&e, None));
                match &norm {
                    Ty::Adt { def, args }
                        if Some(*def) == lang_item(self.index, "Option")
                            || Some(*def) == lang_item(self.index, "Result") =>
                    {
                        args.first().cloned().unwrap_or(Ty::Unknown)
                    }
                    _ => Ty::Unknown,
                }
            }
            ast::Expr::AwaitExpr(ae) => {
                let norm = ae.expr().map_or(Ty::Unknown, |e| self.infer_expr(&e, None));
                self.project_lang(norm, "Future", Vec::new(), "Output")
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
                let rhs = le.expr().map_or(Ty::Unknown, |e| self.infer_expr(&e, None));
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
        resolve_path(
            self.index,
            &self.lowering.mod_id,
            &[name.to_string()],
            Namespace::Type,
        )
        .into_iter()
        .find_map(|r| match r {
            ResolvedItem::Def(d) => Some(d),
            _ => None,
        })
    }

    fn with_synth_parse<R>(
        &mut self,
        prefix: &str,
        inner: &str,
        suffix: &str,
        start: u32,
        f: impl FnOnce(&mut Self, &SourceFile) -> R,
    ) -> R {
        let sf = SourceFile::parse(&format!("{prefix}{inner}{suffix}"), Edition::CURRENT).tree();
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
            .map(|n| clean_ident(&n.text()));

        if mname.as_deref() == Some("vec") {
            let elem_ty =
                self.with_synth_parse("fn _(){let _=[", inner, "];}", start, |this, sf| {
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

        let arg_tys = self.with_synth_parse("fn _(){_m(", inner, ");}", start, |this, sf| {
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
        let segs = path_segments(&path);
        if segs.is_empty() {
            return Ty::Unknown;
        }
        let pr = pe.syntax().text_range();

        if segs.len() == 1
            && let Some((ty, dr)) = self.lookup_local(&segs[0])
        {
            self.result.local_defs.insert(self.map_range(pr), dr);
            return ty;
        }
        let turbofish = self.lower_generic_args(path.segment().and_then(|s| s.generic_arg_list()));
        if let Some((sig, item)) = self.resolve_callable_path(&path) {
            self.record_res(pr, item.clone());
            return match item {
                ResolvedItem::Def(d) => self.value_type_for_def(d, &turbofish),
                _ => Ty::Fn {
                    params: sig.params,
                    ret: Box::new(sig.ret),
                    is_closure: false,
                },
            };
        }
        if let Some(item) = resolve_path(self.index, &self.lowering.mod_id, &segs, Namespace::Value)
            .into_iter()
            .next()
        {
            self.record_res(pr, item.clone());
            if let ResolvedItem::Def(d) = item {
                return self.value_type_for_def(d, &turbofish);
            }
        }
        Ty::Unknown
    }

    fn infer_call_expr(&mut self, ce: &ast::CallExpr, expected: Option<&Ty>) -> Ty {
        let Some(callee) = ce.expr() else {
            return Ty::Unknown;
        };
        if let ast::Expr::PathExpr(pe) = &callee
            && let Some(path) = pe.path()
        {
            let segs = path_segments(&path);
            let is_local = segs.len() == 1 && self.lookup_local(&segs[0]).is_some();
            if !is_local && let Some((sig, item)) = self.resolve_callable_path(&path) {
                self.record_res(pe.syntax().text_range(), item);
                self.infer_call_args(&sig, ce.arg_list());
                let ret = self.normalize(&sig.ret);
                if let Some(exp) = expected {
                    self.table.unify(&ret, exp);
                }
                return self.normalize(&ret);
            }
        }
        let norm_callee = self.infer_expr(&callee, None);
        let (params, ret) = match &norm_callee {
            Ty::Fn { params, ret, .. } => (params.clone(), (**ret).clone()),
            _ => {
                let fts = [
                    lang_item(self.index, "FnOnce"),
                    lang_item(self.index, "FnMut"),
                    lang_item(self.index, "Fn"),
                ];
                fts.into_iter()
                    .flatten()
                    .find_map(|ft| {
                        let m = self.solver().find_trait_impl(&norm_callee, ft, &[], 0)?;
                        Some(self.fn_parts_from_bound(&m.trait_args, &m.assoc_overrides))
                    })
                    .unwrap_or((Vec::new(), Ty::Unknown))
            }
        };
        let sig = FnSig {
            params,
            ret: ret.clone(),
            param_bounds: Vec::new(),
        };
        self.infer_call_args(&sig, ce.arg_list());
        let norm_ret = self.normalize(&ret);
        if let Some(exp) = expected {
            self.table.unify(&norm_ret, exp);
        }
        self.normalize(&norm_ret)
    }

    fn infer_method_call(&mut self, mc: &ast::MethodCallExpr, expected: Option<&Ty>) -> Ty {
        let norm_recv = mc
            .receiver()
            .map_or(Ty::Unknown, |r| self.infer_expr(&r, None));
        let Some(nr) = mc.name_ref() else {
            return Ty::Unknown;
        };
        let turbofish = self.lower_generic_args(mc.generic_arg_list());
        let mut cached = self.cached_traits.take();
        let mod_id = self.lowering.mod_id.clone();
        let mres = self.solver().resolve_assoc_fn(
            &mod_id,
            &norm_recv,
            &clean_ident(&nr.text()),
            &turbofish,
            true,
            &mut cached,
        );
        self.cached_traits = cached;

        let Some(mres) = mres else {
            for arg in mc.arg_list().into_iter().flat_map(|al| al.args()) {
                self.infer_expr(&arg, None);
            }
            return Ty::Unknown;
        };
        self.record_res(nr.syntax().text_range(), ResolvedItem::Def(mres.def));
        self.infer_call_args(&mres.sig, mc.arg_list());
        let ret = self.normalize(&mres.sig.ret);
        if let Some(exp) = expected {
            self.table.unify(&ret, exp);
        }
        self.normalize(&ret)
    }

    fn infer_field_expr(&mut self, fe: &ast::FieldExpr) -> Ty {
        let norm_recv = fe.expr().map_or(Ty::Unknown, |r| self.infer_expr(&r, None));
        let Some(nr) = fe.name_ref() else {
            return Ty::Unknown;
        };
        let Some(fres) = self
            .solver()
            .resolve_field_access(&norm_recv, &clean_ident(&nr.text()))
        else {
            return Ty::Unknown;
        };
        if let Some(fd) = fres.def {
            self.record_res(nr.syntax().text_range(), ResolvedItem::Def(fd));
        }
        fres.ty
    }

    fn infer_record_expr(&mut self, re: &ast::RecordExpr, expected: Option<&Ty>) -> Ty {
        let Some(path) = re.path() else {
            return Ty::Unknown;
        };
        let segs = path_segments(&path);
        let target_def = self.resolve_self_member(&segs).or_else(|| {
            resolve_path(self.index, &self.lowering.mod_id, &segs, Namespace::Any)
                .into_iter()
                .find_map(|r| match r {
                    ResolvedItem::Def(d)
                        if matches!(
                            self.index.get_def(d).kind,
                            DefKind::Struct
                                | DefKind::Union
                                | DefKind::Variant
                                | DefKind::TypeAlias
                        ) =>
                    {
                        Some(d)
                    }
                    _ => None,
                })
        });
        let Some(mut target_def) = target_def else {
            for f in re
                .record_expr_field_list()
                .into_iter()
                .flat_map(|fl| fl.fields())
            {
                if let Some(e) = f.expr() {
                    self.infer_expr(&e, None);
                }
            }
            return Ty::Unknown;
        };
        self.record_res(path.syntax().text_range(), ResolvedItem::Def(target_def));
        if self.index.get_def(target_def).kind == DefKind::TypeAlias
            && let Ty::Adt { def, .. } = self.lower_path(&path)
        {
            target_def = def;
        }
        let owner = self.owner_adt(target_def);
        let explicit = self.lower_generic_args(path.segment().and_then(|s| s.generic_arg_list()));
        let adt_args = self.fresh_adt_args(owner, &explicit);
        let adt_ty = Ty::Adt {
            def: owner,
            args: adt_args.clone(),
        };
        if let Some(exp) = expected {
            self.table.unify(&adt_ty, exp);
        }

        if let Some(fl) = re.record_expr_field_list() {
            for field in fl.fields() {
                let (fname, nr) = if let Some(nr) = field.name_ref() {
                    (clean_ident(&nr.text()), Some(nr.syntax().text_range()))
                } else if let Some(ast::Expr::PathExpr(pe)) = field.expr()
                    && let Some(p) = pe.path()
                {
                    (
                        path_segments(&p).pop().unwrap_or_default(),
                        Some(p.syntax().text_range()),
                    )
                } else {
                    continue;
                };
                let fty = self.resolve_record_field(target_def, owner, &adt_args, &fname, nr);
                if let Some(expr) = field.expr() {
                    let ety = self.infer_expr(&expr, fty.as_ref());
                    if let Some(ft) = fty {
                        self.table.unify(&ft, &ety);
                    }
                }
            }
            if let Some(spread) = fl.spread() {
                self.infer_expr(&spread, Some(&adt_ty));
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
                other => self.project_lang(other, "Deref", Vec::new(), "Target"),
            },
            Some(ast::UnaryOp::Not | ast::UnaryOp::Neg) => self.infer_expr(&inner, expected),
            None => self.infer_expr(&inner, None),
        }
    }

    fn infer_bin_expr(&mut self, be: &ast::BinExpr, expected: Option<&Ty>) -> Ty {
        let op = be.op_kind();
        let (is_cmp, is_logic, is_assign) = (
            matches!(op, Some(ast::BinaryOp::CmpOp(_))),
            matches!(op, Some(ast::BinaryOp::LogicOp(_))),
            matches!(op, Some(ast::BinaryOp::Assignment { .. })),
        );
        let lhs_exp = if is_logic {
            Some(Ty::Primitive(PrimTy::BOOL))
        } else if !is_cmp && !is_assign {
            expected.cloned()
        } else {
            None
        };
        let lhs_ty = be
            .lhs()
            .map_or(Ty::Unknown, |e| self.infer_expr(&e, lhs_exp.as_ref()));
        let rhs_exp = if is_logic {
            Ty::Primitive(PrimTy::BOOL)
        } else {
            lhs_ty.clone()
        };
        if let Some(rhs) = be.rhs() {
            let rhs_ty = self.infer_expr(&rhs, Some(&rhs_exp));
            if !is_logic {
                self.table.unify(&lhs_ty, &rhs_ty);
            }
        }
        if is_cmp || is_logic {
            Ty::Primitive(PrimTy::BOOL)
        } else if is_assign {
            Ty::unit()
        } else {
            lhs_ty
        }
    }

    fn infer_array_expr(&mut self, ae: &ast::ArrayExpr, expected: Option<&Ty>) -> Ty {
        let elem = expected
            .and_then(|t| match self.table.resolve_shallow(t) {
                Ty::Array(e) | Ty::Slice(e) => Some((*e).clone()),
                _ => None,
            })
            .unwrap_or_else(|| self.table.new_var());
        if ae.semicolon_token().is_some() {
            let mut it = ae.exprs();
            if let Some(v) = it.next() {
                let vt = self.infer_expr(&v, Some(&elem));
                self.table.unify(&elem, &vt);
            }
            if let Some(l) = it.next() {
                self.infer_expr(&l, Some(&Ty::Primitive(PrimTy::USIZE)));
            }
        } else {
            for e in ae.exprs() {
                let et = self.infer_expr(&e, Some(&elem));
                self.table.unify(&elem, &et);
            }
        }
        Ty::Array(Box::new(self.normalize(&elem)))
    }

    fn infer_if_expr(&mut self, ie: &ast::IfExpr, expected: Option<&Ty>) -> Ty {
        self.push_scope();
        if let Some(c) = ie.condition() {
            self.infer_expr(&c, Some(&Ty::Primitive(PrimTy::BOOL)));
        }
        let then_ty = ie
            .then_branch()
            .map_or_else(Ty::unit, |b| self.infer_block(&b, expected));
        self.pop_scope();
        match ie.else_branch() {
            Some(eb) => {
                let else_ty = match eb {
                    ast::ElseBranch::Block(b) => self.infer_block(&b, expected.or(Some(&then_ty))),
                    ast::ElseBranch::IfExpr(n) => {
                        self.infer_if_expr(&n, expected.or(Some(&then_ty)))
                    }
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
        let scrut = me.expr().map_or(Ty::Unknown, |e| self.infer_expr(&e, None));
        let res = expected.cloned().unwrap_or_else(|| self.table.new_var());
        for arm in me.match_arm_list().into_iter().flat_map(|al| al.arms()) {
            self.push_scope();
            if let Some(p) = arm.pat() {
                self.bind_pat(&p, &scrut);
            }
            if let Some(c) = arm.guard().and_then(|g| g.condition()) {
                self.infer_expr(&c, Some(&Ty::Primitive(PrimTy::BOOL)));
            }
            if let Some(b) = arm.expr() {
                let at = self.infer_expr(&b, Some(&res));
                self.table.unify(&res, &at);
            }
            self.pop_scope();
        }
        self.normalize(&res)
    }

    fn project_lang(
        &mut self,
        self_ty: Ty,
        trait_name: &str,
        trait_args: Vec<Ty>,
        assoc: &str,
    ) -> Ty {
        let Some(trait_def) = lang_item(self.index, trait_name) else {
            return Ty::Unknown;
        };
        let norm = self.normalize(&Ty::Projection {
            self_ty: Box::new(self_ty),
            trait_def,
            trait_args,
            assoc: assoc.into(),
        });
        if matches!(norm, Ty::Projection { .. }) {
            Ty::Unknown
        } else {
            norm
        }
    }

    fn infer_index_expr(&mut self, ie: &ast::IndexExpr) -> Ty {
        let base_ty = ie.base().map_or(Ty::Unknown, |e| self.infer_expr(&e, None));
        let idx_ty = ie
            .index()
            .map_or(Ty::Unknown, |e| self.infer_expr(&e, None));
        if self.table.is_int_var(&idx_ty) {
            self.table.unify(&idx_ty, &Ty::Primitive(PrimTy::USIZE));
        }
        let norm_idx = self.normalize(&idx_ty);
        for step in self.solver().autoderef_chain(&base_ty) {
            let out = self.project_lang(step, "Index", vec![norm_idx.clone()], "Output");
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
        self.index.ensure_external_crate("core");
        if let Some(cid) = self.index.crate_id_by_name("core")
            && let Some(ResolvedItem::Def(def)) = resolve_path_no_prelude(
                self.index,
                &ModId::crate_root(Some(cid)),
                &["ops".into(), rname.into()],
                Namespace::Type,
            )
            .into_iter()
            .next()
        {
            return Ty::Adt {
                def,
                args: start.or(end).into_iter().collect(),
            };
        }
        Ty::Unknown
    }

    fn infer_closure_expr(&mut self, ce: &ast::ClosureExpr, expected: Option<&Ty>) -> Ty {
        let (exp_params, exp_ret) = expected
            .and_then(|t| match self.normalize(t) {
                Ty::Fn { params, ret, .. } => Some((Some(params), Some(*ret))),
                _ => None,
            })
            .unwrap_or((None, None));
        self.push_scope();
        let mut param_tys = Vec::new();
        for (i, p) in ce
            .param_list()
            .into_iter()
            .flat_map(|pl| pl.params())
            .enumerate()
        {
            let pty = p
                .ty()
                .map(|t| self.lower_ty(&t))
                .or_else(|| exp_params.as_ref().and_then(|ps| ps.get(i).cloned()))
                .unwrap_or_else(|| self.table.new_var());
            if let Some(pat) = p.pat() {
                self.bind_pat(&pat, &pty);
            }
            param_tys.push(pty);
        }
        let explicit_ret = ce
            .ret_type()
            .and_then(|r| r.ty())
            .map(|t| self.lower_ty(&t));
        let body_ty = ce.body().map_or_else(Ty::unit, |b| {
            self.infer_expr(&b, explicit_ret.as_ref().or(exp_ret.as_ref()))
        });
        let ret_ty = explicit_ret.unwrap_or(body_ty);
        if let Some(er) = &exp_ret {
            self.table.unify(er, &ret_ty);
        }
        self.pop_scope();
        Ty::Fn {
            params: param_tys,
            ret: Box::new(self.normalize(&ret_ty)),
            is_closure: true,
        }
    }
}
