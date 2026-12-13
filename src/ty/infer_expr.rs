use ra_ap_syntax::ast::{self, HasArgList, HasLoopBody, HasName, RangeItem};
use ra_ap_syntax::{AstNode, Edition, SourceFile};

use crate::index::ModId;
use crate::parse::{DefKind, PrimTy, clean_ident, path_segments};
use crate::resolve::{Namespace, ResolvedItem, ensure_lang_items, resolve_path, resolve_path_no_prelude};
use crate::ty::infer::InferCtx;
use crate::ty::lower::{field_type, lower_ast_type};
use crate::ty::solve::{
    autoderef_chain, find_trait_impl, resolve_field_access, resolve_method_call,
};
use crate::ty::Ty;

impl<'a> InferCtx<'a> {
    pub(crate) fn infer_block(&mut self, block: &ast::BlockExpr, expected: Option<&Ty>) -> Ty {
        self.push_scope();
        if let Some(stmt_list) = block.stmt_list() {
            for stmt in stmt_list.statements() {
                self.infer_stmt(&stmt);
            }
            let tail_ty = if let Some(tail) = stmt_list.tail_expr() {
                self.infer_expr(&tail, expected)
            } else {
                Ty::unit()
            };
            self.pop_scope();
            let br = self.map_range(block.syntax().text_range());
            self.result.expr_types.insert(br, tail_ty.clone());
            return tail_ty;
        }
        self.pop_scope();
        let unit = Ty::unit();
        let br = self.map_range(block.syntax().text_range());
        self.result.expr_types.insert(br, unit.clone());
        unit
    }

    fn infer_stmt(&mut self, stmt: &ast::Stmt) {
        match stmt {
            ast::Stmt::LetStmt(ls) => {
                let annotated = ls
                    .ty()
                    .map(|t| lower_ast_type(self.index, &mut self.table, &self.lowering, &t));
                let init_ty = if let Some(init) = ls.initializer() {
                    let ty = self.infer_expr(&init, annotated.as_ref());
                    if let Some(ann) = &annotated {
                        self.table.unify(ann, &ty);
                        ann.clone()
                    } else {
                        ty
                    }
                } else {
                    annotated.unwrap_or_else(|| self.table.new_var())
                };
                if let Some(le) = ls.let_else()
                    && let Some(blk) = le.block_expr()
                {
                    self.infer_block(&blk, None);
                }
                if let Some(pat) = ls.pat() {
                    self.bind_pat(&pat, &init_ty);
                }
            }
            ast::Stmt::ExprStmt(es) => {
                if let Some(e) = es.expr() {
                    self.infer_expr(&e, None);
                }
            }
            ast::Stmt::Item(ast::Item::Fn(nested_fn)) => {
                // Bind local `fn helper(...) -> R` in scope so calls to it resolve locally.
                if let Some(name) = nested_fn.name() {
                    let params: Vec<Ty> = nested_fn
                        .param_list()
                        .map(|pl| {
                            pl.params()
                                .map(|p| {
                                    p.ty()
                                        .map(|t| {
                                            lower_ast_type(
                                                self.index,
                                                &mut self.table,
                                                &self.lowering,
                                                &t,
                                            )
                                        })
                                        .unwrap_or_else(|| self.table.new_var())
                                })
                                .collect()
                        })
                        .unwrap_or_default();
                    let ret = nested_fn
                        .ret_type()
                        .and_then(|r| r.ty())
                        .map(|t| lower_ast_type(self.index, &mut self.table, &self.lowering, &t))
                        .unwrap_or_else(Ty::unit);
                    self.bind_local(
                        clean_ident(&name.text()),
                        Ty::FnPtr {
                            params,
                            ret: Box::new(ret),
                        },
                        name.syntax().text_range(),
                    );
                }
            }
            ast::Stmt::Item(ast::Item::MacroCall(mc)) => {
                self.infer_macro_call(mc, None);
            }
            _ => {}
        }
    }

    pub(crate) fn infer_expr(&mut self, expr: &ast::Expr, expected: Option<&Ty>) -> Ty {
        let ty = match expr {
            ast::Expr::BlockExpr(b) => return self.infer_block(b, expected),
            ast::Expr::Literal(lit) => self.infer_literal(lit, expected),
            ast::Expr::PathExpr(pe) => self.infer_path_expr(pe),
            ast::Expr::CallExpr(ce) => self.infer_call_expr(ce, expected),
            ast::Expr::MethodCallExpr(mc) => self.infer_method_call(mc, expected),
            ast::Expr::FieldExpr(fe) => self.infer_field_expr(fe),
            ast::Expr::RecordExpr(re) => self.infer_record_expr(re, expected),
            ast::Expr::RefExpr(re) => {
                let inner_exp = expected.and_then(|t| match self.table.resolve_shallow(t) {
                    Ty::Ref { inner, .. } => Some((*inner).clone()),
                    _ => None,
                });
                let inner = re
                    .expr()
                    .map(|e| self.infer_expr(&e, inner_exp.as_ref()))
                    .unwrap_or(Ty::Unknown);
                Ty::Ref {
                    mutable: re.mut_token().is_some(),
                    inner: Box::new(inner),
                }
            }
            ast::Expr::PrefixExpr(pe) => self.infer_prefix_expr(pe, expected),
            ast::Expr::BinExpr(be) => self.infer_bin_expr(be, expected),
            ast::Expr::CastExpr(ce) => {
                if let Some(inner) = ce.expr() {
                    self.infer_expr(&inner, None);
                }
                ce.ty()
                    .map(|t| lower_ast_type(self.index, &mut self.table, &self.lowering, &t))
                    .unwrap_or(Ty::Unknown)
            }
            ast::Expr::ParenExpr(pe) => pe
                .expr()
                .map(|e| self.infer_expr(&e, expected))
                .unwrap_or(Ty::Unknown),
            ast::Expr::TupleExpr(te) => {
                let exp_elems = expected.and_then(|t| match self.table.resolve_shallow(t) {
                    Ty::Tuple(es) => Some(es),
                    _ => None,
                });
                let elems = te
                    .fields()
                    .enumerate()
                    .map(|(i, e)| {
                        let exp = exp_elems.as_ref().and_then(|es| es.get(i));
                        self.infer_expr(&e, exp)
                    })
                    .collect();
                Ty::Tuple(elems)
            }
            ast::Expr::ArrayExpr(ae) => self.infer_array_expr(ae, expected),
            ast::Expr::IfExpr(ie) => self.infer_if_expr(ie, expected),
            ast::Expr::MatchExpr(me) => self.infer_match_expr(me, expected),
            ast::Expr::LoopExpr(le) => self.infer_loop_expr(le),
            ast::Expr::WhileExpr(we) => self.infer_while_expr(we),
            ast::Expr::ForExpr(fe) => self.infer_for_expr(fe),
            ast::Expr::TryExpr(te) => self.infer_try_expr(te),
            ast::Expr::AwaitExpr(ae) => self.infer_await_expr(ae),
            ast::Expr::IndexExpr(ie) => self.infer_index_expr(ie),
            ast::Expr::RangeExpr(re) => self.infer_range_expr(re),
            ast::Expr::ClosureExpr(ce) => self.infer_closure_expr(ce, expected),
            ast::Expr::LetExpr(le) => {
                let expr_ty = le
                    .expr()
                    .map(|e| self.infer_expr(&e, None))
                    .unwrap_or(Ty::Unknown);
                if let Some(pat) = le.pat() {
                    self.bind_pat(&pat, &expr_ty);
                }
                Ty::Primitive(PrimTy::Bool)
            }
            ast::Expr::ReturnExpr(re) => {
                let ret_exp = self.return_ty.clone();
                if let Some(val) = re.expr() {
                    self.infer_expr(&val, Some(&ret_exp));
                }
                Ty::Never
            }
            ast::Expr::BreakExpr(be) => {
                if let Some(val) = be.expr() {
                    let vty = self.infer_expr(&val, None);
                    if let Some(break_ty) = self.loop_break_tys.last().cloned() {
                        self.table.unify(&break_ty, &vty);
                    }
                }
                Ty::Never
            }
            ast::Expr::ContinueExpr(_) => Ty::Never,
            ast::Expr::MacroExpr(me) => me
                .macro_call()
                .map(|mc| self.infer_macro_call(&mc, expected))
                .unwrap_or(Ty::Unknown),
            _ => Ty::Unknown,
        };

        if let Some(exp) = expected {
            let norm = self.normalize(&ty);
            self.table.unify(exp, &norm);
        }
        self.record_expr(expr, ty)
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
        let inner_start = u32::from(tt.syntax().text_range().start()) + 1;
        let macro_name = mc
            .path()
            .and_then(|p| p.segment())
            .and_then(|s| s.name_ref())
            .map(|n| clean_ident(&n.text()));

        let saved_offset = self.range_offset;

        // `vec![a, b]` or `vec![val; n]`: parse as array literal so element type feeds `Vec<T>`.
        if macro_name.as_deref() == Some("vec") {
            let prefix = "fn _(){let _=[";
            let synth = format!("{prefix}{inner}];}}");
            let parsed = SourceFile::parse(&synth, Edition::CURRENT);
            self.range_offset = saved_offset + inner_start as i32 - prefix.len() as i32;
            let mut elem_ty = self.table.new_var();
            if let Some(arr) = parsed
                .syntax_node()
                .descendants()
                .find_map(ast::ArrayExpr::cast)
            {
                let arr_ty = self.infer_expr(&ast::Expr::ArrayExpr(arr), None);
                if let Ty::Array(elem) = self.normalize(&arr_ty) {
                    elem_ty = *elem;
                }
            }
            self.range_offset = saved_offset;
            if let Some(vec_def) = resolve_path(
                self.index,
                &self.lowering.mod_id,
                &["Vec".to_string()],
                Namespace::Type,
            )
            .into_iter()
            .find_map(|r| match r {
                ResolvedItem::Def(d) => Some(d),
                _ => None,
            }) {
                let res = Ty::Adt {
                    def: vec_def,
                    args: vec![elem_ty],
                };
                if let Some(exp) = expected {
                    self.table.unify(&res, exp);
                }
                return res;
            }
            return Ty::Unknown;
        }

        // General function-like macros (`println!`, `format!`, `assert!`, `assert_eq!`,
        // `debug_assert!`, `dbg!`, `eprintln!`, `write!`, `panic!`, etc.):
        // parse the interior as a synthetic call argument list so every argument expression
        // gets full type inference and exact file-mapped ranges.
        let prefix = "fn _(){_m(";
        let synth = format!("{prefix}{inner});}}");
        let parsed = SourceFile::parse(&synth, Edition::CURRENT);
        self.range_offset = saved_offset + inner_start as i32 - prefix.len() as i32;
        let mut arg_tys = Vec::new();
        if let Some(call) = parsed
            .syntax_node()
            .descendants()
            .find_map(ast::CallExpr::cast)
            && let Some(al) = call.arg_list()
        {
            for arg in al.args() {
                arg_tys.push(self.infer_expr(&arg, None));
            }
        }
        self.range_offset = saved_offset;

        match macro_name.as_deref() {
            Some("format") => resolve_path(
                self.index,
                &self.lowering.mod_id,
                &["String".to_string()],
                Namespace::Type,
            )
            .into_iter()
            .find_map(|r| match r {
                ResolvedItem::Def(d) => Some(Ty::Adt {
                    def: d,
                    args: Vec::new(),
                }),
                _ => None,
            })
            .unwrap_or(Ty::Unknown),
            Some("matches") => Ty::Primitive(PrimTy::Bool),
            Some("dbg") if arg_tys.len() == 1 => arg_tys.into_iter().next().unwrap_or(Ty::Unknown),
            Some(
                "println" | "eprintln" | "print" | "eprint" | "assert" | "assert_eq" | "assert_ne"
                | "debug_assert" | "debug_assert_eq" | "debug_assert_ne",
            ) => Ty::unit(),
            Some("panic" | "todo" | "unimplemented" | "unreachable") => Ty::Never,
            _ => Ty::Unknown,
        }
    }

    fn infer_literal(&mut self, lit: &ast::Literal, expected: Option<&Ty>) -> Ty {
        let ty = match lit.kind() {
            ast::LiteralKind::Bool(_) => Ty::Primitive(PrimTy::Bool),
            ast::LiteralKind::Char(_) => Ty::Primitive(PrimTy::Char),
            ast::LiteralKind::Byte(_) => Ty::Primitive(PrimTy::U8),
            ast::LiteralKind::String(_) => Ty::Ref {
                mutable: false,
                inner: Box::new(Ty::Primitive(PrimTy::Str)),
            },
            ast::LiteralKind::ByteString(_) => Ty::Ref {
                mutable: false,
                inner: Box::new(Ty::Slice(Box::new(Ty::Primitive(PrimTy::U8)))),
            },
            ast::LiteralKind::CString(_) => Ty::Unknown,
            ast::LiteralKind::IntNumber(num) => num
                .suffix()
                .and_then(PrimTy::from_name)
                .map(Ty::Primitive)
                .unwrap_or_else(|| self.table.new_int_var()),
            ast::LiteralKind::FloatNumber(num) => num
                .suffix()
                .and_then(PrimTy::from_name)
                .map(Ty::Primitive)
                .unwrap_or_else(|| self.table.new_float_var()),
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

        // Single-segment local variable lookup takes precedence over module items.
        if segs.len() == 1
            && let Some((ty, def_range)) = self.lookup_local(&segs[0])
        {
            let pr = self.map_range(pe.syntax().text_range());
            self.result.local_defs.insert(pr, def_range);
            return ty;
        }

        let turbofish = self.lower_turbofish(&path);
        if let Some((sig, item)) = self.resolve_callable_path(&path) {
            let pr = self.map_range(pe.syntax().text_range());
            self.result.path_resolutions.insert(pr, item.clone());
            if let ResolvedItem::Def(dref) = item {
                return self.value_type_for_def(dref, &turbofish);
            }
            return Ty::FnPtr {
                params: sig.params,
                ret: Box::new(sig.ret),
            };
        }

        let hits = resolve_path(self.index, &self.lowering.mod_id, &segs, Namespace::Value);
        if let Some(item) = hits.into_iter().next() {
            let pr = self.map_range(pe.syntax().text_range());
            self.result.path_resolutions.insert(pr, item.clone());
            if let ResolvedItem::Def(dref) = item {
                return self.value_type_for_def(dref, &turbofish);
            }
        }
        Ty::Unknown
    }

    fn infer_call_expr(&mut self, ce: &ast::CallExpr, expected: Option<&Ty>) -> Ty {
        let Some(callee) = ce.expr() else {
            return Ty::Unknown;
        };

        // Direct path call (`foo(a, b)`, `Type::new(a)`, `Some(x)`, `Vec::<u8>::new()`).
        if let ast::Expr::PathExpr(pe) = &callee
            && let Some(path) = pe.path()
        {
            let segs = path_segments(&path);
            let is_local = segs.len() == 1 && self.lookup_local(&segs[0]).is_some();
            if !is_local
                && let Some((sig, item)) = self.resolve_callable_path(&path)
            {
                let pr = self.map_range(pe.syntax().text_range());
                self.result.path_resolutions.insert(pr, item);
                self.infer_call_args(&sig, ce.arg_list());
                let ret = self.normalize(&sig.ret);
                if let Some(exp) = expected {
                    self.table.unify(&ret, exp);
                }
                return self.normalize(&ret);
            }
        }

        // Indirect call via local closure, `FnPtr`, or value implementing `Fn*`.
        let callee_ty = self.infer_expr(&callee, None);
        let norm_callee = self.normalize(&callee_ty);

        let (params, ret) = match &norm_callee {
            Ty::FnPtr { params, ret } | Ty::Closure { params, ret } => {
                (params.clone(), (**ret).clone())
            }
            _ => {
                ensure_lang_items(self.index);
                let mut found = None;
                for ftrait in [
                    self.index.lang_items.fn_once,
                    self.index.lang_items.fn_mut,
                    self.index.lang_items.fn_trait,
                ]
                .into_iter()
                .flatten()
                {
                    if let Some(matched) =
                        find_trait_impl(self.index, &mut self.table, &norm_callee, ftrait, &[], 0)
                    {
                        let params = match matched.trait_args.first() {
                            Some(Ty::Tuple(es)) => es.clone(),
                            Some(other) => vec![other.clone()],
                            None => Vec::new(),
                        };
                        let ret = matched
                            .assoc_overrides
                            .iter()
                            .find(|(k, _)| k == "Output")
                            .map(|(_, v)| v.clone())
                            .unwrap_or_else(|| self.table.new_var());
                        found = Some((params, ret));
                        break;
                    }
                }
                found.unwrap_or_else(|| (Vec::new(), Ty::Unknown))
            }
        };

        let sig = crate::ty::FnSig {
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
        let recv_ty = mc
            .receiver()
            .map(|r| self.infer_expr(&r, None))
            .unwrap_or(Ty::Unknown);
        let norm_recv = self.normalize(&recv_ty);

        let Some(name_ref) = mc.name_ref() else {
            return Ty::Unknown;
        };
        let method_name = clean_ident(&name_ref.text());
        let turbofish = self.lower_method_turbofish(mc);

        let Some(mres) = resolve_method_call(
            self.index,
            &mut self.table,
            &self.lowering.mod_id,
            &norm_recv,
            &method_name,
            &turbofish,
            &mut self.cached_traits,
        ) else {
            if let Some(arg_list) = mc.arg_list() {
                for arg in arg_list.args() {
                    self.infer_expr(&arg, None);
                }
            }
            return Ty::Unknown;
        };

        let mr = self.map_range(name_ref.syntax().text_range());
        self.result.method_resolutions.insert(mr, mres.def);
        self.infer_call_args(&mres.sig, mc.arg_list());

        let ret = self.normalize(&mres.sig.ret);
        if let Some(exp) = expected {
            self.table.unify(&ret, exp);
        }
        self.normalize(&ret)
    }

    fn infer_field_expr(&mut self, fe: &ast::FieldExpr) -> Ty {
        let recv_ty = fe
            .expr()
            .map(|r| self.infer_expr(&r, None))
            .unwrap_or(Ty::Unknown);
        let norm_recv = self.normalize(&recv_ty);
        let Some(name_ref) = fe.name_ref() else {
            return Ty::Unknown;
        };
        let field_name = clean_ident(&name_ref.text());
        if let Some(fres) = resolve_field_access(self.index, &mut self.table, &norm_recv, &field_name)
        {
            if let Some(fdef) = fres.def {
                let fr = self.map_range(name_ref.syntax().text_range());
                self.result.field_resolutions.insert(fr, fdef);
            }
            return fres.ty;
        }
        Ty::Unknown
    }

    fn infer_record_expr(&mut self, re: &ast::RecordExpr, expected: Option<&Ty>) -> Ty {
        let Some(path) = re.path() else {
            return Ty::Unknown;
        };
        let segs = path_segments(&path);
        let target_def = if segs.first().map(String::as_str) == Some("Self") {
            self.lowering.self_ty.clone().and_then(|st| match st.strip_refs() {
                Ty::Adt { def, .. } => {
                    if segs.len() == 1 {
                        Some(*def)
                    } else if segs.len() == 2 {
                        self.index.children_by_parent.get(def).and_then(|cs| {
                            cs.iter()
                                .copied()
                                .find(|&c| self.index.get_def(c).name == segs[1])
                        })
                    } else {
                        None
                    }
                }
                _ => None,
            })
        } else {
            resolve_path(self.index, &self.lowering.mod_id, &segs, Namespace::Type)
                .into_iter()
                .chain(resolve_path(
                    self.index,
                    &self.lowering.mod_id,
                    &segs,
                    Namespace::Value,
                ))
                .find_map(|r| match r {
                    ResolvedItem::Def(d)
                        if matches!(
                            self.index.get_def(d).kind,
                            DefKind::Struct | DefKind::Union | DefKind::Variant | DefKind::TypeAlias
                        ) =>
                    {
                        Some(d)
                    }
                    _ => None,
                })
        };

        let Some(mut target_def) = target_def else {
            if let Some(fl) = re.record_expr_field_list() {
                for f in fl.fields() {
                    if let Some(e) = f.expr() {
                        self.infer_expr(&e, None);
                    }
                }
            }
            return Ty::Unknown;
        };

        let pr = self.map_range(path.syntax().text_range());
        self.result
            .path_resolutions
            .insert(pr, ResolvedItem::Def(target_def));

        // Expand `TypeAlias` to its underlying ADT if constructing via an alias.
        if self.index.get_def(target_def).kind == DefKind::TypeAlias {
            if let Some(st) = crate::parse::extract_path_syntax_type(&path) {
                let lowered = crate::ty::lower::lower_syntax_type(
                    self.index,
                    &mut self.table,
                    &self.lowering,
                    &st,
                    0,
                );
                if let Ty::Adt { def, .. } = lowered {
                    target_def = def;
                }
            }
        }

        let owner_adt = if self.index.get_def(target_def).kind == DefKind::Variant {
            self.index
                .get_def(target_def)
                .parent_def
                .map(|pidx| crate::index::DefRef {
                    file_id: target_def.file_id,
                    def_idx: pidx,
                })
                .unwrap_or(target_def)
        } else {
            target_def
        };

        let explicit = self.lower_turbofish(&path);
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
                explicit
                    .get(i)
                    .cloned()
                    .unwrap_or_else(|| self.table.new_var()),
            );
        }
        let adt_ty = Ty::Adt {
            def: owner_adt,
            args: adt_args.clone(),
        };
        if let Some(exp) = expected {
            self.table.unify(&adt_ty, exp);
        }

        let fields = self
            .index
            .children_by_parent
            .get(&target_def)
            .cloned()
            .unwrap_or_default();

        if let Some(fl) = re.record_expr_field_list() {
            for rf in fl.fields() {
                let fname = rf
                    .name_ref()
                    .map(|nr| clean_ident(&nr.text()))
                    .or_else(|| {
                        if let Some(ast::Expr::PathExpr(pe)) = rf.expr() {
                            pe.path().and_then(|p| path_segments(&p).pop())
                        } else {
                            None
                        }
                    });
                let fdef = fname.as_deref().and_then(|n| {
                    fields.iter().copied().find(|&f| {
                        let d = self.index.get_def(f);
                        d.kind == DefKind::Field && d.name == n
                    })
                });
                let expected_fty = fdef.map(|fd| {
                    if let Some(nr) = rf.name_ref() {
                        let fr = self.map_range(nr.syntax().text_range());
                        self.result.field_resolutions.insert(fr, fd);
                    }
                    let raw = field_type(self.index, &mut self.table, owner_adt, &adt_args, fd);
                    self.normalize(&raw)
                });
                if let Some(e) = rf.expr() {
                    self.infer_expr(&e, expected_fty.as_ref());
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
            Some(ast::UnaryOp::Deref) => {
                let ty = self.infer_expr(&inner, None);
                let norm = self.normalize(&ty);
                match norm {
                    Ty::Ref { inner, .. } | Ty::Ptr { inner, .. } => *inner,
                    other => {
                        ensure_lang_items(self.index);
                        if let Some(deref_trait) = self.index.lang_items.deref {
                            let proj = Ty::Projection {
                                self_ty: Box::new(other),
                                trait_def: deref_trait,
                                trait_args: Vec::new(),
                                assoc: "Target".to_string(),
                            };
                            self.normalize(&proj)
                        } else {
                            Ty::Unknown
                        }
                    }
                }
            }
            Some(ast::UnaryOp::Not | ast::UnaryOp::Neg) => self.infer_expr(&inner, expected),
            None => self.infer_expr(&inner, None),
        }
    }

    fn infer_bin_expr(&mut self, be: &ast::BinExpr, expected: Option<&Ty>) -> Ty {
        let op = be.op_kind();
        let is_cmp = matches!(op, Some(ast::BinaryOp::CmpOp(_)));
        let is_logic = matches!(op, Some(ast::BinaryOp::LogicOp(_)));
        let is_assign = matches!(op, Some(ast::BinaryOp::Assignment { .. }));

        let lhs_exp = if is_logic {
            Some(Ty::Primitive(PrimTy::Bool))
        } else if !is_cmp && !is_assign {
            expected.cloned()
        } else {
            None
        };
        let lhs_ty = be
            .lhs()
            .map(|e| self.infer_expr(&e, lhs_exp.as_ref()))
            .unwrap_or(Ty::Unknown);
        let rhs_exp = if is_logic {
            Some(Ty::Primitive(PrimTy::Bool))
        } else {
            Some(lhs_ty.clone())
        };
        if let Some(rhs) = be.rhs() {
            let rhs_ty = self.infer_expr(&rhs, rhs_exp.as_ref());
            if !is_logic {
                self.table.unify(&lhs_ty, &rhs_ty);
            }
        }

        if is_cmp || is_logic {
            Ty::Primitive(PrimTy::Bool)
        } else if is_assign {
            Ty::unit()
        } else {
            lhs_ty
        }
    }

    fn infer_array_expr(&mut self, ae: &ast::ArrayExpr, expected: Option<&Ty>) -> Ty {
        let elem_exp = expected.and_then(|t| match self.table.resolve_shallow(t) {
            Ty::Array(e) | Ty::Slice(e) => Some((*e).clone()),
            _ => None,
        });
        let elem_var = elem_exp.unwrap_or_else(|| self.table.new_var());
        if ae.semicolon_token().is_some() {
            let mut exprs = ae.exprs();
            if let Some(val) = exprs.next() {
                let vty = self.infer_expr(&val, Some(&elem_var));
                self.table.unify(&elem_var, &vty);
            }
            if let Some(len) = exprs.next() {
                let usize_ty = Ty::Primitive(PrimTy::Usize);
                self.infer_expr(&len, Some(&usize_ty));
            }
        } else {
            for e in ae.exprs() {
                let ety = self.infer_expr(&e, Some(&elem_var));
                self.table.unify(&elem_var, &ety);
            }
        }
        Ty::Array(Box::new(self.normalize(&elem_var)))
    }

    fn infer_if_expr(&mut self, ie: &ast::IfExpr, expected: Option<&Ty>) -> Ty {
        self.push_scope();
        if let Some(cond) = ie.condition() {
            let bool_ty = Ty::Primitive(PrimTy::Bool);
            self.infer_expr(&cond, Some(&bool_ty));
        }
        let then_ty = ie
            .then_branch()
            .map(|b| self.infer_block(&b, expected))
            .unwrap_or_else(Ty::unit);
        self.pop_scope();

        if let Some(else_branch) = ie.else_branch() {
            let else_ty = match else_branch {
                ast::ElseBranch::Block(b) => self.infer_block(&b, expected.or(Some(&then_ty))),
                ast::ElseBranch::IfExpr(nested) => {
                    self.infer_if_expr(&nested, expected.or(Some(&then_ty)))
                }
            };
            self.table.unify(&then_ty, &else_ty);
            if matches!(then_ty, Ty::Never) {
                return else_ty;
            }
            then_ty
        } else {
            Ty::unit()
        }
    }

    fn infer_match_expr(&mut self, me: &ast::MatchExpr, expected: Option<&Ty>) -> Ty {
        let scrut_ty = me
            .expr()
            .map(|e| self.infer_expr(&e, None))
            .unwrap_or(Ty::Unknown);
        let result_ty = expected.cloned().unwrap_or_else(|| self.table.new_var());

        if let Some(arm_list) = me.match_arm_list() {
            for arm in arm_list.arms() {
                self.push_scope();
                if let Some(pat) = arm.pat() {
                    self.bind_pat(&pat, &scrut_ty);
                }
                if let Some(guard) = arm.guard()
                    && let Some(cond) = guard.condition()
                {
                    let bool_ty = Ty::Primitive(PrimTy::Bool);
                    self.infer_expr(&cond, Some(&bool_ty));
                }
                if let Some(body) = arm.expr() {
                    let arm_ty = self.infer_expr(&body, Some(&result_ty));
                    self.table.unify(&result_ty, &arm_ty);
                }
                self.pop_scope();
            }
        }
        self.normalize(&result_ty)
    }

    fn infer_loop_expr(&mut self, le: &ast::LoopExpr) -> Ty {
        let break_ty = self.table.new_var();
        self.loop_break_tys.push(break_ty.clone());
        if let Some(body) = le.loop_body() {
            self.infer_block(&body, None);
        }
        self.loop_break_tys.pop();
        let resolved = self.table.resolve_shallow(&break_ty);
        if matches!(resolved, Ty::Infer(_)) {
            Ty::Never
        } else {
            resolved
        }
    }

    fn infer_while_expr(&mut self, we: &ast::WhileExpr) -> Ty {
        self.push_scope();
        if let Some(cond) = we.condition() {
            let bool_ty = Ty::Primitive(PrimTy::Bool);
            self.infer_expr(&cond, Some(&bool_ty));
        }
        if let Some(body) = we.loop_body() {
            self.infer_block(&body, None);
        }
        self.pop_scope();
        Ty::unit()
    }

    fn infer_for_expr(&mut self, fe: &ast::ForExpr) -> Ty {
        let iter_ty = fe
            .iterable()
            .map(|e| self.infer_expr(&e, None))
            .unwrap_or(Ty::Unknown);
        let norm_iter = self.normalize(&iter_ty);

        ensure_lang_items(self.index);
        let item_ty = if let Some(into_iter) = self.index.lang_items.into_iterator {
            let proj = Ty::Projection {
                self_ty: Box::new(norm_iter),
                trait_def: into_iter,
                trait_args: Vec::new(),
                assoc: "Item".to_string(),
            };
            let norm = self.normalize(&proj);
            if matches!(norm, Ty::Projection { .. }) {
                Ty::Unknown
            } else {
                norm
            }
        } else {
            Ty::Unknown
        };

        self.push_scope();
        if let Some(pat) = fe.pat() {
            self.bind_pat(&pat, &item_ty);
        }
        if let Some(body) = fe.loop_body() {
            self.infer_block(&body, None);
        }
        self.pop_scope();
        Ty::unit()
    }

    fn infer_try_expr(&mut self, te: &ast::TryExpr) -> Ty {
        let inner = te
            .expr()
            .map(|e| self.infer_expr(&e, None))
            .unwrap_or(Ty::Unknown);
        let norm = self.normalize(&inner);
        ensure_lang_items(self.index);
        if let Ty::Adt { def, args } = &norm
            && (Some(*def) == self.index.lang_items.option
                || Some(*def) == self.index.lang_items.result)
        {
            return args.first().cloned().unwrap_or(Ty::Unknown);
        }
        Ty::Unknown
    }

    fn infer_await_expr(&mut self, ae: &ast::AwaitExpr) -> Ty {
        let inner = ae
            .expr()
            .map(|e| self.infer_expr(&e, None))
            .unwrap_or(Ty::Unknown);
        let norm = self.normalize(&inner);
        ensure_lang_items(self.index);
        let Some(future_trait) = self.index.lang_items.future else {
            return Ty::Unknown;
        };
        let proj = Ty::Projection {
            self_ty: Box::new(norm),
            trait_def: future_trait,
            trait_args: Vec::new(),
            assoc: "Output".to_string(),
        };
        let out = self.normalize(&proj);
        if matches!(out, Ty::Projection { .. }) {
            Ty::Unknown
        } else {
            out
        }
    }

    fn infer_index_expr(&mut self, ie: &ast::IndexExpr) -> Ty {
        let base_ty = ie
            .base()
            .map(|e| self.infer_expr(&e, None))
            .unwrap_or(Ty::Unknown);
        let idx_ty = ie
            .index()
            .map(|e| self.infer_expr(&e, None))
            .unwrap_or(Ty::Unknown);

        let norm_idx = self.normalize(&idx_ty);
        // Default integer index literals like `xs[0]` to `usize` so `Index<usize>` matches cleanly.
        if matches!(norm_idx, Ty::IntVar(_)) {
            self.table.unify(&norm_idx, &Ty::Primitive(PrimTy::Usize));
        }
        let norm_idx = self.normalize(&idx_ty);

        ensure_lang_items(self.index);
        let Some(index_trait) = self.index.lang_items.index else {
            return Ty::Unknown;
        };

        let chain = autoderef_chain(self.index, &mut self.table, &base_ty);
        for step in chain {
            let proj = Ty::Projection {
                self_ty: Box::new(step),
                trait_def: index_trait,
                trait_args: vec![norm_idx.clone()],
                assoc: "Output".to_string(),
            };
            let out = self.normalize(&proj);
            if !matches!(out, Ty::Projection { .. } | Ty::Unknown) {
                return out;
            }
        }
        Ty::Unknown
    }

    fn infer_range_expr(&mut self, re: &ast::RangeExpr) -> Ty {
        let start_ty = re.start().map(|e| self.infer_expr(&e, None));
        let end_ty = re.end().map(|e| self.infer_expr(&e, start_ty.as_ref()));
        let elem = start_ty.or(end_ty);

        let range_name = match (re.start().is_some(), re.end().is_some(), re.op_kind()) {
            (true, true, Some(ast::RangeOp::Inclusive)) => "RangeInclusive",
            (true, true, _) => "Range",
            (true, false, _) => "RangeFrom",
            (false, true, Some(ast::RangeOp::Inclusive)) => "RangeToInclusive",
            (false, true, _) => "RangeTo",
            (false, false, _) => "RangeFull",
        };

        self.index.ensure_external_crate("core");
        if let Some(core_cid) = self.index.crate_id_by_name("core") {
            let root = ModId::crate_root(Some(core_cid));
            let segs = vec!["ops".to_string(), range_name.to_string()];
            if let Some(ResolvedItem::Def(def)) =
                resolve_path_no_prelude(self.index, &root, &segs, Namespace::Type)
                    .into_iter()
                    .next()
            {
                let args = elem.map(|t| vec![t]).unwrap_or_default();
                return Ty::Adt { def, args };
            }
        }
        Ty::Unknown
    }

    fn infer_closure_expr(&mut self, ce: &ast::ClosureExpr, expected: Option<&Ty>) -> Ty {
        let (exp_params, exp_ret) = expected
            .map(|t| match self.normalize(t) {
                Ty::Closure { params, ret } | Ty::FnPtr { params, ret } => {
                    (Some(params), Some(*ret))
                }
                _ => (None, None),
            })
            .unwrap_or((None, None));

        self.push_scope();
        let mut param_tys = Vec::new();
        if let Some(pl) = ce.param_list() {
            for (i, p) in pl.params().enumerate() {
                let pty = if let Some(ann) = p.ty() {
                    lower_ast_type(self.index, &mut self.table, &self.lowering, &ann)
                } else if let Some(exp) = exp_params.as_ref().and_then(|ps| ps.get(i)) {
                    exp.clone()
                } else {
                    self.table.new_var()
                };
                if let Some(pat) = p.pat() {
                    self.bind_pat(&pat, &pty);
                }
                param_tys.push(pty);
            }
        }

        let explicit_ret = ce
            .ret_type()
            .and_then(|r| r.ty())
            .map(|t| lower_ast_type(self.index, &mut self.table, &self.lowering, &t));
        let body_exp = explicit_ret.as_ref().or(exp_ret.as_ref());

        let body_ty = ce
            .body()
            .map(|b| self.infer_expr(&b, body_exp))
            .unwrap_or_else(Ty::unit);
        let ret_ty = explicit_ret.unwrap_or(body_ty);
        if let Some(er) = &exp_ret {
            self.table.unify(er, &ret_ty);
        }

        self.pop_scope();
        Ty::Closure {
            params: param_tys,
            ret: Box::new(self.normalize(&ret_ty)),
        }
    }
}
