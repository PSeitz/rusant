use std::path::{Path, PathBuf};

use ra_ap_syntax::ast::{self, HasName};
use ra_ap_syntax::{
    AstNode, NodeOrToken, SourceFile, SyntaxKind, SyntaxNode, SyntaxToken, TextRange, TextSize,
    WalkEvent,
};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::index::{DefRef, FileId, ImplRef, WorkspaceIndex};
use crate::parse::{
    DefKind, LineIndex, Pos, Span, TypeHead, contains_ident_word, extract_doc_comments,
    item_header, node_is_test, path_segments, strip_raw_ident,
};
use crate::resolve::{
    Namespace, ResolvedItem, module_locations, resolve_path, resolve_use_path_from,
};
use crate::ty::lower::LowerScope;
use crate::ty::{InferResult, Solver, Ty, UnifyTable, infer_body};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Location {
    pub path: PathBuf,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct HoverContent {
    pub markdown: String,
    pub span: Option<Span>,
}

#[derive(Debug, Clone)]
pub struct WorkspaceSymbol {
    pub name: String,
    pub kind: DefKind,
    pub container: Option<String>,
    pub location: Location,
}

type BodyCache = FxHashMap<TextRange, Option<InferResult>>;

fn load_cursor(
    index: &mut WorkspaceIndex,
    path: &Path,
    pos: Pos,
) -> Option<(String, FileId, SourceFile, LineIndex, SyntaxToken)> {
    let src = index.file_text(path)?;
    index.load_unloaded_mod_for_path(path);
    let file_id = index.file_id(path)?;
    let parsed = index.file_ast(file_id)?;
    let line_index = LineIndex::new(&src);
    let offset = line_index.byte_offset(&src, pos)?;
    let token = ident_token_at(parsed.syntax(), offset)?;
    Some((src, file_id, parsed, line_index, token))
}

#[derive(Debug, Clone)]
enum CursorTarget {
    Items(Vec<ResolvedItem>),
    Local { range: TextRange, ty: Ty },
    DefSite(DefRef),
}

impl CursorTarget {
    fn primary_def(self) -> Option<DefRef> {
        match self {
            CursorTarget::Items(items) => items.into_iter().find_map(|r| match r {
                ResolvedItem::Def(d) => Some(d),
                _ => None,
            }),
            CursorTarget::DefSite(d) => Some(d),
            CursorTarget::Local { ty, .. } => ty.primary_def(),
        }
    }
}

pub fn definition(index: &mut WorkspaceIndex, path: &Path, pos: Pos) -> Vec<Location> {
    let Some((src, file_id, _, line_index, token)) = load_cursor(index, path, pos) else {
        return Vec::new();
    };
    let mut cache = BodyCache::default();
    match resolve_cursor(index, file_id, &token, &src, &line_index, &mut cache) {
        Some(CursorTarget::Local { range, .. }) => vec![Location {
            path: path.to_path_buf(),
            span: line_index.span(&src, range),
        }],
        Some(CursorTarget::Items(items)) => resolved_items_to_locations(index, &items),
        Some(CursorTarget::DefSite(dref)) => vec![def_location(index, dref)],
        None => Vec::new(),
    }
}

pub fn type_definition(index: &mut WorkspaceIndex, path: &Path, pos: Pos) -> Vec<Location> {
    let Some((src, file_id, _, line_index, token)) = load_cursor(index, path, pos) else {
        return Vec::new();
    };
    let mut cache = BodyCache::default();
    if let Some(ty) = cursor_type(index, file_id, &token, &mut cache)
        && let Some(d) = ty.primary_def()
    {
        return vec![def_location(index, d)];
    }
    let Some(res) = resolve_cursor(index, file_id, &token, &src, &line_index, &mut cache) else {
        return Vec::new();
    };
    if let CursorTarget::Local { ty, .. } = res {
        return ty
            .primary_def()
            .map(|d| vec![def_location(index, d)])
            .unwrap_or_default();
    }
    let Some(dref) = res.primary_def() else {
        return Vec::new();
    };
    let def = index.get_def(dref).clone();
    let mut table = UnifyTable::new();
    let mut s = Solver::new(index, &mut table);
    let target = match def.kind {
        DefKind::Struct | DefKind::Enum | DefKind::Union | DefKind::Trait => Some(dref),
        DefKind::Variant => def.parent_def.map(|p| DefRef {
            file_id: dref.file_id,
            def_idx: p,
        }),
        DefKind::Field => def.parent_def.and_then(|p| {
            s.field_type(
                DefRef {
                    file_id: dref.file_id,
                    def_idx: p,
                },
                &[],
                dref,
            )
            .primary_def()
        }),
        DefKind::Function | DefKind::Method => s
            .fn_signature(dref, None, None, None, &[])
            .ret
            .primary_def(),
        DefKind::Const | DefKind::Static => s.const_or_static_type(dref).primary_def(),
        DefKind::TypeAlias => s
            .index
            .def_node::<ast::TypeAlias>(dref)
            .and_then(|ta| ta.ty())
            .and_then(|t| {
                s.lower_ty(&LowerScope::new(s.index.def_mod_id(dref)), &t)
                    .primary_def()
            }),
        _ => None,
    };
    target
        .map(|d| vec![def_location(index, d)])
        .unwrap_or_default()
}

pub fn implementation(index: &mut WorkspaceIndex, path: &Path, pos: Pos) -> Vec<Location> {
    let Some((src, file_id, _, line_index, token)) = load_cursor(index, path, pos) else {
        return Vec::new();
    };
    let mut cache = BodyCache::default();
    let Some(target) = resolve_cursor(index, file_id, &token, &src, &line_index, &mut cache)
        .and_then(CursorTarget::primary_def)
    else {
        return Vec::new();
    };
    let def = index.get_def(target).clone();
    match def.kind {
        DefKind::Trait => impls_of_trait(index, target, None),
        DefKind::Method => def
            .parent_def
            .map(|p| DefRef {
                file_id: target.file_id,
                def_idx: p,
            })
            .filter(|&p| index.get_def(p).kind == DefKind::Trait)
            .map(|p| impls_of_trait(index, p, Some(&def.name)))
            .unwrap_or_default(),
        DefKind::Struct | DefKind::Enum | DefKind::Union => impls_for_adt(index, target),
        _ => Vec::new(),
    }
}

pub fn hover(index: &mut WorkspaceIndex, path: &Path, pos: Pos) -> Option<HoverContent> {
    let (src, file_id, _, line_index, token) = load_cursor(index, path, pos)?;
    let span = line_index.span(&src, token.text_range());
    let mut cache = BodyCache::default();
    match resolve_cursor(index, file_id, &token, &src, &line_index, &mut cache)? {
        CursorTarget::Local { ty, .. } => Some(HoverContent {
            markdown: format!(
                "```rust\nlet {}: {}\n```",
                strip_raw_ident(token.text()),
                ty.format(index)
            ),
            span: Some(span),
        }),
        CursorTarget::Items(items) => items.into_iter().find_map(|item| match item {
            ResolvedItem::Def(dref) => Some(format_def_hover(index, dref, Some(span))),
            ResolvedItem::Module(mid) => {
                let m = mid
                    .path
                    .last()
                    .cloned()
                    .or_else(|| index.crate_name(mid.crate_id).map(str::to_string))?;
                Some(HoverContent {
                    markdown: format!("```rust\nmod {m}\n```"),
                    span: Some(span),
                })
            }
            ResolvedItem::Primitive(_) => None,
        }),
        CursorTarget::DefSite(dref) => Some(format_def_hover(index, dref, Some(span))),
    }
}

fn format_def_hover(index: &mut WorkspaceIndex, dref: DefRef, span: Option<Span>) -> HoverContent {
    let def = index.get_def(dref).clone();
    let syntax = index.syntax_at(dref.file_id, def.range);
    let sig = match def.kind {
        DefKind::Macro => syntax.as_ref().map_or_else(
            || format!("macro_rules! {}", def.name),
            |n| {
                if n.kind() == SyntaxKind::MACRO_RULES {
                    format!("macro_rules! {}", def.name)
                } else {
                    item_header(n)
                }
            },
        ),
        DefKind::Module => format!("mod {}", def.name),
        _ => syntax
            .as_ref()
            .map_or_else(|| def.name.clone(), item_header),
    };
    let mut md = String::new();
    if let Some(c) = &def.container {
        match &def.trait_name {
            Some(tr) => md.push_str(&format!("`impl {tr} for {c}`\n\n")),
            None => md.push_str(&format!("`{c}`\n\n")),
        }
    }
    md.push_str(&format!("```rust\n{sig}\n```"));
    if let Some(doc) = syntax.as_ref().and_then(extract_doc_comments) {
        md.push_str(&format!("\n\n---\n\n{doc}"));
    }
    HoverContent { markdown: md, span }
}

fn infer_body_cached<'c>(
    index: &mut WorkspaceIndex,
    file_id: FileId,
    node: &SyntaxNode,
    cache: &'c mut BodyCache,
) -> Option<&'c InferResult> {
    let key = node.ancestors().find_map(|a| {
        matches!(
            a.kind(),
            SyntaxKind::FN | SyntaxKind::CONST | SyntaxKind::STATIC
        )
        .then(|| a.text_range())
    })?;
    cache
        .entry(key)
        .or_insert_with(|| infer_body(index, file_id, node))
        .as_ref()
}

fn resolve_cursor(
    index: &mut WorkspaceIndex,
    file_id: FileId,
    token: &SyntaxToken,
    src: &str,
    line_index: &LineIndex,
    body_cache: &mut BodyCache,
) -> Option<CursorTarget> {
    let parent = token.parent()?;
    let tr = token.text_range();
    let pr = parent.text_range();

    // 1. External module declaration: `mod foo;`
    if parent.kind() == SyntaxKind::NAME
        && let Some(m) = parent.parent().and_then(ast::Module::cast)
        && m.item_list().is_none()
        && let Some(name) = m.name()
    {
        let mod_name = strip_raw_ident(&name.text());
        let parent_mod = index.enclosing_mod_id(file_id, &parent);
        let child = index
            .modules
            .get(&parent_mod)
            .and_then(|s| s.children.get(&mod_name))
            .cloned()
            .unwrap_or_else(|| parent_mod.child(mod_name));
        return Some(CursorTarget::Items(vec![ResolvedItem::Module(child)]));
    }

    // 2. Inside a `use` statement path.
    let mod_id = index.enclosing_mod_id(file_id, &parent);
    if let Some(use_tree) = parent.ancestors().find_map(ast::UseTree::cast)
        && let Some((segs, cursor_idx)) = use_tree_path_at_token(&use_tree, token)
    {
        let ns = if cursor_idx + 1 < segs.len() {
            Namespace::Type
        } else {
            Namespace::Any
        };
        let hits = resolve_use_path_from(index, &mod_id, &segs[..=cursor_idx], ns);
        return (!hits.is_empty()).then_some(CursorTarget::Items(hits));
    }

    // 3. Body-inference lookup for member names and tokens inside macro calls.
    let is_name_ref_member = parent.kind() == SyntaxKind::NAME_REF
        && parent.parent().is_some_and(|p| {
            matches!(
                p.kind(),
                SyntaxKind::RECORD_EXPR_FIELD | SyntaxKind::RECORD_PAT_FIELD
            ) || ast::MethodCallExpr::cast(p.clone())
                .is_some_and(|mc| mc.name_ref().is_some_and(|n| n.syntax().text_range() == pr))
                || ast::FieldExpr::cast(p)
                    .is_some_and(|fe| fe.name_ref().is_some_and(|n| n.syntax().text_range() == pr))
        });

    if is_name_ref_member || parent.kind() == SyntaxKind::TOKEN_TREE {
        let infer = infer_body_cached(index, file_id, &parent, body_cache)?;
        if let Some(item) = infer
            .resolutions
            .get(&tr)
            .or_else(|| infer.resolutions.get(&pr))
        {
            return Some(CursorTarget::Items(vec![item.clone()]));
        }
        if let Some(&def_r) = infer.local_defs.get(&tr) {
            return Some(CursorTarget::Local {
                range: def_r,
                ty: infer.types.get(&def_r).cloned().unwrap_or(Ty::Unknown),
            });
        }
        if parent.kind() == SyntaxKind::TOKEN_TREE {
            if let Some((_, item)) = infer.resolutions.iter().find(|(r, _)| r.contains_range(tr)) {
                return Some(CursorTarget::Items(vec![item.clone()]));
            }
        }
        return None;
    }

    // 4. `&self` parameter or local binding `NAME` (including match-arm const/variant patterns).
    let is_self_param = parent.kind() == SyntaxKind::SELF_PARAM
        || (parent.kind() == SyntaxKind::NAME
            && parent
                .parent()
                .is_some_and(|p| p.kind() == SyntaxKind::SELF_PARAM));
    if is_self_param && let Some(infer) = infer_body_cached(index, file_id, &parent, body_cache) {
        let sp = if parent.kind() == SyntaxKind::SELF_PARAM {
            parent.clone()
        } else {
            parent.parent()?
        };
        let r = ast::SelfParam::cast(sp.clone())
            .and_then(|s| s.name())
            .map_or_else(|| sp.text_range(), |n| n.syntax().text_range());
        if let Some(ty) = infer.types.get(&r) {
            return Some(CursorTarget::Local {
                range: r,
                ty: ty.clone(),
            });
        }
    }
    if parent.kind() == SyntaxKind::NAME
        && parent
            .parent()
            .is_some_and(|p| p.kind() == SyntaxKind::IDENT_PAT)
        && let Some(infer) = infer_body_cached(index, file_id, &parent, body_cache)
    {
        if let Some(item) = infer.resolutions.get(&pr) {
            return Some(CursorTarget::Items(vec![item.clone()]));
        }
        if let Some(ty) = infer.types.get(&pr) {
            return Some(CursorTarget::Local {
                range: pr,
                ty: ty.clone(),
            });
        }
    }

    // 5. Directly on a definition's name token.
    if parent.kind() == SyntaxKind::NAME {
        let tok_span = line_index.span(src, tr);
        if let Some((def_idx, _)) = index
            .get_file(file_id)
            .summary
            .defs
            .iter()
            .enumerate()
            .find(|(_, d)| d.name_span == tok_span)
        {
            return Some(CursorTarget::DefSite(DefRef { file_id, def_idx }));
        }
    }

    // 6. General `Path` (type, value, macro, `Self`, `self`, local var).
    if let Some(full_path) = outermost_path(&parent) {
        let segs = path_segments(&full_path);
        if segs.is_empty() {
            return None;
        }
        let cursor_idx = path_segment_nodes(&full_path)
            .iter()
            .position(|s| s.syntax().text_range().contains_range(tr))
            .unwrap_or(segs.len() - 1);
        let is_last = cursor_idx + 1 == segs.len();

        if segs[cursor_idx] == "Self" {
            return resolve_self_keyword(index, file_id, &parent);
        }
        if is_last
            && full_path
                .syntax()
                .parent()
                .is_some_and(|p| p.kind() == SyntaxKind::MACRO_CALL)
        {
            let hits = resolve_path(index, &mod_id, &segs, Namespace::Macro);
            return (!hits.is_empty()).then_some(CursorTarget::Items(hits));
        }
        let is_type = full_path.syntax().parent().is_some_and(|p| {
            matches!(
                p.kind(),
                SyntaxKind::PATH_TYPE | SyntaxKind::RECORD_EXPR | SyntaxKind::RECORD_PAT
            )
        });
        let need_body_first = is_last
            && !is_type
            && (segs.len() == 1
                || segs[0] == "Self"
                || full_path
                    .qualifier()
                    .and_then(|q| q.segment())
                    .and_then(|s| s.type_anchor())
                    .is_some());
        if need_body_first
            && let Some(infer) = infer_body_cached(index, file_id, &parent, body_cache)
        {
            let expr_r = full_path
                .syntax()
                .parent()
                .filter(|p| p.kind() == SyntaxKind::PATH_EXPR)
                .map(|p| p.text_range());
            if let Some(er) = expr_r
                && let Some(&dr) = infer.local_defs.get(&er)
            {
                return Some(CursorTarget::Local {
                    range: dr,
                    ty: infer.types.get(&dr).cloned().unwrap_or(Ty::Unknown),
                });
            }
            if let Some(item) = expr_r
                .and_then(|er| infer.resolutions.get(&er))
                .or_else(|| infer.resolutions.get(&full_path.syntax().text_range()))
            {
                return Some(CursorTarget::Items(vec![item.clone()]));
            }
        }
        let ns = if !is_last || is_type {
            Namespace::Type
        } else {
            Namespace::Any
        };
        let hits = resolve_path(index, &mod_id, &segs[..=cursor_idx], ns);
        if !hits.is_empty() {
            return Some(CursorTarget::Items(hits));
        }
        if is_last
            && let Some(qual) = full_path.qualifier()
            && let Some(last) = segs.last()
        {
            let mut table = UnifyTable::new();
            let mut s = Solver::new(index, &mut table);
            let recv = s.lower_path(&LowerScope::new(mod_id.clone()), &qual);
            if !recv.is_unknown()
                && let Some(mres) = s.resolve_assoc_fn(&mod_id, &recv, last, &[], false, &mut None)
            {
                return Some(CursorTarget::Items(vec![ResolvedItem::Def(mres.def)]));
            }
        }
        if is_last
            && !need_body_first
            && let Some(infer) = infer_body_cached(index, file_id, &parent, body_cache)
        {
            let expr_r = full_path
                .syntax()
                .parent()
                .filter(|p| p.kind() == SyntaxKind::PATH_EXPR)
                .map(|p| p.text_range());
            if let Some(item) = expr_r
                .and_then(|er| infer.resolutions.get(&er))
                .or_else(|| infer.resolutions.get(&full_path.syntax().text_range()))
            {
                return Some(CursorTarget::Items(vec![item.clone()]));
            }
        }
    }
    None
}

fn resolve_self_keyword(
    index: &mut WorkspaceIndex,
    file_id: FileId,
    node: &SyntaxNode,
) -> Option<CursorTarget> {
    let mod_id = index.enclosing_mod_id(file_id, node);
    for anc in node.ancestors() {
        if let Some(imp) = ast::Impl::cast(anc.clone())
            && let Some(sty) = imp.self_ty()
        {
            let ty =
                Solver::new(index, &mut UnifyTable::new()).lower_ty(&LowerScope::new(mod_id), &sty);
            return ty
                .primary_def()
                .map(|d| CursorTarget::Items(vec![ResolvedItem::Def(d)]));
        }
        if let Some(tr) = ast::Trait::cast(anc)
            && let Some(n) = tr.name()
        {
            let hits = resolve_path(
                index,
                &mod_id,
                &[strip_raw_ident(&n.text())],
                Namespace::Type,
            );
            return (!hits.is_empty()).then_some(CursorTarget::Items(hits));
        }
    }
    None
}

fn cursor_type(
    index: &mut WorkspaceIndex,
    file_id: FileId,
    token: &SyntaxToken,
    cache: &mut BodyCache,
) -> Option<Ty> {
    let parent = token.parent()?;
    let infer = infer_body_cached(index, file_id, &parent, cache)?;
    for anc in parent.ancestors() {
        if let Some(ty) = infer.types.get(&anc.text_range())
            && !ty.is_unknown()
        {
            return Some(ty.clone());
        }
        if ast::Item::can_cast(anc.kind()) {
            break;
        }
    }
    None
}

fn matching_trait_impls(index: &mut WorkspaceIndex, trait_def: DefRef) -> Vec<ImplRef> {
    let name = index.get_def(trait_def).name.clone();
    let impls = index.impls_by_trait.get(&name).cloned().unwrap_or_default();
    let mut table = UnifyTable::new();
    let mut s = Solver::new(index, &mut table);
    impls
        .into_iter()
        .filter(|&iref| {
            s.index
                .impl_node(iref)
                .and_then(|n| n.trait_())
                .and_then(|t| {
                    s.lower_trait_bound(&LowerScope::new(s.index.impl_mod_id(iref)), &t, 0)
                })
                .is_some_and(|tb| tb.trait_def == trait_def)
        })
        .collect()
}

fn trait_impl_methods(index: &mut WorkspaceIndex, trait_def: DefRef, mname: &str) -> Vec<DefRef> {
    let mut out = Vec::new();
    for iref in matching_trait_impls(index, trait_def) {
        for &idx in &index.get_impl(iref).items {
            let r = DefRef {
                file_id: iref.file_id,
                def_idx: idx,
            };
            if index.get_def(r).name == mname {
                out.push(r);
            }
        }
    }
    out
}

fn impls_of_trait(
    index: &mut WorkspaceIndex,
    trait_def: DefRef,
    method: Option<&str>,
) -> Vec<Location> {
    let locs = match method {
        Some(mname) => trait_impl_methods(index, trait_def, mname)
            .into_iter()
            .map(|r| def_location(index, r))
            .collect(),
        None => matching_trait_impls(index, trait_def)
            .into_iter()
            .map(|iref| Location {
                path: index.get_file(iref.file_id).path.clone(),
                span: index.get_impl(iref).header_span,
            })
            .collect(),
    };
    dedup_locations(locs)
}

fn impls_for_adt(index: &mut WorkspaceIndex, adt_def: DefRef) -> Vec<Location> {
    let name = index.get_def(adt_def).name.clone();
    let impls = index
        .impls_by_head
        .get(&TypeHead::Named(name))
        .cloned()
        .unwrap_or_default();
    let mut table = UnifyTable::new();
    let mut s = Solver::new(index, &mut table);
    let mut locs = Vec::new();
    for iref in impls {
        if s.index
            .impl_node(iref)
            .and_then(|n| n.self_ty())
            .is_some_and(|st| {
                s.lower_ty(&LowerScope::new(s.index.impl_mod_id(iref)), &st)
                    .primary_def()
                    == Some(adt_def)
            })
        {
            locs.push(Location {
                path: s.index.get_file(iref.file_id).path.clone(),
                span: s.index.get_impl(iref).header_span,
            });
        }
    }
    dedup_locations(locs)
}

fn expand_trait_method_targets(index: &mut WorkspaceIndex, items: &mut FxHashSet<ResolvedItem>) {
    // First lift any `impl Trait for T { fn m() }` method up to its `Trait::m`.
    for item in items.iter().cloned().collect::<Vec<_>>() {
        let ResolvedItem::Def(dref) = item else {
            continue;
        };
        let def = index.get_def(dref).clone();
        if def.kind == DefKind::Method
            && let Some(impl_idx) = def.impl_idx
        {
            let iref = ImplRef {
                file_id: dref.file_id,
                impl_idx,
            };
            if index.get_impl(iref).trait_short.is_some()
                && let Some(tref) = resolve_impl_trait_def(index, iref)
                && let Some(tm) = index.children_of(tref).into_iter().find(|&c| {
                    let cd = index.get_def(c);
                    cd.kind == DefKind::Method && cd.name == def.name
                })
            {
                items.insert(ResolvedItem::Def(tm));
            }
        }
    }
    // Then expand every `Trait::m` down to all matching `impl Trait` methods.
    for item in items.iter().cloned().collect::<Vec<_>>() {
        let ResolvedItem::Def(dref) = item else {
            continue;
        };
        let def = index.get_def(dref).clone();
        if def.kind == DefKind::Method
            && let Some(pidx) = def.parent_def
        {
            let parent = DefRef {
                file_id: dref.file_id,
                def_idx: pidx,
            };
            if index.get_def(parent).kind == DefKind::Trait {
                for mref in trait_impl_methods(index, parent, &def.name) {
                    items.insert(ResolvedItem::Def(mref));
                }
            }
        }
    }
}

fn resolve_impl_trait_def(index: &mut WorkspaceIndex, iref: ImplRef) -> Option<DefRef> {
    let trait_ast = index.impl_node(iref)?.trait_()?;
    let mut table = UnifyTable::new();
    let mut s = Solver::new(index, &mut table);
    let mod_id = s.index.impl_mod_id(iref);
    s.lower_trait_bound(&LowerScope::new(mod_id), &trait_ast, 0)
        .map(|tb| tb.trait_def)
}

fn file_can_reference_target(
    index: &WorkspaceIndex,
    fid: FileId,
    target: &FxHashSet<ResolvedItem>,
) -> bool {
    let file = index.get_file(fid);
    target.iter().any(|item| match item {
        ResolvedItem::Def(dref) => {
            let def = index.get_def(*dref);
            if def.is_pub || def.kind == DefKind::Variant {
                return true;
            }
            let tmod = index.def_mod_id(*dref);
            file.crate_id == tmod.crate_id
                && (def.parent_def.is_some()
                    || def.impl_idx.is_some()
                    || fid == dref.file_id
                    || file.mod_path.starts_with(&tmod.path))
        }
        _ => true,
    })
}

#[derive(Debug, Clone, Copy, Default)]
pub struct ReferenceOptions {
    pub include_declaration: bool,
    pub exclude_tests: bool,
}

fn target_is_test_only(
    index: &mut WorkspaceIndex,
    target: Option<&FxHashSet<ResolvedItem>>,
) -> bool {
    let Some(items) = target else {
        return false;
    };
    !items.is_empty()
        && items.iter().all(|it| match *it {
            ResolvedItem::Def(dref) => {
                index.is_test_file(dref.file_id)
                    || index
                        .syntax_at(dref.file_id, index.get_def(dref).range)
                        .is_some_and(|n| node_is_test(&n))
            }
            _ => false,
        })
}

pub fn references(
    index: &mut WorkspaceIndex,
    path: &Path,
    pos: Pos,
    opts: ReferenceOptions,
) -> Vec<Location> {
    let include_declaration = opts.include_declaration;
    let Some((src, cur_fid, parsed, line_index, token)) = load_cursor(index, path, pos) else {
        return Vec::new();
    };
    let name = strip_raw_ident(token.text());
    if name.is_empty() {
        return Vec::new();
    }
    let cur_span = line_index.span(&src, token.text_range());

    let mut cur_cache = BodyCache::default();
    let cursor_target = resolve_cursor(index, cur_fid, &token, &src, &line_index, &mut cur_cache);

    if let Some(CursorTarget::Local {
        range: target_range,
        ..
    }) = cursor_target
    {
        let mut locs = Vec::new();
        if include_declaration {
            locs.push(Location {
                path: path.to_path_buf(),
                span: line_index.span(&src, target_range),
            });
        }
        if let Some(parent) = token.parent()
            && let Some(infer) = infer_body_cached(index, cur_fid, &parent, &mut cur_cache)
        {
            for (&use_r, &def_r) in &infer.local_defs {
                if def_r == target_range {
                    locs.push(Location {
                        path: path.to_path_buf(),
                        span: line_index.span(&src, use_r),
                    });
                }
            }
        }
        locs.sort_by_key(|l| l.span.start);
        return dedup_locations(locs);
    }

    let target: Option<FxHashSet<ResolvedItem>> = match cursor_target {
        Some(CursorTarget::DefSite(dref)) => {
            let mut set: FxHashSet<ResolvedItem> = [ResolvedItem::Def(dref)].into_iter().collect();
            expand_trait_method_targets(index, &mut set);
            Some(set)
        }
        Some(CursorTarget::Items(items)) => {
            let mut set: FxHashSet<ResolvedItem> = items
                .into_iter()
                .filter(|it| !matches!(it, ResolvedItem::Primitive(_)))
                .collect();
            expand_trait_method_targets(index, &mut set);
            (!set.is_empty()).then_some(set)
        }
        Some(CursorTarget::Local { .. }) => unreachable!(),
        None => None,
    };
    let is_member_target = target.as_ref().is_some_and(|set| {
        set.iter().any(|it| {
            matches!(it, ResolvedItem::Def(d)
                if matches!(index.get_def(*d).kind, DefKind::Method | DefKind::Field | DefKind::Variant))
        })
    });
    let pre_filter = target.as_ref().map_or(ReferencePreFilter::Any, |t| {
        build_reference_filter(index, t)
    });

    let filter_tests = opts.exclude_tests && !target_is_test_only(index, target.as_ref());

    let (cur_crate, cur_ext) = (
        index.get_file(cur_fid).crate_id,
        index.get_file(cur_fid).is_external,
    );
    let eligible: Vec<(FileId, PathBuf, Option<String>)> = index
        .files
        .iter()
        .enumerate()
        .filter_map(|(i, f)| {
            let fid = FileId(i as u32);
            let ok = (!f.is_external || (cur_ext && f.crate_id == cur_crate))
                && (!filter_tests || !index.is_test_file(fid))
                && target
                    .as_ref()
                    .is_none_or(|t| file_can_reference_target(index, fid, t));
            ok.then(|| {
                (
                    fid,
                    f.path.clone(),
                    index.open_buffers.get(&f.path).cloned(),
                )
            })
        })
        .collect();

    let candidates: Vec<(FileId, String)> = eligible
        .into_par_iter()
        .filter_map(|(fid, fpath, open)| {
            let text = open.or_else(|| std::fs::read_to_string(&fpath).ok())?;
            contains_ident_word(text.as_bytes(), name.as_bytes()).then_some((fid, text))
        })
        .collect();

    let mut results = Vec::new();
    for (fid, ftext) in candidates {
        let f = index.get_file(fid);
        let fpath = f.path.clone();
        let rank = if fid == cur_fid {
            0
        } else if cur_crate.is_some() && f.crate_id == cur_crate {
            1
        } else {
            2
        };
        let Some(sf) = (if fid == cur_fid {
            Some(parsed.clone())
        } else {
            index.file_ast(fid)
        }) else {
            continue;
        };
        let fline = LineIndex::new(&ftext);
        let mut other_cache = BodyCache::default();
        let bcache = if fid == cur_fid {
            &mut cur_cache
        } else {
            &mut other_cache
        };

        for event in sf.syntax().preorder_with_tokens() {
            let WalkEvent::Enter(NodeOrToken::Token(tok)) = event else {
                continue;
            };
            if tok.kind() != SyntaxKind::IDENT || strip_raw_ident(tok.text()) != name {
                continue;
            }
            if filter_tests && tok.parent().is_some_and(|p| node_is_test(&p)) {
                continue;
            }
            if !token_passes_filter(index, fid, &tok, pre_filter) {
                continue;
            }
            let span = fline.span(&ftext, tok.text_range());
            let matched = match &target {
                None => include_declaration || !(fid == cur_fid && span == cur_span),
                Some(tgt) => match resolve_cursor(index, fid, &tok, &ftext, &fline, bcache) {
                    Some(CursorTarget::DefSite(d)) => {
                        include_declaration && tgt.contains(&ResolvedItem::Def(d))
                    }
                    Some(CursorTarget::Items(items)) => items.iter().any(|it| tgt.contains(it)),
                    Some(CursorTarget::Local { .. }) => {
                        shorthand_field_resolution(index, fid, &tok, bcache)
                            .is_some_and(|it| tgt.contains(&it))
                    }
                    None => {
                        tok.parent_ancestors()
                            .any(|n| n.kind() == SyntaxKind::MACRO_CALL)
                            && !is_member_target
                            && tok.parent().is_some_and(|p| {
                                let mid = index.enclosing_mod_id(fid, &p);
                                resolve_path(
                                    index,
                                    &mid,
                                    std::slice::from_ref(&name),
                                    Namespace::Any,
                                )
                                .iter()
                                .any(|it| tgt.contains(it))
                            })
                    }
                },
            };
            if matched {
                results.push((
                    rank,
                    Location {
                        path: fpath.clone(),
                        span,
                    },
                ));
            }
        }
    }

    results.sort_by(|a, b| {
        a.0.cmp(&b.0)
            .then_with(|| a.1.path.cmp(&b.1.path))
            .then_with(|| a.1.span.start.cmp(&b.1.span.start))
    });
    dedup_locations(results.into_iter().map(|(_, l)| l).collect())
}

#[derive(Debug, Clone, Copy)]
enum ReferencePreFilter {
    Any,
    Field,
    Method {
        has_self: bool,
        inherent_owner: Option<DefRef>,
    },
    TypeOnly,
    FnOrConst,
}

fn build_reference_filter(
    index: &mut WorkspaceIndex,
    target: &FxHashSet<ResolvedItem>,
) -> ReferencePreFilter {
    let mut defs = Vec::with_capacity(target.len());
    for item in target {
        let ResolvedItem::Def(dref) = item else {
            return ReferencePreFilter::Any;
        };
        defs.push(*dref);
    }
    if defs.is_empty() {
        return ReferencePreFilter::Any;
    }

    if defs
        .iter()
        .all(|&d| index.get_def(d).kind == DefKind::Field)
    {
        return ReferencePreFilter::Field;
    }
    if defs
        .iter()
        .all(|&d| index.get_def(d).kind == DefKind::Method)
    {
        let mut has_self: Option<bool> = None;
        let mut owner: Option<Option<DefRef>> = None;
        for &d in &defs {
            let fn_has_self = index
                .def_node::<ast::Fn>(d)
                .and_then(|f| f.param_list())
                .is_some_and(|p| p.self_param().is_some());
            match has_self {
                None => has_self = Some(fn_has_self),
                Some(prev) if prev != fn_has_self => return ReferencePreFilter::Any,
                _ => {}
            }
            let cur_owner = inherent_method_owner(index, d);
            match owner {
                None => owner = Some(cur_owner),
                Some(prev) if prev != cur_owner => owner = Some(None),
                _ => {}
            }
        }
        return ReferencePreFilter::Method {
            has_self: has_self.unwrap_or(false),
            inherent_owner: owner.flatten(),
        };
    }
    if defs.iter().all(|&d| {
        matches!(
            index.get_def(d).kind,
            DefKind::Struct | DefKind::Enum | DefKind::Union | DefKind::Trait | DefKind::TypeAlias
        )
    }) {
        return ReferencePreFilter::TypeOnly;
    }
    if defs.iter().all(|&d| {
        matches!(
            index.get_def(d).kind,
            DefKind::Function | DefKind::Const | DefKind::Static
        )
    }) {
        return ReferencePreFilter::FnOrConst;
    }
    ReferencePreFilter::Any
}

fn inherent_method_owner(index: &mut WorkspaceIndex, dref: DefRef) -> Option<DefRef> {
    let impl_idx = index.get_def(dref).impl_idx?;
    let iref = ImplRef {
        file_id: dref.file_id,
        impl_idx,
    };
    let imp = index.impl_node(iref)?;
    if imp.trait_().is_some() {
        return None;
    }
    let self_ty = imp.self_ty()?;
    let mut table = UnifyTable::new();
    let mut s = Solver::new(index, &mut table);
    let mod_id = s.index.impl_mod_id(iref);
    let ty = s.lower_ty(&LowerScope::new(mod_id), &self_ty);
    let Ty::Adt { def: owner, .. } = ty else {
        return None;
    };
    matches!(
        s.index.get_def(owner).kind,
        DefKind::Struct | DefKind::Enum | DefKind::Union
    )
    .then_some(owner)
}

fn token_passes_filter(
    index: &mut WorkspaceIndex,
    fid: FileId,
    tok: &SyntaxToken,
    filter: ReferencePreFilter,
) -> bool {
    if matches!(filter, ReferencePreFilter::Any) {
        return true;
    }
    let Some(parent) = tok.parent() else {
        return true;
    };
    if parent.kind() == SyntaxKind::TOKEN_TREE {
        return true;
    }
    let gp = parent.parent();
    let gp_kind = gp.as_ref().map(SyntaxNode::kind);

    if parent.kind() == SyntaxKind::NAME {
        return match filter {
            ReferencePreFilter::Field => {
                matches!(
                    gp_kind,
                    Some(SyntaxKind::RECORD_FIELD | SyntaxKind::IDENT_PAT)
                ) && (gp_kind == Some(SyntaxKind::RECORD_FIELD)
                    || gp
                        .as_ref()
                        .and_then(SyntaxNode::parent)
                        .is_some_and(|ggp| ggp.kind() == SyntaxKind::RECORD_PAT_FIELD))
            }
            ReferencePreFilter::Method { .. } => gp_kind == Some(SyntaxKind::FN),
            ReferencePreFilter::TypeOnly => matches!(
                gp_kind,
                Some(
                    SyntaxKind::STRUCT
                        | SyntaxKind::ENUM
                        | SyntaxKind::UNION
                        | SyntaxKind::TRAIT
                        | SyntaxKind::TYPE_ALIAS
                        | SyntaxKind::IDENT_PAT
                )
            ),
            ReferencePreFilter::FnOrConst => matches!(
                gp_kind,
                Some(
                    SyntaxKind::FN | SyntaxKind::CONST | SyntaxKind::STATIC | SyntaxKind::IDENT_PAT
                )
            ),
            ReferencePreFilter::Any => true,
        };
    }

    if parent.kind() != SyntaxKind::NAME_REF {
        return true;
    }

    let pr = parent.text_range();
    let is_method_call = gp
        .clone()
        .and_then(ast::MethodCallExpr::cast)
        .is_some_and(|mc| mc.name_ref().is_some_and(|n| n.syntax().text_range() == pr));
    let is_field_expr = gp
        .clone()
        .and_then(ast::FieldExpr::cast)
        .is_some_and(|fe| fe.name_ref().is_some_and(|n| n.syntax().text_range() == pr));
    let is_record_field = matches!(
        gp_kind,
        Some(SyntaxKind::RECORD_EXPR_FIELD | SyntaxKind::RECORD_PAT_FIELD)
    );

    match filter {
        ReferencePreFilter::Field => {
            if is_field_expr || is_record_field {
                return true;
            }
            // Shorthand `Foo { bar }` parses `bar` as a `PathExpr` directly inside `RecordExprField`.
            gp_kind == Some(SyntaxKind::PATH_SEGMENT)
                && parent.ancestors().take(5).any(|a| {
                    ast::RecordExprField::cast(a)
                        .is_some_and(|rf| rf.name_ref().is_none() && rf.expr().is_some())
                })
        }
        ReferencePreFilter::Method {
            has_self,
            inherent_owner,
        } => {
            if is_method_call {
                return has_self;
            }
            if is_field_expr
                || is_record_field
                || parent.ancestors().any(|a| a.kind() == SyntaxKind::USE_TREE)
            {
                return false;
            }
            if gp_kind != Some(SyntaxKind::PATH_SEGMENT) {
                return false;
            }
            let Some(full_path) = outermost_path(&parent) else {
                return false;
            };
            // Methods require a qualified value path (`Qual::method`).
            if full_path
                .syntax()
                .parent()
                .is_some_and(|p| p.kind() == SyntaxKind::PATH_TYPE)
            {
                return false;
            }
            let Some(qual) = full_path.qualifier() else {
                return false;
            };
            // Require the token to be the final segment of `Qual::method`.
            if !full_path
                .segment()
                .is_some_and(|s| s.syntax().text_range().contains_range(pr))
            {
                return false;
            }
            if let Some(owner) = inherent_owner
                && qual.segment().and_then(|s| s.type_anchor()).is_none()
            {
                let qual_segs = path_segments(&qual);
                if !qual_segs.is_empty() && qual_segs.as_slice() != ["Self"] {
                    let mod_id = index.enclosing_mod_id(fid, &parent);
                    let hits = resolve_path(index, &mod_id, &qual_segs, Namespace::Type);
                    if !hits.is_empty()
                        && hits.iter().all(|h| match h {
                            ResolvedItem::Def(d) => {
                                *d != owner
                                    && matches!(
                                        index.get_def(*d).kind,
                                        DefKind::Struct | DefKind::Enum | DefKind::Union
                                    )
                            }
                            _ => false,
                        })
                    {
                        return false;
                    }
                }
            }
            true
        }
        ReferencePreFilter::TypeOnly | ReferencePreFilter::FnOrConst => {
            !is_method_call && !is_field_expr && !is_record_field
        }
        ReferencePreFilter::Any => true,
    }
}

fn shorthand_field_resolution(
    index: &mut WorkspaceIndex,
    fid: FileId,
    tok: &SyntaxToken,
    bcache: &mut BodyCache,
) -> Option<ResolvedItem> {
    let field = tok
        .parent_ancestors()
        .find_map(ast::RecordExprField::cast)?;
    if field.name_ref().is_some() {
        return None;
    }
    let path = match field.expr()? {
        ast::Expr::PathExpr(pe) => pe.path()?,
        _ => return None,
    };
    let pr = path.syntax().text_range();
    if !pr.contains_range(tok.text_range()) {
        return None;
    }
    let infer = infer_body_cached(index, fid, field.syntax(), bcache)?;
    infer.resolutions.get(&pr).cloned()
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RenameEdit {
    pub span: Span,
    pub new_text: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RenameKind {
    Local,
    Field,
    Item,
}

pub fn prepare_rename(index: &mut WorkspaceIndex, path: &Path, pos: Pos) -> Option<(Span, String)> {
    let (span, name, _) = resolve_rename_target(index, path, pos)?;
    Some((span, name))
}

pub fn rename(
    index: &mut WorkspaceIndex,
    path: &Path,
    pos: Pos,
    new_name: &str,
) -> Result<Vec<(PathBuf, Vec<RenameEdit>)>, String> {
    if !is_valid_rust_ident(new_name) {
        return Err(format!("invalid Rust identifier: `{new_name}`"));
    }
    let Some((_, old_name, kind)) = resolve_rename_target(index, path, pos) else {
        return Err("cannot rename symbol at cursor".into());
    };
    if new_name == old_name {
        return Ok(Vec::new());
    }
    let locs = references(
        index,
        path,
        pos,
        ReferenceOptions {
            include_declaration: true,
            exclude_tests: false,
        },
    );
    let mut by_path: FxHashMap<PathBuf, Vec<Span>> = FxHashMap::default();
    for loc in locs {
        if index
            .file_id(&loc.path)
            .is_some_and(|fid| index.get_file(fid).is_external)
        {
            continue;
        }
        by_path.entry(loc.path).or_default().push(loc.span);
    }

    let mut out = Vec::new();
    for (fpath, spans) in by_path {
        let mut edits = Vec::new();
        let ast_ctx = (kind != RenameKind::Item)
            .then(|| {
                let fid = index.file_id(&fpath)?;
                let text = index.file_text(&fpath)?;
                let sf = index.file_ast(fid)?;
                let li = LineIndex::new(&text);
                Some((sf, text, li))
            })
            .flatten();
        for span in spans {
            if let Some((sf, text, li)) = &ast_ctx
                && let Some(shorthand_edits) =
                    shorthand_rename_edits(sf, text, li, span, &old_name, new_name, kind)
            {
                edits.extend(shorthand_edits);
                continue;
            }
            edits.push(RenameEdit {
                span,
                new_text: new_name.to_string(),
            });
        }
        edits.sort_by_key(|e| (e.span.start, e.span.end));
        edits.dedup_by_key(|e| (e.span.start, e.span.end));
        if !edits.is_empty() {
            out.push((fpath, edits));
        }
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(out)
}

fn resolve_rename_target(
    index: &mut WorkspaceIndex,
    path: &Path,
    pos: Pos,
) -> Option<(Span, String, RenameKind)> {
    let (src, cur_fid, _, line_index, token) = load_cursor(index, path, pos)?;
    if token.kind() != SyntaxKind::IDENT || index.get_file(cur_fid).is_external {
        return None;
    }
    let name = strip_raw_ident(token.text());
    if name.is_empty() || matches!(name.as_str(), "self" | "Self" | "super" | "crate" | "_") {
        return None;
    }
    let span = line_index.span(&src, token.text_range());
    let mut cache = BodyCache::default();
    let res = resolve_cursor(index, cur_fid, &token, &src, &line_index, &mut cache)?;
    match res {
        CursorTarget::Local { .. } => Some((span, name, RenameKind::Local)),
        CursorTarget::DefSite(dref) => {
            let mut set: FxHashSet<ResolvedItem> = [ResolvedItem::Def(dref)].into_iter().collect();
            expand_trait_method_targets(index, &mut set);
            validate_rename_defs(index, &set).map(|k| (span, name, k))
        }
        CursorTarget::Items(items) => {
            let mut set: FxHashSet<ResolvedItem> = items.into_iter().collect();
            expand_trait_method_targets(index, &mut set);
            validate_rename_defs(index, &set).map(|k| (span, name, k))
        }
    }
}

fn validate_rename_defs(
    index: &mut WorkspaceIndex,
    items: &FxHashSet<ResolvedItem>,
) -> Option<RenameKind> {
    if items.is_empty() {
        return None;
    }
    let mut is_field = false;
    for it in items {
        let ResolvedItem::Def(dref) = *it else {
            return None;
        };
        if index.get_file(dref.file_id).is_external {
            return None;
        }
        let kind = index.get_def(dref).kind;
        if kind == DefKind::Module
            && !index
                .def_node::<ast::Module>(dref)
                .is_some_and(|m| m.item_list().is_some())
        {
            return None;
        }
        if kind == DefKind::Field {
            is_field = true;
        }
    }
    Some(if is_field {
        RenameKind::Field
    } else {
        RenameKind::Item
    })
}

fn shorthand_rename_edits(
    sf: &SourceFile,
    text: &str,
    li: &LineIndex,
    span: Span,
    old_name: &str,
    new_name: &str,
    kind: RenameKind,
) -> Option<Vec<RenameEdit>> {
    let off = li.byte_offset(text, span.start)?;
    let tok = ident_token_at(sf.syntax(), off)?;
    let tr = tok.text_range();
    let (start_off, is_shorthand) =
        if let Some(rf) = tok.parent_ancestors().find_map(ast::RecordExprField::cast) {
            if rf.name_ref().is_none()
                && rf
                    .expr()
                    .is_some_and(|e| e.syntax().text_range().contains_range(tr))
            {
                (rf.expr()?.syntax().text_range().start(), true)
            } else {
                (tr.start(), false)
            }
        } else if let Some(rf) = tok.parent_ancestors().find_map(ast::RecordPatField::cast) {
            if rf.name_ref().is_none()
                && rf
                    .pat()
                    .is_some_and(|p| p.syntax().text_range().contains_range(tr))
            {
                (rf.pat()?.syntax().text_range().start(), true)
            } else {
                (tr.start(), false)
            }
        } else {
            (tr.start(), false)
        };
    if !is_shorthand {
        return None;
    }
    let insert_pos = li.pos(text, start_off.into());
    match kind {
        RenameKind::Field => Some(vec![RenameEdit {
            span: Span {
                start: insert_pos,
                end: insert_pos,
            },
            new_text: format!("{new_name}: "),
        }]),
        RenameKind::Local => {
            if start_off == tr.start() {
                Some(vec![RenameEdit {
                    span,
                    new_text: format!("{old_name}: {new_name}"),
                }])
            } else {
                Some(vec![
                    RenameEdit {
                        span: Span {
                            start: insert_pos,
                            end: insert_pos,
                        },
                        new_text: format!("{old_name}: "),
                    },
                    RenameEdit {
                        span,
                        new_text: new_name.to_string(),
                    },
                ])
            }
        }
        RenameKind::Item => None,
    }
}

fn is_valid_rust_ident(s: &str) -> bool {
    let raw = s.strip_prefix("r#");
    let ident = raw.unwrap_or(s);
    let mut chars = ident.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first == '_' || first.is_alphabetic()) || !chars.all(|c| c == '_' || c.is_alphanumeric()) {
        return false;
    }
    if ident == "_" || matches!(ident, "self" | "Self" | "super" | "crate") {
        return false;
    }
    raw.is_some()
        || !matches!(
            ident,
            "as" | "async"
                | "await"
                | "break"
                | "const"
                | "continue"
                | "dyn"
                | "else"
                | "enum"
                | "extern"
                | "false"
                | "fn"
                | "for"
                | "if"
                | "impl"
                | "in"
                | "let"
                | "loop"
                | "match"
                | "mod"
                | "move"
                | "mut"
                | "pub"
                | "ref"
                | "return"
                | "static"
                | "struct"
                | "trait"
                | "true"
                | "type"
                | "unsafe"
                | "use"
                | "where"
                | "while"
        )
}

pub fn workspace_symbols(index: &WorkspaceIndex, query: &str) -> Vec<WorkspaceSymbol> {
    const LIMIT: usize = 200;
    let q = query.to_ascii_lowercase();
    let qb = q.as_bytes();
    if qb.is_empty() {
        return index
            .files
            .iter()
            .filter(|f| !f.is_external)
            .flat_map(|file| {
                file.summary.defs.iter().map(|def| WorkspaceSymbol {
                    name: def.name.clone(),
                    kind: def.kind,
                    container: def.container.clone(),
                    location: Location {
                        path: file.path.clone(),
                        span: def.name_span,
                    },
                })
            })
            .collect();
    }
    let mut scored: Vec<(i32, usize, usize)> = Vec::new();
    for (fi, file) in index.files.iter().enumerate() {
        if file.is_external {
            continue;
        }
        for (di, def) in file.summary.defs.iter().enumerate() {
            let Some(score) = fuzzy_score(def.name.as_bytes(), qb) else {
                continue;
            };
            scored.push((score, fi, di));
        }
    }
    let cmp = |a: &(i32, usize, usize), b: &(i32, usize, usize)| {
        let an = &index.files[a.1].summary.defs[a.2].name;
        let bn = &index.files[b.1].summary.defs[b.2].name;
        a.0.cmp(&b.0)
            .then_with(|| an.len().cmp(&bn.len()))
            .then_with(|| an.cmp(bn))
    };
    if scored.len() > LIMIT {
        scored.select_nth_unstable_by(LIMIT, cmp);
        scored.truncate(LIMIT);
    }
    scored.sort_by(cmp);
    scored
        .into_iter()
        .map(|(_, fi, di)| {
            let file = &index.files[fi];
            let def = &file.summary.defs[di];
            WorkspaceSymbol {
                name: def.name.clone(),
                kind: def.kind,
                container: def.container.clone(),
                location: Location {
                    path: file.path.clone(),
                    span: def.name_span,
                },
            }
        })
        .collect()
}

fn fuzzy_score(name: &[u8], query_lower: &[u8]) -> Option<i32> {
    if name.len() < query_lower.len() {
        return None;
    }
    if name.len() == query_lower.len() && name.eq_ignore_ascii_case(query_lower) {
        return Some(0);
    }
    if name[..query_lower.len()].eq_ignore_ascii_case(query_lower) {
        return Some(1);
    }
    if name
        .windows(query_lower.len())
        .any(|w| w.eq_ignore_ascii_case(query_lower))
    {
        return Some(2);
    }
    let mut it = name.iter().copied();
    for &qb in query_lower {
        it.find(|b| b.to_ascii_lowercase() == qb)?;
    }
    Some(3)
}

fn ident_token_at(root: &SyntaxNode, offset: u32) -> Option<SyntaxToken> {
    let ok = |t: &SyntaxToken| {
        matches!(
            t.kind(),
            SyntaxKind::IDENT
                | SyntaxKind::SELF_KW
                | SyntaxKind::SELF_TYPE_KW
                | SyntaxKind::SUPER_KW
                | SyntaxKind::CRATE_KW
        )
    };
    match root.token_at_offset(TextSize::from(offset)) {
        ra_ap_syntax::TokenAtOffset::None => None,
        ra_ap_syntax::TokenAtOffset::Single(t) => ok(&t).then_some(t),
        ra_ap_syntax::TokenAtOffset::Between(l, r) => [r, l].into_iter().find(ok),
    }
}

fn outermost_path(node: &SyntaxNode) -> Option<ast::Path> {
    let mut cur = node.ancestors().find_map(ast::Path::cast)?;
    while let Some(p) = cur.syntax().parent().and_then(ast::Path::cast) {
        cur = p;
    }
    Some(cur)
}

fn path_segment_nodes(path: &ast::Path) -> Vec<ast::PathSegment> {
    let (mut segs, mut cur) = (Vec::new(), Some(path.clone()));
    while let Some(p) = cur {
        if let Some(s) = p.segment() {
            segs.push(s);
        }
        cur = p.qualifier();
    }
    segs.reverse();
    segs
}

fn use_tree_path_at_token(
    use_tree: &ast::UseTree,
    token: &SyntaxToken,
) -> Option<(Vec<String>, usize)> {
    let mut trees: Vec<ast::UseTree> = use_tree
        .syntax()
        .ancestors()
        .filter_map(ast::UseTree::cast)
        .collect();
    trees.reverse();
    let (mut segs, mut cursor_idx) = (Vec::new(), None);
    for ut in trees {
        let Some(path) = ut.path() else { continue };
        for s in path_segment_nodes(&path) {
            let text = strip_raw_ident(&s.syntax().text().to_string());
            if s.syntax().text_range().contains_range(token.text_range()) {
                cursor_idx = Some(segs.len());
            }
            if text != "self" || segs.is_empty() {
                segs.push(text);
            } else if cursor_idx == Some(segs.len()) {
                cursor_idx = segs.len().checked_sub(1);
            }
        }
    }
    cursor_idx.map(|idx| (segs, idx))
}

fn def_location(index: &WorkspaceIndex, dref: DefRef) -> Location {
    Location {
        path: index.get_file(dref.file_id).path.clone(),
        span: index.get_def(dref).name_span,
    }
}

fn resolved_items_to_locations(index: &WorkspaceIndex, items: &[ResolvedItem]) -> Vec<Location> {
    let mut locs = Vec::new();
    for item in items {
        match item {
            ResolvedItem::Def(d) => locs.push(def_location(index, *d)),
            ResolvedItem::Module(mid) => locs.extend(
                module_locations(index, mid)
                    .into_iter()
                    .map(|(path, span)| Location { path, span }),
            ),
            ResolvedItem::Primitive(_) => {}
        }
    }
    dedup_locations(locs)
}

fn dedup_locations(locs: Vec<Location>) -> Vec<Location> {
    let mut seen = FxHashSet::default();
    locs.into_iter()
        .filter(|l| seen.insert((l.path.clone(), l.span.start.line, l.span.start.col)))
        .collect()
}

#[cfg(test)]
#[path = "query_tests.rs"]
mod tests;
