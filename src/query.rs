use std::path::{Path, PathBuf};

use ra_ap_syntax::ast::{self, HasName};
use ra_ap_syntax::{
    AstNode, NodeOrToken, SourceFile, SyntaxKind, SyntaxNode, SyntaxToken, TextRange, TextSize,
    WalkEvent,
};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::index::{DefRef, FileId, ImplRef, ModId, WorkspaceIndex};
use crate::parse::{
    DefKind, LineIndex, Pos, Span, TypeHead, clean_ident, contains_ident_word,
    extract_doc_comments, item_header, path_segments,
};
use crate::resolve::{
    Namespace, ResolvedItem, module_locations, resolve_path, resolve_use_path_from,
};
use crate::ty::lower::LoweringCtx;
use crate::ty::{InferResult, Solver, Ty, UnifyTable, infer_body};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Location {
    pub path: PathBuf,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct HoverInfo {
    pub markdown: String,
    pub span: Option<Span>,
}

#[derive(Debug, Clone)]
pub struct SymbolHit {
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
    let file_id = index.file_id(path)?;
    let parsed = index.parse_file_ast(file_id)?;
    let line_index = LineIndex::new(&src);
    let offset = line_index.byte_offset(&src, pos)?;
    let token = ident_token_at(parsed.syntax(), offset)?;
    Some((src, file_id, parsed, line_index, token))
}

#[derive(Debug, Clone)]
enum CursorRes {
    Items(Vec<ResolvedItem>),
    Local { range: TextRange, ty: Ty },
    OnDef(DefRef),
}

impl CursorRes {
    fn primary_def(self) -> Option<DefRef> {
        match self {
            CursorRes::Items(items) => items.into_iter().find_map(|r| match r {
                ResolvedItem::Def(d) => Some(d),
                _ => None,
            }),
            CursorRes::OnDef(d) => Some(d),
            CursorRes::Local { ty, .. } => ty.primary_def(),
        }
    }
}

pub fn definition(index: &mut WorkspaceIndex, path: &Path, pos: Pos) -> Vec<Location> {
    let Some((src, file_id, _, line_index, token)) = load_cursor(index, path, pos) else {
        return Vec::new();
    };
    let mut cache = BodyCache::default();
    match resolve_cursor(index, file_id, &token, &src, &line_index, &mut cache) {
        Some(CursorRes::Local { range, .. }) => vec![Location {
            path: path.to_path_buf(),
            span: line_index.span(&src, range),
        }],
        Some(CursorRes::Items(items)) => resolved_items_to_locations(index, &items),
        Some(CursorRes::OnDef(dref)) => vec![def_location(index, dref)],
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
    if let CursorRes::Local { ty, .. } = res {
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
                s.lower_ty(&LoweringCtx::new(s.index.def_mod_id(dref)), &t)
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
        .and_then(CursorRes::primary_def)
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

pub fn hover(index: &mut WorkspaceIndex, path: &Path, pos: Pos) -> Option<HoverInfo> {
    let (src, file_id, _, line_index, token) = load_cursor(index, path, pos)?;
    let span = line_index.span(&src, token.text_range());
    let mut cache = BodyCache::default();
    match resolve_cursor(index, file_id, &token, &src, &line_index, &mut cache)? {
        CursorRes::Local { ty, .. } => Some(HoverInfo {
            markdown: format!(
                "```rust\nlet {}: {}\n```",
                clean_ident(token.text()),
                ty.format(index)
            ),
            span: Some(span),
        }),
        CursorRes::Items(items) => items.into_iter().find_map(|item| match item {
            ResolvedItem::Def(dref) => Some(format_def_hover(index, dref, Some(span))),
            ResolvedItem::Module(mid) => {
                let m = mid
                    .path
                    .last()
                    .cloned()
                    .or_else(|| index.crate_name(mid.crate_id).map(str::to_string))?;
                Some(HoverInfo {
                    markdown: format!("```rust\nmod {m}\n```"),
                    span: Some(span),
                })
            }
            ResolvedItem::Primitive(_) => None,
        }),
        CursorRes::OnDef(dref) => Some(format_def_hover(index, dref, Some(span))),
    }
}

fn format_def_hover(index: &mut WorkspaceIndex, dref: DefRef, span: Option<Span>) -> HoverInfo {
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
    HoverInfo { markdown: md, span }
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
) -> Option<CursorRes> {
    let parent = token.parent()?;
    let tr = token.text_range();
    let pr = parent.text_range();

    // 1. External module declaration: `mod foo;`
    if parent.kind() == SyntaxKind::NAME
        && let Some(m) = parent.parent().and_then(ast::Module::cast)
        && m.item_list().is_none()
        && let Some(name) = m.name()
    {
        let mod_name = clean_ident(&name.text());
        let parent_mod = index.enclosing_mod_id(file_id, &parent);
        let child = index
            .modules
            .get(&parent_mod)
            .and_then(|s| s.children.get(&mod_name))
            .cloned()
            .unwrap_or_else(|| parent_mod.child(mod_name));
        return Some(CursorRes::Items(vec![ResolvedItem::Module(child)]));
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
        return (!hits.is_empty()).then_some(CursorRes::Items(hits));
    }

    // 3. Unified body-inference lookup (methods, fields, struct/pat fields, match-arm consts/variants,
    //    local bindings, `&self`, and macro-remapped expressions).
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
            return Some(CursorRes::Items(vec![item.clone()]));
        }
        if let Some(&def_r) = infer.local_defs.get(&tr) {
            return Some(CursorRes::Local {
                range: def_r,
                ty: infer.types.get(&def_r).cloned().unwrap_or(Ty::Unknown),
            });
        }
        if parent.kind() == SyntaxKind::TOKEN_TREE {
            if let Some((_, item)) = infer.resolutions.iter().find(|(r, _)| r.contains_range(tr)) {
                return Some(CursorRes::Items(vec![item.clone()]));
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
            return Some(CursorRes::Local {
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
            return Some(CursorRes::Items(vec![item.clone()]));
        }
        if let Some(ty) = infer.types.get(&pr) {
            return Some(CursorRes::Local {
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
            return Some(CursorRes::OnDef(DefRef { file_id, def_idx }));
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
            return (!hits.is_empty()).then_some(CursorRes::Items(hits));
        }
        if is_last && let Some(infer) = infer_body_cached(index, file_id, &parent, body_cache) {
            let expr_r = full_path
                .syntax()
                .parent()
                .filter(|p| p.kind() == SyntaxKind::PATH_EXPR)
                .map(|p| p.text_range());
            if let Some(er) = expr_r
                && let Some(&dr) = infer.local_defs.get(&er)
            {
                return Some(CursorRes::Local {
                    range: dr,
                    ty: infer.types.get(&dr).cloned().unwrap_or(Ty::Unknown),
                });
            }
            if let Some(item) = expr_r
                .and_then(|er| infer.resolutions.get(&er))
                .or_else(|| infer.resolutions.get(&full_path.syntax().text_range()))
            {
                return Some(CursorRes::Items(vec![item.clone()]));
            }
        }
        let is_type = full_path.syntax().parent().is_some_and(|p| {
            matches!(
                p.kind(),
                SyntaxKind::PATH_TYPE | SyntaxKind::RECORD_EXPR | SyntaxKind::RECORD_PAT
            )
        });
        let ns = if !is_last || is_type {
            Namespace::Type
        } else {
            Namespace::Any
        };
        let hits = resolve_path(index, &mod_id, &segs[..=cursor_idx], ns);
        if !hits.is_empty() {
            return Some(CursorRes::Items(hits));
        }
    }
    None
}

fn resolve_self_keyword(
    index: &mut WorkspaceIndex,
    file_id: FileId,
    node: &SyntaxNode,
) -> Option<CursorRes> {
    let mod_id = index.enclosing_mod_id(file_id, node);
    for anc in node.ancestors() {
        if let Some(imp) = ast::Impl::cast(anc.clone())
            && let Some(sty) = imp.self_ty()
        {
            let ty = Solver::new(index, &mut UnifyTable::new())
                .lower_ty(&LoweringCtx::new(mod_id), &sty);
            return ty
                .primary_def()
                .map(|d| CursorRes::Items(vec![ResolvedItem::Def(d)]));
        }
        if let Some(tr) = ast::Trait::cast(anc)
            && let Some(n) = tr.name()
        {
            let hits = resolve_path(index, &mod_id, &[clean_ident(&n.text())], Namespace::Type);
            return (!hits.is_empty()).then_some(CursorRes::Items(hits));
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
                    s.lower_trait_bound(&LoweringCtx::new(s.index.impl_mod_id(iref)), &t, 0)
                })
                .is_some_and(|tb| tb.trait_def == trait_def)
        })
        .collect()
}

fn impls_of_trait(
    index: &mut WorkspaceIndex,
    trait_def: DefRef,
    method: Option<&str>,
) -> Vec<Location> {
    let mut locs = Vec::new();
    for iref in matching_trait_impls(index, trait_def) {
        if let Some(mname) = method {
            for &idx in &index.get_impl(iref).items {
                let r = DefRef {
                    file_id: iref.file_id,
                    def_idx: idx,
                };
                if index.get_def(r).name == mname {
                    locs.push(def_location(index, r));
                }
            }
        } else {
            locs.push(Location {
                path: index.get_file(iref.file_id).path.clone(),
                span: index.get_impl(iref).header_span,
            });
        }
    }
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
                s.lower_ty(&LoweringCtx::new(s.index.impl_mod_id(iref)), &st)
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

#[derive(Debug, Clone)]
enum RefTarget {
    Defs(FxHashSet<DefRef>),
    Module(ModId),
}

impl RefTarget {
    fn matches_def(&self, d: DefRef) -> bool {
        matches!(self, RefTarget::Defs(s) if s.contains(&d))
    }
    fn matches_item(&self, item: &ResolvedItem) -> bool {
        match (self, item) {
            (RefTarget::Defs(s), ResolvedItem::Def(d)) => s.contains(d),
            (RefTarget::Module(m), ResolvedItem::Module(im)) => m == im,
            _ => false,
        }
    }
    fn is_member(&self, index: &WorkspaceIndex) -> bool {
        matches!(self, RefTarget::Defs(s) if s.iter().any(|&d| matches!(index.get_def(d).kind, DefKind::Method | DefKind::Field | DefKind::Variant)))
    }
}

fn expand_trait_method_targets(index: &mut WorkspaceIndex, defs: &mut FxHashSet<DefRef>) {
    for dref in defs.iter().copied().collect::<Vec<_>>() {
        let def = index.get_def(dref).clone();
        if def.kind == DefKind::Method
            && let Some(pidx) = def.parent_def
        {
            let parent = DefRef {
                file_id: dref.file_id,
                def_idx: pidx,
            };
            if index.get_def(parent).kind == DefKind::Trait {
                for iref in matching_trait_impls(index, parent) {
                    for &idx in &index.get_impl(iref).items {
                        let mref = DefRef {
                            file_id: iref.file_id,
                            def_idx: idx,
                        };
                        if index.get_def(mref).name == def.name {
                            defs.insert(mref);
                        }
                    }
                }
            }
        }
    }
}

fn file_can_reference_target(index: &WorkspaceIndex, fid: FileId, target: &RefTarget) -> bool {
    let RefTarget::Defs(defs) = target else {
        return true;
    };
    if defs.is_empty() {
        return true;
    }
    let file = index.get_file(fid);
    defs.iter().any(|&dref| {
        let def = index.get_def(dref);
        if def.is_pub || def.kind == DefKind::Variant {
            return true;
        }
        let tmod = index.def_mod_id(dref);
        if file.crate_id != tmod.crate_id {
            return false;
        }
        if def.parent_def.is_none() && def.impl_idx.is_none() {
            fid == dref.file_id || file.mod_path.starts_with(&tmod.path)
        } else {
            true
        }
    })
}

pub fn references(
    index: &mut WorkspaceIndex,
    path: &Path,
    pos: Pos,
    include_declaration: bool,
) -> Vec<Location> {
    let Some((src, cur_fid, parsed, line_index, token)) = load_cursor(index, path, pos) else {
        return Vec::new();
    };
    let name = clean_ident(token.text());
    if name.is_empty() {
        return Vec::new();
    }
    let cur_span = line_index.span(&src, token.text_range());

    let mut cur_cache = BodyCache::default();
    let cursor_res = resolve_cursor(index, cur_fid, &token, &src, &line_index, &mut cur_cache);

    if let Some(CursorRes::Local {
        range: target_range,
        ..
    }) = cursor_res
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

    let target = match cursor_res {
        Some(CursorRes::OnDef(dref)) => {
            let mut set: FxHashSet<DefRef> = [dref].into_iter().collect();
            expand_trait_method_targets(index, &mut set);
            Some(RefTarget::Defs(set))
        }
        Some(CursorRes::Items(items)) => {
            let (mut defs, mut mod_hit) = (FxHashSet::default(), None);
            for it in items {
                match it {
                    ResolvedItem::Def(d) => {
                        defs.insert(d);
                    }
                    ResolvedItem::Module(m) => {
                        mod_hit = Some(m);
                    }
                    ResolvedItem::Primitive(_) => {}
                }
            }
            if !defs.is_empty() {
                expand_trait_method_targets(index, &mut defs);
                Some(RefTarget::Defs(defs))
            } else {
                mod_hit.map(RefTarget::Module)
            }
        }
        Some(CursorRes::Local { .. }) => unreachable!(),
        None => None,
    };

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
            index.parse_file_ast(fid)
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
            if tok.kind() != SyntaxKind::IDENT || clean_ident(tok.text()) != name {
                continue;
            }
            let span = fline.span(&ftext, tok.text_range());
            let matched = match &target {
                None => include_declaration || !(fid == cur_fid && span == cur_span),
                Some(tgt) => match resolve_cursor(index, fid, &tok, &ftext, &fline, bcache) {
                    Some(CursorRes::OnDef(d)) => include_declaration && tgt.matches_def(d),
                    Some(CursorRes::Items(items)) => items.iter().any(|it| tgt.matches_item(it)),
                    Some(CursorRes::Local { .. }) => false,
                    None => {
                        tok.parent_ancestors()
                            .any(|n| n.kind() == SyntaxKind::MACRO_CALL)
                            && !tgt.is_member(index)
                            && tok.parent().is_some_and(|p| {
                                let mid = index.enclosing_mod_id(fid, &p);
                                resolve_path(
                                    index,
                                    &mid,
                                    std::slice::from_ref(&name),
                                    Namespace::Any,
                                )
                                .iter()
                                .any(|it| tgt.matches_item(it))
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

pub fn workspace_symbols(index: &WorkspaceIndex, query: &str) -> Vec<SymbolHit> {
    let q = query.to_ascii_lowercase();
    let mut scored = Vec::new();
    for file in index.files.iter().filter(|f| !f.is_external) {
        for def in &file.summary.defs {
            let score = if q.is_empty() {
                0
            } else {
                let Some(s) = fuzzy_score(&def.name.to_ascii_lowercase(), &q) else {
                    continue;
                };
                s
            };
            scored.push((
                score,
                SymbolHit {
                    name: def.name.clone(),
                    kind: def.kind,
                    container: def.container.clone(),
                    location: Location {
                        path: file.path.clone(),
                        span: def.name_span,
                    },
                },
            ));
        }
    }
    scored.sort_by(|a, b| {
        a.0.cmp(&b.0)
            .then_with(|| a.1.name.len().cmp(&b.1.name.len()))
            .then_with(|| a.1.name.cmp(&b.1.name))
    });
    scored.truncate(200);
    scored.into_iter().map(|(_, s)| s).collect()
}

fn fuzzy_score(name: &str, query: &str) -> Option<i32> {
    if name == query {
        return Some(0);
    }
    if name.starts_with(query) {
        return Some(1);
    }
    if name.contains(query) {
        return Some(2);
    }
    let mut it = name.bytes();
    for qb in query.bytes() {
        it.find(|&b| b == qb)?;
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
            let text = clean_ident(&s.syntax().text().to_string());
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
