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
    is_valid_rust_ident, item_header, node_is_test, path_segment_nodes, path_segments,
    strip_raw_ident,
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

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InlayHintItem {
    pub pos: Pos,
    pub label: String,
    pub padding_left: bool,
}

type BodyCache = FxHashMap<TextRange, Option<InferResult>>;

fn with_solver<R>(index: &mut WorkspaceIndex, f: impl FnOnce(&mut Solver<'_>) -> R) -> R {
    let mut table = UnifyTable::new();
    let mut solver = Solver::new(index, &mut table);
    f(&mut solver)
}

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
    let token = ident_token_at(parsed.syntax(), line_index.byte_offset(&src, pos)?)?;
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

    fn local(infer: &InferResult, range: TextRange) -> Self {
        CursorTarget::Local {
            range,
            ty: infer.types.get(&range).cloned().unwrap_or(Ty::Unknown),
        }
    }
}

pub fn definition(index: &mut WorkspaceIndex, path: &Path, pos: Pos) -> Vec<Location> {
    let Some((src, file_id, _, li, token)) = load_cursor(index, path, pos) else {
        return Vec::new();
    };
    let mut cache = BodyCache::default();
    match resolve_cursor(index, file_id, &token, &src, &li, &mut cache) {
        Some(CursorTarget::Local { range, .. }) => vec![Location {
            path: path.to_path_buf(),
            span: li.span(&src, range),
        }],
        Some(CursorTarget::Items(items)) => resolved_items_to_locations(index, &items),
        Some(CursorTarget::DefSite(dref)) => vec![def_location(index, dref)],
        None => Vec::new(),
    }
}

pub fn type_definition(index: &mut WorkspaceIndex, path: &Path, pos: Pos) -> Vec<Location> {
    let Some((src, file_id, _, li, token)) = load_cursor(index, path, pos) else {
        return Vec::new();
    };
    let mut cache = BodyCache::default();
    if let Some(d) = cursor_type(index, file_id, &token, &mut cache).and_then(|t| t.primary_def()) {
        return vec![def_location(index, d)];
    }
    let Some(res) = resolve_cursor(index, file_id, &token, &src, &li, &mut cache) else {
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
    let (kind, parent) = {
        let d = index.get_def(dref);
        (
            d.kind,
            d.parent_def.map(|def_idx| DefRef {
                file_id: dref.file_id,
                def_idx,
            }),
        )
    };
    let target = with_solver(index, |s| match kind {
        DefKind::Struct | DefKind::Enum | DefKind::Union | DefKind::Trait => Some(dref),
        DefKind::Variant => parent,
        DefKind::Field => parent.and_then(|p| s.field_type(p, &[], dref).primary_def()),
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
    });
    target
        .map(|d| vec![def_location(index, d)])
        .unwrap_or_default()
}

pub fn implementation(index: &mut WorkspaceIndex, path: &Path, pos: Pos) -> Vec<Location> {
    let Some((src, file_id, _, li, token)) = load_cursor(index, path, pos) else {
        return Vec::new();
    };
    let mut cache = BodyCache::default();
    let Some(target) = resolve_cursor(index, file_id, &token, &src, &li, &mut cache)
        .and_then(CursorTarget::primary_def)
    else {
        return Vec::new();
    };
    let def = index.get_def(target).clone();
    match def.kind {
        DefKind::Trait => impls_of_trait(index, target, None),
        DefKind::Method => def
            .parent_def
            .map(|def_idx| DefRef {
                file_id: target.file_id,
                def_idx,
            })
            .filter(|&p| index.get_def(p).kind == DefKind::Trait)
            .map(|p| impls_of_trait(index, p, Some(def.name.as_str())))
            .unwrap_or_default(),
        DefKind::Struct | DefKind::Enum | DefKind::Union => impls_for_adt(index, target),
        _ => Vec::new(),
    }
}

pub fn hover(index: &mut WorkspaceIndex, path: &Path, pos: Pos) -> Option<HoverContent> {
    let (src, file_id, _, li, token) = load_cursor(index, path, pos)?;
    let span = li.span(&src, token.text_range());
    let mut cache = BodyCache::default();
    match resolve_cursor(index, file_id, &token, &src, &li, &mut cache)? {
        CursorTarget::Local { ty, .. } => Some(HoverContent {
            markdown: format!(
                "```rust\nlet {}: {}\n```",
                strip_raw_ident(token.text()),
                ty.format(index)
            ),
            span: Some(span),
        }),
        CursorTarget::DefSite(dref) => Some(format_def_hover(index, dref, Some(span))),
        CursorTarget::Items(items) => items.into_iter().find_map(|item| match item {
            ResolvedItem::Def(dref) => Some(format_def_hover(index, dref, Some(span))),
            ResolvedItem::Module(mid) => {
                let m = mid
                    .path
                    .last()
                    .map(|s| s.as_str())
                    .or_else(|| index.crate_name(mid.crate_id))?;
                Some(HoverContent {
                    markdown: format!("```rust\nmod {m}\n```"),
                    span: Some(span),
                })
            }
            ResolvedItem::Primitive(_) => None,
        }),
    }
}

fn format_def_hover(index: &mut WorkspaceIndex, dref: DefRef, span: Option<Span>) -> HoverContent {
    let def = index.get_def(dref).clone();
    let container = index.def_container(dref);
    let trait_name = index.def_trait_name(dref).map(str::to_string);
    let syntax = index.syntax_at(dref.file_id, def.range);
    let sig = match def.kind {
        DefKind::Macro
            if syntax
                .as_ref()
                .is_none_or(|n| n.kind() == SyntaxKind::MACRO_RULES) =>
        {
            format!("macro_rules! {}", def.name)
        }
        DefKind::Module => format!("mod {}", def.name),
        _ => syntax
            .as_ref()
            .map_or_else(|| def.name.to_string(), item_header),
    };
    let mut md = String::new();
    if let Some(c) = &container {
        match &trait_name {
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
    li: &LineIndex,
    body_cache: &mut BodyCache,
) -> Option<CursorTarget> {
    let parent = token.parent()?;
    let (tr, pr) = (token.text_range(), parent.text_range());
    let mod_id = index.enclosing_mod_id(file_id, &parent);

    // 1. External module declaration: `mod foo;`
    if parent.kind() == SyntaxKind::NAME
        && let Some(m) = parent.parent().and_then(ast::Module::cast)
        && m.item_list().is_none()
        && let Some(name) = m.name()
    {
        let mod_name = strip_raw_ident(name.text());
        let child = index
            .modules
            .get(&mod_id)
            .and_then(|s| s.children.get(mod_name))
            .cloned()
            .unwrap_or_else(|| mod_id.child(mod_name));
        return Some(CursorTarget::Items(vec![ResolvedItem::Module(child)]));
    }

    // 2. Inside a `use` statement path.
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
    if classify_member_ref(&parent).is_some() || parent.kind() == SyntaxKind::TOKEN_TREE {
        let infer = infer_body_cached(index, file_id, &parent, body_cache)?;
        if let Some(item) = infer
            .resolutions
            .get(&tr)
            .or_else(|| infer.resolutions.get(&pr))
        {
            return Some(CursorTarget::Items(vec![item.clone()]));
        }
        if let Some(&def_r) = infer.local_defs.get(&tr) {
            return Some(CursorTarget::local(infer, def_r));
        }
        if parent.kind() == SyntaxKind::TOKEN_TREE
            && let Some((_, item)) = infer.resolutions.iter().find(|(r, _)| r.contains_range(tr))
        {
            return Some(CursorTarget::Items(vec![item.clone()]));
        }
        return None;
    }

    // 4. `&self` parameter or local binding `NAME` (including match-arm const/variant patterns).
    let gp_kind = parent.parent().map(|p| p.kind());
    if parent.kind() == SyntaxKind::SELF_PARAM
        || (parent.kind() == SyntaxKind::NAME && gp_kind == Some(SyntaxKind::SELF_PARAM))
    {
        let sp = if parent.kind() == SyntaxKind::SELF_PARAM {
            parent.clone()
        } else {
            parent.parent()?
        };
        let r = ast::SelfParam::cast(sp.clone())
            .and_then(|s| s.name())
            .map_or_else(|| sp.text_range(), |n| n.syntax().text_range());
        if let Some(infer) = infer_body_cached(index, file_id, &parent, body_cache)
            && infer.types.contains_key(&r)
        {
            return Some(CursorTarget::local(infer, r));
        }
    }
    if parent.kind() == SyntaxKind::NAME
        && gp_kind == Some(SyntaxKind::IDENT_PAT)
        && let Some(infer) = infer_body_cached(index, file_id, &parent, body_cache)
    {
        if let Some(item) = infer.resolutions.get(&pr) {
            return Some(CursorTarget::Items(vec![item.clone()]));
        }
        if infer.types.contains_key(&pr) {
            return Some(CursorTarget::local(infer, pr));
        }
    }

    // 5. Directly on a definition's name token.
    if parent.kind() == SyntaxKind::NAME {
        let tok_span = li.span(src, tr);
        if let Some(def_idx) = index
            .get_file(file_id)
            .summary
            .defs
            .iter()
            .position(|d| d.name_span == tok_span)
        {
            return Some(CursorTarget::DefSite(DefRef {
                file_id,
                def_idx: def_idx as u32,
            }));
        }
    }

    // 6. General `Path` (type, value, macro, `Self`, `self`, local var).
    let full_path = outermost_path(&parent)?;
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
    let path_parent = full_path.syntax().parent().map(|p| p.kind());
    if is_last && path_parent == Some(SyntaxKind::MACRO_CALL) {
        let hits = resolve_path(index, &mod_id, &segs, Namespace::Macro);
        return (!hits.is_empty()).then_some(CursorTarget::Items(hits));
    }
    let is_type = matches!(
        path_parent,
        Some(SyntaxKind::PATH_TYPE | SyntaxKind::RECORD_EXPR | SyntaxKind::RECORD_PAT)
    );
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
        && let Some(hit) =
            resolve_path_in_body(index, file_id, &parent, &full_path, body_cache, true)
    {
        return Some(hit);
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
        && let Some(def) = with_solver(index, |s| {
            let recv = s.lower_path(&LowerScope::new(mod_id.clone()), &qual);
            (!recv.is_unknown())
                .then(|| s.resolve_assoc_fn(&mod_id, &recv, last, &[], false, &mut None))
                .flatten()
                .map(|m| m.def)
        })
    {
        return Some(CursorTarget::Items(vec![ResolvedItem::Def(def)]));
    }
    (is_last && !need_body_first)
        .then(|| resolve_path_in_body(index, file_id, &parent, &full_path, body_cache, false))
        .flatten()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum MemberSite {
    MethodCall,
    FieldAccess,
    RecordField,
}

fn classify_member_ref(parent: &SyntaxNode) -> Option<MemberSite> {
    if parent.kind() != SyntaxKind::NAME_REF {
        return None;
    }
    let gp = parent.parent()?;
    if matches!(
        gp.kind(),
        SyntaxKind::RECORD_EXPR_FIELD | SyntaxKind::RECORD_PAT_FIELD
    ) {
        return Some(MemberSite::RecordField);
    }
    let pr = parent.text_range();
    if ast::MethodCallExpr::cast(gp.clone())
        .is_some_and(|mc| mc.name_ref().is_some_and(|n| n.syntax().text_range() == pr))
    {
        return Some(MemberSite::MethodCall);
    }
    ast::FieldExpr::cast(gp)
        .is_some_and(|fe| fe.name_ref().is_some_and(|n| n.syntax().text_range() == pr))
        .then_some(MemberSite::FieldAccess)
}

fn resolve_path_in_body(
    index: &mut WorkspaceIndex,
    file_id: FileId,
    node: &SyntaxNode,
    full_path: &ast::Path,
    body_cache: &mut BodyCache,
    check_locals: bool,
) -> Option<CursorTarget> {
    let infer = infer_body_cached(index, file_id, node, body_cache)?;
    let expr_r = full_path
        .syntax()
        .parent()
        .filter(|p| p.kind() == SyntaxKind::PATH_EXPR)
        .map(|p| p.text_range());
    if check_locals
        && let Some(er) = expr_r
        && let Some(&dr) = infer.local_defs.get(&er)
    {
        return Some(CursorTarget::local(infer, dr));
    }
    expr_r
        .and_then(|er| infer.resolutions.get(&er))
        .or_else(|| infer.resolutions.get(&full_path.syntax().text_range()))
        .map(|item| CursorTarget::Items(vec![item.clone()]))
}

fn resolve_self_keyword(
    index: &mut WorkspaceIndex,
    file_id: FileId,
    node: &SyntaxNode,
) -> Option<CursorTarget> {
    let mod_id = index.enclosing_mod_id(file_id, node);
    for anc in node.ancestors() {
        if let Some(sty) = ast::Impl::cast(anc.clone()).and_then(|i| i.self_ty()) {
            return with_solver(index, |s| {
                s.lower_ty(&LowerScope::new(mod_id), &sty).primary_def()
            })
            .map(|d| CursorTarget::Items(vec![ResolvedItem::Def(d)]));
        }
        if let Some(n) = ast::Trait::cast(anc).and_then(|t| t.name()) {
            let hits = resolve_path(
                index,
                &mod_id,
                &[strip_raw_ident(n.text()).to_string()],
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
    parent
        .ancestors()
        .take_while(|a| !ast::Item::can_cast(a.kind()))
        .find_map(|a| {
            infer
                .types
                .get(&a.text_range())
                .filter(|t| !t.is_unknown())
                .cloned()
        })
}

fn resolve_impl_trait_def(s: &mut Solver<'_>, iref: ImplRef) -> Option<DefRef> {
    let trait_ast = s.index.impl_node(iref)?.trait_()?;
    let mod_id = s.index.impl_mod_id(iref);
    s.lower_trait_bound(&LowerScope::new(mod_id), &trait_ast, 0)
        .map(|tb| tb.trait_def)
}

fn impl_header_loc(index: &WorkspaceIndex, iref: ImplRef) -> Location {
    Location {
        path: index.get_file(iref.file_id).path.clone(),
        span: index.get_impl(iref).header_span,
    }
}

fn matching_trait_impls(index: &mut WorkspaceIndex, trait_def: DefRef) -> Vec<ImplRef> {
    let name = index.get_def(trait_def).name.clone();
    let impls = index.impls_by_trait.get(&name).cloned().unwrap_or_default();
    with_solver(index, |s| {
        impls
            .into_iter()
            .filter(|&iref| resolve_impl_trait_def(s, iref) == Some(trait_def))
            .collect()
    })
}

fn trait_impl_methods(index: &mut WorkspaceIndex, trait_def: DefRef, mname: &str) -> Vec<DefRef> {
    matching_trait_impls(index, trait_def)
        .into_iter()
        .flat_map(|iref| {
            index
                .get_impl(iref)
                .items
                .iter()
                .map(move |&def_idx| DefRef {
                    file_id: iref.file_id,
                    def_idx,
                })
        })
        .filter(|&r| index.get_def(r).name == mname)
        .collect()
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
            .map(|iref| impl_header_loc(index, iref))
            .collect(),
    };
    dedup_locations(locs)
}

fn impls_for_adt(index: &mut WorkspaceIndex, adt_def: DefRef) -> Vec<Location> {
    let head = TypeHead::Named(index.get_def(adt_def).name.clone());
    let impls = index.impls_by_head.get(&head).cloned().unwrap_or_default();
    let locs = with_solver(index, |s| {
        impls
            .into_iter()
            .filter_map(|iref| {
                let st = s.index.impl_node(iref)?.self_ty()?;
                (s.lower_ty(&LowerScope::new(s.index.impl_mod_id(iref)), &st)
                    .primary_def()
                    == Some(adt_def))
                .then(|| impl_header_loc(s.index, iref))
            })
            .collect()
    });
    dedup_locations(locs)
}

fn expand_trait_method_targets(index: &mut WorkspaceIndex, items: &mut FxHashSet<ResolvedItem>) {
    let defs: Vec<DefRef> = items
        .iter()
        .filter_map(|i| match *i {
            ResolvedItem::Def(d) => Some(d),
            _ => None,
        })
        .collect();
    let mut trait_methods = Vec::new();
    for dref in defs {
        let def = index.get_def(dref).clone();
        if def.kind != DefKind::Method {
            continue;
        }
        if let Some(impl_idx) = def.impl_idx {
            let iref = ImplRef {
                file_id: dref.file_id,
                impl_idx,
            };
            if index.get_impl(iref).trait_short.is_some()
                && let Some(tref) = with_solver(index, |s| resolve_impl_trait_def(s, iref))
                && let Some(tm) = index.children_of(tref).into_iter().find(|&c| {
                    let cd = index.get_def(c);
                    cd.kind == DefKind::Method && cd.name == def.name
                })
            {
                items.insert(ResolvedItem::Def(tm));
                trait_methods.push((tref, def.name));
            }
        } else if let Some(def_idx) = def.parent_def {
            let parent = DefRef {
                file_id: dref.file_id,
                def_idx,
            };
            if index.get_def(parent).kind == DefKind::Trait {
                trait_methods.push((parent, def.name));
            }
        }
    }
    for (tref, name) in trait_methods {
        items.extend(
            trait_impl_methods(index, tref, name.as_str())
                .into_iter()
                .map(ResolvedItem::Def),
        );
    }
}

fn file_can_reference_target(
    index: &WorkspaceIndex,
    fid: FileId,
    target: &FxHashSet<ResolvedItem>,
) -> bool {
    let file = index.get_file(fid);
    target.iter().any(|item| match *item {
        ResolvedItem::Def(dref) => {
            let def = index.get_def(dref);
            if def.is_pub || def.kind == DefKind::Variant {
                return true;
            }
            let tmod = index.def_mod_id(dref);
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
    target.is_some_and(|items| {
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
    })
}

pub fn references(
    index: &mut WorkspaceIndex,
    path: &Path,
    pos: Pos,
    opts: ReferenceOptions,
) -> Vec<Location> {
    let Some((src, cur_fid, parsed, li, token)) = load_cursor(index, path, pos) else {
        return Vec::new();
    };
    let name = strip_raw_ident(token.text()).to_string();
    if name.is_empty() {
        return Vec::new();
    }
    let cur_span = li.span(&src, token.text_range());
    let mut cur_cache = BodyCache::default();
    let cursor_target = resolve_cursor(index, cur_fid, &token, &src, &li, &mut cur_cache);

    if let Some(CursorTarget::Local {
        range: target_range,
        ..
    }) = cursor_target
    {
        let mut locs = Vec::new();
        if opts.include_declaration {
            locs.push(Location {
                path: path.to_path_buf(),
                span: li.span(&src, target_range),
            });
        }
        if let Some(infer) = token
            .parent()
            .and_then(|p| infer_body_cached(index, cur_fid, &p, &mut cur_cache))
        {
            for (&use_r, &def_r) in &infer.local_defs {
                if def_r == target_range {
                    locs.push(Location {
                        path: path.to_path_buf(),
                        span: li.span(&src, use_r),
                    });
                }
            }
        }
        locs.sort_by_key(|l| l.span.start);
        return dedup_locations(locs);
    }

    let target = cursor_target.and_then(|ct| expand_cursor_items(index, ct, true));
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
    let (cur_crate, cur_ext) = {
        let f = index.get_file(cur_fid);
        (f.crate_id, f.is_external)
    };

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
            if (filter_tests && tok.parent().is_some_and(|p| node_is_test(&p)))
                || !token_passes_filter(&tok, pre_filter)
            {
                continue;
            }
            let span = fline.span(&ftext, tok.text_range());
            let matched = match &target {
                None => opts.include_declaration || !(fid == cur_fid && span == cur_span),
                Some(tgt) => match resolve_cursor(index, fid, &tok, &ftext, &fline, bcache) {
                    Some(CursorTarget::DefSite(d)) => {
                        opts.include_declaration && tgt.contains(&ResolvedItem::Def(d))
                    }
                    Some(CursorTarget::Items(items)) => items.iter().any(|it| tgt.contains(it)),
                    Some(CursorTarget::Local { .. }) => {
                        shorthand_field_resolution(index, fid, &tok, bcache)
                            .is_some_and(|it| tgt.contains(&it))
                    }
                    None => {
                        !is_member_target
                            && tok
                                .parent_ancestors()
                                .any(|n| n.kind() == SyntaxKind::MACRO_CALL)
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
    Method { has_self: bool },
    NonMember,
}

fn build_reference_filter(
    index: &WorkspaceIndex,
    target: &FxHashSet<ResolvedItem>,
) -> ReferencePreFilter {
    let Some(defs): Option<Vec<_>> = target
        .iter()
        .map(|it| match *it {
            ResolvedItem::Def(d) => Some(index.get_def(d)),
            _ => None,
        })
        .collect()
    else {
        return ReferencePreFilter::Any;
    };
    if defs.is_empty() {
        return ReferencePreFilter::Any;
    }
    if defs.iter().all(|d| d.kind == DefKind::Field) {
        return ReferencePreFilter::Field;
    }
    if defs.iter().all(|d| d.kind == DefKind::Method) {
        let has_self = defs[0].has_self;
        return if defs.iter().all(|d| d.has_self == has_self) {
            ReferencePreFilter::Method { has_self }
        } else {
            ReferencePreFilter::Any
        };
    }
    if defs.iter().all(|d| {
        matches!(
            d.kind,
            DefKind::Struct
                | DefKind::Enum
                | DefKind::Union
                | DefKind::Trait
                | DefKind::TypeAlias
                | DefKind::Function
                | DefKind::Const
                | DefKind::Static
        )
    }) {
        return ReferencePreFilter::NonMember;
    }
    ReferencePreFilter::Any
}

fn token_passes_filter(tok: &SyntaxToken, filter: ReferencePreFilter) -> bool {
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
                gp_kind == Some(SyntaxKind::RECORD_FIELD)
                    || (gp_kind == Some(SyntaxKind::IDENT_PAT)
                        && gp
                            .as_ref()
                            .and_then(SyntaxNode::parent)
                            .is_some_and(|g| g.kind() == SyntaxKind::RECORD_PAT_FIELD))
            }
            ReferencePreFilter::Method { .. } => gp_kind == Some(SyntaxKind::FN),
            ReferencePreFilter::NonMember => !matches!(gp_kind, Some(SyntaxKind::RECORD_FIELD)),
            ReferencePreFilter::Any => true,
        };
    }
    if parent.kind() != SyntaxKind::NAME_REF {
        return true;
    }
    let member = classify_member_ref(&parent);
    match filter {
        ReferencePreFilter::Field => {
            matches!(
                member,
                Some(MemberSite::FieldAccess | MemberSite::RecordField)
            ) || (gp_kind == Some(SyntaxKind::PATH_SEGMENT)
                && parent.ancestors().take(5).any(|a| {
                    ast::RecordExprField::cast(a)
                        .is_some_and(|rf| rf.name_ref().is_none() && rf.expr().is_some())
                }))
        }
        ReferencePreFilter::Method { has_self } => {
            if member == Some(MemberSite::MethodCall) {
                return has_self;
            }
            member.is_none()
                && gp_kind == Some(SyntaxKind::PATH_SEGMENT)
                && !parent.ancestors().any(|a| a.kind() == SyntaxKind::USE_TREE)
                && outermost_path(&parent).is_some_and(|fp| {
                    fp.qualifier().is_some()
                        && !fp
                            .syntax()
                            .parent()
                            .is_some_and(|p| p.kind() == SyntaxKind::PATH_TYPE)
                        && fp.segment().is_some_and(|s| {
                            s.syntax().text_range().contains_range(parent.text_range())
                        })
                })
        }
        ReferencePreFilter::NonMember => member.is_none(),
        ReferencePreFilter::Any => true,
    }
}

fn expand_cursor_items(
    index: &mut WorkspaceIndex,
    target: CursorTarget,
    skip_primitives: bool,
) -> Option<FxHashSet<ResolvedItem>> {
    let mut set: FxHashSet<ResolvedItem> = match target {
        CursorTarget::DefSite(dref) => [ResolvedItem::Def(dref)].into_iter().collect(),
        CursorTarget::Items(items) => items
            .into_iter()
            .filter(|it| !skip_primitives || !matches!(it, ResolvedItem::Primitive(_)))
            .collect(),
        CursorTarget::Local { .. } => return None,
    };
    expand_trait_method_targets(index, &mut set);
    (!set.is_empty()).then_some(set)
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
    let ast::Expr::PathExpr(pe) = field.expr()? else {
        return None;
    };
    let pr = pe.path()?.syntax().text_range();
    pr.contains_range(tok.text_range())
        .then(|| {
            infer_body_cached(index, fid, field.syntax(), bcache)?
                .resolutions
                .get(&pr)
                .cloned()
        })
        .flatten()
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
        if !index
            .file_id(&loc.path)
            .is_some_and(|fid| index.get_file(fid).is_external)
        {
            by_path.entry(loc.path).or_default().push(loc.span);
        }
    }

    let mut out = Vec::new();
    for (fpath, spans) in by_path {
        let ast_ctx = (kind != RenameKind::Item)
            .then(|| {
                let fid = index.file_id(&fpath)?;
                let text = index.file_text(&fpath)?;
                let sf = index.file_ast(fid)?;
                let li = LineIndex::new(&text);
                Some((sf, text, li))
            })
            .flatten();
        let mut edits = Vec::new();
        for span in spans {
            if let Some((sf, text, li)) = &ast_ctx
                && let Some(sh) =
                    shorthand_rename_edits(sf, text, li, span, &old_name, new_name, kind)
            {
                edits.extend(sh);
            } else {
                edits.push(RenameEdit {
                    span,
                    new_text: new_name.to_string(),
                });
            }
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
    let (src, cur_fid, _, li, token) = load_cursor(index, path, pos)?;
    if token.kind() != SyntaxKind::IDENT || index.get_file(cur_fid).is_external {
        return None;
    }
    let name = strip_raw_ident(token.text()).to_string();
    if name.is_empty() || matches!(name.as_str(), "self" | "Self" | "super" | "crate" | "_") {
        return None;
    }
    let span = li.span(&src, token.text_range());
    let mut cache = BodyCache::default();
    match resolve_cursor(index, cur_fid, &token, &src, &li, &mut cache)? {
        CursorTarget::Local { .. } => Some((span, name, RenameKind::Local)),
        other => {
            let set = expand_cursor_items(index, other, false)?;
            let mut is_field = false;
            for it in &set {
                let ResolvedItem::Def(dref) = *it else {
                    return None;
                };
                if index.get_file(dref.file_id).is_external {
                    return None;
                }
                let kind = index.get_def(dref).kind;
                match kind {
                    DefKind::Module
                        if !index
                            .def_node::<ast::Module>(dref)
                            .is_some_and(|m| m.item_list().is_some()) =>
                    {
                        return None;
                    }
                    DefKind::Field => is_field = true,
                    _ => {}
                }
            }
            Some((
                span,
                name,
                if is_field {
                    RenameKind::Field
                } else {
                    RenameKind::Item
                },
            ))
        }
    }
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
    let tok = ident_token_at(sf.syntax(), li.byte_offset(text, span.start)?)?;
    let tr = tok.text_range();
    let inner_range = tok
        .parent_ancestors()
        .find_map(|a| {
            if let Some(rf) = ast::RecordExprField::cast(a.clone()) {
                return rf
                    .name_ref()
                    .is_none()
                    .then(|| rf.expr().map(|e| e.syntax().text_range()))
                    .flatten();
            }
            let rf = ast::RecordPatField::cast(a)?;
            rf.name_ref()
                .is_none()
                .then(|| rf.pat().map(|p| p.syntax().text_range()))
                .flatten()
        })
        .filter(|r| r.contains_range(tr))?;
    let insert_pos = li.pos(text, inner_range.start().into());
    let ins = |s: String| RenameEdit {
        span: Span {
            start: insert_pos,
            end: insert_pos,
        },
        new_text: s,
    };
    match kind {
        RenameKind::Field => Some(vec![ins(format!("{new_name}: "))]),
        RenameKind::Local if inner_range.start() == tr.start() => Some(vec![RenameEdit {
            span,
            new_text: format!("{old_name}: {new_name}"),
        }]),
        RenameKind::Local => Some(vec![
            ins(format!("{old_name}: ")),
            RenameEdit {
                span,
                new_text: new_name.to_string(),
            },
        ]),
        RenameKind::Item => None,
    }
}

pub fn workspace_symbols(index: &WorkspaceIndex, query: &str) -> Vec<WorkspaceSymbol> {
    const LIMIT: usize = 200;
    let make_symbol = |fi: usize, di: usize| {
        let file = &index.files[fi];
        let def = &file.summary.defs[di];
        WorkspaceSymbol {
            name: def.name.to_string(),
            kind: def.kind,
            container: index.def_container(DefRef {
                file_id: FileId(fi as u32),
                def_idx: di as u32,
            }),
            location: Location {
                path: file.path.clone(),
                span: def.name_span,
            },
        }
    };
    let q = query.to_ascii_lowercase();
    let qb = q.as_bytes();
    if qb.is_empty() {
        return index
            .files
            .iter()
            .enumerate()
            .filter(|(_, f)| !f.is_external)
            .flat_map(|(fi, f)| (0..f.summary.defs.len()).map(move |di| make_symbol(fi, di)))
            .collect();
    }
    let mut scored: Vec<(i32, usize, usize)> = index
        .files
        .iter()
        .enumerate()
        .filter(|(_, f)| !f.is_external)
        .flat_map(|(fi, f)| {
            f.summary
                .defs
                .iter()
                .enumerate()
                .filter_map(move |(di, d)| Some((fuzzy_score(d.name.as_bytes(), qb)?, fi, di)))
        })
        .collect();
    let cmp = |a: &(i32, usize, usize), b: &(i32, usize, usize)| {
        let an = index.files[a.1].summary.defs[a.2].name.as_str();
        let bn = index.files[b.1].summary.defs[b.2].name.as_str();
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
        .map(|(_, fi, di)| make_symbol(fi, di))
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
            let raw = s.syntax().text().to_string();
            let text = strip_raw_ident(&raw);
            if s.syntax().text_range().contains_range(token.text_range()) {
                cursor_idx = Some(segs.len());
            }
            if text != "self" || segs.is_empty() {
                segs.push(text.to_string());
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

pub fn inlay_hints(index: &mut WorkspaceIndex, path: &Path, range: Span) -> Vec<InlayHintItem> {
    let Some(file_id) = index.file_id(path) else {
        return Vec::new();
    };
    let Some(src) = index.file_text(path) else {
        return Vec::new();
    };
    let Some(sf) = index.file_ast(file_id) else {
        return Vec::new();
    };
    let lines = LineIndex::new(&src);
    let start_off = lines.byte_offset(&src, range.start).unwrap_or(0);
    let end_off = lines
        .byte_offset(&src, range.end)
        .unwrap_or(src.len() as u32)
        .max(start_off);
    let req_range = TextRange::new(start_off.into(), end_off.into());

    let bodies: Vec<SyntaxNode> = sf
        .syntax()
        .descendants()
        .filter_map(|node| {
            let body = ast::Fn::cast(node.clone())
                .and_then(|f| f.body().map(|b| b.syntax().clone()))
                .or_else(|| {
                    ast::Const::cast(node.clone())
                        .and_then(|c| c.body().map(|b| b.syntax().clone()))
                })
                .or_else(|| {
                    ast::Static::cast(node).and_then(|s| s.body().map(|b| b.syntax().clone()))
                })?;
            body.text_range().intersect(req_range).map(|_| body)
        })
        .collect();

    let mut hints = Vec::new();
    for body in bodies {
        let Some(res) = infer_body(index, file_id, &body) else {
            continue;
        };
        let mut chain_lines = FxHashSet::default();
        let mut walk = body.preorder();
        while let Some(ev) = walk.next() {
            let WalkEvent::Enter(node) = ev else {
                continue;
            };
            if node != body && ast::Item::can_cast(node.kind()) {
                walk.skip_subtree();
                continue;
            }
            if node.text_range().intersect(req_range).is_none() {
                walk.skip_subtree();
                continue;
            }
            if let Some(ls) = ast::LetStmt::cast(node.clone()) {
                if ls.ty().is_none()
                    && let Some(pat) = ls.pat()
                {
                    collect_pat_hints(index, &src, &lines, req_range, &res, &pat, &mut hints);
                }
            } else if let Some(fe) = ast::ForExpr::cast(node.clone()) {
                if let Some(pat) = fe.pat() {
                    collect_pat_hints(index, &src, &lines, req_range, &res, &pat, &mut hints);
                }
            } else if let Some(le) = ast::LetExpr::cast(node.clone()) {
                if let Some(pat) = le.pat() {
                    collect_pat_hints(index, &src, &lines, req_range, &res, &pat, &mut hints);
                }
            } else if let Some(arm) = ast::MatchArm::cast(node.clone()) {
                if let Some(pat) = arm.pat() {
                    collect_pat_hints(index, &src, &lines, req_range, &res, &pat, &mut hints);
                }
            } else if let Some(ce) = ast::ClosureExpr::cast(node.clone()) {
                for p in ce.param_list().into_iter().flat_map(|pl| pl.params()) {
                    if p.ty().is_none()
                        && let Some(pat) = p.pat()
                    {
                        collect_pat_hints(index, &src, &lines, req_range, &res, &pat, &mut hints);
                    }
                }
            } else if let Some(recv) = postfix_chain_receiver(&node)
                && (matches!(
                    recv,
                    ast::Expr::MethodCallExpr(_) | ast::Expr::AwaitExpr(_) | ast::Expr::TryExpr(_)
                ) || (matches!(recv, ast::Expr::CallExpr(_))
                    && node
                        .parent()
                        .is_some_and(|p| postfix_chain_receiver(&p).is_some())))
            {
                let recv_range = recv.syntax().text_range();
                if req_range.contains(recv_range.end()) {
                    let recv_end = lines.pos(&src, u32::from(recv_range.end()));
                    let outer_end = lines.pos(&src, u32::from(node.text_range().end()));
                    if recv_end.line < outer_end.line
                        && chain_lines.insert(recv_end.line)
                        && let Some(ty) = res.types.get(&recv_range)
                        && let Some(label) = format_hint_type(index, ty)
                    {
                        hints.push(InlayHintItem {
                            pos: recv_end,
                            label,
                            padding_left: true,
                        });
                    }
                }
            }
        }
    }

    hints.sort_by_key(|a| (a.pos.line, a.pos.col));
    hints.dedup_by(|a, b| a.pos == b.pos && a.label == b.label);
    hints
}

fn postfix_chain_receiver(node: &SyntaxNode) -> Option<ast::Expr> {
    ast::MethodCallExpr::cast(node.clone())
        .and_then(|e| e.receiver())
        .or_else(|| ast::FieldExpr::cast(node.clone()).and_then(|e| e.expr()))
        .or_else(|| ast::AwaitExpr::cast(node.clone()).and_then(|e| e.expr()))
        .or_else(|| ast::TryExpr::cast(node.clone()).and_then(|e| e.expr()))
}

fn collect_pat_hints(
    index: &WorkspaceIndex,
    src: &str,
    lines: &LineIndex,
    req_range: TextRange,
    res: &InferResult,
    pat: &ast::Pat,
    out: &mut Vec<InlayHintItem>,
) {
    for ip in pat.syntax().descendants().filter_map(ast::IdentPat::cast) {
        let Some(name) = ip.name() else { continue };
        let name_range = name.syntax().text_range();
        if !req_range.contains_range(name_range) || res.resolutions.contains_key(&name_range) {
            continue;
        }
        let Some(ty) = res.types.get(&name_range) else {
            continue;
        };
        let Some(ty_str) = format_hint_type(index, ty) else {
            continue;
        };
        out.push(InlayHintItem {
            pos: lines.pos(src, u32::from(name_range.end())),
            label: format!(": {ty_str}"),
            padding_left: false,
        });
    }
}

fn format_hint_type(index: &WorkspaceIndex, ty: &Ty) -> Option<String> {
    if matches!(ty, Ty::Unknown | Ty::Infer(_)) {
        return None;
    }
    let formatted = ty.format(index).replace("{unknown}", "_");
    if formatted.is_empty() || formatted == "_" {
        return None;
    }
    const MAX_LEN: usize = 60;
    if formatted.chars().count() > MAX_LEN {
        let cut: String = formatted.chars().take(MAX_LEN - 1).collect();
        Some(format!("{cut}…"))
    } else {
        Some(formatted)
    }
}

#[cfg(test)]
#[path = "query_tests.rs"]
mod tests;
