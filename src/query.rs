use std::path::{Path, PathBuf};

use ra_ap_syntax::ast::{self, HasName};
use ra_ap_syntax::{
    AstNode, NodeOrToken, SourceFile, SyntaxKind, SyntaxNode, SyntaxToken, TextRange, TextSize,
    WalkEvent,
};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::index::{DefRef, FileId, ImplRef, WorkspaceIndex, par_filter_map};
use crate::parse::{
    DefKind, DefOwner, LineIndex, Pos, Span, TypeHead, contains_ident_word, extract_doc_comments,
    is_valid_rust_ident, item_header, node_is_test, path_segments, strip_raw_ident,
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
    let mut table = UnifyTable::default();
    let mut solver = Solver::new(index, &mut table);
    f(&mut solver)
}

fn load_file(
    index: &mut WorkspaceIndex,
    path: &Path,
) -> Option<(String, FileId, SourceFile, LineIndex)> {
    let src = index.file_text(path)?;
    index.load_unloaded_mod_for_path(path);
    let file_id = index.file_id(path)?;
    let sf = index.file_ast_with_text(file_id, &src);
    let line_index = LineIndex::new(&src);
    Some((src, file_id, sf, line_index))
}

fn load_cursor(
    index: &mut WorkspaceIndex,
    path: &Path,
    pos: Pos,
) -> Option<(String, FileId, LineIndex, SyntaxToken)> {
    let (src, file_id, sf, line_index) = load_file(index, path)?;
    let token = ident_token_at(sf.syntax(), line_index.byte_offset(&src, pos)?)?;
    Some((src, file_id, line_index, token))
}

#[derive(Debug, Clone)]
enum CursorTarget {
    Items(Vec<ResolvedItem>),
    Local { range: TextRange, ty: Ty },
    DefSite(DefRef),
}

impl CursorTarget {
    fn item(item: ResolvedItem) -> Self {
        CursorTarget::Items(vec![item])
    }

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
    let Some((src, file_id, li, token)) = load_cursor(index, path, pos) else {
        return Vec::new();
    };
    let mut cache = BodyCache::default();
    match resolve_cursor(index, file_id, &token, &mut cache) {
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
    let Some((_, file_id, _, token)) = load_cursor(index, path, pos) else {
        return Vec::new();
    };
    let mut cache = BodyCache::default();
    if let Some(d) = cursor_type(index, file_id, &token, &mut cache).and_then(|t| t.primary_def()) {
        return vec![def_location(index, d)];
    }
    let Some(dref) =
        resolve_cursor(index, file_id, &token, &mut cache).and_then(CursorTarget::primary_def)
    else {
        return Vec::new();
    };
    let (kind, parent) = (index.get_def(dref).kind, index.parent_of(dref));
    let target = with_solver(index, |s| match kind {
        DefKind::Struct | DefKind::Enum | DefKind::Union | DefKind::Trait => Some(dref),
        DefKind::Variant => parent,
        DefKind::Field => parent.and_then(|p| s.field_type(p, &[], dref).primary_def()),
        DefKind::Function | DefKind::Method => s
            .fn_signature(dref, None, None, None, &[])
            .ret
            .primary_def(),
        DefKind::Const | DefKind::Static | DefKind::TypeAlias => s.def_type(dref).primary_def(),
        _ => None,
    });
    target
        .map(|d| vec![def_location(index, d)])
        .unwrap_or_default()
}

pub fn implementation(index: &mut WorkspaceIndex, path: &Path, pos: Pos) -> Vec<Location> {
    let Some((_, file_id, _, token)) = load_cursor(index, path, pos) else {
        return Vec::new();
    };
    let mut cache = BodyCache::default();
    let Some(target) =
        resolve_cursor(index, file_id, &token, &mut cache).and_then(CursorTarget::primary_def)
    else {
        return Vec::new();
    };
    let (kind, name, parent) = (
        index.get_def(target).kind,
        index.get_def(target).name.clone(),
        index.parent_of(target),
    );
    let locs = match kind {
        DefKind::Trait => matching_trait_impls(index, target)
            .into_iter()
            .map(|iref| impl_header_loc(index, iref))
            .collect(),
        DefKind::Method => parent
            .filter(|&p| index.get_def(p).kind == DefKind::Trait)
            .map(|p| {
                trait_impl_methods(index, p, name.as_str())
                    .into_iter()
                    .map(|r| def_location(index, r))
                    .collect()
            })
            .unwrap_or_default(),
        DefKind::Struct | DefKind::Enum | DefKind::Union => impls_for_adt(index, target),
        _ => Vec::new(),
    };
    dedup_locations(locs)
}

pub fn hover(index: &mut WorkspaceIndex, path: &Path, pos: Pos) -> Option<HoverContent> {
    let (src, file_id, li, token) = load_cursor(index, path, pos)?;
    let span = li.span(&src, token.text_range());
    let mut cache = BodyCache::default();
    match resolve_cursor(index, file_id, &token, &mut cache)? {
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
        return Some(CursorTarget::item(ResolvedItem::Module(child)));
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
            return Some(CursorTarget::item(item.clone()));
        }
        if let Some(&def_r) = infer.local_defs.get(&tr) {
            return Some(CursorTarget::local(infer, def_r));
        }
        if parent.kind() == SyntaxKind::TOKEN_TREE
            && let Some((_, item)) = infer.resolutions.iter().find(|(r, _)| r.contains_range(tr))
        {
            return Some(CursorTarget::item(item.clone()));
        }
        return None;
    }

    // 4. `&self` parameter or local binding `NAME` (including match-arm const/variant patterns).
    if let Some(sp) = parent.ancestors().take(2).find_map(ast::SelfParam::cast) {
        let r = sp
            .name()
            .map_or_else(|| sp.syntax().text_range(), |n| n.syntax().text_range());
        if let Some(infer) = infer_body_cached(index, file_id, &parent, body_cache)
            && infer.types.contains_key(&r)
        {
            return Some(CursorTarget::local(infer, r));
        }
    }
    if parent.kind() == SyntaxKind::NAME
        && parent
            .parent()
            .is_some_and(|p| p.kind() == SyntaxKind::IDENT_PAT)
        && let Some(infer) = infer_body_cached(index, file_id, &parent, body_cache)
    {
        if let Some(item) = infer.resolutions.get(&pr) {
            return Some(CursorTarget::item(item.clone()));
        }
        if infer.types.contains_key(&pr) {
            return Some(CursorTarget::local(infer, pr));
        }
    }

    // 5. Directly on a definition's name token.
    if parent.kind() == SyntaxKind::NAME
        && let Some(gp) = parent.parent()
        && let Some(dref) = index.def_at_range(file_id, gp.text_range(), None)
    {
        return Some(CursorTarget::DefSite(dref));
    }

    // 6. General `Path` (type, value, macro, `Self`, `self`, local var).
    let full_path = parent.ancestors().find_map(ast::Path::cast)?.top_path();
    let segs = path_segments(&full_path);
    if segs.is_empty() {
        return None;
    }
    let cursor_idx = full_path
        .segments()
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
        return Some(CursorTarget::item(ResolvedItem::Def(def)));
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
    match parent.parent()?.kind() {
        SyntaxKind::RECORD_EXPR_FIELD | SyntaxKind::RECORD_PAT_FIELD => {
            Some(MemberSite::RecordField)
        }
        SyntaxKind::METHOD_CALL_EXPR => Some(MemberSite::MethodCall),
        SyntaxKind::FIELD_EXPR => Some(MemberSite::FieldAccess),
        _ => None,
    }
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
    let pr = full_path.syntax().text_range();
    if check_locals && let Some(&dr) = infer.local_defs.get(&pr) {
        return Some(CursorTarget::local(infer, dr));
    }
    infer.resolutions.get(&pr).cloned().map(CursorTarget::item)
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
            .map(|d| CursorTarget::item(ResolvedItem::Def(d)));
        }
        if ast::Trait::can_cast(anc.kind()) {
            return index
                .def_at_range(file_id, anc.text_range(), Some(DefKind::Trait))
                .map(|d| CursorTarget::item(ResolvedItem::Def(d)));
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
        .flat_map(|iref| index.impl_items(iref))
        .filter(|&r| index.get_def(r).name == mname)
        .collect()
}

fn impls_for_adt(index: &mut WorkspaceIndex, adt_def: DefRef) -> Vec<Location> {
    let head = TypeHead::Named(index.get_def(adt_def).name.clone());
    let impls = index.impls_by_head.get(&head).cloned().unwrap_or_default();
    with_solver(index, |s| {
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
    })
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
        match def.owner {
            DefOwner::Impl(impl_idx) => {
                let iref = ImplRef {
                    file_id: dref.file_id,
                    impl_idx,
                };
                if index.get_impl(iref).trait_short.is_some()
                    && let Some(tref) = with_solver(index, |s| resolve_impl_trait_def(s, iref))
                    && let Some(tm) = index.find_child(tref, &def.name, Some(DefKind::Method))
                {
                    items.insert(ResolvedItem::Def(tm));
                    trait_methods.push((tref, def.name));
                }
            }
            DefOwner::Def(parent_idx) => {
                let parent = DefRef {
                    file_id: dref.file_id,
                    def_idx: parent_idx,
                };
                if index.get_def(parent).kind == DefKind::Trait {
                    trait_methods.push((parent, def.name));
                }
            }
            DefOwner::Module => {}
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
                && (def.owner != DefOwner::Module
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
    let Some((src, cur_fid, li, token)) = load_cursor(index, path, pos) else {
        return Vec::new();
    };
    let name = strip_raw_ident(token.text()).to_string();
    if name.is_empty() {
        return Vec::new();
    }
    let mut cur_cache = BodyCache::default();
    let cursor_target = resolve_cursor(index, cur_fid, &token, &mut cur_cache);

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

    let target = cursor_target.and_then(|ct| expand_cursor_items(index, ct));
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

    let candidates = par_filter_map(eligible, |(fid, fpath, open)| {
        let text = open.or_else(|| std::fs::read_to_string(&fpath).ok())?;
        contains_ident_word(text.as_bytes(), name.as_bytes()).then_some((fid, text))
    });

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
        let sf = index.file_ast_with_text(fid, &ftext);
        let mut fline = None;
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
            let matched = match &target {
                None => {
                    opts.include_declaration
                        || !(fid == cur_fid && tok.text_range() == token.text_range())
                }
                Some(tgt) => match resolve_cursor(index, fid, &tok, bcache) {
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
                let li = fline.get_or_insert_with(|| LineIndex::new(&ftext));
                results.push((
                    rank,
                    Location {
                        path: fpath.clone(),
                        span: li.span(&ftext, tok.text_range()),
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
        !matches!(
            d.kind,
            DefKind::Field | DefKind::Method | DefKind::Variant | DefKind::Macro | DefKind::Module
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
    let gp_kind = gp.as_ref().map(|g| g.kind());

    if let Some(name) = ast::Name::cast(parent.clone()) {
        return match filter {
            ReferencePreFilter::Field => {
                gp_kind == Some(SyntaxKind::RECORD_FIELD)
                    || ast::RecordPatField::for_field_name(&name).is_some()
            }
            ReferencePreFilter::Method { .. } => gp_kind == Some(SyntaxKind::FN),
            ReferencePreFilter::NonMember => gp_kind != Some(SyntaxKind::RECORD_FIELD),
            ReferencePreFilter::Any => true,
        };
    }
    let Some(nr) = ast::NameRef::cast(parent.clone()) else {
        return true;
    };
    let member = classify_member_ref(&parent);
    match filter {
        ReferencePreFilter::Field => {
            matches!(
                member,
                Some(MemberSite::FieldAccess | MemberSite::RecordField)
            ) || ast::RecordExprField::for_field_name(&nr).is_some()
        }
        ReferencePreFilter::Method { has_self } => {
            if member == Some(MemberSite::MethodCall) {
                return has_self;
            }
            if member.is_some() || gp_kind != Some(SyntaxKind::PATH_SEGMENT) {
                return false;
            }
            gp.and_then(|seg| seg.parent())
                .and_then(ast::Path::cast)
                .is_some_and(|fp| {
                    fp.parent_path().is_none()
                        && fp.qualifier().is_some()
                        && !matches!(
                            fp.syntax().parent().map(|p| p.kind()),
                            Some(SyntaxKind::PATH_TYPE | SyntaxKind::USE_TREE)
                        )
                })
        }
        ReferencePreFilter::NonMember => member.is_none(),
        ReferencePreFilter::Any => true,
    }
}

fn expand_cursor_items(
    index: &mut WorkspaceIndex,
    target: CursorTarget,
) -> Option<FxHashSet<ResolvedItem>> {
    let mut set: FxHashSet<ResolvedItem> = match target {
        CursorTarget::DefSite(dref) => [ResolvedItem::Def(dref)].into_iter().collect(),
        CursorTarget::Items(items) => items
            .into_iter()
            .filter(|it| !matches!(it, ResolvedItem::Primitive(_)))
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
    let nr = ast::NameRef::cast(tok.parent()?)?;
    let field = ast::RecordExprField::for_field_name(&nr)?;
    field.name_ref().is_none().then(|| {
        infer_body_cached(index, fid, field.syntax(), bcache)?
            .resolutions
            .get(&nr.syntax().text_range())
            .cloned()
    })?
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
        by_path.entry(loc.path).or_default().push(loc.span);
    }

    let mut out = Vec::new();
    for (fpath, spans) in by_path {
        let ast_ctx = (kind != RenameKind::Item)
            .then(|| load_file(index, &fpath))
            .flatten();
        let mut edits = Vec::new();
        for span in spans {
            if let Some((text, _, sf, li)) = &ast_ctx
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
    let (src, cur_fid, li, token) = load_cursor(index, path, pos)?;
    if index.get_file(cur_fid).is_external || !is_valid_rust_ident(token.text()) {
        return None;
    }
    let name = strip_raw_ident(token.text()).to_string();
    let span = li.span(&src, token.text_range());
    let mut cache = BodyCache::default();
    match resolve_cursor(index, cur_fid, &token, &mut cache)? {
        CursorTarget::Local { .. } => Some((span, name, RenameKind::Local)),
        other => {
            let set = expand_cursor_items(index, other)?;
            let mut is_field = false;
            for it in &set {
                let ResolvedItem::Def(dref) = *it else {
                    return None;
                };
                if index.get_file(dref.file_id).is_external {
                    return None;
                }
                is_field |= index.get_def(dref).kind == DefKind::Field;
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
    let parent = tok.parent()?;
    let inner_range = ast::NameRef::cast(parent.clone())
        .and_then(|nr| ast::RecordExprField::for_field_name(&nr))
        .filter(|rf| rf.name_ref().is_none())
        .and_then(|rf| rf.expr())
        .map(|e| e.syntax().text_range())
        .or_else(|| {
            ast::Name::cast(parent)
                .and_then(|n| ast::RecordPatField::for_field_name(&n))
                .filter(|rf| rf.name_ref().is_none())
                .and_then(|rf| rf.pat())
                .map(|p| p.syntax().text_range())
        })?;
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
        RenameKind::Local if inner_range.start() == tok.text_range().start() => {
            Some(vec![RenameEdit {
                span,
                new_text: format!("{old_name}: {new_name}"),
            }])
        }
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
    let make_symbol = |dref: DefRef| {
        let def = index.get_def(dref);
        WorkspaceSymbol {
            name: def.name.to_string(),
            kind: def.kind,
            container: index.def_container(dref),
            location: def_location(index, dref),
        }
    };
    let defs = index
        .files
        .iter()
        .enumerate()
        .filter(|(_, f)| !f.is_external)
        .flat_map(|(fi, f)| {
            f.summary.defs.iter().enumerate().map(move |(di, d)| {
                (
                    DefRef {
                        file_id: FileId(fi as u32),
                        def_idx: di as u32,
                    },
                    d,
                )
            })
        });
    let q = query.to_ascii_lowercase();
    let qb = q.as_bytes();
    if qb.is_empty() {
        return defs.map(|(dref, _)| make_symbol(dref)).collect();
    }
    let mut scored: Vec<(i32, DefRef)> = defs
        .filter_map(|(dref, d)| Some((fuzzy_score(d.name.as_bytes(), qb)?, dref)))
        .collect();
    let cmp = |a: &(i32, DefRef), b: &(i32, DefRef)| {
        let an = index.get_def(a.1).name.as_str();
        let bn = index.get_def(b.1).name.as_str();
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
        .map(|(_, dref)| make_symbol(dref))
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
        for s in path.segments() {
            let Some(nr) = s.name_ref() else { continue };
            let text = strip_raw_ident(nr.text());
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
    dedup_locations(
        items
            .iter()
            .flat_map(|item| match item {
                ResolvedItem::Def(d) => vec![def_location(index, *d)],
                ResolvedItem::Module(mid) => module_locations(index, mid)
                    .into_iter()
                    .map(|(path, span)| Location { path, span })
                    .collect(),
                ResolvedItem::Primitive(_) => Vec::new(),
            })
            .collect(),
    )
}

fn dedup_locations(locs: Vec<Location>) -> Vec<Location> {
    let mut seen = FxHashSet::default();
    locs.into_iter()
        .filter(|l| seen.insert((l.path.clone(), l.span.start.line, l.span.start.col)))
        .collect()
}

pub fn inlay_hints(index: &mut WorkspaceIndex, path: &Path, range: Span) -> Vec<InlayHintItem> {
    let Some((src, file_id, sf, lines)) = load_file(index, path) else {
        return Vec::new();
    };
    let start_off = lines
        .byte_offset(&src, range.start)
        .unwrap_or(src.len() as u32);
    let end_off = lines
        .byte_offset(&src, range.end)
        .unwrap_or(src.len() as u32)
        .max(start_off);
    let req_range = TextRange::new(start_off.into(), end_off.into());

    let mut bodies = Vec::new();
    let mut walk = sf.syntax().preorder();
    while let Some(ev) = walk.next() {
        let WalkEvent::Enter(node) = ev else {
            continue;
        };
        if node.text_range().intersect(req_range).is_none() {
            walk.skip_subtree();
            continue;
        }
        let body = match ast::Item::cast(node) {
            Some(ast::Item::Fn(n)) => n.body().map(|b| b.syntax().clone()),
            Some(ast::Item::Const(n)) => n.body().map(|b| b.syntax().clone()),
            Some(ast::Item::Static(n)) => n.body().map(|b| b.syntax().clone()),
            _ => None,
        };
        if let Some(b) = body
            && b.text_range().intersect(req_range).is_some()
        {
            bodies.push(b);
        }
    }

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
            if (node != body && ast::Item::can_cast(node.kind()))
                || node.text_range().intersect(req_range).is_none()
            {
                walk.skip_subtree();
                continue;
            }
            if let Some(ip) = ast::IdentPat::cast(node.clone()) {
                let Some(name_range) = ip.name().map(|n| n.syntax().text_range()) else {
                    continue;
                };
                if req_range.contains_range(name_range)
                    && !res.resolutions.contains_key(&name_range)
                    && !pat_has_type_annotation(&ip)
                    && let Some(label) = res
                        .types
                        .get(&name_range)
                        .and_then(|t| format_hint_type(index, t))
                {
                    hints.push(InlayHintItem {
                        pos: lines.pos(&src, u32::from(name_range.end())),
                        label: format!(": {label}"),
                        padding_left: false,
                    });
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
                if !req_range.contains(recv_range.end()) {
                    continue;
                }
                let recv_end = lines.pos(&src, u32::from(recv_range.end()));
                let outer_end = lines.pos(&src, u32::from(node.text_range().end()));
                if recv_end.line < outer_end.line
                    && chain_lines.insert(recv_end.line)
                    && let Some(label) = res
                        .types
                        .get(&recv_range)
                        .and_then(|t| format_hint_type(index, t))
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

    hints.sort_by_key(|a| (a.pos.line, a.pos.col));
    hints
}

fn pat_has_type_annotation(ip: &ast::IdentPat) -> bool {
    ip.syntax()
        .ancestors()
        .skip(1)
        .find_map(|a| match a.kind() {
            SyntaxKind::LET_STMT => Some(ast::LetStmt::cast(a)?.ty().is_some()),
            SyntaxKind::PARAM => Some(ast::Param::cast(a)?.ty().is_some()),
            SyntaxKind::FOR_EXPR | SyntaxKind::LET_EXPR | SyntaxKind::MATCH_ARM => Some(false),
            _ => None,
        })
        == Some(true)
}

fn postfix_chain_receiver(node: &SyntaxNode) -> Option<ast::Expr> {
    match ast::Expr::cast(node.clone())? {
        ast::Expr::MethodCallExpr(e) => e.receiver(),
        ast::Expr::FieldExpr(e) => e.expr(),
        ast::Expr::AwaitExpr(e) => e.expr(),
        ast::Expr::TryExpr(e) => e.expr(),
        _ => None,
    }
}

fn format_hint_type(index: &WorkspaceIndex, ty: &Ty) -> Option<String> {
    if matches!(ty, Ty::Unknown | Ty::Infer(_)) {
        return None;
    }
    let formatted = ty.format(index).replace("{unknown}", "_");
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
