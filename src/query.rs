use std::path::{Path, PathBuf};

use ra_ap_syntax::ast::{self, HasGenericParams, HasName, HasTypeBounds, HasVisibility};
use ra_ap_syntax::{
    AstNode, NodeOrToken, SmolStr, SourceFile, SyntaxKind, SyntaxNode, SyntaxToken, TextRange,
    TextSize, WalkEvent,
};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::index::{DefRef, FileId, ImplRef, ModId, WorkspaceIndex};
use crate::parse::{
    DefKind, DefOwner, ImplTarget, LineIndex, Position, Span, extract_doc_comments, has_test_attr,
    is_valid_rust_identifier, item_header, node_is_test, path_segments, strip_raw_prefix,
};
use crate::resolve::{
    Namespace, ResolvedItem, block_scopes_at, in_scope_traits, prelude_module, resolve_path,
    resolve_use_path_from,
};
use crate::ty::{AssociatedFnLookup, BodyTypes, Solver, Type, TypeScope, infer_body};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Location {
    pub path: PathBuf,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Hover {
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
pub struct InlayHint {
    pub pos: Position,
    pub label: String,
    pub padding_left: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallHierarchyItem {
    pub name: String,
    pub kind: DefKind,
    pub detail: Option<String>,
    pub path: PathBuf,
    pub span: Span,
    pub selection_span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallHierarchyIncomingCall {
    pub from: CallHierarchyItem,
    pub from_ranges: Vec<Span>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallHierarchyOutgoingCall {
    pub to: CallHierarchyItem,
    pub from_ranges: Vec<Span>,
}

type BodyTypeCache = FxHashMap<TextRange, Option<BodyTypes>>;

fn load_file(
    index: &mut WorkspaceIndex,
    path: &Path,
) -> Option<(String, FileId, SourceFile, LineIndex)> {
    let src = index.file_text(path)?;
    index.load_deferred_module_for_path(path);
    let file_id = index.file_id(path)?;
    let sf = index.file_syntax_with_text(file_id, &src);
    let line_index = LineIndex::new(&src);
    Some((src, file_id, sf, line_index))
}

fn load_cursor(
    index: &mut WorkspaceIndex,
    path: &Path,
    pos: Position,
) -> Option<(String, FileId, LineIndex, SyntaxToken)> {
    let (src, file_id, sf, line_index) = load_file(index, path)?;
    let token = identifier_token_at(sf.syntax(), line_index.byte_offset(&src, pos)?)?;
    Some((src, file_id, line_index, token))
}

#[derive(Debug, Clone)]
enum CursorTarget {
    Items {
        items: Vec<ResolvedItem>,
        is_definition: bool,
    },
    Local {
        range: TextRange,
        ty: Type,
    },
}

impl CursorTarget {
    fn single(item: ResolvedItem) -> Self {
        CursorTarget::Items {
            items: vec![item],
            is_definition: false,
        }
    }

    fn first_def(self) -> Option<DefRef> {
        match self {
            CursorTarget::Items { items, .. } => items.iter().find_map(ResolvedItem::as_def),
            CursorTarget::Local { ty, .. } => ty.definition(),
        }
    }

    fn local(infer: &BodyTypes, range: TextRange) -> Self {
        CursorTarget::Local {
            range,
            ty: infer.types.get(&range).cloned().unwrap_or(Type::Unknown),
        }
    }
}

fn resolve_cursor_at(
    index: &mut WorkspaceIndex,
    path: &Path,
    pos: Position,
) -> Option<(String, FileId, LineIndex, SyntaxToken, CursorTarget)> {
    let (src, file_id, li, token) = load_cursor(index, path, pos)?;
    let target = resolve_cursor(index, file_id, &token, &mut BodyTypeCache::default())?;
    Some((src, file_id, li, token, target))
}

pub fn definition(index: &mut WorkspaceIndex, path: &Path, pos: Position) -> Vec<Location> {
    let Some((src, _, li, _, target)) = resolve_cursor_at(index, path, pos) else {
        return Vec::new();
    };
    match target {
        CursorTarget::Local { range, .. } => vec![Location {
            path: path.to_path_buf(),
            span: li.span(&src, range),
        }],
        CursorTarget::Items { items, .. } => dedup_locations(
            items
                .into_iter()
                .flat_map(|item| match item {
                    ResolvedItem::Def(d) => vec![definition_location(index, d)],
                    ResolvedItem::Module(mid) => {
                        let out: Vec<_> = mid
                            .path
                            .last()
                            .and_then(|last| index.modules.get(&mid.parent(index))?.items.get(last))
                            .into_iter()
                            .flatten()
                            .filter(|&&dref| index.get_def(dref).kind == DefKind::Module)
                            .map(|&dref| definition_location(index, dref))
                            .collect();
                        if !out.is_empty() {
                            out
                        } else {
                            index
                                .modules
                                .get(&mid)
                                .into_iter()
                                .flat_map(|s| &s.files)
                                .map(|&fid| Location {
                                    path: index.get_file(fid).path.clone(),
                                    span: Span::default(),
                                })
                                .collect()
                        }
                    }
                    ResolvedItem::Primitive(_) => Vec::new(),
                })
                .collect(),
        ),
    }
}

pub fn type_definition(index: &mut WorkspaceIndex, path: &Path, pos: Position) -> Vec<Location> {
    let Some((_, file_id, _, token)) = load_cursor(index, path, pos) else {
        return Vec::new();
    };
    let mut cache = BodyTypeCache::default();
    let target = cursor_type(index, file_id, &token, &mut cache)
        .and_then(|t| t.definition())
        .or_else(|| {
            let dref = resolve_cursor(index, file_id, &token, &mut cache)?.first_def()?;
            let (kind, parent) = (index.get_def(dref).kind, index.parent_of(dref));
            let mut s = Solver::new(index);
            match kind {
                DefKind::Struct | DefKind::Enum | DefKind::Union | DefKind::Trait => Some(dref),
                DefKind::Variant => parent,
                DefKind::Field => parent.and_then(|p| s.field_type(p, &[], dref).definition()),
                DefKind::Function | DefKind::Method => {
                    s.fn_signature(dref, None, None, None, &[]).ret.definition()
                }
                DefKind::Const | DefKind::Static | DefKind::TypeAlias => {
                    s.def_type(dref).definition()
                }
                _ => None,
            }
        });
    target
        .into_iter()
        .map(|d| definition_location(index, d))
        .collect()
}

pub fn implementation(index: &mut WorkspaceIndex, path: &Path, pos: Position) -> Vec<Location> {
    let Some(target) =
        resolve_cursor_at(index, path, pos).and_then(|(_, _, _, _, t)| t.first_def())
    else {
        return Vec::new();
    };
    let (kind, name, parent) = (
        index.get_def(target).kind,
        index.get_def(target).name.clone(),
        index.parent_of(target),
    );
    let impl_loc = |index: &WorkspaceIndex, i: ImplRef| Location {
        path: index.get_file(i.file_id).path.clone(),
        span: index.get_impl(i).header_span,
    };
    let locs = match kind {
        DefKind::Trait => matching_trait_impls(index, target)
            .into_iter()
            .map(|i| impl_loc(index, i))
            .collect(),
        DefKind::Method if parent.is_some_and(|p| index.get_def(p).kind == DefKind::Trait) => {
            trait_impl_methods(index, parent.unwrap(), &name)
                .into_iter()
                .map(|r| definition_location(index, r))
                .collect()
        }
        DefKind::Struct | DefKind::Enum | DefKind::Union => {
            let impls = index.impls_for_target(&ImplTarget::Named(name));
            let mut s = Solver::new(index);
            impls
                .into_iter()
                .filter_map(|i| {
                    let st = s.index.impl_node(i)?.self_ty()?;
                    let m = s.index.impl_mod_id(i);
                    (s.type_from_syntax(&TypeScope::new(m), &st).definition() == Some(target))
                        .then(|| impl_loc(s.index, i))
                })
                .collect()
        }
        _ => Vec::new(),
    };
    dedup_locations(locs)
}

pub fn hover(index: &mut WorkspaceIndex, path: &Path, pos: Position) -> Option<Hover> {
    let (src, _, li, token, target) = resolve_cursor_at(index, path, pos)?;
    let span = li.span(&src, token.text_range());
    match target {
        CursorTarget::Local { ty, .. } => Some(Hover {
            markdown: format!(
                "```rust\nlet {}: {}\n```",
                strip_raw_prefix(token.text()),
                ty.format(index)
            ),
            span: Some(span),
        }),
        CursorTarget::Items { items, .. } => items.into_iter().find_map(|item| match item {
            ResolvedItem::Def(dref) => Some(format_definition_hover(index, dref, Some(span))),
            ResolvedItem::Module(mid) => {
                let m = mid
                    .path
                    .last()
                    .map(|s| s.as_str())
                    .or_else(|| index.crate_name(mid.crate_id))?;
                Some(Hover {
                    markdown: format!("```rust\nmod {m}\n```"),
                    span: Some(span),
                })
            }
            ResolvedItem::Primitive(_) => None,
        }),
    }
}

fn format_definition_hover(index: &mut WorkspaceIndex, dref: DefRef, span: Option<Span>) -> Hover {
    let def = index.get_def(dref).clone();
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
    let mut md = match (index.def_container(dref), index.def_trait_name(dref)) {
        (Some(c), Some(tr)) => format!("`impl {tr} for {c}`\n\n"),
        (Some(c), None) => format!("`{c}`\n\n"),
        _ => String::new(),
    };
    md.push_str(&format!("```rust\n{sig}\n```"));
    if let Some(doc) = syntax.as_ref().and_then(extract_doc_comments) {
        md.push_str(&format!("\n\n---\n\n{doc}"));
    }
    Hover { markdown: md, span }
}

fn infer_body_cached<'c>(
    index: &mut WorkspaceIndex,
    file_id: FileId,
    node: &SyntaxNode,
    cache: &'c mut BodyTypeCache,
) -> Option<&'c BodyTypes> {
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
    body_cache: &mut BodyTypeCache,
) -> Option<CursorTarget> {
    let parent = token.parent()?;
    let (tr, pr) = (token.text_range(), parent.text_range());
    let mod_id = index.enclosing_mod_id(file_id, &parent);

    // 1. External `mod foo;`, local binding / pattern `NAME`, or definition `NAME`.
    if parent.kind() == SyntaxKind::NAME
        && let Some(gp) = parent.parent()
    {
        if ast::Module::cast(gp.clone()).is_some_and(|m| m.item_list().is_none()) {
            let mod_name = strip_raw_prefix(token.text());
            let child = index
                .modules
                .get(&mod_id)
                .and_then(|s| s.children.get(mod_name))
                .cloned()
                .unwrap_or_else(|| mod_id.child(mod_name));
            index.load_deferred_module(&child);
            return Some(CursorTarget::single(ResolvedItem::Module(child)));
        }
        if matches!(gp.kind(), SyntaxKind::IDENT_PAT | SyntaxKind::SELF_PARAM)
            && let Some(infer) = infer_body_cached(index, file_id, &parent, body_cache)
        {
            if let Some(hit) = lookup_in_body(infer, pr, false) {
                return Some(hit);
            }
            if infer.types.contains_key(&pr) {
                return Some(CursorTarget::local(infer, pr));
            }
        }
        if let Some(dref) = index.def_at_range(file_id, gp.text_range(), None) {
            let def = index.get_def(dref);
            let item = if def.kind == DefKind::Module && def.owner == DefOwner::Module {
                ResolvedItem::Module(index.def_mod_id(dref).child(def.name.clone()))
            } else {
                ResolvedItem::Def(dref)
            };
            return Some(CursorTarget::Items {
                items: vec![item],
                is_definition: true,
            });
        }
    }

    // 2. Inside a `use` statement path.
    if let Some(use_tree) = parent.ancestors().find_map(ast::UseTree::cast)
        && let Some((segs, cursor_idx)) = use_path_at_token(&use_tree, token)
    {
        let ns = if cursor_idx + 1 < segs.len() {
            Namespace::Type
        } else {
            Namespace::Any
        };
        let hits = resolve_use_path_from(index, &mod_id, &segs[..=cursor_idx], ns);
        return (!hits.is_empty()).then_some(CursorTarget::Items {
            items: hits,
            is_definition: false,
        });
    }

    // 3. Body-inference lookup for member names, tokens inside macro calls, and `&self` params.
    if member_access_kind(&parent).is_some()
        || matches!(
            parent.kind(),
            SyntaxKind::TOKEN_TREE | SyntaxKind::SELF_PARAM
        )
    {
        let infer = infer_body_cached(index, file_id, &parent, body_cache)?;
        if parent.kind() == SyntaxKind::SELF_PARAM {
            return infer
                .types
                .contains_key(&tr)
                .then(|| CursorTarget::local(infer, tr));
        }
        return lookup_in_body(infer, tr, true).or_else(|| {
            (parent.kind() == SyntaxKind::TOKEN_TREE)
                .then(|| infer.resolutions.iter().find(|(r, _)| r.contains_range(tr)))
                .flatten()
                .map(|(_, it)| CursorTarget::single(it.clone()))
        });
    }

    // 4. General `Path` (type, value, macro, `Self`, `self`, local var).
    let full_path = parent.ancestors().find_map(ast::Path::cast)?.top_path();
    let segs = path_segments(&full_path);
    if segs.is_empty() {
        return None;
    }
    let cursor_idx = full_path
        .segments()
        .filter(|s| s.name_ref().is_some())
        .position(|s| s.syntax().text_range().contains_range(tr))
        .unwrap_or(segs.len() - 1);
    let is_last = cursor_idx + 1 == segs.len();

    if segs[cursor_idx] == "Self" {
        return parent
            .ancestors()
            .find_map(|anc| match ast::Item::cast(anc)? {
                ast::Item::Impl(i) => Solver::new(index)
                    .type_from_syntax(&TypeScope::new(mod_id.clone()), &i.self_ty()?)
                    .definition(),
                ast::Item::Trait(t) => {
                    index.def_at_range(file_id, t.syntax().text_range(), Some(DefKind::Trait))
                }
                _ => None,
            })
            .map(|d| CursorTarget::single(ResolvedItem::Def(d)));
    }
    let path_parent = full_path.syntax().parent().map(|p| p.kind());
    let is_macro = is_last && path_parent == Some(SyntaxKind::MACRO_CALL);
    let is_type = matches!(
        path_parent,
        Some(SyntaxKind::PATH_TYPE | SyntaxKind::RECORD_EXPR | SyntaxKind::RECORD_PAT)
    );
    let full_range = full_path.syntax().text_range();
    let need_body_first = is_last
        && !is_type
        && !is_macro
        && (segs.len() == 1
            || segs[0] == "Self"
            || full_path
                .qualifier()
                .and_then(|q| q.segment()?.type_anchor())
                .is_some());
    let body_hit = |index: &mut WorkspaceIndex, cache: &mut BodyTypeCache, locals| {
        lookup_in_body(
            infer_body_cached(index, file_id, &parent, cache)?,
            full_range,
            locals,
        )
    };
    if need_body_first && let Some(hit) = body_hit(index, body_cache, true) {
        return Some(hit);
    }
    let ns = if is_macro {
        Namespace::Macro
    } else if !is_last || is_type {
        Namespace::Type
    } else {
        Namespace::Any
    };
    let local_scopes = block_scopes_at(index, file_id, &parent);
    let hits = resolve_path(index, &mod_id, &local_scopes, &segs[..=cursor_idx], ns);
    if !hits.is_empty() || is_macro {
        return (!hits.is_empty()).then_some(CursorTarget::Items {
            items: hits,
            is_definition: false,
        });
    }
    if is_last
        && let Some(qual) = full_path.qualifier()
        && let Some(last) = segs.last()
    {
        let mut s = Solver::new(index);
        let mut ts = TypeScope::new(mod_id.clone());
        ts.local_scopes = local_scopes.clone();
        let recv = s.path_type_from_syntax(&ts, &qual);
        if !recv.is_unknown() {
            match s.resolve_associated_fn(&mod_id, &local_scopes, &recv, last, &[], false, None) {
                Some(AssociatedFnLookup::Resolved(def, _)) => {
                    return Some(CursorTarget::single(ResolvedItem::Def(def)));
                }
                Some(AssociatedFnLookup::NeedsCallHint) => {
                    if !need_body_first && let Some(hit) = body_hit(index, body_cache, false) {
                        return Some(hit);
                    }
                    let mut s = Solver::new(index);
                    if let Some(AssociatedFnLookup::Resolved(def, _)) = s.resolve_associated_fn(
                        &mod_id,
                        &local_scopes,
                        &recv,
                        last,
                        &[],
                        false,
                        Some((&[], None)),
                    ) {
                        return Some(CursorTarget::single(ResolvedItem::Def(def)));
                    }
                    return None;
                }
                None => {}
            }
        }
    }
    (is_last && !need_body_first)
        .then(|| body_hit(index, body_cache, false))
        .flatten()
}

fn lookup_in_body(infer: &BodyTypes, range: TextRange, check_locals: bool) -> Option<CursorTarget> {
    if check_locals && let Some(&dr) = infer.local_defs.get(&range) {
        return Some(CursorTarget::local(infer, dr));
    }
    infer
        .resolutions
        .get(&range)
        .cloned()
        .map(CursorTarget::single)
}

fn member_access_kind(parent: &SyntaxNode) -> Option<SyntaxKind> {
    (parent.kind() == SyntaxKind::NAME_REF)
        .then(|| parent.parent())
        .flatten()
        .map(|p| p.kind())
        .filter(|k| {
            matches!(
                k,
                SyntaxKind::METHOD_CALL_EXPR
                    | SyntaxKind::FIELD_EXPR
                    | SyntaxKind::RECORD_EXPR_FIELD
                    | SyntaxKind::RECORD_PAT_FIELD
            )
        })
}

fn cursor_type(
    index: &mut WorkspaceIndex,
    file_id: FileId,
    token: &SyntaxToken,
    cache: &mut BodyTypeCache,
) -> Option<Type> {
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

fn impl_trait_def(s: &mut Solver<'_>, iref: ImplRef) -> Option<DefRef> {
    let trait_ast = s.index.impl_node(iref)?.trait_()?;
    let mod_id = s.index.impl_mod_id(iref);
    s.trait_bound_from_syntax(&TypeScope::new(mod_id), &trait_ast, 0)
        .map(|tb| tb.trait_def)
}

fn matching_trait_impls(index: &mut WorkspaceIndex, trait_def: DefRef) -> Vec<ImplRef> {
    let impls = index.trait_impls(&index.get_def(trait_def).name);
    let mut s = Solver::new(index);
    impls
        .into_iter()
        .filter(|&iref| impl_trait_def(&mut s, iref) == Some(trait_def))
        .collect()
}

fn trait_impl_methods(index: &mut WorkspaceIndex, trait_def: DefRef, mname: &str) -> Vec<DefRef> {
    matching_trait_impls(index, trait_def)
        .into_iter()
        .flat_map(|iref| index.impl_items(iref))
        .filter(|&r| index.get_def(r).name == mname)
        .collect()
}

fn expand_trait_and_impl_methods(
    index: &mut WorkspaceIndex,
    target: CursorTarget,
    include_sibling_impls: bool,
) -> Option<FxHashSet<ResolvedItem>> {
    let CursorTarget::Items { items, .. } = target else {
        return None;
    };
    let mut set: FxHashSet<ResolvedItem> = items
        .into_iter()
        .filter(|it| !matches!(it, ResolvedItem::Primitive(_)))
        .collect();
    let defs: Vec<DefRef> = set.iter().filter_map(ResolvedItem::as_def).collect();
    for dref in defs {
        let def = index.get_def(dref).clone();
        if def.kind != DefKind::Method {
            continue;
        }
        let (tref, is_trait_def) = match def.owner {
            DefOwner::Impl(impl_idx) => {
                let iref = ImplRef {
                    file_id: dref.file_id,
                    impl_idx,
                };
                let t = index
                    .get_impl(iref)
                    .trait_name
                    .is_some()
                    .then(|| impl_trait_def(&mut Solver::new(index), iref))
                    .flatten();
                (t, false)
            }
            DefOwner::Def(_) => (
                index
                    .parent_of(dref)
                    .filter(|&p| index.get_def(p).kind == DefKind::Trait),
                true,
            ),
            DefOwner::Module | DefOwner::Local => (None, false),
        };
        if let Some(t) = tref {
            set.extend(
                index
                    .find_child(t, &def.name, Some(DefKind::Method))
                    .map(ResolvedItem::Def),
            );
            if include_sibling_impls || is_trait_def {
                set.extend(
                    trait_impl_methods(index, t, &def.name)
                        .into_iter()
                        .map(ResolvedItem::Def),
                );
            }
        }
    }
    (!set.is_empty()).then_some(set)
}

fn file_may_reference(
    index: &WorkspaceIndex,
    fid: FileId,
    target: &FxHashSet<ResolvedItem>,
) -> bool {
    let file = index.get_file(fid);
    target.iter().any(|item| match *item {
        ResolvedItem::Def(dref) => {
            let def = index.get_def(dref);
            if def.owner == DefOwner::Local {
                return fid == dref.file_id;
            }
            if def.is_pub || def.kind == DefKind::Variant {
                return true;
            }
            let tmod = index.def_mod_id(dref);
            file.crate_id == tmod.crate_id
                && (def.owner != DefOwner::Module
                    || def.kind == DefKind::Macro
                    || fid == dref.file_id
                    || index.is_descendant_module(&file.inline_module(0), &tmod))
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

fn resolved_item_name(index: &WorkspaceIndex, item: &ResolvedItem) -> Option<SmolStr> {
    match item {
        ResolvedItem::Def(dref) => Some(index.get_def(*dref).name.clone()),
        ResolvedItem::Module(mid) => mid
            .path
            .last()
            .cloned()
            .or_else(|| index.crate_name(mid.crate_id).map(SmolStr::new)),
        ResolvedItem::Primitive(_) => None,
    }
}

fn collect_reference_names(
    index: &WorkspaceIndex,
    name: &str,
    target: Option<&FxHashSet<ResolvedItem>>,
    include_aliases: bool,
    can_be_use_aliased: bool,
) -> Vec<SmolStr> {
    let mut seeds = vec![SmolStr::new(name)];
    let Some(tgt) = target.filter(|_| include_aliases && can_be_use_aliased) else {
        return seeds;
    };
    seeds.extend(tgt.iter().filter_map(|it| resolved_item_name(index, it)));
    index.alias_names(&seeds, false)
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum AliasBinding {
    Block(FileId, TextRange),
    Module(ModId, bool),
}

pub fn references(
    index: &mut WorkspaceIndex,
    path: &Path,
    pos: Position,
    opts: ReferenceOptions,
) -> Vec<Location> {
    find_references(index, path, pos, opts, true, true, true)
}

#[cfg(test)]
fn references_unnarrowed(
    index: &mut WorkspaceIndex,
    path: &Path,
    pos: Position,
    opts: ReferenceOptions,
) -> Vec<Location> {
    find_references(index, path, pos, opts, true, false, true)
}

fn find_references(
    index: &mut WorkspaceIndex,
    path: &Path,
    pos: Position,
    opts: ReferenceOptions,
    include_aliases: bool,
    narrow: bool,
    include_sibling_impls: bool,
) -> Vec<Location> {
    let Some((src, cur_fid, li, token)) = load_cursor(index, path, pos) else {
        return Vec::new();
    };
    let name = strip_raw_prefix(token.text()).to_string();
    if name.is_empty() {
        return Vec::new();
    }
    let mut cur_cache = BodyTypeCache::default();
    let cursor_target = resolve_cursor(index, cur_fid, &token, &mut cur_cache);

    if let Some(CursorTarget::Local { range: target, .. }) = cursor_target {
        let mut ranges: Vec<_> = opts
            .include_declaration
            .then_some(target)
            .into_iter()
            .chain(
                token
                    .parent()
                    .and_then(|p| infer_body_cached(index, cur_fid, &p, &mut cur_cache))
                    .into_iter()
                    .flat_map(|inf| inf.local_defs.iter())
                    .filter_map(|(&ur, &dr)| (dr == target).then_some(ur)),
            )
            .collect();
        ranges.sort_by_key(|r| r.start());
        ranges.dedup();
        return ranges
            .into_iter()
            .map(|r| Location {
                path: path.to_path_buf(),
                span: li.span(&src, r),
            })
            .collect();
    }

    let target = cursor_target
        .and_then(|ct| expand_trait_and_impl_methods(index, ct, include_sibling_impls));
    let pre_filter = target.as_ref().map_or(ReferenceSyntaxFilter::Any, |t| {
        reference_syntax_filter(index, t)
    });
    let can_be_use_aliased = !matches!(
        pre_filter,
        ReferenceSyntaxFilter::Field | ReferenceSyntaxFilter::Method { .. }
    );
    let filter_tests = opts.exclude_tests && !target_is_test_only(index, target.as_ref());
    let (cur_crate, cur_ext) = {
        let f = index.get_file(cur_fid);
        (f.crate_id, f.is_external)
    };

    let search_names = collect_reference_names(
        index,
        &name,
        target.as_ref(),
        include_aliases,
        can_be_use_aliased,
    );
    let mut candidates: Vec<FileId> = index
        .files_containing_identifiers(&search_names)
        .into_iter()
        .filter(|&fid| {
            let f = index.get_file(fid);
            (!f.is_external || (cur_ext && f.crate_id == cur_crate))
                && (!filter_tests || !index.is_test_file(fid))
                && target
                    .as_ref()
                    .is_none_or(|t| file_may_reference(index, fid, t))
        })
        .collect();
    let mut assoc_qualifiers: Option<FxHashSet<SmolStr>> = None;
    if narrow
        && let Some(tgt) = target.as_ref()
        && candidates.len() > 8
        && let Some((allowed, quals)) = narrow_member_candidates(index, tgt, &candidates)
    {
        candidates.retain(|fid| allowed.contains(fid));
        assoc_qualifiers = quals;
    }

    let mut results = Vec::new();
    for fid in candidates {
        let f = index.get_file(fid);
        let fpath = f.path.clone();
        let rank = if fid == cur_fid {
            0u8
        } else {
            1 + u8::from(cur_crate.is_none() || f.crate_id != cur_crate)
        };
        let Some(ftext) = index.file_text(&fpath) else {
            continue;
        };
        let sf = index
            .cached_syntax(fid)
            .unwrap_or_else(|| crate::parse::parse_source_file(&ftext));
        let mut fline = None;
        let mut other_cache = BodyTypeCache::default();
        let bcache = if fid == cur_fid {
            &mut cur_cache
        } else {
            &mut other_cache
        };

        let mut walk = sf.syntax().preorder_with_tokens();
        while let Some(event) = walk.next() {
            let WalkEvent::Enter(elem) = event else {
                continue;
            };
            let tok = match elem {
                NodeOrToken::Node(n) => {
                    if filter_tests && has_test_attr(&n) {
                        walk.skip_subtree();
                    }
                    continue;
                }
                NodeOrToken::Token(t) => t,
            };
            if tok.kind() != SyntaxKind::IDENT {
                continue;
            }
            let tok_name = strip_raw_prefix(tok.text());
            if !search_names.iter().any(|n| n == tok_name)
                || !token_matches_reference_syntax(&tok, pre_filter)
            {
                continue;
            }
            if let Some(allowed) = &assoc_qualifiers
                && let Some(qual) = tok
                    .parent()
                    .and_then(|p| p.parent())
                    .filter(|s| s.kind() == SyntaxKind::PATH_SEGMENT)
                    .and_then(|s| ast::Path::cast(s.parent()?))
                    .and_then(|fp| fp.qualifier())
                && let Some(seg) = qual.segment()
                && seg.type_anchor().is_none()
                && seg.self_type_token().is_none()
                && let Some(nr) = seg.name_ref()
                && !allowed.contains(strip_raw_prefix(nr.text()))
            {
                continue;
            }
            let matched = match &target {
                None => {
                    opts.include_declaration
                        || !(fid == cur_fid && tok.text_range() == token.text_range())
                }
                Some(tgt) => match resolve_cursor(index, fid, &tok, bcache) {
                    Some(CursorTarget::Items {
                        items,
                        is_definition,
                    }) => {
                        (!is_definition || opts.include_declaration)
                            && items.iter().any(|it| tgt.contains(it))
                    }
                    Some(CursorTarget::Local { .. }) => tok
                        .parent()
                        .and_then(|p| {
                            infer_body_cached(index, fid, &p, bcache)?
                                .resolutions
                                .get(&p.text_range())
                        })
                        .is_some_and(|it| tgt.contains(it)),
                    None => {
                        can_be_use_aliased
                            && tok.parent().is_some_and(|p| {
                                p.ancestors().any(|n| n.kind() == SyntaxKind::MACRO_CALL)
                                    && resolve_path(
                                        index,
                                        &index.enclosing_mod_id(fid, &p),
                                        &block_scopes_at(index, fid, &p),
                                        &[tok_name],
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

    results.sort_by(|a, b| (a.0, &a.1.path, a.1.span).cmp(&(b.0, &b.1.path, b.1.span)));
    dedup_locations(results.into_iter().map(|(_, l)| l).collect())
}

fn syntax_mentions_any(node: &SyntaxNode, names: &FxHashSet<SmolStr>) -> bool {
    node.descendants_with_tokens().any(|el| {
        el.into_token().is_some_and(|t| {
            t.kind() == SyntaxKind::IDENT && names.contains(strip_raw_prefix(t.text()))
        })
    })
}

fn head_type_name(ty: &ast::Type) -> Option<SmolStr> {
    match ty {
        ast::Type::PathType(pt) => {
            let seg = pt.path()?.segment()?;
            Some(SmolStr::new(strip_raw_prefix(seg.name_ref()?.text())))
        }
        ast::Type::RefType(rt) => head_type_name(&rt.ty()?),
        ast::Type::ParenType(pt) => head_type_name(&pt.ty()?),
        _ => None,
    }
}

fn collect_exposed_producers(
    sf: &SourceFile,
    active_types: &FxHashSet<SmolStr>,
    propagate_values: bool,
    include_private: bool,
    new_types: &mut Vec<SmolStr>,
    new_idents: &mut Vec<SmolStr>,
    local_aliases: &mut Vec<SmolStr>,
) {
    let name_str = |n: ast::Name| SmolStr::new(strip_raw_prefix(n.text()));
    let mentions = |n: &SyntaxNode| syntax_mentions_any(n, active_types);
    let visible = |v: Option<ast::Visibility>| include_private || v.is_some();

    for node in sf.syntax().descendants() {
        let parent_impl = || {
            node.parent()
                .and_then(|p| p.parent())
                .and_then(ast::Impl::cast)
        };
        let parent_trait = || {
            node.parent()
                .and_then(|p| p.parent())
                .and_then(ast::Trait::cast)
        };
        match node.kind() {
            SyntaxKind::TRAIT => {
                // Supertrait: `pub trait Sub: Base` exposes `Base`'s methods wherever `Sub` is in scope.
                let tr = ast::Trait::cast(node).unwrap();
                let mentions_super = tr.type_bound_list().is_some_and(|b| mentions(b.syntax()))
                    || tr.where_clause().is_some_and(|w| mentions(w.syntax()));
                if mentions_super && visible(tr.visibility()) {
                    new_types.extend(tr.name().map(name_str));
                }
            }
            SyntaxKind::TYPE_ALIAS => {
                let ta = ast::TypeAlias::cast(node.clone()).unwrap();
                if ta.ty().is_some_and(|t| mentions(t.syntax())) {
                    if let Some(imp) = parent_impl() {
                        if propagate_values
                            && let Some(name) = imp.self_ty().and_then(|t| head_type_name(&t))
                        {
                            new_types.push(name);
                        }
                        new_types.extend(ta.name().map(name_str));
                    } else if visible(ta.visibility()) {
                        new_types.extend(ta.name().map(name_str));
                    } else {
                        local_aliases.extend(ta.name().map(name_str));
                    }
                }
            }
            _ if !propagate_values => {}
            SyntaxKind::FN => {
                let f = ast::Fn::cast(node.clone()).unwrap();
                let imp = parent_impl();
                let in_trait_impl = imp.as_ref().is_some_and(|i| i.trait_().is_some());
                let in_visible_trait = parent_trait().is_some_and(|t| visible(t.visibility()));
                if !visible(f.visibility()) && !in_trait_impl && !in_visible_trait {
                    continue;
                }
                let self_on_tracked = imp
                    .as_ref()
                    .filter(|i| i.trait_().is_none())
                    .and_then(|i| i.self_ty())
                    .and_then(|t| head_type_name(&t))
                    .is_some_and(|n| active_types.contains(&n))
                    && f.param_list().and_then(|pl| pl.self_param()).is_some();
                if self_on_tracked {
                    continue;
                }
                let exposes = f.ret_type().is_some_and(|r| mentions(r.syntax()))
                    || f.param_list().is_some_and(|pl| {
                        pl.params().any(|p| {
                            p.ty().is_some_and(|t| {
                                let is_out_or_cb = t.syntax().text().contains_char('&')
                                    || t.syntax().descendants_with_tokens().any(|el| {
                                        el.into_token().is_some_and(|tk| {
                                            matches!(tk.text(), "Fn" | "FnMut" | "FnOnce")
                                        })
                                    });
                                is_out_or_cb && mentions(t.syntax())
                            })
                        })
                    });
                if exposes {
                    if in_trait_impl
                        && let Some(name) = imp
                            .and_then(|i| i.self_ty())
                            .and_then(|t| head_type_name(&t))
                    {
                        new_types.push(name);
                    }
                    new_idents.extend(f.name().map(name_str));
                }
            }
            SyntaxKind::RECORD_FIELD => {
                let rf = ast::RecordField::cast(node).unwrap();
                if visible(rf.visibility()) && rf.ty().is_some_and(|t| mentions(t.syntax())) {
                    new_idents.extend(rf.name().map(name_str));
                }
            }
            SyntaxKind::TUPLE_FIELD => {
                let tf = ast::TupleField::cast(node.clone()).unwrap();
                if visible(tf.visibility()) && tf.ty().is_some_and(|t| mentions(t.syntax())) {
                    if let Some(st) = node.ancestors().find_map(ast::Struct::cast) {
                        new_types.extend(st.name().map(name_str));
                    } else if let Some(v) = node.ancestors().find_map(ast::Variant::cast) {
                        new_idents.extend(v.name().map(name_str));
                    }
                }
            }
            SyntaxKind::VARIANT => {
                let v = ast::Variant::cast(node.clone()).unwrap();
                if v.field_list().is_some_and(|fl| mentions(fl.syntax()))
                    && node
                        .ancestors()
                        .find_map(ast::Enum::cast)
                        .is_some_and(|e| visible(e.visibility()))
                {
                    new_idents.extend(v.name().map(name_str));
                }
            }
            SyntaxKind::STATIC => {
                let st = ast::Static::cast(node).unwrap();
                if visible(st.visibility()) && st.ty().is_some_and(|t| mentions(t.syntax())) {
                    new_idents.extend(st.name().map(name_str));
                }
            }
            SyntaxKind::CONST => {
                let co = ast::Const::cast(node).unwrap();
                if visible(co.visibility()) && co.ty().is_some_and(|t| mentions(t.syntax())) {
                    new_idents.extend(co.name().map(name_str));
                }
            }
            SyntaxKind::MACRO_RULES => {
                let mr = ast::MacroRules::cast(node).unwrap();
                if mentions(mr.syntax()) {
                    new_idents.extend(mr.name().map(name_str));
                }
            }
            _ => {}
        }
    }
}

/// Narrow `find_references` candidate files by starting from the owning receiver type or trait
/// rather than scanning every file containing a ubiquitous member name like `new`, `len`, or `collect`.
///
/// Works for struct fields, inherent methods/associated functions, and non-prelude trait methods.
/// Because Rust requires explicit types on all item signatures, a value of type `S` can only reach
/// another file through an item whose signature mentions `S` (or a propagated alias/wrapper).
/// For inherent `has_self == false` methods, also returns the allowed qualifier type names.
fn narrow_member_candidates(
    index: &mut WorkspaceIndex,
    target: &FxHashSet<ResolvedItem>,
    name_candidates: &[FileId],
) -> Option<(FxHashSet<FileId>, Option<FxHashSet<SmolStr>>)> {
    const MAX_NARROWED_FILES: usize = 128;

    let drefs: Vec<DefRef> = target.iter().filter_map(ResolvedItem::as_def).collect();
    if drefs.is_empty() || drefs.len() != target.len() {
        return None;
    }

    let mut seed_types = Vec::new();
    let mut seed_files: FxHashSet<FileId> = drefs.iter().map(|r| r.file_id).collect();
    let mut target_trait: Option<DefRef> = None;
    let mut propagate_values = false;

    if drefs
        .iter()
        .all(|&r| index.get_def(r).kind == DefKind::Field)
    {
        propagate_values = true;
        for &r in &drefs {
            let parent = index.parent_of(r)?;
            let pdef = index.get_def(parent);
            if pdef.kind != DefKind::Struct {
                return None;
            }
            seed_types.push(pdef.name.clone());
        }
    } else if drefs
        .iter()
        .all(|&r| index.get_def(r).kind == DefKind::Method)
    {
        let mut all_inherent = true;
        let mut single_trait: Option<DefRef> = None;
        for &r in &drefs {
            let def = index.get_def(r);
            propagate_values |= def.has_self;
            match def.owner {
                DefOwner::Impl(impl_idx) => {
                    let iref = ImplRef {
                        file_id: r.file_id,
                        impl_idx,
                    };
                    if index.get_impl(iref).trait_name.is_some() {
                        all_inherent = false;
                        let td = impl_trait_def(&mut Solver::new(index), iref)?;
                        if single_trait.is_some_and(|prev| prev != td) {
                            return None;
                        }
                        single_trait = Some(td);
                    } else if let ImplTarget::Named(name) = &index.get_impl(iref).target {
                        seed_types.push(name.clone());
                    } else {
                        return None;
                    }
                }
                DefOwner::Def(_) => {
                    all_inherent = false;
                    let td = index
                        .parent_of(r)
                        .filter(|&p| index.get_def(p).kind == DefKind::Trait)?;
                    if single_trait.is_some_and(|prev| prev != td) {
                        return None;
                    }
                    single_trait = Some(td);
                }
                DefOwner::Module | DefOwner::Local => return None,
            }
        }
        if !all_inherent {
            let td = single_trait?;
            // Prelude traits (Iterator, Clone, From, ...) are in scope in every file.
            let tfile = index.get_file(td.file_id);
            if tfile.is_external
                && matches!(
                    index.crate_name(tfile.crate_id),
                    Some("core" | "alloc" | "std")
                )
            {
                let tmod = index.def_mod_id(td);
                if ["rust_2024", "v1"].iter().any(|ed| {
                    prelude_module(index, &tmod, ed)
                        .is_some_and(|pm| in_scope_traits(index, &pm, &[]).contains(&td))
                }) {
                    return None;
                }
            }
            seed_types.clear();
            seed_types.push(index.get_def(td).name.clone());
            seed_files.insert(td.file_id);
            target_trait = Some(td);
        }
    } else {
        return None;
    }

    // External crates are not indexed in IdentifierIndex, so we cannot trace
    // cross-file value producers inside them.
    if propagate_values
        && target_trait.is_none()
        && drefs.iter().any(|r| index.get_file(r.file_id).is_external)
    {
        return None;
    }

    if seed_types.is_empty() {
        return None;
    }

    let mut active_types: FxHashSet<SmolStr> =
        index.alias_names(&seed_types, true).into_iter().collect();
    let initial_type_vec: Vec<SmolStr> = active_types.iter().cloned().collect();
    let mut allowed_files: FxHashSet<FileId> = seed_files;
    allowed_files.extend(index.files_containing_identifiers(&initial_type_vec));

    // For trait methods, also include any candidate file whose glob import brings the trait into scope.
    if let Some(td) = target_trait {
        let mut checked_mods = FxHashMap::default();
        for &fid in name_candidates {
            if allowed_files.contains(&fid) {
                continue;
            }
            let f = index.get_file(fid);
            if !f.summary.uses.iter().any(|u| u.is_glob) {
                continue;
            }
            let mod_indices: Vec<u16> = f
                .summary
                .uses
                .iter()
                .filter(|u| u.is_glob)
                .map(|u| u.mod_idx)
                .collect();
            for midx in mod_indices {
                let mid = index.get_file(fid).inline_module(midx);
                let has_trait = *checked_mods
                    .entry(mid.clone())
                    .or_insert_with(|| in_scope_traits(index, &mid, &[]).contains(&td));
                if has_trait {
                    allowed_files.insert(fid);
                    break;
                }
            }
        }
    }

    let mut queue: Vec<FileId> = allowed_files.iter().copied().collect();
    let mut inspected: FxHashSet<FileId> = FxHashSet::default();
    let mut exposed_idents: FxHashSet<SmolStr> = FxHashSet::default();
    let mut local_aliases: Vec<SmolStr> = Vec::new();

    while let Some(fid) = queue.pop() {
        if !inspected.insert(fid) {
            continue;
        }
        if allowed_files.len() > MAX_NARROWED_FILES {
            return None;
        }
        let fpath = index.get_file(fid).path.clone();
        let Some(ftext) = index.file_text(&fpath) else {
            continue;
        };
        let sf = index
            .cached_syntax(fid)
            .unwrap_or_else(|| crate::parse::parse_source_file(&ftext));

        // Child submodules in separate files can access private items of their parent file.
        let file_mod = index.get_file(fid).inline_module(0);
        let has_external_children = index.modules.get(&file_mod).is_some_and(|m| {
            m.children.values().any(|cm| {
                index
                    .modules
                    .get(cm)
                    .is_some_and(|cs| cs.files.iter().any(|&cf| cf != fid))
            })
        });

        let mut new_types = Vec::new();
        let mut new_idents = Vec::new();
        collect_exposed_producers(
            &sf,
            &active_types,
            propagate_values,
            has_external_children,
            &mut new_types,
            &mut new_idents,
            &mut local_aliases,
        );

        if !new_types.is_empty() {
            let expanded = index.alias_names(&new_types, true);
            let fresh: Vec<SmolStr> = expanded
                .into_iter()
                .filter(|n| active_types.insert(n.clone()))
                .collect();
            if !fresh.is_empty() {
                for next_fid in index.files_containing_identifiers(&fresh) {
                    if allowed_files.insert(next_fid) {
                        queue.push(next_fid);
                    }
                }
            }
        }
        if !new_idents.is_empty() {
            let expanded = index.alias_names(&new_idents, false);
            let fresh: Vec<SmolStr> = expanded
                .into_iter()
                .filter(|n| exposed_idents.insert(n.clone()))
                .collect();
            if !fresh.is_empty() {
                allowed_files.extend(index.files_containing_identifiers(&fresh));
            }
        }
    }

    let assoc_quals = (!propagate_values && target_trait.is_none()).then(|| {
        active_types.extend(local_aliases);
        active_types
    });
    (allowed_files.len() <= MAX_NARROWED_FILES).then_some((allowed_files, assoc_quals))
}

#[derive(Debug, Clone, Copy)]
enum ReferenceSyntaxFilter {
    Any,
    Field,
    Method { has_self: bool },
    NonMember,
}

fn reference_syntax_filter(
    index: &WorkspaceIndex,
    target: &FxHashSet<ResolvedItem>,
) -> ReferenceSyntaxFilter {
    let defs: Vec<_> = target
        .iter()
        .filter_map(|it| Some(index.get_def(it.as_def()?)))
        .collect();
    let has_member = defs
        .iter()
        .any(|d| matches!(d.kind, DefKind::Field | DefKind::Method | DefKind::Variant));
    if defs.is_empty() || defs.len() != target.len() {
        ReferenceSyntaxFilter::Any
    } else if defs.iter().all(|d| d.kind == DefKind::Field) {
        ReferenceSyntaxFilter::Field
    } else if defs
        .iter()
        .all(|d| d.kind == DefKind::Method && d.has_self == defs[0].has_self)
    {
        ReferenceSyntaxFilter::Method {
            has_self: defs[0].has_self,
        }
    } else if !has_member
        && defs
            .iter()
            .all(|d| !matches!(d.kind, DefKind::Macro | DefKind::Module))
    {
        ReferenceSyntaxFilter::NonMember
    } else {
        ReferenceSyntaxFilter::Any
    }
}

fn token_matches_reference_syntax(tok: &SyntaxToken, filter: ReferenceSyntaxFilter) -> bool {
    let Some(parent) = tok.parent().filter(|p| {
        !matches!(filter, ReferenceSyntaxFilter::Any) && p.kind() != SyntaxKind::TOKEN_TREE
    }) else {
        return true;
    };
    let gp = parent.parent();
    let gpk = gp.as_ref().map(SyntaxNode::kind);
    if let Some(name) = ast::Name::cast(parent.clone()) {
        return match filter {
            ReferenceSyntaxFilter::Field => {
                gpk == Some(SyntaxKind::RECORD_FIELD)
                    || ast::RecordPatField::for_field_name(&name).is_some()
            }
            ReferenceSyntaxFilter::Method { .. } => gpk == Some(SyntaxKind::FN),
            ReferenceSyntaxFilter::NonMember => gpk != Some(SyntaxKind::RECORD_FIELD),
            ReferenceSyntaxFilter::Any => true,
        };
    }
    let Some(nr) = ast::NameRef::cast(parent.clone()) else {
        return true;
    };
    match (filter, member_access_kind(&parent)) {
        (ReferenceSyntaxFilter::Field, Some(k)) => k != SyntaxKind::METHOD_CALL_EXPR,
        (ReferenceSyntaxFilter::Field, None) => ast::RecordExprField::for_field_name(&nr).is_some(),
        (ReferenceSyntaxFilter::Method { has_self }, Some(SyntaxKind::METHOD_CALL_EXPR)) => {
            has_self
        }
        (ReferenceSyntaxFilter::Method { .. }, Some(_)) => false,
        (ReferenceSyntaxFilter::Method { .. }, None) => gp
            .filter(|s| s.kind() == SyntaxKind::PATH_SEGMENT)
            .and_then(|s| ast::Path::cast(s.parent()?))
            .is_some_and(|fp| fp.parent_path().is_none() && fp.qualifier().is_some()),
        (ReferenceSyntaxFilter::NonMember, m) => m.is_none(),
        (ReferenceSyntaxFilter::Any, _) => true,
    }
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

pub fn prepare_rename(
    index: &mut WorkspaceIndex,
    path: &Path,
    pos: Position,
) -> Option<(Span, String)> {
    let (span, name, _, _) = resolve_rename_target(index, path, pos)?;
    Some((span, name))
}

pub fn rename(
    index: &mut WorkspaceIndex,
    path: &Path,
    pos: Position,
    new_name: &str,
) -> Result<Vec<(PathBuf, Vec<RenameEdit>)>, String> {
    if !is_valid_rust_identifier(new_name) {
        return Err(format!("invalid Rust identifier: `{new_name}`"));
    }
    let Some((_, old_name, kind, alias_binding)) = resolve_rename_target(index, path, pos) else {
        return Err("cannot rename symbol at cursor".into());
    };
    if new_name == old_name {
        return Ok(Vec::new());
    }
    let mut by_path: std::collections::BTreeMap<PathBuf, Vec<Span>> = Default::default();
    for loc in find_references(
        index,
        path,
        pos,
        ReferenceOptions {
            include_declaration: true,
            exclude_tests: false,
        },
        false,
        true,
        true,
    ) {
        if let Some(ref expected) = alias_binding {
            let Some((_, fid, _, tok)) = load_cursor(index, &loc.path, loc.span.start) else {
                continue;
            };
            let found = alias_binding_at(index, fid, &tok, &old_name);
            let same = found.as_ref() == Some(expected)
                || (matches!(expected, AliasBinding::Module(_, true))
                    && found.is_none()
                    && !is_use_rename_token(&tok));
            if !same {
                continue;
            }
        }
        by_path.entry(loc.path).or_default().push(loc.span);
    }

    let out = by_path
        .into_iter()
        .filter_map(|(fpath, spans)| {
            let ast_ctx = (kind != RenameKind::Item)
                .then(|| load_file(index, &fpath))
                .flatten();
            let mut edits: Vec<RenameEdit> = spans
                .into_iter()
                .flat_map(|span| {
                    ast_ctx
                        .as_ref()
                        .and_then(|(text, _, sf, li)| {
                            shorthand_rename_edits(sf, text, li, span, &old_name, new_name, kind)
                        })
                        .unwrap_or_else(|| {
                            vec![RenameEdit {
                                span,
                                new_text: new_name.into(),
                            }]
                        })
                })
                .collect();
            edits.sort_by_key(|e| e.span);
            edits.dedup_by_key(|e| e.span);
            (!edits.is_empty()).then_some((fpath, edits))
        })
        .collect();
    Ok(out)
}

fn is_use_rename_token(tok: &SyntaxToken) -> bool {
    tok.parent()
        .and_then(|p| p.ancestors().find_map(ast::UseTree::cast))
        .and_then(|ut| ut.rename())
        .is_some_and(|r| r.syntax().text_range().contains_range(tok.text_range()))
}

fn alias_binding_at(
    index: &WorkspaceIndex,
    file_id: FileId,
    token: &SyntaxToken,
    alias_name: &str,
) -> Option<AliasBinding> {
    let parent = token.parent()?;
    if let Some(bs) = block_scopes_at(index, file_id, &parent)
        .into_iter()
        .rev()
        .find(|bs| {
            bs.uses
                .iter()
                .any(|u| u.alias.as_deref() == Some(alias_name))
        })
    {
        return Some(AliasBinding::Block(file_id, bs.range));
    }
    let mod_id = index.enclosing_mod_id(file_id, &parent);
    index
        .module_uses(&mod_id)
        .into_iter()
        .find(|u| u.alias.as_deref() == Some(alias_name))
        .map(|u| AliasBinding::Module(mod_id, u.is_pub))
}

fn resolve_rename_target(
    index: &mut WorkspaceIndex,
    path: &Path,
    pos: Position,
) -> Option<(Span, String, RenameKind, Option<AliasBinding>)> {
    let (src, cur_fid, li, token, target) = resolve_cursor_at(index, path, pos)?;
    if index.get_file(cur_fid).is_external || !is_valid_rust_identifier(token.text()) {
        return None;
    }
    let tok_name = strip_raw_prefix(token.text()).to_string();
    let is_alias = matches!(
        &target,
        CursorTarget::Items { items, is_definition }
            if is_use_rename_token(&token)
                || (!is_definition
                    && !items.iter().any(|it| {
                        resolved_item_name(index, it).as_deref() == Some(tok_name.as_str())
                    }))
    );
    let (kind, alias_binding) = if is_alias {
        (
            RenameKind::Item,
            Some(alias_binding_at(index, cur_fid, &token, &tok_name)?),
        )
    } else {
        let kind = match target {
            CursorTarget::Local { .. } => RenameKind::Local,
            other => {
                let is_field = expand_trait_and_impl_methods(index, other, true)?
                    .iter()
                    .try_fold(false, |acc, it| {
                        let d = it.as_def()?;
                        (!index.get_file(d.file_id).is_external)
                            .then_some(acc || index.get_def(d).kind == DefKind::Field)
                    })?;
                if is_field {
                    RenameKind::Field
                } else {
                    RenameKind::Item
                }
            }
        };
        (kind, None)
    };
    Some((
        li.span(&src, token.text_range()),
        tok_name,
        kind,
        alias_binding,
    ))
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
    let tok = identifier_token_at(sf.syntax(), li.byte_offset(text, span.start)?)?;
    let parent = tok.parent()?;
    let inner_start = ast::NameRef::cast(parent.clone())
        .and_then(|nr| ast::RecordExprField::for_field_name(&nr))
        .filter(|rf| rf.name_ref().is_none())
        .and_then(|rf| Some(rf.expr()?.syntax().text_range().start()))
        .or_else(|| {
            let rf = ast::RecordPatField::for_field_name(&ast::Name::cast(parent)?)?;
            rf.name_ref()
                .is_none()
                .then(|| Some(rf.pat()?.syntax().text_range().start()))?
        })?;
    let p = li.position(text, inner_start.into());
    let ins = |s| RenameEdit {
        span: Span { start: p, end: p },
        new_text: s,
    };
    Some(match kind {
        RenameKind::Field => vec![ins(format!("{new_name}: "))],
        RenameKind::Local if inner_start == tok.text_range().start() => vec![RenameEdit {
            span,
            new_text: format!("{old_name}: {new_name}"),
        }],
        RenameKind::Local => vec![
            ins(format!("{old_name}: ")),
            RenameEdit {
                span,
                new_text: new_name.into(),
            },
        ],
        RenameKind::Item => return None,
    })
}

pub fn workspace_symbols(index: &WorkspaceIndex, query: &str) -> Vec<WorkspaceSymbol> {
    const LIMIT: usize = 200;
    let make_symbol = |dref: DefRef| {
        let def = index.get_def(dref);
        WorkspaceSymbol {
            name: def.name.to_string(),
            kind: def.kind,
            container: index.def_container(dref),
            location: definition_location(index, dref),
        }
    };
    let defs = index
        .files
        .iter()
        .enumerate()
        .filter(|(_, f)| !f.is_external)
        .flat_map(|(fi, f)| {
            f.summary
                .defs
                .iter()
                .enumerate()
                .filter(|(_, d)| d.owner != DefOwner::Local)
                .map(move |(di, d)| {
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
    let mut scored: Vec<(u8, DefRef)> = defs
        .filter_map(|(dref, d)| Some((symbol_match_score(d.name.as_bytes(), qb)?, dref)))
        .collect();
    let cmp = |a: &(u8, DefRef), b: &(u8, DefRef)| {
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

fn symbol_match_score(name: &[u8], q: &[u8]) -> Option<u8> {
    if name.len() < q.len() {
        return None;
    }
    if name.eq_ignore_ascii_case(q) {
        return Some(0);
    }
    if name[..q.len()].eq_ignore_ascii_case(q) {
        return Some(1);
    }
    if name.windows(q.len()).any(|w| w.eq_ignore_ascii_case(q)) {
        return Some(2);
    }
    let mut it = name.iter();
    q.iter()
        .all(|&qb| it.any(|b| b.to_ascii_lowercase() == qb))
        .then_some(3)
}

fn identifier_token_at(root: &SyntaxNode, offset: u32) -> Option<SyntaxToken> {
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

fn use_path_at_token(use_tree: &ast::UseTree, token: &SyntaxToken) -> Option<(Vec<String>, usize)> {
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
            let text = strip_raw_prefix(nr.text());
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
    if cursor_idx.is_none()
        && !segs.is_empty()
        && use_tree
            .rename()
            .is_some_and(|r| r.syntax().text_range().contains_range(token.text_range()))
    {
        cursor_idx = Some(segs.len() - 1);
    }
    cursor_idx.map(|idx| (segs, idx))
}

fn definition_location(index: &WorkspaceIndex, dref: DefRef) -> Location {
    Location {
        path: index.get_file(dref.file_id).path.clone(),
        span: index.get_def(dref).name_span,
    }
}

fn dedup_locations(locs: Vec<Location>) -> Vec<Location> {
    let mut seen = FxHashSet::default();
    locs.into_iter()
        .filter(|l| seen.insert((l.path.clone(), l.span.start)))
        .collect()
}

pub fn inlay_hints(index: &mut WorkspaceIndex, path: &Path, range: Span) -> Vec<InlayHint> {
    let Some((src, file_id, sf, lines)) = load_file(index, path) else {
        return Vec::new();
    };
    let off = |p| lines.byte_offset(&src, p).unwrap_or(src.len() as u32);
    let start_off = off(range.start);
    let req_range = TextRange::new(start_off.into(), off(range.end).max(start_off).into());
    let (mut hints, mut outer) = (Vec::new(), sf.syntax().preorder());

    while let Some(ev) = outer.next() {
        let WalkEvent::Enter(node) = ev else {
            continue;
        };
        if node.text_range().intersect(req_range).is_none() {
            outer.skip_subtree();
            continue;
        }
        let body = match ast::Item::cast(node) {
            Some(ast::Item::Fn(n)) => n.body().map(|b| b.syntax().clone()),
            Some(ast::Item::Const(n)) => n.body().map(|b| b.syntax().clone()),
            Some(ast::Item::Static(n)) => n.body().map(|b| b.syntax().clone()),
            _ => None,
        };
        let Some(body) = body.filter(|b| b.text_range().intersect(req_range).is_some()) else {
            continue;
        };
        let Some(res) = infer_body(index, file_id, &body) else {
            continue;
        };
        let (mut chain_lines, mut walk) = (FxHashSet::default(), body.preorder());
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
            if let Some(ip) = ast::IdentPat::cast(node.clone())
                && let Some(nr) = ip.name().map(|n| n.syntax().text_range())
                && req_range.contains_range(nr)
                && !res.resolutions.contains_key(&nr)
                && !binding_has_type_annotation(&ip)
                && let Some(label) = res.types.get(&nr).and_then(|t| format_inlay_type(index, t))
            {
                hints.push(InlayHint {
                    pos: lines.position(&src, u32::from(nr.end())),
                    label: format!(": {label}"),
                    padding_left: false,
                });
            } else if let Some(recv) = postfix_chain_receiver(&node)
                && (matches!(
                    recv,
                    ast::Expr::MethodCallExpr(_) | ast::Expr::AwaitExpr(_) | ast::Expr::TryExpr(_)
                ) || (matches!(recv, ast::Expr::CallExpr(_))
                    && node
                        .parent()
                        .is_some_and(|p| postfix_chain_receiver(&p).is_some())))
                && let rr = recv.syntax().text_range()
                && req_range.contains(rr.end())
                && let recv_end = lines.position(&src, u32::from(rr.end()))
                && recv_end.line
                    < lines
                        .position(&src, u32::from(node.text_range().end()))
                        .line
                && chain_lines.insert(recv_end.line)
                && let Some(label) = res.types.get(&rr).and_then(|t| format_inlay_type(index, t))
            {
                hints.push(InlayHint {
                    pos: recv_end,
                    label,
                    padding_left: true,
                });
            }
        }
    }

    hints.sort_by_key(|a| a.pos);
    hints
}

fn binding_has_type_annotation(ip: &ast::IdentPat) -> bool {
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

fn format_inlay_type(index: &WorkspaceIndex, ty: &Type) -> Option<String> {
    if matches!(ty, Type::Unknown | Type::InferVar(_)) {
        return None;
    }
    let s = ty.format(index).replace("{unknown}", "_");
    Some(match s.char_indices().nth(59) {
        Some((i, _)) => format!("{}…", &s[..i]),
        None => s,
    })
}

fn is_callable_kind(kind: DefKind) -> bool {
    matches!(kind, DefKind::Function | DefKind::Method | DefKind::Macro)
}

pub(crate) fn qualified_def_name(index: &WorkspaceIndex, dref: DefRef) -> String {
    let def = index.get_def(dref);
    match (index.def_container(dref), index.def_trait_name(dref)) {
        (Some(c), Some(t)) if c == t => format!("{t}::{}", def.name),
        (Some(c), Some(t)) => format!("<{c} as {t}>::{}", def.name),
        (Some(c), None) => format!("{c}::{}", def.name),
        (None, Some(t)) => format!("{t}::{}", def.name),
        (None, None) => def.name.to_string(),
    }
}

fn call_hierarchy_item(index: &WorkspaceIndex, dref: DefRef) -> CallHierarchyItem {
    let def = index.get_def(dref);
    let path = index.get_file(dref.file_id).path.clone();
    let span = index.file_text(&path).map_or(def.name_span, |src| {
        LineIndex::new(&src).span(&src, def.range)
    });
    let name = qualified_def_name(index, dref);
    let kind = if def.kind == DefKind::Method && !def.has_self {
        DefKind::Function
    } else {
        def.kind
    };
    CallHierarchyItem {
        name,
        kind,
        detail: None,
        path,
        span,
        selection_span: def.name_span,
    }
}

fn callable_defs_at(index: &mut WorkspaceIndex, path: &Path, pos: Position) -> Vec<DefRef> {
    if let Some((_, _, _, _, CursorTarget::Items { items, .. })) =
        resolve_cursor_at(index, path, pos)
    {
        let mut defs = Vec::new();
        for item in items {
            if let Some(dref) = item.as_def()
                && is_callable_kind(index.get_def(dref).kind)
                && !defs.contains(&dref)
            {
                defs.push(dref);
            }
        }
        if !defs.is_empty() {
            return defs;
        }
    }
    let Some((src, fid, sf, li)) = load_file(index, path) else {
        return Vec::new();
    };
    let Some(off) = li.byte_offset(&src, pos) else {
        return Vec::new();
    };
    let tok = sf
        .syntax()
        .token_at_offset(TextSize::from(off))
        .right_biased();
    let Some(fn_node) = tok.and_then(|t| t.parent_ancestors().find_map(ast::Fn::cast)) else {
        return Vec::new();
    };
    index
        .def_at_range(fid, fn_node.syntax().text_range(), None)
        .into_iter()
        .collect()
}

pub fn prepare_call_hierarchy(
    index: &mut WorkspaceIndex,
    path: &Path,
    pos: Position,
) -> Vec<CallHierarchyItem> {
    callable_defs_at(index, path, pos)
        .into_iter()
        .map(|dref| call_hierarchy_item(index, dref))
        .collect()
}

pub fn incoming_calls(
    index: &mut WorkspaceIndex,
    path: &Path,
    pos: Position,
    exclude_tests: bool,
) -> Vec<CallHierarchyIncomingCall> {
    // Do not fan out a concrete trait impl method `<T as Trait>::m` to unrelated sibling impls
    // `<Other as Trait>::m`; still include generic/dyn calls through `Trait::m`.
    let refs = find_references(
        index,
        path,
        pos,
        ReferenceOptions {
            include_declaration: false,
            exclude_tests,
        },
        true,
        true,
        false,
    );
    let mut file_cache: FxHashMap<PathBuf, Option<(String, FileId, SourceFile, LineIndex)>> =
        FxHashMap::default();
    let mut grouped: Vec<(DefRef, Vec<Span>)> = Vec::new();
    let mut pos_by_caller: FxHashMap<DefRef, usize> = FxHashMap::default();

    for loc in refs {
        let loaded = file_cache
            .entry(loc.path.clone())
            .or_insert_with(|| load_file(index, &loc.path));
        let Some((src, fid, sf, li)) = loaded.as_ref() else {
            continue;
        };
        let Some(off) = li.byte_offset(src, loc.span.start) else {
            continue;
        };
        let Some(tok) = identifier_token_at(sf.syntax(), off) else {
            continue;
        };
        if tok
            .parent_ancestors()
            .any(|a| a.kind() == SyntaxKind::USE_TREE)
        {
            continue;
        }
        let Some(fn_node) = tok.parent_ancestors().find_map(ast::Fn::cast) else {
            continue;
        };
        if !fn_node
            .body()
            .is_some_and(|b| b.syntax().text_range().contains_range(tok.text_range()))
        {
            continue;
        }
        let Some(caller_def) = index.def_at_range(*fid, fn_node.syntax().text_range(), None) else {
            continue;
        };
        let idx = *pos_by_caller.entry(caller_def).or_insert_with(|| {
            grouped.push((caller_def, Vec::new()));
            grouped.len() - 1
        });
        let ranges = &mut grouped[idx].1;
        if !ranges.contains(&loc.span) {
            ranges.push(loc.span);
        }
    }

    grouped
        .into_iter()
        .map(|(caller_def, mut from_ranges)| {
            from_ranges.sort_by_key(|s| s.start);
            CallHierarchyIncomingCall {
                from: call_hierarchy_item(index, caller_def),
                from_ranges,
            }
        })
        .collect()
}

pub fn outgoing_calls(
    index: &mut WorkspaceIndex,
    path: &Path,
    pos: Position,
) -> Vec<CallHierarchyOutgoingCall> {
    let Some(&dref) = callable_defs_at(index, path, pos).first() else {
        return Vec::new();
    };
    let fid = dref.file_id;
    let fpath = index.get_file(fid).path.clone();
    let Some(src) = index.file_text(&fpath) else {
        return Vec::new();
    };
    let sf = index.file_syntax_with_text(fid, &src);
    let li = LineIndex::new(&src);
    let def_range = index.get_def(dref).range;
    let Some(fn_node) = sf
        .syntax()
        .covering_element(def_range)
        .ancestors()
        .find_map(ast::Fn::cast)
    else {
        return Vec::new();
    };
    let Some(body) = fn_node.body() else {
        return Vec::new();
    };

    let mut body_cache = BodyTypeCache::default();
    let mut grouped: Vec<(DefRef, Vec<Span>)> = Vec::new();
    let mut pos_by_callee: FxHashMap<DefRef, usize> = FxHashMap::default();
    let mut record = |callee: DefRef, range: TextRange| {
        let span = li.span(&src, range);
        let idx = *pos_by_callee.entry(callee).or_insert_with(|| {
            grouped.push((callee, Vec::new()));
            grouped.len() - 1
        });
        let ranges = &mut grouped[idx].1;
        if !ranges.contains(&span) {
            ranges.push(span);
        }
    };

    let mut walk = body.syntax().preorder();
    while let Some(event) = walk.next() {
        let WalkEvent::Enter(node) = event else {
            continue;
        };
        if node.kind() != SyntaxKind::MACRO_CALL && ast::Item::can_cast(node.kind()) {
            walk.skip_subtree();
            continue;
        }
        let tok = match node.kind() {
            SyntaxKind::METHOD_CALL_EXPR => {
                ast::MethodCallExpr::cast(node.clone()).and_then(|mc| mc.name_ref()?.ident_token())
            }
            SyntaxKind::PATH_EXPR => ast::PathExpr::cast(node.clone())
                .and_then(|pe| pe.path()?.segment()?.name_ref()?.ident_token()),
            SyntaxKind::MACRO_CALL => {
                if let Some(mc) = ast::MacroCall::cast(node.clone()) {
                    if let Some(tt) = mc.token_tree()
                        && let Some(infer) = infer_body_cached(index, fid, &node, &mut body_cache)
                    {
                        let tt_range = tt.syntax().text_range();
                        let mut nested: Vec<_> = infer
                            .resolutions
                            .iter()
                            .filter_map(|(&r, item)| {
                                let callee = item.as_def()?;
                                (tt_range.contains_range(r)
                                    && is_callable_kind(index.get_def(callee).kind))
                                .then_some((r, callee))
                            })
                            .collect();
                        nested.sort_by_key(|(r, _)| r.start());
                        for (r, callee) in nested {
                            record(callee, r);
                        }
                    }
                    mc.path()
                        .and_then(|p| p.segment()?.name_ref()?.ident_token())
                } else {
                    None
                }
            }
            _ => None,
        };
        let Some(tok) = tok else {
            continue;
        };
        if let Some(CursorTarget::Items { items, .. }) =
            resolve_cursor(index, fid, &tok, &mut body_cache)
        {
            for item in items {
                if let Some(callee) = item.as_def()
                    && is_callable_kind(index.get_def(callee).kind)
                {
                    record(callee, tok.text_range());
                    break;
                }
            }
        }
    }

    grouped
        .into_iter()
        .map(|(callee, mut from_ranges)| {
            from_ranges.sort_by_key(|s| s.start);
            CallHierarchyOutgoingCall {
                to: call_hierarchy_item(index, callee),
                from_ranges,
            }
        })
        .collect()
}

#[cfg(test)]
#[path = "query_tests.rs"]
mod tests;
