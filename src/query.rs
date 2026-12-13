use std::path::{Path, PathBuf};

use ra_ap_syntax::ast::{self, HasName};
use ra_ap_syntax::{
    AstNode, Edition, SourceFile, SyntaxKind, SyntaxNode, SyntaxToken, TextRange, TextSize,
};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::index::{DefRef, FileId, ModId, RefCacheEntry, WorkspaceIndex};
use crate::parse::{
    DefKind, LineIndex, Pos, Span, TypeHead, clean_ident, extract_path_attr,
    find_ident_occurrences, path_segments,
};
use crate::resolve::{Namespace, ResolvedItem, module_locations, resolve_path};
use crate::ty::{
    InferResult, LoweringCtx, Ty, UnifyTable, const_or_static_type, field_type, fn_signature,
    infer_body, lower_ast_type, lower_syntax_type,
};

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
pub struct WorkspaceSymbolItem {
    pub name: String,
    pub kind: DefKind,
    pub container: Option<String>,
    pub path: PathBuf,
    pub span: Span,
}

#[derive(Debug, Clone)]
enum CursorResolution {
    Items(Vec<ResolvedItem>),
    LocalBinding { range: TextRange, ty: Ty },
    ModDecl { name: String, path_attr: Option<String> },
    OnDef(DefRef),
}

pub fn definition(index: &mut WorkspaceIndex, path: &Path, pos: Pos) -> Vec<Location> {
    let Some((src, file_id)) = load_active(index, path) else {
        return Vec::new();
    };
    let parsed = SourceFile::parse(&src, Edition::CURRENT);
    let line_index = LineIndex::new(&src);
    let Some(offset) = line_index.byte_offset(&src, pos) else {
        return Vec::new();
    };
    let Some(token) = find_ident_token(&parsed.syntax_node(), TextSize::from(offset)) else {
        return Vec::new();
    };

    let Some(res) = resolve_cursor(index, file_id, &token, &src, &line_index) else {
        return Vec::new();
    };

    match res {
        CursorResolution::ModDecl { name, path_attr } => {
            resolve_mod_decl(index, path, &name, path_attr.as_deref())
        }
        CursorResolution::LocalBinding { range, .. } => vec![Location {
            path: path.to_path_buf(),
            span: line_index.span(&src, range),
        }],
        CursorResolution::Items(items) => resolved_items_to_locations(index, &items),
        CursorResolution::OnDef(dref) => {
            // On a method inside `impl Trait for Type`, jumping to definition goes to the trait method.
            let def = index.get_def(dref);
            if def.kind == DefKind::Method
                && let Some(impl_idx) = def.impl_idx
            {
                let iref = crate::index::ImplRef {
                    file_id: dref.file_id,
                    impl_idx,
                };
                if let Some(trait_st) = index.get_impl(iref).trait_ty.clone() {
                    let imp_mod = index.impl_mod_id(iref);
                    let mname = def.name.clone();
                    let mut table = UnifyTable::new();
                    let ctx = LoweringCtx::new(imp_mod);
                    if let Some(tb) =
                        crate::ty::lower::lower_trait_bound(index, &mut table, &ctx, &trait_st, 0)
                        && let Some(children) = index.children_by_parent.get(&tb.trait_def)
                    {
                        let locs: Vec<Location> = children
                            .iter()
                            .copied()
                            .filter(|&c| index.get_def(c).name == mname)
                            .map(|c| def_location(index, c))
                            .collect();
                        if !locs.is_empty() {
                            return locs;
                        }
                    }
                }
            }
            Vec::new()
        }
    }
}

pub fn declaration(index: &mut WorkspaceIndex, path: &Path, pos: Pos) -> Vec<Location> {
    definition(index, path, pos)
}

pub fn type_definition(index: &mut WorkspaceIndex, path: &Path, pos: Pos) -> Vec<Location> {
    let Some((src, file_id)) = load_active(index, path) else {
        return Vec::new();
    };
    let parsed = SourceFile::parse(&src, Edition::CURRENT);
    let line_index = LineIndex::new(&src);
    let Some(offset) = line_index.byte_offset(&src, pos) else {
        return Vec::new();
    };
    let Some(token) = find_ident_token(&parsed.syntax_node(), TextSize::from(offset)) else {
        return Vec::new();
    };

    if let Some(ty) = cursor_type(index, file_id, &token)
        && let Some(def) = ty.primary_def()
    {
        return vec![def_location(index, def)];
    }

    // Fallback: resolve the symbol under cursor and map its type/definition.
    let Some(res) = resolve_cursor(index, file_id, &token, &src, &line_index) else {
        return Vec::new();
    };
    let dref = match res {
        CursorResolution::Items(items) => items.into_iter().find_map(|r| match r {
            ResolvedItem::Def(d) => Some(d),
            _ => None,
        }),
        CursorResolution::OnDef(d) => Some(d),
        CursorResolution::LocalBinding { ty, .. } => {
            return ty
                .primary_def()
                .map(|d| vec![def_location(index, d)])
                .unwrap_or_default();
        }
        CursorResolution::ModDecl { .. } => None,
    };
    let Some(dref) = dref else {
        return Vec::new();
    };

    let kind = index.get_def(dref).kind;
    let mut table = UnifyTable::new();
    match kind {
        DefKind::Struct | DefKind::Enum | DefKind::Union | DefKind::Trait => {
            vec![def_location(index, dref)]
        }
        DefKind::TypeAlias => {
            if let Some(rhs) = index.get_def(dref).return_type.clone() {
                let ctx = LoweringCtx::new(index.def_mod_id(dref));
                let ty = lower_syntax_type(index, &mut table, &ctx, &rhs, 0);
                if let Some(target) = ty.primary_def() {
                    return vec![def_location(index, target)];
                }
            }
            vec![def_location(index, dref)]
        }
        DefKind::Field => {
            if let Some(pidx) = index.get_def(dref).parent_def {
                let parent = DefRef {
                    file_id: dref.file_id,
                    def_idx: pidx,
                };
                let ty = field_type(index, &mut table, parent, &[], dref);
                if let Some(target) = ty.primary_def() {
                    return vec![def_location(index, target)];
                }
            }
            Vec::new()
        }
        DefKind::Const | DefKind::Static => {
            let ty = const_or_static_type(index, &mut table, dref);
            ty.primary_def()
                .map(|d| vec![def_location(index, d)])
                .unwrap_or_default()
        }
        DefKind::Function | DefKind::Method => {
            let sig = fn_signature(index, &mut table, dref, None, None, None, &[]);
            sig.ret
                .primary_def()
                .map(|d| vec![def_location(index, d)])
                .unwrap_or_default()
        }
        _ => Vec::new(),
    }
}

pub fn implementation(index: &mut WorkspaceIndex, path: &Path, pos: Pos) -> Vec<Location> {
    let Some((src, file_id)) = load_active(index, path) else {
        return Vec::new();
    };
    let parsed = SourceFile::parse(&src, Edition::CURRENT);
    let line_index = LineIndex::new(&src);
    let Some(offset) = line_index.byte_offset(&src, pos) else {
        return Vec::new();
    };
    let Some(token) = find_ident_token(&parsed.syntax_node(), TextSize::from(offset)) else {
        return Vec::new();
    };

    let Some(res) = resolve_cursor(index, file_id, &token, &src, &line_index) else {
        return Vec::new();
    };

    let target_def = match res {
        CursorResolution::Items(items) => items.into_iter().find_map(|r| match r {
            ResolvedItem::Def(d) => Some(d),
            _ => None,
        }),
        CursorResolution::OnDef(d) => Some(d),
        CursorResolution::LocalBinding { ty, .. } => ty.primary_def(),
        CursorResolution::ModDecl { .. } => None,
    };
    let Some(target_def) = target_def else {
        return Vec::new();
    };

    let def = index.get_def(target_def).clone();
    match def.kind {
        DefKind::Trait => impls_of_trait(index, target_def, None),
        DefKind::Method => {
            if let Some(pidx) = def.parent_def {
                let parent = DefRef {
                    file_id: target_def.file_id,
                    def_idx: pidx,
                };
                if index.get_def(parent).kind == DefKind::Trait {
                    return impls_of_trait(index, parent, Some(&def.name));
                }
            }
            Vec::new()
        }
        DefKind::Struct | DefKind::Enum | DefKind::Union => impls_for_adt(index, target_def),
        _ => Vec::new(),
    }
}

pub fn hover(index: &mut WorkspaceIndex, path: &Path, pos: Pos) -> Option<HoverInfo> {
    let (src, file_id) = load_active(index, path)?;
    let parsed = SourceFile::parse(&src, Edition::CURRENT);
    let line_index = LineIndex::new(&src);
    let offset = line_index.byte_offset(&src, pos)?;
    let token = find_ident_token(&parsed.syntax_node(), TextSize::from(offset))?;
    let span = line_index.span(&src, token.text_range());

    let res = resolve_cursor(index, file_id, &token, &src, &line_index)?;
    match res {
        CursorResolution::LocalBinding { ty, .. } => {
            let name = clean_ident(token.text());
            let formatted = ty.format(index);
            Some(HoverInfo {
                markdown: format!("```rust\nlet {name}: {formatted}\n```"),
                span: Some(span),
            })
        }
        CursorResolution::Items(items) => {
            let dref = items.into_iter().find_map(|r| match r {
                ResolvedItem::Def(d) => Some(d),
                _ => None,
            })?;
            Some(format_def_hover(index, dref, Some(span)))
        }
        CursorResolution::OnDef(dref) => Some(format_def_hover(index, dref, Some(span))),
        CursorResolution::ModDecl { name, .. } => Some(HoverInfo {
            markdown: format!("```rust\nmod {name}\n```"),
            span: Some(span),
        }),
    }
}

fn format_def_hover(index: &WorkspaceIndex, dref: DefRef, span: Option<Span>) -> HoverInfo {
    let def = index.get_def(dref);
    let mut md = String::new();
    if let Some(container) = &def.container {
        if let Some(tr) = &def.trait_name {
            md.push_str(&format!("`impl {tr} for {container}`\n\n"));
        } else {
            md.push_str(&format!("`{container}`\n\n"));
        }
    }
    md.push_str("```rust\n");
    md.push_str(&def.signature);
    md.push_str("\n```");
    if let Some(doc) = &def.doc {
        md.push_str("\n\n---\n\n");
        md.push_str(doc);
    }
    HoverInfo { markdown: md, span }
}

type BodyCache = FxHashMap<TextRange, Option<InferResult>>;

fn enclosing_body_range(node: &SyntaxNode) -> Option<TextRange> {
    for anc in node.ancestors() {
        if matches!(
            anc.kind(),
            SyntaxKind::FN | SyntaxKind::CONST | SyntaxKind::STATIC
        ) {
            return Some(anc.text_range());
        }
    }
    None
}

fn infer_body_cached<'a>(
    index: &mut WorkspaceIndex,
    file_id: FileId,
    node: &SyntaxNode,
    cache: &'a mut BodyCache,
) -> Option<&'a InferResult> {
    let key = enclosing_body_range(node)?;
    if !cache.contains_key(&key) {
        let res = infer_body(index, file_id, node);
        cache.insert(key, res);
    }
    cache.get(&key).and_then(|o| o.as_ref())
}

fn resolve_cursor(
    index: &mut WorkspaceIndex,
    file_id: FileId,
    token: &SyntaxToken,
    src: &str,
    line_index: &LineIndex,
) -> Option<CursorResolution> {
    let mut cache = BodyCache::default();
    resolve_cursor_cached(index, file_id, token, src, line_index, &mut cache)
}

fn resolve_cursor_cached(
    index: &mut WorkspaceIndex,
    file_id: FileId,
    token: &SyntaxToken,
    src: &str,
    line_index: &LineIndex,
    body_cache: &mut BodyCache,
) -> Option<CursorResolution> {
    let parent = token.parent()?;

    // 1. External module declaration: `mod foo;`
    if parent.kind() == SyntaxKind::NAME
        && let Some(m) = parent.parent().and_then(ast::Module::cast)
        && m.item_list().is_none()
        && let Some(name) = m.name()
    {
        return Some(CursorResolution::ModDecl {
            name: clean_ident(&name.text()),
            path_attr: extract_path_attr(&m),
        });
    }

    // 1b. Cursor on `&self` / `self` parameter in a method signature.
    if token.kind() == SyntaxKind::SELF_KW
        && let Some(sp) = ast::SelfParam::cast(parent.clone())
            .or_else(|| parent.parent().and_then(ast::SelfParam::cast))
    {
        let range = sp
            .name()
            .map(|n| n.syntax().text_range())
            .unwrap_or_else(|| sp.syntax().text_range());
        let ty = infer_body_cached(index, file_id, &parent, body_cache)
            .and_then(|res| res.local_types.get(&range).cloned())
            .unwrap_or(Ty::Unknown);
        return Some(CursorResolution::LocalBinding { range, ty });
    }

    // 2. Cursor directly on a local binding pattern (`let x = ...` or `fn f(x: T)`),
    //    or on a const/unit-variant pattern in a `match` arm (`VINT_MODE =>`).
    if parent.kind() == SyntaxKind::NAME
        && parent
            .parent()
            .is_some_and(|p| p.kind() == SyntaxKind::IDENT_PAT)
    {
        let range = parent.text_range();
        if let Some(infer) = infer_body_cached(index, file_id, &parent, body_cache) {
            if let Some(item) = infer.path_resolutions.get(&range) {
                return Some(CursorResolution::Items(vec![item.clone()]));
            }
            let ty = infer.local_types.get(&range).cloned().unwrap_or(Ty::Unknown);
            return Some(CursorResolution::LocalBinding { range, ty });
        }
        return Some(CursorResolution::LocalBinding {
            range,
            ty: Ty::Unknown,
        });
    }

    // 2b. Cursor on an identifier inside a macro call's `TokenTree` (e.g. `println!`, `assert!`, `vec!`).
    if parent.kind() == SyntaxKind::TOKEN_TREE
        && parent.ancestors().any(|n| n.kind() == SyntaxKind::MACRO_CALL)
    {
        let tr = token.text_range();
        if let Some(infer) = infer_body_cached(index, file_id, &parent, body_cache) {
            if let Some(&dref) = infer.method_resolutions.get(&tr) {
                return Some(CursorResolution::Items(vec![ResolvedItem::Def(dref)]));
            }
            if let Some(&dref) = infer.field_resolutions.get(&tr) {
                return Some(CursorResolution::Items(vec![ResolvedItem::Def(dref)]));
            }
            if let Some(&def_range) = infer.local_defs.get(&tr) {
                let ty = infer
                    .local_types
                    .get(&def_range)
                    .cloned()
                    .unwrap_or(Ty::Unknown);
                return Some(CursorResolution::LocalBinding {
                    range: def_range,
                    ty,
                });
            }
            if let Some(item) = infer.path_resolutions.get(&tr) {
                return Some(CursorResolution::Items(vec![item.clone()]));
            }
            // Multi-segment path inside a macro (e.g. `Foo::bar`): match path ending at `tr.end()`.
            if let Some((_, item)) = infer
                .path_resolutions
                .iter()
                .filter(|(r, _)| r.contains_range(tr) && r.end() == tr.end())
                .min_by_key(|(r, _)| r.len())
            {
                return Some(CursorResolution::Items(vec![item.clone()]));
            }
        }
        return None;
    }

    // 3. Cursor directly on an indexed item declaration (`struct Foo`, `fn bar`, `trait Baz`).
    if parent.kind() == SyntaxKind::NAME
        && let Some(dref) = find_def_at_span(index, file_id, line_index.span(src, parent.text_range()))
    {
        return Some(CursorResolution::OnDef(dref));
    }

    let mod_id = enclosing_mod_id(index, file_id, &parent);

    // 4. Cursor inside a `use` statement path.
    if let Some(use_tree) = parent.ancestors().find_map(ast::UseTree::cast) {
        if let Some((segs, cursor_idx)) = use_tree_path_at_token(&use_tree, token) {
            let prefix = &segs[..=cursor_idx];
            let ns = if cursor_idx + 1 < segs.len() {
                Namespace::Type
            } else {
                Namespace::Any
            };
            let hits = resolve_path(index, &mod_id, prefix, ns);
            if !hits.is_empty() {
                return Some(CursorResolution::Items(hits));
            }
            // Rust 2015 crate-root-relative fallback for nested modules.
            if !mod_id.path.is_empty()
                && !matches!(
                    prefix.first().map(String::as_str),
                    Some("crate" | "self" | "super")
                )
            {
                let root = ModId::crate_root(mod_id.crate_id);
                let hits = resolve_path(index, &root, prefix, ns);
                if !hits.is_empty() {
                    return Some(CursorResolution::Items(hits));
                }
            }
            return None;
        }
    }

    // 5. Cursor on a `MethodCallExpr` method name (`recv.foo()`).
    if parent.kind() == SyntaxKind::NAME_REF
        && let Some(mc) = parent.parent().and_then(ast::MethodCallExpr::cast)
        && mc
            .name_ref()
            .is_some_and(|nr| nr.syntax().text_range() == parent.text_range())
    {
        let infer = infer_body_cached(index, file_id, &parent, body_cache)?;
        if let Some(&dref) = infer.method_resolutions.get(&parent.text_range()) {
            return Some(CursorResolution::Items(vec![ResolvedItem::Def(dref)]));
        }
        return None;
    }

    // 6. Cursor on a `FieldExpr` field name (`recv.field`).
    if parent.kind() == SyntaxKind::NAME_REF
        && let Some(fe) = parent.parent().and_then(ast::FieldExpr::cast)
        && fe
            .name_ref()
            .is_some_and(|nr| nr.syntax().text_range() == parent.text_range())
    {
        let infer = infer_body_cached(index, file_id, &parent, body_cache)?;
        if let Some(&dref) = infer.field_resolutions.get(&parent.text_range()) {
            return Some(CursorResolution::Items(vec![ResolvedItem::Def(dref)]));
        }
        return None;
    }

    // 7. Cursor on a struct literal or struct pattern field name (`Foo { bar: 1 }`).
    if parent.kind() == SyntaxKind::NAME_REF
        && parent
            .parent()
            .is_some_and(|p| matches!(p.kind(), SyntaxKind::RECORD_EXPR_FIELD | SyntaxKind::RECORD_PAT_FIELD))
    {
        let infer = infer_body_cached(index, file_id, &parent, body_cache)?;
        if let Some(&dref) = infer.field_resolutions.get(&parent.text_range()) {
            return Some(CursorResolution::Items(vec![ResolvedItem::Def(dref)]));
        }
        return None;
    }

    // 8. Cursor on a `Path` (type path, value path, macro path, `Self`, `self`, local var).
    if let Some(full_path) = outermost_path(&parent) {
        let segs = path_segments(&full_path);
        if segs.is_empty() {
            return None;
        }
        let cursor_idx = cursor_segment_index(&full_path, token).unwrap_or(segs.len() - 1);
        let is_last = cursor_idx + 1 == segs.len();

        // Check `self` / `Self` keyword.
        if segs[cursor_idx] == "Self" {
            return resolve_self_keyword(index, file_id, &parent);
        }
        if segs.len() == 1 && segs[0] == "self" {
            if let Some(infer) = infer_body_cached(index, file_id, &parent, body_cache)
                && let Some(pe) = full_path.syntax().parent().and_then(ast::PathExpr::cast)
                && let Some(&def_range) = infer.local_defs.get(&pe.syntax().text_range())
            {
                let ty = infer
                    .local_types
                    .get(&def_range)
                    .cloned()
                    .unwrap_or(Ty::Unknown);
                return Some(CursorResolution::LocalBinding {
                    range: def_range,
                    ty,
                });
            }
        }

        // Macro call `foo!(...)`.
        if is_last
            && full_path
                .syntax()
                .parent()
                .is_some_and(|p| p.kind() == SyntaxKind::MACRO_CALL)
        {
            let hits = resolve_path(index, &mod_id, &segs, Namespace::Macro);
            return (!hits.is_empty()).then_some(CursorResolution::Items(hits));
        }

        // Expression or pattern path inside a body: consult `infer_body` first for locals,
        // `Self::...`, `T::...`, enum variants, and associated functions.
        if is_last
            && let Some(infer) = infer_body_cached(index, file_id, &parent, body_cache)
        {
            if let Some(pe) = full_path.syntax().parent().and_then(ast::PathExpr::cast) {
                let pe_range = pe.syntax().text_range();
                if let Some(&def_range) = infer.local_defs.get(&pe_range) {
                    let ty = infer
                        .local_types
                        .get(&def_range)
                        .cloned()
                        .unwrap_or(Ty::Unknown);
                    return Some(CursorResolution::LocalBinding {
                        range: def_range,
                        ty,
                    });
                }
                if let Some(item) = infer.path_resolutions.get(&pe_range) {
                    return Some(CursorResolution::Items(vec![item.clone()]));
                }
            }
            if let Some(item) = infer.path_resolutions.get(&full_path.syntax().text_range()) {
                return Some(CursorResolution::Items(vec![item.clone()]));
            }
        }

        // General path resolution (prefix if cursor is on an intermediate segment).
        let prefix = &segs[..=cursor_idx];
        let is_type_pos = full_path
            .syntax()
            .parent()
            .is_some_and(|p| matches!(p.kind(), SyntaxKind::PATH_TYPE | SyntaxKind::RECORD_EXPR | SyntaxKind::RECORD_PAT));
        let ns = if !is_last || is_type_pos {
            Namespace::Type
        } else {
            Namespace::Any
        };
        let hits = resolve_path(index, &mod_id, prefix, ns);
        if !hits.is_empty() {
            return Some(CursorResolution::Items(hits));
        }
    }

    None
}

fn resolve_self_keyword(
    index: &mut WorkspaceIndex,
    file_id: FileId,
    node: &SyntaxNode,
) -> Option<CursorResolution> {
    let mod_id = enclosing_mod_id(index, file_id, node);
    for anc in node.ancestors() {
        if let Some(imp) = ast::Impl::cast(anc.clone())
            && let Some(sty) = imp.self_ty()
        {
            let mut table = UnifyTable::new();
            let ctx = LoweringCtx::new(mod_id);
            let ty = lower_ast_type(index, &mut table, &ctx, &sty);
            if let Some(dref) = ty.primary_def() {
                return Some(CursorResolution::Items(vec![ResolvedItem::Def(dref)]));
            }
            return None;
        }
        if let Some(tr) = ast::Trait::cast(anc)
            && let Some(name) = tr.name()
        {
            let hits = resolve_path(index, &mod_id, &[clean_ident(&name.text())], Namespace::Type);
            return (!hits.is_empty()).then_some(CursorResolution::Items(hits));
        }
    }
    None
}

fn cursor_type(index: &mut WorkspaceIndex, file_id: FileId, token: &SyntaxToken) -> Option<Ty> {
    let parent = token.parent()?;
    let infer: InferResult = infer_body(index, file_id, &parent)?;

    // Local binding `let x = ...` or param `x: T`.
    if parent.kind() == SyntaxKind::NAME
        && let Some(ty) = infer.local_types.get(&parent.text_range())
        && !ty.is_unknown()
    {
        return Some(ty.clone());
    }

    // Walk up from token to nearest typed `Expr` or `Pat`.
    for anc in parent.ancestors() {
        let range = anc.text_range();
        if let Some(ty) = infer.expr_types.get(&range)
            && !ty.is_unknown()
        {
            return Some(ty.clone());
        }
        if let Some(ty) = infer.pat_types.get(&range)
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

fn impls_of_trait(
    index: &mut WorkspaceIndex,
    trait_def: DefRef,
    method_name: Option<&str>,
) -> Vec<Location> {
    let trait_name = index.get_def(trait_def).name.clone();
    let impl_refs = index
        .impls_by_trait
        .get(&trait_name)
        .cloned()
        .unwrap_or_default();
    let mut locs = Vec::new();
    let mut table = UnifyTable::new();

    for iref in impl_refs {
        let Some(trait_st) = index.get_impl(iref).trait_ty.clone() else {
            continue;
        };
        let ctx = LoweringCtx::new(index.impl_mod_id(iref));
        let Some(tb) = crate::ty::lower::lower_trait_bound(index, &mut table, &ctx, &trait_st, 0)
        else {
            continue;
        };
        if tb.trait_def != trait_def {
            continue;
        }
        if let Some(mname) = method_name {
            let items = index.get_impl(iref).items.clone();
            for idx in items {
                let mref = DefRef {
                    file_id: iref.file_id,
                    def_idx: idx,
                };
                if index.get_def(mref).name == mname {
                    locs.push(def_location(index, mref));
                }
            }
        } else {
            let file = index.get_file(iref.file_id);
            locs.push(Location {
                path: file.path.clone(),
                span: index.get_impl(iref).header_span,
            });
        }
    }
    dedup_locations(locs)
}

fn impls_for_adt(index: &mut WorkspaceIndex, adt_def: DefRef) -> Vec<Location> {
    let adt_name = index.get_def(adt_def).name.clone();
    let impl_refs = index
        .impls_by_head
        .get(&TypeHead::Named(adt_name))
        .cloned()
        .unwrap_or_default();
    let mut locs = Vec::new();
    let mut table = UnifyTable::new();

    for iref in impl_refs {
        let self_st = index.get_impl(iref).self_ty.clone();
        let ctx = LoweringCtx::new(index.impl_mod_id(iref));
        let ty = lower_syntax_type(index, &mut table, &ctx, &self_st, 0);
        if ty.primary_def() == Some(adt_def) {
            let file = index.get_file(iref.file_id);
            locs.push(Location {
                path: file.path.clone(),
                span: index.get_impl(iref).header_span,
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
        matches!(self, RefTarget::Defs(set) if set.contains(&d))
    }

    fn matches_item(&self, item: &ResolvedItem) -> bool {
        match (self, item) {
            (RefTarget::Defs(set), ResolvedItem::Def(d)) => set.contains(d),
            (RefTarget::Module(m), ResolvedItem::Module(im)) => m == im,
            _ => false,
        }
    }

    fn is_member(&self, index: &WorkspaceIndex) -> bool {
        let RefTarget::Defs(set) = self else {
            return false;
        };
        set.iter().any(|&d| {
            matches!(
                index.get_def(d).kind,
                DefKind::Method | DefKind::Field | DefKind::Variant
            )
        })
    }
}

fn expand_trait_method_targets(index: &mut WorkspaceIndex, defs: &mut FxHashSet<DefRef>) {
    let initial: Vec<DefRef> = defs.iter().copied().collect();
    for dref in initial {
        let def = index.get_def(dref).clone();
        if def.kind != DefKind::Method {
            continue;
        }
        if let Some(pidx) = def.parent_def {
            let parent = DefRef {
                file_id: dref.file_id,
                def_idx: pidx,
            };
            if index.get_def(parent).kind == DefKind::Trait {
                for mref in trait_impl_methods(index, parent, &def.name) {
                    defs.insert(mref);
                }
            }
        }
    }
}

fn trait_impl_methods(
    index: &mut WorkspaceIndex,
    trait_def: DefRef,
    method_name: &str,
) -> Vec<DefRef> {
    let trait_name = index.get_def(trait_def).name.clone();
    let impl_refs = index
        .impls_by_trait
        .get(&trait_name)
        .cloned()
        .unwrap_or_default();
    let mut out = Vec::new();
    let mut table = UnifyTable::new();
    for iref in impl_refs {
        let Some(trait_st) = index.get_impl(iref).trait_ty.clone() else {
            continue;
        };
        let ctx = LoweringCtx::new(index.impl_mod_id(iref));
        let Some(tb) = crate::ty::lower::lower_trait_bound(index, &mut table, &ctx, &trait_st, 0)
        else {
            continue;
        };
        if tb.trait_def != trait_def {
            continue;
        }
        let items = index.get_impl(iref).items.clone();
        for idx in items {
            let mref = DefRef {
                file_id: iref.file_id,
                def_idx: idx,
            };
            if index.get_def(mref).name == method_name {
                out.push(mref);
            }
        }
    }
    out
}

fn file_can_reference_target(index: &WorkspaceIndex, fid: FileId, target: &RefTarget) -> bool {
    let RefTarget::Defs(defs) = target else {
        return true;
    };
    if defs.is_empty() {
        return true;
    }
    let file = index.get_file(fid);
    for &dref in defs {
        let def = index.get_def(dref);
        if def.is_pub || def.kind == DefKind::Variant {
            return true;
        }
        let target_mod = index.def_mod_id(dref);
        if file.crate_id != target_mod.crate_id {
            continue;
        }
        if def.parent_def.is_none() && def.impl_idx.is_none() {
            if fid == dref.file_id || file.mod_path.starts_with(&target_mod.path) {
                return true;
            }
            continue;
        }
        return true;
    }
    false
}

fn macro_token_matches(
    index: &mut WorkspaceIndex,
    fid: FileId,
    token: &SyntaxToken,
    name: &str,
    target: &RefTarget,
) -> bool {
    let in_macro = token
        .parent_ancestors()
        .any(|n| n.kind() == SyntaxKind::MACRO_CALL);
    if !in_macro || target.is_member(index) {
        return false;
    }
    let Some(parent) = token.parent() else {
        return false;
    };
    let mod_id = enclosing_mod_id(index, fid, &parent);
    let hits = resolve_path(index, &mod_id, &[name.to_string()], Namespace::Any);
    hits.iter().any(|it| target.matches_item(it))
}

pub fn references(
    index: &mut WorkspaceIndex,
    path: &Path,
    pos: Pos,
    include_declaration: bool,
) -> Vec<Location> {
    let Some((src, cur_fid)) = load_active(index, path) else {
        return Vec::new();
    };
    let parsed = SourceFile::parse(&src, Edition::CURRENT);
    let line_index = LineIndex::new(&src);
    let Some(offset) = line_index.byte_offset(&src, pos) else {
        return Vec::new();
    };
    let Some(token) = find_ident_token(&parsed.syntax_node(), TextSize::from(offset)) else {
        return Vec::new();
    };
    let name = clean_ident(token.text());
    if name.is_empty() {
        return Vec::new();
    }
    let cur_span = line_index.span(&src, token.text_range());

    let mut cur_body_cache = BodyCache::default();
    let cursor_res =
        resolve_cursor_cached(index, cur_fid, &token, &src, &line_index, &mut cur_body_cache);

    // 1. Local variables and parameters: exact binding + uses (respecting shadowing).
    if let Some(CursorResolution::LocalBinding {
        range: target_def_range,
        ..
    }) = cursor_res
    {
        let mut locs = Vec::new();
        if include_declaration {
            locs.push(Location {
                path: path.to_path_buf(),
                span: line_index.span(&src, target_def_range),
            });
        }
        if let Some(parent) = token.parent()
            && let Some(infer) = infer_body_cached(index, cur_fid, &parent, &mut cur_body_cache)
        {
            for (&use_range, &def_range) in &infer.local_defs {
                if def_range == target_def_range {
                    locs.push(Location {
                        path: path.to_path_buf(),
                        span: line_index.span(&src, use_range),
                    });
                }
            }
        }
        locs.sort_by_key(|l| l.span.start);
        return dedup_locations(locs);
    }

    // 2. Semantic target for item / module references.
    let target: Option<RefTarget> = match cursor_res {
        Some(CursorResolution::OnDef(dref)) => {
            let mut set = FxHashSet::default();
            set.insert(dref);
            expand_trait_method_targets(index, &mut set);
            Some(RefTarget::Defs(set))
        }
        Some(CursorResolution::Items(items)) => {
            let mut defs = FxHashSet::default();
            let mut mod_hit = None;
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
        Some(CursorResolution::ModDecl { name: mname, .. }) => token.parent().map(|p| {
            let mut m = enclosing_mod_id(index, cur_fid, &p);
            m.path.push(mname);
            RefTarget::Module(m)
        }),
        Some(CursorResolution::LocalBinding { .. }) => unreachable!(),
        None => None,
    };

    let cur_crate = index.get_file(cur_fid).crate_id;
    let cur_is_external = index.get_file(cur_fid).is_external;
    let ext_scope = cur_is_external.then_some(cur_crate).flatten();

    let cache_pos = index
        .refs_cache
        .iter()
        .position(|c| c.name == name && c.external_crate == ext_scope);

    let mut entry = if let Some(idx) = cache_pos {
        index.refs_cache.remove(idx)
    } else {
        RefCacheEntry {
            name: name.clone(),
            external_crate: ext_scope,
            by_file: FxHashMap::default(),
            scanned_files: FxHashSet::default(),
        }
    };

    let to_scan: Vec<FileId> = index
        .files
        .iter()
        .enumerate()
        .filter_map(|(i, f)| {
            let fid = FileId(i as u32);
            let eligible = !f.is_external || (cur_is_external && f.crate_id == cur_crate);
            if eligible && !entry.scanned_files.contains(&fid) {
                Some(fid)
            } else {
                None
            }
        })
        .collect();

    if !to_scan.is_empty() {
        let scanned: Vec<(FileId, Vec<Span>)> = to_scan
            .par_iter()
            .map(|&fid| {
                let f = index.get_file(fid);
                let text = index
                    .open_buffers
                    .get(&f.path)
                    .cloned()
                    .or_else(|| std::fs::read_to_string(&f.path).ok());
                let spans = text
                    .map(|t| find_ident_occurrences(&t, &name))
                    .unwrap_or_default();
                (fid, spans)
            })
            .collect();

        for (fid, spans) in scanned {
            entry.scanned_files.insert(fid);
            if !spans.is_empty() {
                entry.by_file.insert(fid, spans);
            }
        }
    }

    let candidates: Vec<(FileId, PathBuf, i32, Vec<Span>)> = entry
        .by_file
        .iter()
        .filter_map(|(&fid, spans)| {
            if let Some(ref tgt) = target
                && !file_can_reference_target(index, fid, tgt)
            {
                return None;
            }
            let f = index.get_file(fid);
            let is_cur_file = f.path == path;
            let same_crate = cur_crate.is_some() && f.crate_id == cur_crate;
            let rank = if is_cur_file {
                0
            } else if same_crate {
                1
            } else {
                2
            };
            Some((fid, f.path.clone(), rank, spans.clone()))
        })
        .collect();

    index.refs_cache.push(entry);
    if index.refs_cache.len() > 16 {
        index.refs_cache.remove(0);
    }

    let mut results: Vec<(i32, Location)> = Vec::new();
    for (fid, fpath, rank, spans) in candidates {
        let Some(ref tgt) = target else {
            let is_cur_file = fpath == path;
            for span in spans {
                if include_declaration || !(is_cur_file && span == cur_span) {
                    results.push((rank, Location { path: fpath.clone(), span }));
                }
            }
            continue;
        };

        let is_cur_file = fid == cur_fid;
        let ftext_owned;
        let fparsed_owned;
        let fline_owned;
        let mut other_cache = BodyCache::default();

        let (ftext, froot, fline, bcache) = if is_cur_file {
            (&src, parsed.syntax_node(), &line_index, &mut cur_body_cache)
        } else {
            let Some(text) = index.file_text(&fpath) else {
                continue;
            };
            ftext_owned = text;
            fparsed_owned = SourceFile::parse(&ftext_owned, Edition::CURRENT);
            fline_owned = LineIndex::new(&ftext_owned);
            (
                &ftext_owned,
                fparsed_owned.syntax_node(),
                &fline_owned,
                &mut other_cache,
            )
        };

        for span in spans {
            let Some(off) = fline.byte_offset(ftext, span.start) else {
                continue;
            };
            let Some(tok) = find_ident_token(&froot, TextSize::from(off)) else {
                continue;
            };
            let matched = match resolve_cursor_cached(index, fid, &tok, ftext, fline, bcache) {
                Some(CursorResolution::OnDef(d)) => include_declaration && tgt.matches_def(d),
                Some(CursorResolution::Items(items)) => {
                    items.iter().any(|it| tgt.matches_item(it))
                }
                Some(CursorResolution::ModDecl { name: mname, .. }) => {
                    if !include_declaration {
                        false
                    } else if let RefTarget::Module(target_mod) = tgt
                        && let Some(parent) = tok.parent()
                    {
                        let mut m = enclosing_mod_id(index, fid, &parent);
                        m.path.push(mname);
                        &m == target_mod
                    } else {
                        false
                    }
                }
                Some(CursorResolution::LocalBinding { .. }) => false,
                None => macro_token_matches(index, fid, &tok, &name, tgt),
            };
            if matched {
                results.push((rank, Location { path: fpath.clone(), span }));
            }
        }
    }

    results.sort_by(|a, b| {
        a.0.cmp(&b.0)
            .then_with(|| a.1.path.cmp(&b.1.path))
            .then_with(|| a.1.span.start.cmp(&b.1.span.start))
    });
    results.into_iter().map(|(_, loc)| loc).collect()
}

pub fn workspace_symbols(index: &WorkspaceIndex, query: &str) -> Vec<WorkspaceSymbolItem> {
    let q = query.trim().to_ascii_lowercase();
    let mut scored: Vec<(i32, WorkspaceSymbolItem)> = Vec::new();

    for (name, refs) in &index.defs_by_name {
        let score = if q.is_empty() {
            10
        } else {
            let Some(s) = match_symbol_score(&name.to_ascii_lowercase(), &q) else {
                continue;
            };
            s
        };
        for &dref in refs {
            let file = index.get_file(dref.file_id);
            if file.is_external {
                continue;
            }
            let def = index.get_def(dref);
            if def.kind == DefKind::Field {
                continue;
            }
            scored.push((
                score,
                WorkspaceSymbolItem {
                    name: def.name.clone(),
                    kind: def.kind,
                    container: def.container.clone(),
                    path: file.path.clone(),
                    span: def.name_span,
                },
            ));
        }
    }

    scored.sort_by(|a, b| {
        b.0.cmp(&a.0)
            .then_with(|| a.1.name.len().cmp(&b.1.name.len()))
            .then_with(|| a.1.name.cmp(&b.1.name))
    });
    scored.truncate(200);
    scored.into_iter().map(|(_, item)| item).collect()
}

fn match_symbol_score(name_lower: &str, query_lower: &str) -> Option<i32> {
    if name_lower == query_lower {
        return Some(1000);
    }
    if name_lower.starts_with(query_lower) {
        return Some(500);
    }
    if name_lower.contains(query_lower) {
        return Some(250);
    }
    let mut qi = query_lower.bytes().peekable();
    for b in name_lower.bytes() {
        if qi.peek() == Some(&b) {
            qi.next();
            if qi.peek().is_none() {
                return Some(100);
            }
        }
    }
    None
}

fn load_active(index: &mut WorkspaceIndex, path: &Path) -> Option<(String, FileId)> {
    let src = index.file_text(path)?;
    let fid = match index.file_id(path) {
        Some(id) => id,
        None => index.open_file(path, src.clone()),
    };
    Some((src, fid))
}

fn find_ident_token(root: &SyntaxNode, offset: TextSize) -> Option<SyntaxToken> {
    let tok = root.token_at_offset(offset);
    let is_ident = |t: &SyntaxToken| {
        matches!(
            t.kind(),
            SyntaxKind::IDENT | SyntaxKind::SELF_KW | SyntaxKind::SELF_TYPE_KW | SyntaxKind::SUPER_KW | SyntaxKind::CRATE_KW
        )
    };
    match tok {
        ra_ap_syntax::TokenAtOffset::None => None,
        ra_ap_syntax::TokenAtOffset::Single(t) => is_ident(&t).then_some(t),
        ra_ap_syntax::TokenAtOffset::Between(left, right) => {
            if is_ident(&right) {
                Some(right)
            } else if is_ident(&left) {
                Some(left)
            } else {
                None
            }
        }
    }
}

fn enclosing_mod_id(index: &WorkspaceIndex, file_id: FileId, node: &SyntaxNode) -> ModId {
    let mut mod_id = index.file_mod_id(file_id);
    let mut inline = Vec::new();
    for anc in node.ancestors() {
        if let Some(m) = ast::Module::cast(anc)
            && m.item_list().is_some()
            && let Some(name) = m.name()
        {
            inline.push(clean_ident(&name.text()));
        }
    }
    inline.reverse();
    mod_id.path.extend(inline);
    mod_id
}

fn find_def_at_span(index: &WorkspaceIndex, file_id: FileId, span: Span) -> Option<DefRef> {
    let defs = &index.get_file(file_id).summary.defs;
    defs.iter().enumerate().find_map(|(i, d)| {
        (d.name_span == span).then_some(DefRef {
            file_id,
            def_idx: i,
        })
    })
}

fn outermost_path(node: &SyntaxNode) -> Option<ast::Path> {
    let mut best = None;
    for anc in node.ancestors() {
        if let Some(p) = ast::Path::cast(anc.clone()) {
            best = Some(p);
        } else if best.is_some() {
            break;
        }
    }
    best
}

fn cursor_segment_index(path: &ast::Path, token: &SyntaxToken) -> Option<usize> {
    let mut segs = Vec::new();
    let mut cur = Some(path.clone());
    while let Some(p) = cur {
        if let Some(s) = p.segment() {
            segs.push(s);
        }
        cur = p.qualifier();
    }
    segs.reverse();
    segs.iter()
        .position(|s| s.syntax().text_range().contains_range(token.text_range()))
}

fn use_tree_path_at_token(
    use_tree: &ast::UseTree,
    token: &SyntaxToken,
) -> Option<(Vec<String>, usize)> {
    // Collect ancestor `UseTree` path prefixes from outermost to innermost.
    let mut trees = Vec::new();
    for anc in use_tree.syntax().ancestors() {
        if let Some(ut) = ast::UseTree::cast(anc) {
            trees.push(ut);
        }
    }
    trees.reverse();

    let mut segs = Vec::new();
    let mut cursor_idx = None;
    for ut in trees {
        let Some(path) = ut.path() else { continue };
        let mut local_segs = Vec::new();
        let mut cur = Some(path);
        while let Some(p) = cur {
            if let Some(s) = p.segment() {
                local_segs.push(s);
            }
            cur = p.qualifier();
        }
        local_segs.reverse();
        for s in local_segs {
            let text = clean_ident(&s.syntax().text().to_string());
            if s.syntax().text_range().contains_range(token.text_range()) {
                cursor_idx = Some(segs.len());
            }
            if text != "self" || segs.is_empty() {
                segs.push(text);
            } else if cursor_idx == Some(segs.len()) {
                // `use foo::{self}`: cursor on `self` refers to `foo`.
                cursor_idx = segs.len().checked_sub(1);
            }
        }
    }
    cursor_idx.map(|idx| (segs, idx))
}

fn resolve_mod_decl(
    index: &WorkspaceIndex,
    cur_file: &Path,
    name: &str,
    path_attr: Option<&str>,
) -> Vec<Location> {
    let dir = cur_file.parent().unwrap_or(Path::new(""));
    let zero_span = Span {
        start: Pos { line: 0, col: 0 },
        end: Pos { line: 0, col: 0 },
    };
    let mut candidates = Vec::new();
    if let Some(rel) = path_attr {
        candidates.push(dir.join(rel));
    } else {
        let stem = cur_file.file_stem().and_then(|s| s.to_str()).unwrap_or("");
        if matches!(stem, "lib" | "main" | "mod") {
            candidates.push(dir.join(format!("{name}.rs")));
            candidates.push(dir.join(name).join("mod.rs"));
        } else {
            candidates.push(dir.join(stem).join(format!("{name}.rs")));
            candidates.push(dir.join(stem).join(name).join("mod.rs"));
            candidates.push(dir.join(format!("{name}.rs")));
        }
    }
    for cand in candidates {
        if index.file_id(&cand).is_some() || cand.is_file() {
            return vec![Location {
                path: cand,
                span: zero_span,
            }];
        }
    }
    Vec::new()
}

fn def_location(index: &WorkspaceIndex, dref: DefRef) -> Location {
    let file = index.get_file(dref.file_id);
    let def = index.get_def(dref);
    Location {
        path: file.path.clone(),
        span: def.name_span,
    }
}

fn resolved_items_to_locations(index: &WorkspaceIndex, items: &[ResolvedItem]) -> Vec<Location> {
    let mut locs = Vec::new();
    for item in items {
        match item {
            ResolvedItem::Def(dref) => locs.push(def_location(index, *dref)),
            ResolvedItem::Module(mid) => {
                for (path, span) in module_locations(index, mid) {
                    locs.push(Location { path, span });
                }
            }
            ResolvedItem::Primitive(_) => {}
        }
    }
    dedup_locations(locs)
}

fn dedup_locations(locs: Vec<Location>) -> Vec<Location> {
    let mut seen = FxHashSet::default();
    let mut out = Vec::with_capacity(locs.len());
    for l in locs {
        let key = (l.path.clone(), l.span.start.line, l.span.start.col);
        if seen.insert(key) {
            out.push(l);
        }
    }
    out
}

#[cfg(test)]
#[path = "query_tests.rs"]
mod tests;
