use ra_ap_syntax::ast::{
    self, HasAttrs, HasGenericParams, HasModuleItem, HasName, HasTypeBounds, HasVisibility,
};
use ra_ap_syntax::{
    AstNode, Edition, NodeOrToken, SmolStr, SourceFile, SyntaxKind, SyntaxNode, TextRange,
    WalkEvent,
};
use rustc_hash::FxHashSet;

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Position {
    pub line: u32,
    pub col: u32,
}

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Span {
    pub start: Position,
    pub end: Position,
}

pub struct LineIndex {
    line_starts: Vec<u32>,
}

impl LineIndex {
    pub fn new(src: &str) -> Self {
        let mut line_starts = vec![0u32];
        line_starts.extend(memchr::memchr_iter(b'\n', src.as_bytes()).map(|i| (i + 1) as u32));
        Self { line_starts }
    }

    pub fn position(&self, src: &str, offset: u32) -> Position {
        let offset = src.floor_char_boundary((offset as usize).min(src.len()));
        let line = self
            .line_starts
            .partition_point(|&s| (s as usize) <= offset)
            - 1;
        let slice = &src[self.line_starts[line] as usize..offset];
        let col = if slice.is_ascii() {
            slice.len()
        } else {
            slice.encode_utf16().count()
        } as u32;
        Position {
            line: line as u32,
            col,
        }
    }

    pub fn span(&self, src: &str, range: TextRange) -> Span {
        Span {
            start: self.position(src, u32::from(range.start())),
            end: self.position(src, u32::from(range.end())),
        }
    }

    pub fn byte_offset(&self, src: &str, pos: Position) -> Option<u32> {
        let line = pos.line as usize;
        let start = *self.line_starts.get(line)? as usize;
        let end = self
            .line_starts
            .get(line + 1)
            .map_or(src.len(), |&o| o as usize);
        let mut col = 0u32;
        for (idx, ch) in src[start..end].char_indices() {
            if col >= pos.col {
                return Some((start + idx) as u32);
            }
            col += ch.len_utf16() as u32;
        }
        Some(end as u32)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DefKind {
    Struct,
    Enum,
    Variant,
    Union,
    Trait,
    TypeAlias,
    Function,
    Method,
    Const,
    Static,
    Macro,
    Module,
    Field,
}

const PRIMITIVE_TYPES: &[&str] = &[
    "bool", "char", "str", "i8", "i16", "i32", "i64", "i128", "isize", "u8", "u16", "u32", "u64",
    "u128", "usize", "f16", "f32", "f64", "f128",
];

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct PrimitiveType(pub &'static str);

impl PrimitiveType {
    pub const BOOL: Self = Self("bool");
    pub const CHAR: Self = Self("char");
    pub const STR: Self = Self("str");
    pub const I32: Self = Self("i32");
    pub const U8: Self = Self("u8");
    pub const USIZE: Self = Self("usize");
    pub const F64: Self = Self("f64");

    pub fn from_name(s: &str) -> Option<Self> {
        PRIMITIVE_TYPES.iter().copied().find(|&p| p == s).map(Self)
    }
    pub fn as_str(self) -> &'static str {
        self.0
    }
    pub fn is_integer(self) -> bool {
        matches!(self.0.as_bytes()[0], b'i' | b'u')
    }
    pub fn is_float(self) -> bool {
        self.0.starts_with('f')
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum ImplTarget {
    Named(SmolStr),
    Primitive(PrimitiveType),
    Slice,
    Array,
    Tuple(usize),
    Ptr,
    FnPtr,
    DynTrait(SmolStr),
    Blanket,
}

impl ImplTarget {
    pub fn short_name(&self) -> Option<SmolStr> {
        Some(match self {
            ImplTarget::Named(s) => s.clone(),
            ImplTarget::Primitive(p) => SmolStr::new_static(p.as_str()),
            ImplTarget::Slice => SmolStr::new_static("slice"),
            ImplTarget::Array => SmolStr::new_static("array"),
            ImplTarget::Tuple(_) => SmolStr::new_static("tuple"),
            ImplTarget::DynTrait(s) => ra_ap_syntax::format_smolstr!("dyn {s}"),
            _ => return None,
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DefOwner {
    Module,
    Def(u32),
    Impl(u32),
    Local,
}

#[derive(Debug, Clone)]
pub struct Def {
    pub name: SmolStr,
    pub kind: DefKind,
    pub is_pub: bool,
    pub has_self: bool,
    pub mod_idx: u16,
    pub range: TextRange,
    pub name_span: Span,
    pub owner: DefOwner,
}

#[derive(Debug, Clone)]
pub struct ImplBlock {
    pub target: ImplTarget,
    pub trait_name: Option<SmolStr>,
    pub mod_idx: u16,
    pub range: TextRange,
    pub header_span: Span,
}

#[derive(Debug, Clone)]
pub struct UseImport {
    pub path: Box<str>,
    pub alias: Option<SmolStr>,
    pub mod_idx: u16,
    pub is_glob: bool,
    pub is_pub: bool,
}

impl UseImport {
    pub fn last_segment(&self) -> &str {
        self.path.rsplit_once("::").map_or(&self.path, |(_, s)| s)
    }

    pub fn bound_name(&self) -> Option<&str> {
        match self.alias.as_deref() {
            Some("_") => None,
            Some(a) => Some(a),
            None => Some(self.last_segment()),
        }
    }
}

#[derive(Debug, Clone)]
pub struct ModuleDeclaration {
    pub name: SmolStr,
    pub path_attr: Option<Box<str>>,
    pub mod_idx: u16,
    pub is_cfg_test: bool,
}

/// Data extracted during `parse_file` that `WorkspaceIndex` indexes once and discards.
#[derive(Debug, Default)]
pub struct FileIndexData {
    pub module_declarations: Vec<ModuleDeclaration>,
    pub associated_type_bounds: Vec<(u32, SmolStr, SmolStr)>,
    pub root_extern_crates: Vec<(SmolStr, SmolStr)>,
    pub aliases: Vec<(u16, SmolStr, SmolStr, bool)>,
    pub identifiers: Vec<SmolStr>,
}

#[derive(Debug, Default, Clone)]
pub struct FileSummary {
    pub inline_mods: Vec<Vec<SmolStr>>,
    pub defs: Vec<Def>,
    pub impls: Vec<ImplBlock>,
    pub uses: Vec<UseImport>,
}

impl FileSummary {
    pub fn mod_path(&self, mod_idx: u16) -> &[SmolStr] {
        if mod_idx == 0 {
            &[]
        } else {
            &self.inline_mods[mod_idx as usize - 1]
        }
    }
}

/// Parse `src` synchronously on the calling thread, bypassing `ra_ap_syntax`'s background drop thread.
fn parse_syntax(
    entry: ra_ap_parser::TopEntryPoint,
    src: &str,
    collect_identifiers: bool,
) -> (SyntaxNode, Vec<SmolStr>) {
    let lexed = ra_ap_parser::LexedStr::new(Edition::CURRENT, src);
    let identifiers = if collect_identifiers {
        let mut seen = FxHashSet::default();
        (0..lexed.len())
            .filter(|&i| lexed.kind(i) == SyntaxKind::IDENT)
            .filter_map(|i| {
                let ident = strip_raw_prefix(lexed.text(i));
                seen.insert(ident).then(|| SmolStr::new(ident))
            })
            .collect()
    } else {
        Vec::new()
    };
    let output = entry.parse(&lexed.to_input(Edition::CURRENT));
    let mut builder = rowan::GreenNodeBuilder::new();
    lexed.intersperse_trivia(&output, &mut |step| match step {
        ra_ap_parser::StrStep::Token { kind, text } => {
            builder.token(rowan::SyntaxKind(kind.into()), text)
        }
        ra_ap_parser::StrStep::Enter { kind } => builder.start_node(rowan::SyntaxKind(kind.into())),
        ra_ap_parser::StrStep::Exit => builder.finish_node(),
        ra_ap_parser::StrStep::Error { .. } => {}
    });
    (SyntaxNode::new_root(builder.finish()), identifiers)
}

pub fn parse_source_file(src: &str) -> SourceFile {
    SourceFile::cast(parse_syntax(ra_ap_parser::TopEntryPoint::SourceFile, src, false).0).unwrap()
}

pub fn parse_expr_snippet(src: &str) -> Option<ast::Expr> {
    ast::Expr::cast(parse_syntax(ra_ap_parser::TopEntryPoint::Expr, src, false).0)
}

pub fn is_valid_rust_identifier(s: &str) -> bool {
    if matches!(
        strip_raw_prefix(s),
        "_" | "self" | "Self" | "super" | "crate"
    ) {
        return false;
    }
    let lexed = ra_ap_parser::LexedStr::new(Edition::Edition2024, s);
    lexed.len() == 1 && lexed.kind(0) == SyntaxKind::IDENT && lexed.errors().next().is_none()
}

pub fn parse_file(src: &str) -> (FileSummary, FileIndexData) {
    let (node, identifiers) = parse_syntax(ra_ap_parser::TopEntryPoint::SourceFile, src, true);
    let tree = SourceFile::cast(node).unwrap();
    let mut c = Collector {
        src,
        lines: LineIndex::new(src),
        mod_path: Vec::new(),
        cur_mod_idx: 0,
        in_body: false,
        summary: FileSummary::default(),
        index_data: FileIndexData {
            identifiers,
            ..Default::default()
        },
    };
    for item in tree.items() {
        c.collect_item(&item);
    }
    c.summary.defs.shrink_to_fit();
    c.summary.impls.shrink_to_fit();
    c.summary.uses.shrink_to_fit();
    (c.summary, c.index_data)
}

struct Collector<'a> {
    src: &'a str,
    lines: LineIndex,
    mod_path: Vec<SmolStr>,
    cur_mod_idx: u16,
    in_body: bool,
    summary: FileSummary,
    index_data: FileIndexData,
}

impl<'a> Collector<'a> {
    fn push_def(
        &mut self,
        name: SmolStr,
        kind: DefKind,
        is_pub: bool,
        range: TextRange,
        name_range: TextRange,
        owner: DefOwner,
    ) -> u32 {
        let idx = self.summary.defs.len() as u32;
        self.summary.defs.push(Def {
            name,
            kind,
            is_pub,
            has_self: false,
            mod_idx: self.cur_mod_idx,
            range,
            name_span: self.lines.span(self.src, name_range),
            owner,
        });
        idx
    }

    fn push_named(
        &mut self,
        kind: DefKind,
        is_pub: bool,
        name: Option<ast::Name>,
        node: &SyntaxNode,
        owner: DefOwner,
    ) -> Option<u32> {
        let n = name?;
        Some(self.push_def(
            SmolStr::new(strip_raw_prefix(n.text())),
            kind,
            is_pub,
            node.text_range(),
            n.syntax().text_range(),
            owner,
        ))
    }

    fn item_owner(&self) -> DefOwner {
        if self.in_body {
            DefOwner::Local
        } else {
            DefOwner::Module
        }
    }

    fn push_item<N: AstNode + HasName + HasVisibility>(
        &mut self,
        kind: DefKind,
        node: &N,
    ) -> Option<u32> {
        self.push_named(
            kind,
            !self.in_body && node.visibility().is_some(),
            node.name(),
            node.syntax(),
            self.item_owner(),
        )
    }

    fn push_fields(&mut self, fields: ast::RecordFieldList, parent: u32, force_pub: Option<bool>) {
        for f in fields.fields() {
            self.push_named(
                DefKind::Field,
                force_pub.unwrap_or_else(|| f.visibility().is_some()),
                f.name(),
                f.syntax(),
                DefOwner::Def(parent),
            );
        }
    }

    fn collect_in_body(&mut self, node: &SyntaxNode) {
        let prev = std::mem::replace(&mut self.in_body, true);
        for child in node.children() {
            match ast::Item::cast(child.clone()) {
                Some(item) => self.collect_item(&item),
                None => self.collect_in_body(&child),
            }
        }
        self.in_body = prev;
    }

    fn collect_item(&mut self, item: &ast::Item) {
        match item {
            ast::Item::Struct(s) => {
                let Some(idx) = self.push_item(DefKind::Struct, s) else {
                    return;
                };
                match s.field_list() {
                    Some(ast::FieldList::RecordFieldList(fs)) => self.push_fields(fs, idx, None),
                    Some(ast::FieldList::TupleFieldList(fs)) => {
                        for (fi, f) in fs.fields().enumerate() {
                            let r = f.syntax().text_range();
                            self.push_def(
                                ra_ap_syntax::format_smolstr!("{fi}"),
                                DefKind::Field,
                                f.visibility().is_some(),
                                r,
                                r,
                                DefOwner::Def(idx),
                            );
                        }
                    }
                    None => {}
                }
            }
            ast::Item::Enum(e) => {
                let is_pub = e.visibility().is_some();
                let Some(eidx) = self.push_item(DefKind::Enum, e) else {
                    return;
                };
                for v in e.variant_list().into_iter().flat_map(|vl| vl.variants()) {
                    if let Some(vidx) = self.push_named(
                        DefKind::Variant,
                        is_pub,
                        v.name(),
                        v.syntax(),
                        DefOwner::Def(eidx),
                    ) && let Some(ast::FieldList::RecordFieldList(fs)) = v.field_list()
                    {
                        self.push_fields(fs, vidx, Some(is_pub));
                    }
                }
            }
            ast::Item::Union(u) => {
                if let Some(idx) = self.push_item(DefKind::Union, u)
                    && let Some(fs) = u.record_field_list()
                {
                    self.push_fields(fs, idx, None);
                }
            }
            ast::Item::Trait(t) => {
                let Some(tidx) = self.push_item(DefKind::Trait, t) else {
                    return;
                };
                self.collect_associated_items(t.assoc_item_list(), true, DefOwner::Def(tidx));
                for (assoc_name, bounds) in trait_associated_type_bounds(t) {
                    for short in bounds
                        .bounds()
                        .filter_map(|b| impl_target_from_syntax(&b.ty()?, &[]).short_name())
                    {
                        self.index_data.associated_type_bounds.push((
                            tidx,
                            assoc_name.clone(),
                            short,
                        ));
                    }
                }
            }
            ast::Item::Impl(imp) => {
                let Some(self_ty) = imp.self_ty() else { return };
                let type_params: Vec<SmolStr> = type_params_of(imp)
                    .into_iter()
                    .filter_map(|tp| tp.name().map(|n| SmolStr::new(strip_raw_prefix(n.text()))))
                    .collect();
                let trait_name = imp
                    .trait_()
                    .and_then(|t| impl_target_from_syntax(&t, &[]).short_name());
                let impl_idx = self.summary.impls.len() as u32;
                self.collect_associated_items(
                    imp.assoc_item_list(),
                    trait_name.is_some(),
                    DefOwner::Impl(impl_idx),
                );
                self.summary.impls.push(ImplBlock {
                    target: impl_target_from_syntax(&self_ty, &type_params),
                    trait_name,
                    mod_idx: self.cur_mod_idx,
                    range: imp.syntax().text_range(),
                    header_span: self.lines.span(self.src, self_ty.syntax().text_range()),
                });
            }
            ast::Item::Fn(f) => {
                self.push_item(DefKind::Function, f);
                if let Some(b) = f.body() {
                    self.collect_in_body(b.syntax());
                }
            }
            ast::Item::TypeAlias(n) => {
                if let Some(idx) = self.push_item(DefKind::TypeAlias, n)
                    && let Some(ty) = n.ty()
                    && let Some(target_short) = impl_target_from_syntax(&ty, &[]).short_name()
                {
                    let alias_name = self.summary.defs[idx as usize].name.clone();
                    if alias_name != target_short {
                        self.index_data.aliases.push((
                            self.cur_mod_idx,
                            target_short,
                            alias_name,
                            true,
                        ));
                    }
                }
            }
            ast::Item::Const(n) => {
                self.push_item(DefKind::Const, n);
                if let Some(b) = n.body() {
                    self.collect_in_body(b.syntax());
                }
            }
            ast::Item::Static(n) => {
                self.push_item(DefKind::Static, n);
                if let Some(b) = n.body() {
                    self.collect_in_body(b.syntax());
                }
            }
            ast::Item::MacroDef(n) => _ = self.push_item(DefKind::Macro, n),
            ast::Item::MacroRules(m) => {
                self.push_named(
                    DefKind::Macro,
                    !self.in_body
                        && m.attrs()
                            .any(|a| a.simple_name().as_deref() == Some("macro_export")),
                    m.name(),
                    m.syntax(),
                    self.item_owner(),
                );
            }
            ast::Item::Module(m) => {
                let Some(n) = m.name() else { return };
                let name = SmolStr::new(strip_raw_prefix(n.text()));
                if let Some(list) = m.item_list() {
                    self.push_item(DefKind::Module, m);
                    if self.in_body {
                        list.items().for_each(|sub| self.collect_item(&sub));
                        return;
                    }
                    let prev = self.cur_mod_idx;
                    self.mod_path.push(name);
                    let pos = self
                        .summary
                        .inline_mods
                        .iter()
                        .position(|p| *p == self.mod_path)
                        .unwrap_or_else(|| {
                            self.summary.inline_mods.push(self.mod_path.clone());
                            self.summary.inline_mods.len() - 1
                        });
                    self.cur_mod_idx = (pos + 1) as u16;
                    list.items().for_each(|sub| self.collect_item(&sub));
                    self.mod_path.pop();
                    self.cur_mod_idx = prev;
                } else if !self.in_body {
                    self.index_data.module_declarations.push(ModuleDeclaration {
                        mod_idx: self.cur_mod_idx,
                        name,
                        path_attr: extract_path_attr(m),
                        is_cfg_test: node_is_test(m.syntax()),
                    });
                }
            }
            ast::Item::Use(u) => {
                let uses = parse_use_item(u, self.cur_mod_idx);
                for imp in &uses {
                    if let Some(alias) = imp.alias.as_ref().filter(|a| a.as_str() != "_") {
                        self.index_data.aliases.push((
                            self.cur_mod_idx,
                            SmolStr::new(imp.last_segment()),
                            alias.clone(),
                            false,
                        ));
                    }
                }
                if !self.in_body {
                    self.summary.uses.extend(uses);
                }
            }
            ast::Item::ExternCrate(ec) if !self.in_body && self.cur_mod_idx == 0 => {
                if let Some(nr) = ec.name_ref() {
                    let name = SmolStr::new(strip_raw_prefix(nr.text()));
                    let local = ec.rename().and_then(|r| r.name()).map_or_else(
                        || name.clone(),
                        |n| SmolStr::new(strip_raw_prefix(n.text())),
                    );
                    self.index_data.root_extern_crates.push((local, name));
                }
            }
            ast::Item::ExternBlock(eb) => {
                for ext in eb
                    .extern_item_list()
                    .into_iter()
                    .flat_map(|l| l.extern_items())
                {
                    match ext {
                        ast::ExternItem::Fn(f) => _ = self.push_item(DefKind::Function, &f),
                        ast::ExternItem::Static(st) => _ = self.push_item(DefKind::Static, &st),
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    fn collect_associated_items(
        &mut self,
        list: Option<ast::AssocItemList>,
        in_trait: bool,
        owner: DefOwner,
    ) {
        for assoc in list.into_iter().flat_map(|al| al.assoc_items()) {
            let (kind, vis, name, has_self) = match &assoc {
                ast::AssocItem::Fn(f) => {
                    if let Some(b) = f.body() {
                        self.collect_in_body(b.syntax());
                    }
                    (
                        DefKind::Method,
                        f.visibility().is_some(),
                        f.name(),
                        f.param_list().is_some_and(|pl| pl.self_param().is_some()),
                    )
                }
                ast::AssocItem::TypeAlias(ta) => (
                    DefKind::TypeAlias,
                    ta.visibility().is_some(),
                    ta.name(),
                    false,
                ),
                ast::AssocItem::Const(c) => {
                    if let Some(b) = c.body() {
                        self.collect_in_body(b.syntax());
                    }
                    (DefKind::Const, c.visibility().is_some(), c.name(), false)
                }
                ast::AssocItem::MacroCall(_) => continue,
            };
            if let Some(idx) = self.push_named(kind, vis || in_trait, name, assoc.syntax(), owner) {
                self.summary.defs[idx as usize].has_self = has_self;
            }
        }
    }
}

fn impl_target_from_syntax(ty: &ast::Type, type_params: &[SmolStr]) -> ImplTarget {
    match ty {
        ast::Type::RefType(rt) => rt.ty().map_or(ImplTarget::Blanket, |t| {
            impl_target_from_syntax(&t, type_params)
        }),
        ast::Type::ParenType(pt) => pt.ty().map_or(ImplTarget::Blanket, |t| {
            impl_target_from_syntax(&t, type_params)
        }),
        ast::Type::PathType(pt) => {
            let Some((p, nr)) = pt
                .path()
                .and_then(|p| Some((p.clone(), p.segment()?.name_ref()?)))
            else {
                return ImplTarget::Blanket;
            };
            let last = strip_raw_prefix(nr.text());
            if p.qualifier().is_none() {
                if type_params.iter().any(|tp| tp.as_str() == last) {
                    return ImplTarget::Blanket;
                }
                if let Some(prim) = PrimitiveType::from_name(last) {
                    return ImplTarget::Primitive(prim);
                }
            }
            ImplTarget::Named(SmolStr::new(last))
        }
        ast::Type::SliceType(_) => ImplTarget::Slice,
        ast::Type::ArrayType(_) => ImplTarget::Array,
        ast::Type::TupleType(tt) => ImplTarget::Tuple(tt.fields().count()),
        ast::Type::PtrType(_) => ImplTarget::Ptr,
        ast::Type::FnPtrType(_) => ImplTarget::FnPtr,
        ast::Type::DynTraitType(dt) => dt
            .type_bound_list()
            .and_then(|l| {
                l.bounds()
                    .find_map(|b| impl_target_from_syntax(&b.ty()?, &[]).short_name())
            })
            .map_or(ImplTarget::Blanket, ImplTarget::DynTrait),
        _ => ImplTarget::Blanket,
    }
}

pub fn extract_derive_paths(attrs: ast::AstChildren<ast::Attr>) -> Vec<Vec<String>> {
    let mut out = Vec::new();
    for tt in attrs.filter_map(|a| {
        a.as_simple_call()
            .filter(|(n, _)| n == "derive")
            .map(|(_, t)| t)
    }) {
        let mut cur = Vec::new();
        for tok in tt
            .syntax()
            .descendants_with_tokens()
            .filter_map(NodeOrToken::into_token)
        {
            match tok.kind() {
                SyntaxKind::IDENT => cur.push(strip_raw_prefix(tok.text()).to_string()),
                SyntaxKind::COMMA | SyntaxKind::R_PAREN if !cur.is_empty() => {
                    out.push(std::mem::take(&mut cur));
                }
                _ => {}
            }
        }
        if !cur.is_empty() {
            out.push(cur);
        }
    }
    out
}

pub fn parse_use_item(u: &ast::Use, mod_idx: u16) -> Vec<UseImport> {
    let mut out = Vec::new();
    if let Some(tree) = u.use_tree() {
        collect_use_tree(
            &tree,
            mod_idx,
            u.visibility().is_some(),
            &mut Vec::new(),
            &mut out,
        );
    }
    out
}

fn collect_use_tree(
    tree: &ast::UseTree,
    mod_idx: u16,
    is_pub: bool,
    prefix: &mut Vec<String>,
    out: &mut Vec<UseImport>,
) {
    let added = tree.path().map_or(0, |p| {
        let segs = path_segments(&p);
        let len = segs.len();
        prefix.extend(segs);
        len
    });
    if let Some(list) = tree.use_tree_list() {
        list.use_trees()
            .for_each(|sub| collect_use_tree(&sub, mod_idx, is_pub, prefix, out));
    } else if !prefix.is_empty() {
        let is_glob = tree.star_token().is_some();
        let trim = !is_glob && prefix.len() > 1 && prefix.last().is_some_and(|s| s == "self");
        let slice = &prefix[..prefix.len() - usize::from(trim)];
        let alias = (!is_glob)
            .then(|| {
                let r = tree.rename()?;
                r.underscore_token()
                    .map(|_| SmolStr::new_static("_"))
                    .or_else(|| r.name().map(|n| SmolStr::new(strip_raw_prefix(n.text()))))
            })
            .flatten();
        out.push(UseImport {
            mod_idx,
            path: slice.join("::").into_boxed_str(),
            alias,
            is_glob,
            is_pub,
        });
    }
    prefix.truncate(prefix.len() - added);
}

pub fn path_segments(path: &ast::Path) -> Vec<String> {
    path.segments()
        .filter_map(|s| s.name_ref().map(|n| strip_raw_prefix(n.text()).to_string()))
        .collect()
}

fn extract_path_attr(m: &ast::Module) -> Option<Box<str>> {
    m.attrs().find_map(|a| {
        if let Some(ast::Meta::KeyValueMeta(kv)) = a.meta()
            && kv.path().is_some_and(|p| p.syntax().text() == "path")
            && let Some(ast::Expr::Literal(lit)) = kv.expr()
            && let ast::LiteralKind::String(s) = lit.kind()
            && let Ok(val) = s.value()
            && !val.is_empty()
        {
            Some(val.into_owned().into_boxed_str())
        } else {
            None
        }
    })
}

pub fn type_params_of(node: &impl HasGenericParams) -> Vec<ast::TypeParam> {
    node.generic_param_list()
        .into_iter()
        .flat_map(|g| g.generic_params())
        .filter_map(|p| match p {
            ast::GenericParam::TypeParam(tp) => Some(tp),
            _ => None,
        })
        .collect()
}

pub fn trait_associated_type_bounds(tr: &ast::Trait) -> Vec<(SmolStr, ast::TypeBoundList)> {
    let mut out: Vec<(SmolStr, ast::TypeBoundList)> = tr
        .assoc_item_list()
        .into_iter()
        .flat_map(|l| l.assoc_items())
        .filter_map(|item| match item {
            ast::AssocItem::TypeAlias(ta) => Some((
                SmolStr::new(strip_raw_prefix(ta.name()?.text())),
                ta.type_bound_list()?,
            )),
            _ => None,
        })
        .collect();
    for pred in tr.where_clause().into_iter().flat_map(|w| w.predicates()) {
        if let Some(ast::Type::PathType(pt)) = pred.ty()
            && let Some(p) = pt.path()
            && let [first, assoc] = path_segments(&p).as_slice()
            && first == "Self"
            && let Some(bl) = pred.type_bound_list()
        {
            out.push((SmolStr::new(assoc), bl));
        }
    }
    out
}

pub fn extract_doc_comments(node: &SyntaxNode) -> Option<String> {
    let mut lines: Vec<String> = node
        .children()
        .filter_map(ast::DocComment::cast)
        .flat_map(|doc| {
            let text = doc.text();
            if doc.shape() == ast::CommentShape::Block {
                text.lines()
                    .map(|l| l.trim().trim_start_matches('*').trim_start().to_string())
                    .collect::<Vec<_>>()
            } else {
                vec![text.strip_prefix(' ').unwrap_or(text).to_string()]
            }
        })
        .collect();
    if lines.len() > 25 {
        lines.truncate(25);
        lines.push("...".into());
    }
    (!lines.is_empty()).then(|| lines.join("\n"))
}

pub fn item_header(node: &SyntaxNode) -> String {
    let (mut out, mut walk) = (String::new(), node.preorder_with_tokens());
    while let Some(ev) = walk.next() {
        let WalkEvent::Enter(elem) = ev else { continue };
        let NodeOrToken::Token(tok) = elem else {
            if out.is_empty() && elem.kind() == SyntaxKind::ATTR && elem.as_node() != Some(node) {
                walk.skip_subtree();
            }
            continue;
        };
        match tok.kind() {
            SyntaxKind::COMMENT | SyntaxKind::OUTER_DOC_COMMENT | SyntaxKind::INNER_DOC_COMMENT => {
            }
            SyntaxKind::L_CURLY | SyntaxKind::SEMICOLON if !out.is_empty() => break,
            SyntaxKind::WHITESPACE if !out.is_empty() && !out.ends_with(' ') => out.push(' '),
            SyntaxKind::WHITESPACE => {}
            _ => out.push_str(tok.text()),
        }
        if out.len() > 200 {
            out.push_str("...");
            break;
        }
    }
    out.trim().to_string()
}

pub fn has_test_attr(node: &SyntaxNode) -> bool {
    node.children().filter_map(ast::Attr::cast).any(|a| {
        if let Some(ast::Meta::CfgMeta(cm)) = a.meta() {
            return cm
                .cfg_predicate()
                .is_some_and(|p| cfg_predicate_is_test(&p));
        }
        a.path()
            .and_then(|p| p.segment()?.name_ref())
            .is_some_and(|nr| {
                let last = strip_raw_prefix(nr.text());
                matches!(
                    last,
                    "test" | "rstest" | "test_case" | "proptest" | "quickcheck"
                ) || last.ends_with("_test")
            })
    })
}

pub fn node_is_test(node: &SyntaxNode) -> bool {
    node.ancestors().any(|anc| has_test_attr(&anc))
}

fn cfg_predicate_is_test(pred: &ast::CfgPredicate) -> bool {
    match pred {
        ast::CfgPredicate::CfgAtom(a) => {
            a.eq_token().is_none() && a.ident_token().is_some_and(|t| t.text() == "test")
        }
        ast::CfgPredicate::CfgComposite(c) => {
            c.keyword().is_none_or(|k| k.text() != "not")
                && c.cfg_predicates().any(|p| cfg_predicate_is_test(&p))
        }
    }
}

pub fn strip_raw_prefix(raw: &str) -> &str {
    raw.strip_prefix("r#").unwrap_or(raw)
}
