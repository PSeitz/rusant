use ra_ap_syntax::ast::{
    self, HasAttrs, HasGenericParams, HasModuleItem, HasName, HasTypeBounds, HasVisibility,
};
use ra_ap_syntax::{
    AstNode, Edition, NodeOrToken, SourceFile, SyntaxKind, SyntaxNode, TextRange, WalkEvent,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Pos {
    pub line: u32,
    pub col: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Span {
    pub start: Pos,
    pub end: Pos,
}

pub struct LineIndex {
    line_starts: Vec<u32>,
}

impl LineIndex {
    pub fn new(src: &str) -> Self {
        let mut line_starts = vec![0u32];
        for (idx, b) in src.bytes().enumerate() {
            if b == b'\n' {
                line_starts.push((idx + 1) as u32);
            }
        }
        Self { line_starts }
    }

    pub fn pos(&self, src: &str, offset: u32) -> Pos {
        let offset = (offset as usize).min(src.len());
        let line = match self.line_starts.binary_search(&(offset as u32)) {
            Ok(l) => l,
            Err(next) => next - 1,
        };
        let slice = &src[self.line_starts[line] as usize..offset];
        let col = if slice.is_ascii() {
            slice.len()
        } else {
            slice.encode_utf16().count()
        } as u32;
        Pos {
            line: line as u32,
            col,
        }
    }

    pub fn span(&self, src: &str, range: TextRange) -> Span {
        Span {
            start: self.pos(src, u32::from(range.start())),
            end: self.pos(src, u32::from(range.end())),
        }
    }

    pub fn byte_offset(&self, src: &str, pos: Pos) -> Option<u32> {
        let line = pos.line as usize;
        let start = *self.line_starts.get(line)? as usize;
        let end = self
            .line_starts
            .get(line + 1)
            .map(|&o| o as usize)
            .unwrap_or(src.len());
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

const PRIMS: &[&str] = &[
    "bool", "char", "str", "i8", "i16", "i32", "i64", "i128", "isize", "u8", "u16", "u32", "u64",
    "u128", "usize", "f16", "f32", "f64", "f128",
];

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct PrimTy(pub &'static str);

impl PrimTy {
    pub const BOOL: Self = Self("bool");
    pub const CHAR: Self = Self("char");
    pub const STR: Self = Self("str");
    pub const I32: Self = Self("i32");
    pub const U8: Self = Self("u8");
    pub const USIZE: Self = Self("usize");
    pub const F64: Self = Self("f64");

    pub fn from_name(s: &str) -> Option<Self> {
        PRIMS.iter().copied().find(|&p| p == s).map(Self)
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
pub enum TypeHead {
    Named(String),
    Primitive(PrimTy),
    Slice,
    Array,
    Tuple(usize),
    Ptr,
    FnPtr,
    DynTrait(String),
    Blanket,
}

impl TypeHead {
    fn short_name(&self) -> Option<String> {
        Some(match self {
            TypeHead::Named(s) => s.clone(),
            TypeHead::Primitive(p) => p.as_str().to_string(),
            TypeHead::Slice => "slice".into(),
            TypeHead::Array => "array".into(),
            TypeHead::Tuple(_) => "tuple".into(),
            TypeHead::DynTrait(s) => format!("dyn {s}"),
            _ => return None,
        })
    }
}

#[derive(Debug, Clone)]
pub struct Def {
    pub name: String,
    pub kind: DefKind,
    pub is_pub: bool,
    pub has_self: bool,
    pub range: TextRange,
    pub name_span: Span,
    pub container: Option<String>,
    pub trait_name: Option<String>,
    pub parent_def: Option<usize>,
    pub impl_idx: Option<usize>,
    pub mod_path: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct ImplBlock {
    pub self_head: TypeHead,
    pub trait_short: Option<String>,
    pub mod_path: Vec<String>,
    pub range: TextRange,
    pub header_span: Span,
    pub items: Vec<usize>,
}

#[derive(Debug, Clone)]
pub struct UseImport {
    pub mod_path: Vec<String>,
    pub path: Vec<String>,
    pub alias: Option<String>,
    pub is_glob: bool,
    pub is_pub: bool,
}

#[derive(Debug, Clone)]
pub struct ModDecl {
    pub mod_path: Vec<String>,
    pub name: String,
    pub path_attr: Option<String>,
    pub is_cfg_test: bool,
}

#[derive(Debug, Clone)]
pub struct ExternCrate {
    pub mod_path: Vec<String>,
    pub name: String,
    pub alias: Option<String>,
}

#[derive(Debug, Clone)]
pub struct AssocBound {
    pub owner_trait_idx: usize,
    pub assoc_name: String,
    pub bound_trait_short: String,
}

#[derive(Debug, Default, Clone)]
pub struct FileSummary {
    pub defs: Vec<Def>,
    pub impls: Vec<ImplBlock>,
    pub uses: Vec<UseImport>,
    pub mod_decls: Vec<ModDecl>,
    pub extern_crates: Vec<ExternCrate>,
    pub assoc_bounds: Vec<AssocBound>,
}

pub fn parse_file(src: &str) -> FileSummary {
    let parsed = SourceFile::parse(src, Edition::CURRENT);
    let mut c = Collector {
        src,
        lines: LineIndex::new(src),
        mod_path: Vec::new(),
        out: FileSummary::default(),
    };
    for item in parsed.tree().items() {
        c.collect_item(&item);
    }
    c.out
}

struct Collector<'a> {
    src: &'a str,
    lines: LineIndex,
    mod_path: Vec<String>,
    out: FileSummary,
}

impl<'a> Collector<'a> {
    fn push_def(
        &mut self,
        name: String,
        kind: DefKind,
        is_pub: bool,
        range: TextRange,
        name_range: TextRange,
    ) -> usize {
        let idx = self.out.defs.len();
        self.out.defs.push(Def {
            name,
            kind,
            is_pub,
            has_self: false,
            range,
            name_span: self.lines.span(self.src, name_range),
            container: None,
            trait_name: None,
            parent_def: None,
            impl_idx: None,
            mod_path: self.mod_path.clone(),
        });
        idx
    }

    fn push_named_def(
        &mut self,
        kind: DefKind,
        is_pub: bool,
        name: Option<ast::Name>,
        node: &SyntaxNode,
    ) -> Option<(usize, String)> {
        let n = name?;
        let s = strip_raw_ident(&n.text());
        let idx = self.push_def(
            s.clone(),
            kind,
            is_pub,
            node.text_range(),
            n.syntax().text_range(),
        );
        Some((idx, s))
    }

    fn collect_assoc_bounds(
        &mut self,
        owner_trait_idx: usize,
        assoc_name: &str,
        bounds: Option<ast::TypeBoundList>,
    ) {
        for b in bounds.into_iter().flat_map(|l| l.bounds()) {
            if let Some(short) = b.ty().and_then(|t| ast_type_head(&t, &[]).short_name()) {
                self.out.assoc_bounds.push(AssocBound {
                    owner_trait_idx,
                    assoc_name: assoc_name.to_string(),
                    bound_trait_short: short,
                });
            }
        }
    }

    fn push_named_fields(
        &mut self,
        fields: ast::RecordFieldList,
        container: &str,
        parent: usize,
        force_pub: Option<bool>,
    ) {
        for f in fields.fields() {
            let is_pub = force_pub.unwrap_or_else(|| f.visibility().is_some());
            if let Some((idx, _)) =
                self.push_named_def(DefKind::Field, is_pub, f.name(), f.syntax())
            {
                self.out.defs[idx].container = Some(container.to_string());
                self.out.defs[idx].parent_def = Some(parent);
            }
        }
    }

    fn collect_in_body(&mut self, node: &SyntaxNode) {
        for child in node.children() {
            if let Some(item) = ast::Item::cast(child.clone()) {
                self.collect_item(&item);
            } else if !matches!(
                child.kind(),
                SyntaxKind::FN | SyntaxKind::MODULE | SyntaxKind::IMPL | SyntaxKind::TRAIT
            ) {
                self.collect_in_body(&child);
            }
        }
    }

    fn collect_item(&mut self, item: &ast::Item) {
        match item {
            ast::Item::Struct(s) => {
                let Some((idx, name)) = self.push_named_def(
                    DefKind::Struct,
                    s.visibility().is_some(),
                    s.name(),
                    s.syntax(),
                ) else {
                    return;
                };
                match s.field_list() {
                    Some(ast::FieldList::RecordFieldList(fs)) => {
                        self.push_named_fields(fs, &name, idx, None)
                    }
                    Some(ast::FieldList::TupleFieldList(fs)) => {
                        for (fi, f) in fs.fields().enumerate() {
                            let r = f.syntax().text_range();
                            let fidx = self.push_def(
                                fi.to_string(),
                                DefKind::Field,
                                f.visibility().is_some(),
                                r,
                                r,
                            );
                            self.out.defs[fidx].container = Some(name.clone());
                            self.out.defs[fidx].parent_def = Some(idx);
                        }
                    }
                    None => {}
                }
            }
            ast::Item::Enum(e) => {
                let is_pub = e.visibility().is_some();
                let Some((eidx, name)) =
                    self.push_named_def(DefKind::Enum, is_pub, e.name(), e.syntax())
                else {
                    return;
                };
                for v in e.variant_list().into_iter().flat_map(|vl| vl.variants()) {
                    let Some((vidx, vname)) =
                        self.push_named_def(DefKind::Variant, is_pub, v.name(), v.syntax())
                    else {
                        continue;
                    };
                    self.out.defs[vidx].container = Some(name.clone());
                    self.out.defs[vidx].parent_def = Some(eidx);
                    if let Some(ast::FieldList::RecordFieldList(fs)) = v.field_list() {
                        self.push_named_fields(fs, &format!("{name}::{vname}"), vidx, Some(is_pub));
                    }
                }
            }
            ast::Item::Union(u) => {
                let Some((idx, name)) = self.push_named_def(
                    DefKind::Union,
                    u.visibility().is_some(),
                    u.name(),
                    u.syntax(),
                ) else {
                    return;
                };
                if let Some(fs) = u.record_field_list() {
                    self.push_named_fields(fs, &name, idx, None);
                }
            }
            ast::Item::Trait(t) => {
                let Some((tidx, name)) = self.push_named_def(
                    DefKind::Trait,
                    t.visibility().is_some(),
                    t.name(),
                    t.syntax(),
                ) else {
                    return;
                };
                for a in t
                    .assoc_item_list()
                    .into_iter()
                    .flat_map(|al| al.assoc_items())
                {
                    if let ast::AssocItem::TypeAlias(ta) = &a
                        && let Some(aname) = ta.name()
                    {
                        self.collect_assoc_bounds(
                            tidx,
                            &strip_raw_ident(&aname.text()),
                            ta.type_bound_list(),
                        );
                    }
                    self.collect_assoc(&a, &name, Some(&name), Some(tidx), None);
                }
                for pred in t.where_clause().into_iter().flat_map(|w| w.predicates()) {
                    if let Some(ast::Type::PathType(pt)) = pred.ty()
                        && let Some(p) = pt.path()
                    {
                        let segs = path_segments(&p);
                        if segs.len() == 2 && segs[0] == "Self" {
                            self.collect_assoc_bounds(tidx, &segs[1], pred.type_bound_list());
                        }
                    }
                }
            }
            ast::Item::Impl(imp) => {
                let Some(self_ty) = imp.self_ty() else { return };
                let tps: Vec<String> = imp
                    .generic_param_list()
                    .into_iter()
                    .flat_map(|g| g.generic_params())
                    .filter_map(|p| match p {
                        ast::GenericParam::TypeParam(tp) => {
                            tp.name().map(|n| strip_raw_ident(&n.text()))
                        }
                        _ => None,
                    })
                    .collect();
                let self_head = ast_type_head(&self_ty, &tps);
                let container = self_head.short_name().unwrap_or_else(|| "Self".into());
                let trait_short = imp
                    .trait_()
                    .and_then(|t| ast_type_head(&t, &[]).short_name());
                let impl_idx = self.out.impls.len();
                let mut items = Vec::new();
                for a in imp
                    .assoc_item_list()
                    .into_iter()
                    .flat_map(|al| al.assoc_items())
                {
                    if let Some(idx) = self.collect_assoc(
                        &a,
                        &container,
                        trait_short.as_deref(),
                        None,
                        Some(impl_idx),
                    ) {
                        items.push(idx);
                    }
                }
                self.out.impls.push(ImplBlock {
                    self_head,
                    trait_short,
                    mod_path: self.mod_path.clone(),
                    range: imp.syntax().text_range(),
                    header_span: self.lines.span(self.src, self_ty.syntax().text_range()),
                    items,
                });
            }
            ast::Item::Fn(f) => {
                self.push_named_def(
                    DefKind::Function,
                    f.visibility().is_some(),
                    f.name(),
                    f.syntax(),
                );
                if let Some(b) = f.body() {
                    self.collect_in_body(b.syntax());
                }
            }
            ast::Item::TypeAlias(ta) => {
                self.push_named_def(
                    DefKind::TypeAlias,
                    ta.visibility().is_some(),
                    ta.name(),
                    ta.syntax(),
                );
            }
            ast::Item::Const(c) => {
                self.push_named_def(
                    DefKind::Const,
                    c.visibility().is_some(),
                    c.name(),
                    c.syntax(),
                );
            }
            ast::Item::Static(st) => {
                self.push_named_def(
                    DefKind::Static,
                    st.visibility().is_some(),
                    st.name(),
                    st.syntax(),
                );
            }
            ast::Item::MacroRules(m) => {
                let is_pub = m
                    .attrs()
                    .any(|a| a.simple_name().as_deref() == Some("macro_export"));
                self.push_named_def(DefKind::Macro, is_pub, m.name(), m.syntax());
            }
            ast::Item::MacroDef(m) => {
                self.push_named_def(
                    DefKind::Macro,
                    m.visibility().is_some(),
                    m.name(),
                    m.syntax(),
                );
            }
            ast::Item::Module(m) => {
                let Some(n) = m.name() else { return };
                let name = strip_raw_ident(&n.text());
                if let Some(list) = m.item_list() {
                    self.push_named_def(
                        DefKind::Module,
                        m.visibility().is_some(),
                        Some(n),
                        m.syntax(),
                    );
                    self.mod_path.push(name);
                    for sub in list.items() {
                        self.collect_item(&sub);
                    }
                    self.mod_path.pop();
                } else {
                    self.out.mod_decls.push(ModDecl {
                        mod_path: self.mod_path.clone(),
                        name,
                        path_attr: extract_path_attr(m),
                        is_cfg_test: node_is_test(m.syntax()),
                    });
                }
            }
            ast::Item::Use(u) => {
                if let Some(tree) = u.use_tree() {
                    collect_use_tree(
                        &tree,
                        &self.mod_path,
                        u.visibility().is_some(),
                        &mut Vec::new(),
                        &mut self.out.uses,
                    );
                }
            }
            ast::Item::ExternCrate(ec) => {
                if let Some(nr) = ec.name_ref() {
                    self.out.extern_crates.push(ExternCrate {
                        mod_path: self.mod_path.clone(),
                        name: strip_raw_ident(&nr.text()),
                        alias: ec
                            .rename()
                            .and_then(|r| r.name())
                            .map(|n| strip_raw_ident(&n.text())),
                    });
                }
            }
            ast::Item::ExternBlock(eb) => {
                for ext in eb
                    .extern_item_list()
                    .into_iter()
                    .flat_map(|l| l.extern_items())
                {
                    match ext {
                        ast::ExternItem::Fn(f) => self.collect_item(&ast::Item::Fn(f)),
                        ast::ExternItem::Static(st) => self.collect_item(&ast::Item::Static(st)),
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    fn collect_assoc(
        &mut self,
        assoc: &ast::AssocItem,
        container: &str,
        trait_name: Option<&str>,
        parent: Option<usize>,
        impl_idx: Option<usize>,
    ) -> Option<usize> {
        let (idx, has_self) = match assoc {
            ast::AssocItem::Fn(f) => {
                let (idx, _) = self.push_named_def(
                    DefKind::Method,
                    f.visibility().is_some() || trait_name.is_some(),
                    f.name(),
                    f.syntax(),
                )?;
                (
                    idx,
                    f.param_list().is_some_and(|pl| pl.self_param().is_some()),
                )
            }
            ast::AssocItem::TypeAlias(ta) => (
                self.push_named_def(
                    DefKind::TypeAlias,
                    ta.visibility().is_some() || trait_name.is_some(),
                    ta.name(),
                    ta.syntax(),
                )?
                .0,
                false,
            ),
            ast::AssocItem::Const(c) => (
                self.push_named_def(
                    DefKind::Const,
                    c.visibility().is_some() || trait_name.is_some(),
                    c.name(),
                    c.syntax(),
                )?
                .0,
                false,
            ),
            ast::AssocItem::MacroCall(_) => return None,
        };
        let d = &mut self.out.defs[idx];
        d.has_self = has_self;
        d.container = Some(container.to_string());
        d.trait_name = trait_name.map(str::to_string);
        d.parent_def = parent;
        d.impl_idx = impl_idx;
        Some(idx)
    }
}

fn ast_type_head(ty: &ast::Type, tps: &[String]) -> TypeHead {
    match ty {
        ast::Type::RefType(rt) => rt
            .ty()
            .map_or(TypeHead::Blanket, |t| ast_type_head(&t, tps)),
        ast::Type::ParenType(pt) => pt
            .ty()
            .map_or(TypeHead::Blanket, |t| ast_type_head(&t, tps)),
        ast::Type::PathType(pt) => {
            let Some(segs) = pt.path().map(|p| path_segments(&p)) else {
                return TypeHead::Blanket;
            };
            let Some(last) = segs.last() else {
                return TypeHead::Blanket;
            };
            if segs.len() == 1 {
                if tps.iter().any(|p| p == last) {
                    return TypeHead::Blanket;
                }
                if let Some(p) = PrimTy::from_name(last) {
                    return TypeHead::Primitive(p);
                }
            }
            TypeHead::Named(last.clone())
        }
        ast::Type::SliceType(_) => TypeHead::Slice,
        ast::Type::ArrayType(_) => TypeHead::Array,
        ast::Type::TupleType(tt) => TypeHead::Tuple(tt.fields().count()),
        ast::Type::PtrType(_) => TypeHead::Ptr,
        ast::Type::FnPtrType(_) => TypeHead::FnPtr,
        ast::Type::DynTraitType(dt) => dt
            .type_bound_list()
            .and_then(|l| {
                l.bounds()
                    .find_map(|b| b.ty().and_then(|t| ast_type_head(&t, &[]).short_name()))
            })
            .map_or(TypeHead::Blanket, TypeHead::DynTrait),
        _ => TypeHead::Blanket,
    }
}

pub fn extract_derive_paths(attrs: ast::AstChildren<ast::Attr>) -> Vec<Vec<String>> {
    let mut out = Vec::new();
    for attr in attrs {
        let Some(ast::Meta::TokenTreeMeta(meta)) = attr.meta() else {
            continue;
        };
        if meta.path().is_none_or(|p| p.syntax().text() != "derive") {
            continue;
        }
        let Some(tt) = meta.token_tree() else {
            continue;
        };
        let mut cur: Vec<String> = Vec::new();
        for event in tt.syntax().preorder_with_tokens() {
            let WalkEvent::Enter(NodeOrToken::Token(tok)) = event else {
                continue;
            };
            match tok.kind() {
                SyntaxKind::IDENT => cur.push(strip_raw_ident(tok.text())),
                SyntaxKind::COMMA | SyntaxKind::R_PAREN => {
                    if !cur.is_empty() {
                        out.push(std::mem::take(&mut cur));
                    }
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

fn collect_use_tree(
    tree: &ast::UseTree,
    mod_path: &[String],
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
        for sub in list.use_trees() {
            collect_use_tree(&sub, mod_path, is_pub, prefix, out);
        }
    } else if tree.star_token().is_some() {
        if !prefix.is_empty() {
            out.push(UseImport {
                mod_path: mod_path.to_vec(),
                path: prefix.clone(),
                alias: None,
                is_glob: true,
                is_pub,
            });
        }
    } else if !prefix.is_empty() {
        let mut path = prefix.clone();
        if path.last().map(String::as_str) == Some("self") && path.len() > 1 {
            path.pop();
        }
        let alias = tree.rename().and_then(|r| {
            if r.underscore_token().is_some() {
                Some("_".into())
            } else {
                r.name().map(|n| strip_raw_ident(&n.text()))
            }
        });
        out.push(UseImport {
            mod_path: mod_path.to_vec(),
            path,
            alias,
            is_glob: false,
            is_pub,
        });
    }
    prefix.truncate(prefix.len() - added);
}

pub fn path_segments(path: &ast::Path) -> Vec<String> {
    let mut segs = Vec::new();
    let mut cur = Some(path.clone());
    while let Some(p) = cur {
        if let Some(s) = p.segment() {
            let text = s
                .name_ref()
                .map(|n| strip_raw_ident(&n.text()))
                .or_else(|| s.self_token().map(|_| "self".into()))
                .or_else(|| s.super_token().map(|_| "super".into()))
                .or_else(|| s.crate_token().map(|_| "crate".into()))
                .or_else(|| s.self_type_token().map(|_| "Self".into()));
            if let Some(t) = text {
                segs.push(t);
            }
        }
        cur = p.qualifier();
    }
    segs.reverse();
    segs
}

fn extract_path_attr(m: &ast::Module) -> Option<String> {
    m.attrs().find_map(|attr| {
        let ast::Meta::KeyValueMeta(kv) = attr.meta()? else {
            return None;
        };
        (kv.path()?.syntax().text() == "path").then_some(())?;
        let ast::Expr::Literal(lit) = kv.expr()? else {
            return None;
        };
        let s = lit.syntax().text().to_string();
        let trimmed = s.trim().trim_matches('"');
        (!trimmed.is_empty()).then(|| trimmed.to_string())
    })
}

pub fn extract_doc_comments(node: &SyntaxNode) -> Option<String> {
    let mut lines = Vec::new();
    for doc in node.children().filter_map(ast::DocComment::cast) {
        let raw = doc.syntax().text().to_string();
        if let Some(rest) = raw.strip_prefix("///") {
            if !rest.starts_with('/') {
                lines.push(rest.strip_prefix(' ').unwrap_or(rest).to_string());
            }
        } else if let Some(inner) = raw.strip_prefix("/**").and_then(|s| s.strip_suffix("*/")) {
            lines.extend(
                inner
                    .lines()
                    .map(|l| l.trim().trim_start_matches('*').trim_start().to_string()),
            );
        }
    }
    if lines.is_empty() {
        return None;
    }
    if lines.len() > 25 {
        lines.truncate(25);
        lines.push("...".into());
    }
    Some(lines.join("\n"))
}

pub fn item_header(node: &SyntaxNode) -> String {
    let (mut out, mut started) = (String::new(), false);
    for event in node.preorder_with_tokens() {
        let WalkEvent::Enter(NodeOrToken::Token(tok)) = event else {
            continue;
        };
        let k = tok.kind();
        if matches!(
            k,
            SyntaxKind::COMMENT | SyntaxKind::OUTER_DOC_COMMENT | SyntaxKind::INNER_DOC_COMMENT
        ) {
            continue;
        }
        if !started {
            if k == SyntaxKind::WHITESPACE
                || tok
                    .parent_ancestors()
                    .any(|a| a.kind() == SyntaxKind::ATTR && a != *node)
            {
                continue;
            }
            started = true;
        }
        if k == SyntaxKind::L_CURLY || k == SyntaxKind::SEMICOLON {
            break;
        }
        if k == SyntaxKind::WHITESPACE {
            if !out.ends_with(' ') {
                out.push(' ');
            }
        } else {
            out.push_str(tok.text());
        }
        if out.len() > 200 {
            out.push_str("...");
            break;
        }
    }
    out.trim().to_string()
}

pub fn node_is_test(node: &SyntaxNode) -> bool {
    node.ancestors().any(|anc| {
        anc.children()
            .filter_map(ast::Attr::cast)
            .any(|a| is_cfg_test(&a) || is_test_attr(&a))
    })
}

fn is_cfg_test(attr: &ast::Attr) -> bool {
    let Some(ast::Meta::CfgMeta(cm)) = attr.meta() else {
        return false;
    };
    cm.cfg_predicate().is_some_and(|p| cfg_pred_is_test(&p))
}

fn cfg_pred_is_test(pred: &ast::CfgPredicate) -> bool {
    match pred {
        ast::CfgPredicate::CfgAtom(a) => {
            a.eq_token().is_none() && a.ident_token().is_some_and(|t| t.text() == "test")
        }
        ast::CfgPredicate::CfgComposite(c) => {
            c.keyword().is_none_or(|k| k.text() != "not")
                && c.cfg_predicates().any(|p| cfg_pred_is_test(&p))
        }
    }
}

fn is_test_attr(attr: &ast::Attr) -> bool {
    let Some(meta) = attr.meta() else {
        return false;
    };
    let path = match meta {
        ast::Meta::PathMeta(m) => m.path(),
        ast::Meta::TokenTreeMeta(m) => m.path(),
        ast::Meta::KeyValueMeta(m) => m.path(),
        _ => return false,
    };
    let Some(last) = path.and_then(|p| path_segments(&p).pop()) else {
        return false;
    };
    matches!(
        last.as_str(),
        "test" | "rstest" | "test_case" | "proptest" | "quickcheck"
    ) || last.ends_with("_test")
}

pub fn strip_raw_ident(raw: &str) -> String {
    raw.strip_prefix("r#").unwrap_or(raw).to_string()
}

pub fn contains_ident_word(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() {
        return false;
    }
    let is_word = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    memchr::memmem::find_iter(haystack, needle).any(|pos| {
        let end = pos + needle.len();
        (pos == 0 || !is_word(haystack[pos - 1]))
            && (end == haystack.len() || !is_word(haystack[end]))
    })
}
