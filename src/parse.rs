use ra_ap_syntax::ast::{
    self, HasAttrs, HasGenericArgs, HasGenericParams, HasModuleItem, HasName, HasTypeBounds,
    HasVisibility,
};
use ra_ap_syntax::{AstNode, Edition, SourceFile, SyntaxKind, SyntaxNode, TextRange, WalkEvent};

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
            Ok(line) => line,
            Err(next_line) => next_line.saturating_sub(1),
        };
        let line_start = self.line_starts[line] as usize;
        let slice = &src[line_start..offset];
        let col = if slice.is_ascii() {
            slice.len() as u32
        } else {
            slice.encode_utf16().count() as u32
        };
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
        let line_start = *self.line_starts.get(line)? as usize;
        let line_end = self
            .line_starts
            .get(line + 1)
            .map(|&o| o as usize)
            .unwrap_or(src.len());
        let line_str = &src[line_start..line_end];
        let mut utf16_col = 0u32;
        for (byte_idx, ch) in line_str.char_indices() {
            if utf16_col >= pos.col {
                return Some((line_start + byte_idx) as u32);
            }
            utf16_col += ch.len_utf16() as u32;
        }
        Some((line_start + line_str.len()) as u32)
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

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PrimTy {
    Bool,
    Char,
    Str,
    I8,
    I16,
    I32,
    I64,
    I128,
    Isize,
    U8,
    U16,
    U32,
    U64,
    U128,
    Usize,
    F16,
    F32,
    F64,
    F128,
}

impl PrimTy {
    pub fn from_name(s: &str) -> Option<Self> {
        Some(match s {
            "bool" => Self::Bool,
            "char" => Self::Char,
            "str" => Self::Str,
            "i8" => Self::I8,
            "i16" => Self::I16,
            "i32" => Self::I32,
            "i64" => Self::I64,
            "i128" => Self::I128,
            "isize" => Self::Isize,
            "u8" => Self::U8,
            "u16" => Self::U16,
            "u32" => Self::U32,
            "u64" => Self::U64,
            "u128" => Self::U128,
            "usize" => Self::Usize,
            "f16" => Self::F16,
            "f32" => Self::F32,
            "f64" => Self::F64,
            "f128" => Self::F128,
            _ => return None,
        })
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Bool => "bool",
            Self::Char => "char",
            Self::Str => "str",
            Self::I8 => "i8",
            Self::I16 => "i16",
            Self::I32 => "i32",
            Self::I64 => "i64",
            Self::I128 => "i128",
            Self::Isize => "isize",
            Self::U8 => "u8",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::U64 => "u64",
            Self::U128 => "u128",
            Self::Usize => "usize",
            Self::F16 => "f16",
            Self::F32 => "f32",
            Self::F64 => "f64",
            Self::F128 => "f128",
        }
    }

    pub fn is_integer(self) -> bool {
        matches!(
            self,
            Self::I8
                | Self::I16
                | Self::I32
                | Self::I64
                | Self::I128
                | Self::Isize
                | Self::U8
                | Self::U16
                | Self::U32
                | Self::U64
                | Self::U128
                | Self::Usize
        )
    }

    pub fn is_float(self) -> bool {
        matches!(self, Self::F16 | Self::F32 | Self::F64 | Self::F128)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SyntaxType {
    Path {
        segments: Vec<String>,
        args: Vec<SyntaxType>,
        assoc_bindings: Vec<(String, SyntaxType)>,
    },
    QualifiedPath {
        self_ty: Box<SyntaxType>,
        trait_segments: Vec<String>,
        trait_args: Vec<SyntaxType>,
        assoc: String,
    },
    Ref {
        mutable: bool,
        inner: Box<SyntaxType>,
    },
    Ptr {
        mutable: bool,
        inner: Box<SyntaxType>,
    },
    Slice(Box<SyntaxType>),
    Array(Box<SyntaxType>),
    Tuple(Vec<SyntaxType>),
    DynTrait(Vec<SyntaxType>),
    ImplTrait(Vec<SyntaxType>),
    FnPtr {
        params: Vec<SyntaxType>,
        ret: Option<Box<SyntaxType>>,
    },
    Never,
    Infer,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum TypeHead {
    Named(String),
    Primitive(PrimTy),
    Slice,
    Array,
    Tuple(usize),
    Ptr,
    DynTrait(String),
    FnPtr,
    Blanket,
}

impl SyntaxType {
    /// Short display name for UI/index keys (e.g. document symbols, trait impl pre-filtering).
    pub fn short_name(&self) -> Option<String> {
        match self {
            SyntaxType::Path { segments, .. } => segments.last().cloned(),
            SyntaxType::Ref { inner, .. } | SyntaxType::Ptr { inner, .. } => inner.short_name(),
            SyntaxType::Slice(_) => Some("[T]".to_string()),
            SyntaxType::Array(_) => Some("[T; N]".to_string()),
            SyntaxType::Tuple(elems) if elems.is_empty() => Some("()".to_string()),
            SyntaxType::DynTrait(bounds) | SyntaxType::ImplTrait(bounds) => {
                bounds.first().and_then(SyntaxType::short_name)
            }
            _ => None,
        }
    }

    /// Coarse head used as an O(1) candidate pre-filter in `impls_by_head`.
    /// Strips `&` / `&mut` so `impl IntoIterator for &Vec<T>` indexes under `Named("Vec")`.
    pub fn impl_head(&self, generic_param_names: &[&str]) -> TypeHead {
        match self {
            SyntaxType::Ref { inner, .. } => inner.impl_head(generic_param_names),
            SyntaxType::Ptr { .. } => TypeHead::Ptr,
            SyntaxType::Slice(_) => TypeHead::Slice,
            SyntaxType::Array(_) => TypeHead::Array,
            SyntaxType::Tuple(elems) => TypeHead::Tuple(elems.len()),
            SyntaxType::FnPtr { .. } => TypeHead::FnPtr,
            SyntaxType::DynTrait(bounds) | SyntaxType::ImplTrait(bounds) => bounds
                .first()
                .and_then(SyntaxType::short_name)
                .map(TypeHead::DynTrait)
                .unwrap_or(TypeHead::Blanket),
            SyntaxType::Path { segments, .. } => {
                if segments.len() == 1 {
                    let s = &segments[0];
                    if let Some(p) = PrimTy::from_name(s) {
                        return TypeHead::Primitive(p);
                    }
                    if generic_param_names.contains(&s.as_str()) {
                        return TypeHead::Blanket;
                    }
                }
                segments
                    .last()
                    .map(|s| TypeHead::Named(s.clone()))
                    .unwrap_or(TypeHead::Blanket)
            }
            SyntaxType::QualifiedPath { .. } | SyntaxType::Never | SyntaxType::Infer => {
                TypeHead::Blanket
            }
        }
    }
}

#[derive(Debug, Clone)]
pub struct GenericParamDef {
    pub name: String,
    pub bounds: Vec<SyntaxType>,
    pub default: Option<SyntaxType>,
}

#[derive(Debug, Clone)]
pub struct WhereBoundDef {
    pub ty: SyntaxType,
    pub bounds: Vec<SyntaxType>,
}

#[derive(Debug, Clone, Default)]
pub struct GenericsDef {
    pub params: Vec<GenericParamDef>,
    pub where_bounds: Vec<WhereBoundDef>,
}

impl GenericsDef {
    pub fn is_empty(&self) -> bool {
        self.params.is_empty() && self.where_bounds.is_empty()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SelfParamKind {
    Value,
    Ref,
    RefMut,
    Explicit,
}

#[derive(Debug, Clone)]
pub struct Def {
    pub name: String,
    pub kind: DefKind,
    pub is_pub: bool,
    pub is_async: bool,
    pub name_span: Span,
    pub full_span: Span,
    pub container: Option<String>,
    pub trait_name: Option<String>,
    pub parent_def: Option<usize>,
    pub impl_idx: Option<usize>,
    pub mod_path: Vec<String>,
    pub signature: String,
    pub doc: Option<String>,
    pub generics: Option<Box<GenericsDef>>,
    pub self_param: Option<SelfParamKind>,
    pub params: Vec<SyntaxType>,
    pub return_type: Option<SyntaxType>,
    pub field_type: Option<SyntaxType>,
    pub derives: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct ImplInfo {
    pub self_ty: SyntaxType,
    pub trait_ty: Option<SyntaxType>,
    pub generics: Option<Box<GenericsDef>>,
    pub mod_path: Vec<String>,
    pub header_span: Span,
    pub items: Vec<usize>,
}

impl ImplInfo {
    pub fn head(&self) -> TypeHead {
        let param_names: Vec<&str> = self
            .generics
            .as_ref()
            .map(|g| g.params.iter().map(|p| p.name.as_str()).collect())
            .unwrap_or_default();
        self.self_ty.impl_head(&param_names)
    }

    pub fn trait_short_name(&self) -> Option<String> {
        self.trait_ty.as_ref().and_then(SyntaxType::short_name)
    }
}

#[derive(Debug, Clone)]
pub struct TraitInfo {
    pub def_idx: usize,
    pub name: String,
    pub supertraits: Vec<SyntaxType>,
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
pub struct ModDeclInfo {
    pub mod_path: Vec<String>,
    pub name: String,
    pub path_attr: Option<String>,
}

#[derive(Debug, Clone)]
pub struct ExternCrateInfo {
    pub mod_path: Vec<String>,
    pub name: String,
    pub alias: Option<String>,
}

#[derive(Debug, Clone, Default)]
pub struct FileSummary {
    pub defs: Vec<Def>,
    pub impls: Vec<ImplInfo>,
    pub traits: Vec<TraitInfo>,
    pub uses: Vec<UseImport>,
    pub mod_decls: Vec<ModDeclInfo>,
    pub extern_crates: Vec<ExternCrateInfo>,
}

pub fn parse_file(src: &str) -> FileSummary {
    let parsed = SourceFile::parse(src, Edition::CURRENT);
    let file = parsed.tree();
    let line_index = LineIndex::new(src);
    let mut summary = FileSummary::default();
    let mut mod_path = Vec::new();
    collect_items_in_node(file.syntax(), src, &line_index, &mut mod_path, &mut summary);
    summary
}

fn collect_items_in_node(
    node: &SyntaxNode,
    src: &str,
    lines: &LineIndex,
    mod_path: &mut Vec<String>,
    out: &mut FileSummary,
) {
    for child in node.children() {
        if let Some(item) = ast::Item::cast(child.clone()) {
            collect_item(&item, src, lines, mod_path, out);
        } else {
            collect_items_in_node(&child, src, lines, mod_path, out);
        }
    }
}

fn collect_item(
    item: &ast::Item,
    src: &str,
    lines: &LineIndex,
    mod_path: &mut Vec<String>,
    out: &mut FileSummary,
) {
    match item {
        ast::Item::Struct(s) => {
            if let Some(name_node) = s.name() {
                let name = clean_ident(&name_node.text());
                let struct_idx = out.defs.len();
                let generics = extract_generics(s.generic_param_list(), s.where_clause());
                let derives = extract_derives(s.attrs());
                let mut tuple_params = Vec::new();
                if let Some(ast::FieldList::TupleFieldList(fields)) = s.field_list() {
                    for field in fields.fields() {
                        tuple_params.push(
                            field
                                .ty()
                                .and_then(|t| extract_syntax_type(&t))
                                .unwrap_or(SyntaxType::Infer),
                        );
                    }
                }
                out.defs.push(Def {
                    name: name.clone(),
                    kind: DefKind::Struct,
                    is_pub: s.visibility().is_some(),
                    is_async: false,
                    name_span: lines.span(src, name_node.syntax().text_range()),
                    full_span: lines.span(src, s.syntax().text_range()),
                    container: None,
                    trait_name: None,
                    parent_def: None,
                    impl_idx: None,
                    mod_path: mod_path.clone(),
                    signature: item_header(s.syntax()),
                    doc: extract_doc_comments(s.syntax()),
                    generics,
                    self_param: None,
                    params: tuple_params,
                    return_type: None,
                    field_type: None,
                    derives,
                });
                match s.field_list() {
                    Some(ast::FieldList::RecordFieldList(fields)) => {
                        for field in fields.fields() {
                            if let Some(fname) = field.name() {
                                let ftype = field.ty().and_then(|t| extract_syntax_type(&t));
                                out.defs.push(Def {
                                    name: clean_ident(&fname.text()),
                                    kind: DefKind::Field,
                                    is_pub: field.visibility().is_some(),
                                    is_async: false,
                                    name_span: lines.span(src, fname.syntax().text_range()),
                                    full_span: lines.span(src, field.syntax().text_range()),
                                    container: Some(name.clone()),
                                    trait_name: None,
                                    parent_def: Some(struct_idx),
                                    impl_idx: None,
                                    mod_path: mod_path.clone(),
                                    signature: item_header(field.syntax()),
                                    doc: extract_doc_comments(field.syntax()),
                                    generics: None,
                                    self_param: None,
                                    params: Vec::new(),
                                    return_type: None,
                                    field_type: ftype,
                                    derives: Vec::new(),
                                });
                            }
                        }
                    }
                    Some(ast::FieldList::TupleFieldList(fields)) => {
                        for (idx, field) in fields.fields().enumerate() {
                            let ftype = field.ty().and_then(|t| extract_syntax_type(&t));
                            let span = lines.span(src, field.syntax().text_range());
                            out.defs.push(Def {
                                name: idx.to_string(),
                                kind: DefKind::Field,
                                is_pub: field.visibility().is_some(),
                                is_async: false,
                                name_span: span,
                                full_span: span,
                                container: Some(name.clone()),
                                trait_name: None,
                                parent_def: Some(struct_idx),
                                impl_idx: None,
                                mod_path: mod_path.clone(),
                                signature: item_header(field.syntax()),
                                doc: extract_doc_comments(field.syntax()),
                                generics: None,
                                self_param: None,
                                params: Vec::new(),
                                return_type: None,
                                field_type: ftype,
                                derives: Vec::new(),
                            });
                        }
                    }
                    None => {}
                }
            }
        }
        ast::Item::Enum(e) => {
            if let Some(name_node) = e.name() {
                let name = clean_ident(&name_node.text());
                let enum_idx = out.defs.len();
                let generics = extract_generics(e.generic_param_list(), e.where_clause());
                let derives = extract_derives(e.attrs());
                out.defs.push(Def {
                    name: name.clone(),
                    kind: DefKind::Enum,
                    is_pub: e.visibility().is_some(),
                    is_async: false,
                    name_span: lines.span(src, name_node.syntax().text_range()),
                    full_span: lines.span(src, e.syntax().text_range()),
                    container: None,
                    trait_name: None,
                    parent_def: None,
                    impl_idx: None,
                    mod_path: mod_path.clone(),
                    signature: item_header(e.syntax()),
                    doc: extract_doc_comments(e.syntax()),
                    generics,
                    self_param: None,
                    params: Vec::new(),
                    return_type: None,
                    field_type: None,
                    derives,
                });
                if let Some(vlist) = e.variant_list() {
                    for variant in vlist.variants() {
                        if let Some(vname) = variant.name() {
                            let vname_str = clean_ident(&vname.text());
                            let variant_idx = out.defs.len();
                            let mut vparams = Vec::new();
                            if let Some(ast::FieldList::TupleFieldList(fields)) =
                                variant.field_list()
                            {
                                for field in fields.fields() {
                                    vparams.push(
                                        field
                                            .ty()
                                            .and_then(|t| extract_syntax_type(&t))
                                            .unwrap_or(SyntaxType::Infer),
                                    );
                                }
                            }
                            out.defs.push(Def {
                                name: vname_str.clone(),
                                kind: DefKind::Variant,
                                is_pub: e.visibility().is_some(),
                                is_async: false,
                                name_span: lines.span(src, vname.syntax().text_range()),
                                full_span: lines.span(src, variant.syntax().text_range()),
                                container: Some(name.clone()),
                                trait_name: None,
                                parent_def: Some(enum_idx),
                                impl_idx: None,
                                mod_path: mod_path.clone(),
                                signature: item_header(variant.syntax()),
                                doc: extract_doc_comments(variant.syntax()),
                                generics: None,
                                self_param: None,
                                params: vparams,
                                return_type: None,
                                field_type: None,
                                derives: Vec::new(),
                            });
                            if let Some(ast::FieldList::RecordFieldList(fields)) =
                                variant.field_list()
                            {
                                for field in fields.fields() {
                                    if let Some(fname) = field.name() {
                                        let ftype =
                                            field.ty().and_then(|t| extract_syntax_type(&t));
                                        out.defs.push(Def {
                                            name: clean_ident(&fname.text()),
                                            kind: DefKind::Field,
                                            is_pub: e.visibility().is_some(),
                                            is_async: false,
                                            name_span: lines.span(src, fname.syntax().text_range()),
                                            full_span: lines.span(src, field.syntax().text_range()),
                                            container: Some(format!("{name}::{vname_str}")),
                                            trait_name: None,
                                            parent_def: Some(variant_idx),
                                            impl_idx: None,
                                            mod_path: mod_path.clone(),
                                            signature: item_header(field.syntax()),
                                            doc: extract_doc_comments(field.syntax()),
                                            generics: None,
                                            self_param: None,
                                            params: Vec::new(),
                                            return_type: None,
                                            field_type: ftype,
                                            derives: Vec::new(),
                                        });
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        ast::Item::Union(u) => {
            if let Some(name_node) = u.name() {
                let name = clean_ident(&name_node.text());
                let union_idx = out.defs.len();
                let generics = extract_generics(u.generic_param_list(), u.where_clause());
                let derives = extract_derives(u.attrs());
                out.defs.push(Def {
                    name: name.clone(),
                    kind: DefKind::Union,
                    is_pub: u.visibility().is_some(),
                    is_async: false,
                    name_span: lines.span(src, name_node.syntax().text_range()),
                    full_span: lines.span(src, u.syntax().text_range()),
                    container: None,
                    trait_name: None,
                    parent_def: None,
                    impl_idx: None,
                    mod_path: mod_path.clone(),
                    signature: item_header(u.syntax()),
                    doc: extract_doc_comments(u.syntax()),
                    generics,
                    self_param: None,
                    params: Vec::new(),
                    return_type: None,
                    field_type: None,
                    derives,
                });
                if let Some(fields) = u.record_field_list() {
                    for field in fields.fields() {
                        if let Some(fname) = field.name() {
                            let ftype = field.ty().and_then(|t| extract_syntax_type(&t));
                            out.defs.push(Def {
                                name: clean_ident(&fname.text()),
                                kind: DefKind::Field,
                                is_pub: field.visibility().is_some(),
                                is_async: false,
                                name_span: lines.span(src, fname.syntax().text_range()),
                                full_span: lines.span(src, field.syntax().text_range()),
                                container: Some(name.clone()),
                                trait_name: None,
                                parent_def: Some(union_idx),
                                impl_idx: None,
                                mod_path: mod_path.clone(),
                                signature: item_header(field.syntax()),
                                doc: extract_doc_comments(field.syntax()),
                                generics: None,
                                self_param: None,
                                params: Vec::new(),
                                return_type: None,
                                field_type: ftype,
                                derives: Vec::new(),
                            });
                        }
                    }
                }
            }
        }
        ast::Item::Trait(t) => {
            if let Some(name_node) = t.name() {
                let name = clean_ident(&name_node.text());
                let trait_def_idx = out.defs.len();
                let generics = extract_generics(t.generic_param_list(), t.where_clause());
                out.defs.push(Def {
                    name: name.clone(),
                    kind: DefKind::Trait,
                    is_pub: t.visibility().is_some(),
                    is_async: false,
                    name_span: lines.span(src, name_node.syntax().text_range()),
                    full_span: lines.span(src, t.syntax().text_range()),
                    container: None,
                    trait_name: None,
                    parent_def: None,
                    impl_idx: None,
                    mod_path: mod_path.clone(),
                    signature: item_header(t.syntax()),
                    doc: extract_doc_comments(t.syntax()),
                    generics,
                    self_param: None,
                    params: Vec::new(),
                    return_type: None,
                    field_type: None,
                    derives: Vec::new(),
                });
                let supertraits = extract_type_bounds(t.type_bound_list());
                if let Some(assoc_list) = t.assoc_item_list() {
                    for assoc in assoc_list.assoc_items() {
                        collect_assoc_item(
                            &assoc,
                            &name,
                            Some(&name),
                            Some(trait_def_idx),
                            None,
                            src,
                            lines,
                            mod_path,
                            out,
                        );
                    }
                }
                out.traits.push(TraitInfo {
                    def_idx: trait_def_idx,
                    name,
                    supertraits,
                });
            }
        }
        ast::Item::Impl(imp) => {
            let self_ty_node = imp.self_ty();
            let Some(self_ty) = self_ty_node.as_ref().and_then(extract_syntax_type) else {
                return;
            };
            let trait_ty = imp.trait_().and_then(|t| extract_syntax_type(&t));
            let generics = extract_generics(imp.generic_param_list(), imp.where_clause());
            let container_name = self_ty.short_name().unwrap_or_else(|| "Self".to_string());
            let trait_short = trait_ty.as_ref().and_then(SyntaxType::short_name);
            let header_range = self_ty_node
                .as_ref()
                .map(|t| t.syntax().text_range())
                .unwrap_or_else(|| imp.syntax().text_range());
            let impl_idx = out.impls.len();
            let mut item_indices = Vec::new();
            if let Some(assoc_list) = imp.assoc_item_list() {
                for assoc in assoc_list.assoc_items() {
                    let before = out.defs.len();
                    collect_assoc_item(
                        &assoc,
                        &container_name,
                        trait_short.as_deref(),
                        None,
                        Some(impl_idx),
                        src,
                        lines,
                        mod_path,
                        out,
                    );
                    if out.defs.len() > before {
                        item_indices.push(before);
                    }
                }
            }
            out.impls.push(ImplInfo {
                self_ty,
                trait_ty,
                generics,
                mod_path: mod_path.clone(),
                header_span: lines.span(src, header_range),
                items: item_indices,
            });
        }
        ast::Item::TypeAlias(ta) => {
            if let Some(name_node) = ta.name() {
                let target = ta.ty().and_then(|t| extract_syntax_type(&t));
                let generics = extract_generics(ta.generic_param_list(), ta.where_clause());
                out.defs.push(Def {
                    name: clean_ident(&name_node.text()),
                    kind: DefKind::TypeAlias,
                    is_pub: ta.visibility().is_some(),
                    is_async: false,
                    name_span: lines.span(src, name_node.syntax().text_range()),
                    full_span: lines.span(src, ta.syntax().text_range()),
                    container: None,
                    trait_name: None,
                    parent_def: None,
                    impl_idx: None,
                    mod_path: mod_path.clone(),
                    signature: item_header(ta.syntax()),
                    doc: extract_doc_comments(ta.syntax()),
                    generics,
                    self_param: None,
                    params: Vec::new(),
                    return_type: target,
                    field_type: None,
                    derives: Vec::new(),
                });
            }
        }
        ast::Item::Fn(f) => {
            if let Some(name_node) = f.name() {
                let ret = f
                    .ret_type()
                    .and_then(|r| r.ty())
                    .and_then(|t| extract_syntax_type(&t));
                let generics = extract_generics(f.generic_param_list(), f.where_clause());
                let (_, params) = extract_fn_params(f.param_list());
                out.defs.push(Def {
                    name: clean_ident(&name_node.text()),
                    kind: DefKind::Function,
                    is_pub: f.visibility().is_some(),
                    is_async: f.async_token().is_some(),
                    name_span: lines.span(src, name_node.syntax().text_range()),
                    full_span: lines.span(src, f.syntax().text_range()),
                    container: None,
                    trait_name: None,
                    parent_def: None,
                    impl_idx: None,
                    mod_path: mod_path.clone(),
                    signature: item_header(f.syntax()),
                    doc: extract_doc_comments(f.syntax()),
                    generics,
                    self_param: None,
                    params,
                    return_type: ret,
                    field_type: None,
                    derives: Vec::new(),
                });
            }
            if let Some(body) = f.body() {
                collect_items_in_node(body.syntax(), src, lines, mod_path, out);
            }
        }
        ast::Item::Const(c) => {
            if let Some(name_node) = c.name() {
                let ty = c.ty().and_then(|t| extract_syntax_type(&t));
                out.defs.push(Def {
                    name: clean_ident(&name_node.text()),
                    kind: DefKind::Const,
                    is_pub: c.visibility().is_some(),
                    is_async: false,
                    name_span: lines.span(src, name_node.syntax().text_range()),
                    full_span: lines.span(src, c.syntax().text_range()),
                    container: None,
                    trait_name: None,
                    parent_def: None,
                    impl_idx: None,
                    mod_path: mod_path.clone(),
                    signature: item_header(c.syntax()),
                    doc: extract_doc_comments(c.syntax()),
                    generics: None,
                    self_param: None,
                    params: Vec::new(),
                    return_type: ty,
                    field_type: None,
                    derives: Vec::new(),
                });
            }
        }
        ast::Item::Static(st) => {
            if let Some(name_node) = st.name() {
                let ty = st.ty().and_then(|t| extract_syntax_type(&t));
                out.defs.push(Def {
                    name: clean_ident(&name_node.text()),
                    kind: DefKind::Static,
                    is_pub: st.visibility().is_some(),
                    is_async: false,
                    name_span: lines.span(src, name_node.syntax().text_range()),
                    full_span: lines.span(src, st.syntax().text_range()),
                    container: None,
                    trait_name: None,
                    parent_def: None,
                    impl_idx: None,
                    mod_path: mod_path.clone(),
                    signature: item_header(st.syntax()),
                    doc: extract_doc_comments(st.syntax()),
                    generics: None,
                    self_param: None,
                    params: Vec::new(),
                    return_type: ty,
                    field_type: None,
                    derives: Vec::new(),
                });
            }
        }
        ast::Item::MacroRules(m) => {
            if let Some(name_node) = m.name() {
                let name = clean_ident(&name_node.text());
                let has_export = m
                    .attrs()
                    .any(|a| a.simple_name().as_deref() == Some("macro_export"));
                out.defs.push(Def {
                    name: name.clone(),
                    kind: DefKind::Macro,
                    is_pub: has_export,
                    is_async: false,
                    name_span: lines.span(src, name_node.syntax().text_range()),
                    full_span: lines.span(src, m.syntax().text_range()),
                    container: None,
                    trait_name: None,
                    parent_def: None,
                    impl_idx: None,
                    mod_path: mod_path.clone(),
                    signature: format!("macro_rules! {name}"),
                    doc: extract_doc_comments(m.syntax()),
                    generics: None,
                    self_param: None,
                    params: Vec::new(),
                    return_type: None,
                    field_type: None,
                    derives: Vec::new(),
                });
            }
        }
        ast::Item::MacroDef(m) => {
            if let Some(name_node) = m.name() {
                out.defs.push(Def {
                    name: clean_ident(&name_node.text()),
                    kind: DefKind::Macro,
                    is_pub: m.visibility().is_some(),
                    is_async: false,
                    name_span: lines.span(src, name_node.syntax().text_range()),
                    full_span: lines.span(src, m.syntax().text_range()),
                    container: None,
                    trait_name: None,
                    parent_def: None,
                    impl_idx: None,
                    mod_path: mod_path.clone(),
                    signature: item_header(m.syntax()),
                    doc: extract_doc_comments(m.syntax()),
                    generics: None,
                    self_param: None,
                    params: Vec::new(),
                    return_type: None,
                    field_type: None,
                    derives: Vec::new(),
                });
            }
        }
        ast::Item::Module(m) => {
            if let Some(name_node) = m.name() {
                let name = clean_ident(&name_node.text());
                let name_span = lines.span(src, name_node.syntax().text_range());
                let is_pub = m.visibility().is_some();
                if let Some(item_list) = m.item_list() {
                    out.defs.push(Def {
                        name: name.clone(),
                        kind: DefKind::Module,
                        is_pub,
                        is_async: false,
                        name_span,
                        full_span: lines.span(src, m.syntax().text_range()),
                        container: None,
                        trait_name: None,
                        parent_def: None,
                        impl_idx: None,
                        mod_path: mod_path.clone(),
                        signature: format!("mod {name}"),
                        doc: extract_doc_comments(m.syntax()),
                        generics: None,
                        self_param: None,
                        params: Vec::new(),
                        return_type: None,
                        field_type: None,
                        derives: Vec::new(),
                    });
                    mod_path.push(name);
                    for sub in item_list.items() {
                        collect_item(&sub, src, lines, mod_path, out);
                    }
                    mod_path.pop();
                } else {
                    out.mod_decls.push(ModDeclInfo {
                        mod_path: mod_path.clone(),
                        name,
                        path_attr: extract_path_attr(m),
                    });
                }
            }
        }
        ast::Item::Use(u) => {
            if let Some(tree) = u.use_tree() {
                let is_pub = u.visibility().is_some();
                let mut prefix = Vec::new();
                collect_use_tree(&tree, mod_path, is_pub, &mut prefix, &mut out.uses);
            }
        }
        ast::Item::ExternCrate(ec) => {
            if let Some(name_ref) = ec.name_ref() {
                let name = clean_ident(&name_ref.text());
                let alias = ec
                    .rename()
                    .and_then(|r| r.name())
                    .map(|n| clean_ident(&n.text()));
                out.extern_crates.push(ExternCrateInfo {
                    mod_path: mod_path.clone(),
                    name,
                    alias,
                });
            }
        }
        ast::Item::ExternBlock(eb) => {
            if let Some(items) = eb.extern_item_list() {
                for ext in items.extern_items() {
                    match ext {
                        ast::ExternItem::Fn(f) => {
                            let item = ast::Item::Fn(f);
                            collect_item(&item, src, lines, mod_path, out);
                        }
                        ast::ExternItem::Static(st) => {
                            let item = ast::Item::Static(st);
                            collect_item(&item, src, lines, mod_path, out);
                        }
                        _ => {}
                    }
                }
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_assoc_item(
    assoc: &ast::AssocItem,
    container: &str,
    trait_name: Option<&str>,
    parent_def: Option<usize>,
    impl_idx: Option<usize>,
    src: &str,
    lines: &LineIndex,
    mod_path: &[String],
    out: &mut FileSummary,
) {
    match assoc {
        ast::AssocItem::Fn(f) => {
            if let Some(name_node) = f.name() {
                let ret = f
                    .ret_type()
                    .and_then(|r| r.ty())
                    .and_then(|t| extract_syntax_type(&t));
                let generics = extract_generics(f.generic_param_list(), f.where_clause());
                let (self_param, params) = extract_fn_params(f.param_list());
                out.defs.push(Def {
                    name: clean_ident(&name_node.text()),
                    kind: DefKind::Method,
                    is_pub: f.visibility().is_some() || trait_name.is_some(),
                    is_async: f.async_token().is_some(),
                    name_span: lines.span(src, name_node.syntax().text_range()),
                    full_span: lines.span(src, f.syntax().text_range()),
                    container: Some(container.to_string()),
                    trait_name: trait_name.map(str::to_string),
                    parent_def,
                    impl_idx,
                    mod_path: mod_path.to_vec(),
                    signature: item_header(f.syntax()),
                    doc: extract_doc_comments(f.syntax()),
                    generics,
                    self_param,
                    params,
                    return_type: ret,
                    field_type: None,
                    derives: Vec::new(),
                });
            }
        }
        ast::AssocItem::TypeAlias(ta) => {
            if let Some(name_node) = ta.name() {
                let target = ta.ty().and_then(|t| extract_syntax_type(&t));
                let generics = extract_generics(ta.generic_param_list(), ta.where_clause());
                out.defs.push(Def {
                    name: clean_ident(&name_node.text()),
                    kind: DefKind::TypeAlias,
                    is_pub: ta.visibility().is_some() || trait_name.is_some(),
                    is_async: false,
                    name_span: lines.span(src, name_node.syntax().text_range()),
                    full_span: lines.span(src, ta.syntax().text_range()),
                    container: Some(container.to_string()),
                    trait_name: trait_name.map(str::to_string),
                    parent_def,
                    impl_idx,
                    mod_path: mod_path.to_vec(),
                    signature: item_header(ta.syntax()),
                    doc: extract_doc_comments(ta.syntax()),
                    generics,
                    self_param: None,
                    params: Vec::new(),
                    return_type: target,
                    field_type: None,
                    derives: Vec::new(),
                });
            }
        }
        ast::AssocItem::Const(c) => {
            if let Some(name_node) = c.name() {
                let ty = c.ty().and_then(|t| extract_syntax_type(&t));
                out.defs.push(Def {
                    name: clean_ident(&name_node.text()),
                    kind: DefKind::Const,
                    is_pub: c.visibility().is_some() || trait_name.is_some(),
                    is_async: false,
                    name_span: lines.span(src, name_node.syntax().text_range()),
                    full_span: lines.span(src, c.syntax().text_range()),
                    container: Some(container.to_string()),
                    trait_name: trait_name.map(str::to_string),
                    parent_def,
                    impl_idx,
                    mod_path: mod_path.to_vec(),
                    signature: item_header(c.syntax()),
                    doc: extract_doc_comments(c.syntax()),
                    generics: None,
                    self_param: None,
                    params: Vec::new(),
                    return_type: ty,
                    field_type: None,
                    derives: Vec::new(),
                });
            }
        }
        ast::AssocItem::MacroCall(_) => {}
    }
}

fn extract_fn_params(
    plist: Option<ast::ParamList>,
) -> (Option<SelfParamKind>, Vec<SyntaxType>) {
    let Some(plist) = plist else {
        return (None, Vec::new());
    };
    let self_param = plist.self_param().map(|sp| {
        if sp.ty().is_some() {
            SelfParamKind::Explicit
        } else if sp.amp_token().is_some() {
            if sp.mut_token().is_some() {
                SelfParamKind::RefMut
            } else {
                SelfParamKind::Ref
            }
        } else {
            SelfParamKind::Value
        }
    });
    let mut params = Vec::new();
    for p in plist.params() {
        let ty = p
            .ty()
            .and_then(|t| extract_syntax_type(&t))
            .unwrap_or(SyntaxType::Infer);
        params.push(ty);
    }
    (self_param, params)
}

pub fn extract_generics(
    params: Option<ast::GenericParamList>,
    where_clause: Option<ast::WhereClause>,
) -> Option<Box<GenericsDef>> {
    let mut out = GenericsDef::default();
    if let Some(plist) = params {
        for gp in plist.generic_params() {
            if let ast::GenericParam::TypeParam(tp) = gp
                && let Some(name) = tp.name()
            {
                let bounds = extract_type_bounds(tp.type_bound_list());
                let default = tp.default_type().and_then(|t| extract_syntax_type(&t));
                out.params.push(GenericParamDef {
                    name: clean_ident(&name.text()),
                    bounds,
                    default,
                });
            }
        }
    }
    if let Some(wc) = where_clause {
        for pred in wc.predicates() {
            if let Some(ty) = pred.ty().and_then(|t| extract_syntax_type(&t)) {
                let bounds = extract_type_bounds(pred.type_bound_list());
                if !bounds.is_empty() {
                    out.where_bounds.push(WhereBoundDef { ty, bounds });
                }
            }
        }
    }
    if out.is_empty() {
        None
    } else {
        Some(Box::new(out))
    }
}

fn extract_type_bounds(bounds: Option<ast::TypeBoundList>) -> Vec<SyntaxType> {
    let Some(bounds) = bounds else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for b in bounds.bounds() {
        // Skip `?Sized` / `?PointeeSized` negative relaxation bounds.
        if b.question_mark_token().is_some() {
            continue;
        }
        if let Some(ty) = b.ty()
            && let Some(st) = extract_syntax_type(&ty)
        {
            out.push(st);
        }
    }
    out
}

fn extract_derives(attrs: ast::AstChildren<ast::Attr>) -> Vec<String> {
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
        let mut cur_last: Option<String> = None;
        for event in tt.syntax().preorder_with_tokens() {
            let WalkEvent::Enter(ra_ap_syntax::NodeOrToken::Token(tok)) = event else {
                continue;
            };
            match tok.kind() {
                SyntaxKind::IDENT => {
                    cur_last = Some(clean_ident(tok.text()));
                }
                SyntaxKind::COMMA | SyntaxKind::R_PAREN => {
                    if let Some(name) = cur_last.take() {
                        out.push(name);
                    }
                }
                _ => {}
            }
        }
        if let Some(name) = cur_last.take() {
            out.push(name);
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
    let added = if let Some(path) = tree.path() {
        let segs = path_segments(&path);
        let len = segs.len();
        prefix.extend(segs);
        len
    } else {
        0
    };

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
                Some("_".to_string())
            } else {
                r.name().map(|n| clean_ident(&n.text()))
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
        if let Some(seg) = p.segment() {
            if let Some(name_ref) = seg.name_ref() {
                segs.push(clean_ident(&name_ref.text()));
            } else if seg.self_token().is_some() {
                segs.push("self".to_string());
            } else if seg.super_token().is_some() {
                segs.push("super".to_string());
            } else if seg.crate_token().is_some() {
                segs.push("crate".to_string());
            } else if seg.self_type_token().is_some() {
                segs.push("Self".to_string());
            }
        }
        cur = p.qualifier();
    }
    segs.reverse();
    segs
}

pub fn extract_syntax_type(ty: &ast::Type) -> Option<SyntaxType> {
    match ty {
        ast::Type::RefType(r) => {
            let inner = r.ty().and_then(|t| extract_syntax_type(&t))?;
            Some(SyntaxType::Ref {
                mutable: r.mut_token().is_some(),
                inner: Box::new(inner),
            })
        }
        ast::Type::PtrType(p) => {
            let inner = p.ty().and_then(|t| extract_syntax_type(&t))?;
            Some(SyntaxType::Ptr {
                mutable: p.mut_token().is_some(),
                inner: Box::new(inner),
            })
        }
        ast::Type::ParenType(p) => p.ty().and_then(|t| extract_syntax_type(&t)),
        ast::Type::SliceType(s) => {
            let inner = s.ty().and_then(|t| extract_syntax_type(&t))?;
            Some(SyntaxType::Slice(Box::new(inner)))
        }
        ast::Type::ArrayType(a) => {
            let inner = a.ty().and_then(|t| extract_syntax_type(&t))?;
            Some(SyntaxType::Array(Box::new(inner)))
        }
        ast::Type::TupleType(t) => {
            let elems = t
                .fields()
                .map(|f| extract_syntax_type(&f).unwrap_or(SyntaxType::Infer))
                .collect();
            Some(SyntaxType::Tuple(elems))
        }
        ast::Type::NeverType(_) => Some(SyntaxType::Never),
        ast::Type::InferType(_) => Some(SyntaxType::Infer),
        ast::Type::FnPtrType(fp) => {
            let params = fp
                .param_list()
                .map(|pl| {
                    pl.params()
                        .map(|p| {
                            p.ty()
                                .and_then(|t| extract_syntax_type(&t))
                                .unwrap_or(SyntaxType::Infer)
                        })
                        .collect()
                })
                .unwrap_or_default();
            let ret = fp
                .ret_type()
                .and_then(|r| r.ty())
                .and_then(|t| extract_syntax_type(&t))
                .map(Box::new);
            Some(SyntaxType::FnPtr { params, ret })
        }
        ast::Type::DynTraitType(d) => {
            let bounds = extract_type_bounds(d.type_bound_list());
            if bounds.is_empty() {
                None
            } else {
                Some(SyntaxType::DynTrait(bounds))
            }
        }
        ast::Type::ImplTraitType(i) => {
            let bounds = extract_type_bounds(i.type_bound_list());
            if bounds.is_empty() {
                None
            } else {
                Some(SyntaxType::ImplTrait(bounds))
            }
        }
        ast::Type::PathType(pt) => {
            let path = pt.path()?;
            extract_path_syntax_type(&path)
        }
        _ => None,
    }
}

pub fn extract_path_syntax_type(path: &ast::Path) -> Option<SyntaxType> {
    // Handle `<SelfTy as Trait>::Assoc` or `<SelfTy>::Assoc`.
    if let Some(qual) = path.qualifier()
        && let Some((self_ty, trait_segments, trait_args)) = extract_type_anchor(&qual)
    {
        let assoc = path
            .segment()
            .and_then(|s| s.name_ref())
            .map(|nr| clean_ident(&nr.text()))?;
        return Some(SyntaxType::QualifiedPath {
            self_ty: Box::new(self_ty),
            trait_segments,
            trait_args,
            assoc,
        });
    }

    let segments = path_segments(path);
    if segments.is_empty() {
        return None;
    }
    let seg = path.segment()?;
    let (args, assoc_bindings) = extract_segment_args(&seg);
    Some(SyntaxType::Path {
        segments,
        args,
        assoc_bindings,
    })
}

fn extract_type_anchor(path: &ast::Path) -> Option<(SyntaxType, Vec<String>, Vec<SyntaxType>)> {
    let mut cur = Some(path.clone());
    let mut anchor = None;
    while let Some(p) = cur {
        if let Some(seg) = p.segment()
            && let Some(ta) = seg.type_anchor()
        {
            anchor = Some(ta);
            break;
        }
        cur = p.qualifier();
    }
    let ta = anchor?;
    let mut tys = ta.syntax().children().filter_map(ast::Type::cast);
    let self_ty = tys.next().and_then(|t| extract_syntax_type(&t))?;
    if let Some(trait_ast) = tys.next()
        && let Some(SyntaxType::Path { segments, args, .. }) = extract_syntax_type(&trait_ast)
    {
        return Some((self_ty, segments, args));
    }
    Some((self_ty, Vec::new(), Vec::new()))
}

pub fn extract_segment_args(seg: &ast::PathSegment) -> (Vec<SyntaxType>, Vec<(String, SyntaxType)>) {
    let mut args = Vec::new();
    let mut assoc_bindings = Vec::new();

    if let Some(pal) = seg.parenthesized_arg_list() {
        let params: Vec<SyntaxType> = pal
            .type_args()
            .map(|ta| {
                ta.ty()
                    .and_then(|t| extract_syntax_type(&t))
                    .unwrap_or(SyntaxType::Infer)
            })
            .collect();
        args.push(SyntaxType::Tuple(params));
        let ret = seg
            .ret_type()
            .and_then(|r| r.ty())
            .and_then(|t| extract_syntax_type(&t))
            .unwrap_or_else(|| SyntaxType::Tuple(Vec::new()));
        assoc_bindings.push(("Output".to_string(), ret));
        return (args, assoc_bindings);
    }

    if let Some(gal) = seg.generic_arg_list() {
        for arg in gal.generic_args() {
            match arg {
                ast::GenericArg::TypeArg(ta) => {
                    if let Some(t) = ta.ty().and_then(|t| extract_syntax_type(&t)) {
                        args.push(t);
                    }
                }
                ast::GenericArg::AssocTypeArg(ata) => {
                    if let Some(nr) = ata.name_ref()
                        && let Some(t) = ata.ty().and_then(|t| extract_syntax_type(&t))
                    {
                        assoc_bindings.push((clean_ident(&nr.text()), t));
                    }
                }
                _ => {}
            }
        }
    }

    (args, assoc_bindings)
}

pub fn extract_path_attr(m: &ast::Module) -> Option<String> {
    for attr in m.attrs() {
        if let Some(ast::Meta::KeyValueMeta(kv)) = attr.meta()
            && kv.path().is_some_and(|p| p.syntax().text() == "path")
            && let Some(ast::Expr::Literal(lit)) = kv.expr()
        {
            let raw = lit.syntax().text().to_string();
            let trimmed = raw.trim().trim_matches('"');
            if !trimmed.is_empty() {
                return Some(trimmed.to_string());
            }
        }
    }
    None
}

fn extract_doc_comments(node: &SyntaxNode) -> Option<String> {
    let mut lines = Vec::new();
    for child in node.children() {
        let Some(doc) = ast::DocComment::cast(child) else {
            continue;
        };
        let raw = doc.syntax().text().to_string();
        if let Some(rest) = raw.strip_prefix("///") {
            if !rest.starts_with('/') {
                lines.push(rest.strip_prefix(' ').unwrap_or(rest).to_string());
            }
        } else if let Some(rest) = raw.strip_prefix("/**")
            && let Some(inner) = rest.strip_suffix("*/")
        {
            for l in inner.lines() {
                let cleaned = l.trim().trim_start_matches('*').trim_start();
                lines.push(cleaned.to_string());
            }
        }
    }
    if lines.is_empty() {
        return None;
    }
    if lines.len() > 25 {
        lines.truncate(25);
        lines.push("...".to_string());
    }
    Some(lines.join("\n"))
}

fn item_header(node: &SyntaxNode) -> String {
    let mut out = String::new();
    let mut started = false;
    for event in node.preorder_with_tokens() {
        let WalkEvent::Enter(elem) = event else {
            continue;
        };
        match elem {
            ra_ap_syntax::NodeOrToken::Node(n) => {
                if !started && n.kind() == SyntaxKind::ATTR {
                    continue;
                }
            }
            ra_ap_syntax::NodeOrToken::Token(tok) => {
                let kind = tok.kind();
                if matches!(
                    kind,
                    SyntaxKind::COMMENT
                        | SyntaxKind::OUTER_DOC_COMMENT
                        | SyntaxKind::INNER_DOC_COMMENT
                ) {
                    continue;
                }
                if !started {
                    if kind == SyntaxKind::WHITESPACE {
                        continue;
                    }
                    if tok
                        .parent_ancestors()
                        .any(|a| a.kind() == SyntaxKind::ATTR && a != *node)
                    {
                        continue;
                    }
                    started = true;
                }
                if kind == SyntaxKind::L_CURLY || kind == SyntaxKind::SEMICOLON {
                    break;
                }
                if kind == SyntaxKind::WHITESPACE {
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
        }
    }
    out.trim().to_string()
}

pub fn clean_ident(raw: &str) -> String {
    raw.strip_prefix("r#").unwrap_or(raw).to_string()
}

pub fn find_ident_occurrences(src: &str, name: &str) -> Vec<Span> {
    if !contains_ident_word(src.as_bytes(), name.as_bytes()) {
        return Vec::new();
    }
    let parsed = SourceFile::parse(src, Edition::CURRENT);
    let line_index = LineIndex::new(src);
    let mut spans = Vec::new();
    for event in parsed.syntax_node().preorder_with_tokens() {
        if let WalkEvent::Enter(ra_ap_syntax::NodeOrToken::Token(tok)) = event
            && tok.kind() == SyntaxKind::IDENT
        {
            let text = tok.text();
            let cleaned = text.strip_prefix("r#").unwrap_or(text);
            if cleaned == name {
                spans.push(line_index.span(src, tok.text_range()));
            }
        }
    }
    spans
}

fn contains_ident_word(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() {
        return false;
    }
    let is_word = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    for pos in memchr::memmem::find_iter(haystack, needle) {
        let before_ok = pos == 0 || !is_word(haystack[pos - 1]);
        let end = pos + needle.len();
        let after_ok = end == haystack.len() || !is_word(haystack[end]);
        if before_ok && after_ok {
            return true;
        }
    }
    false
}
