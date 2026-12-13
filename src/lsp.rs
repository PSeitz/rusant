use std::path::{Path, PathBuf};
use std::str::FromStr;

use lsp_server::{Connection, ErrorCode, Message, Notification, Request, RequestId, Response};
use lsp_types::notification::{
    DidChangeConfiguration, DidChangeTextDocument, DidChangeWatchedFiles, DidCloseTextDocument,
    DidOpenTextDocument, DidSaveTextDocument, Notification as LspNotification,
};
use lsp_types::request::{
    DocumentSymbolRequest, GotoDeclaration, GotoDefinition, GotoImplementation, GotoTypeDefinition,
    HoverRequest, PrepareRenameRequest, References, Rename, Request as LspRequest,
    WorkspaceSymbolRequest,
};
use lsp_types::{
    DeclarationCapability, DocumentSymbol, DocumentSymbolResponse, GotoDefinitionResponse, Hover,
    HoverContents, HoverProviderCapability, ImplementationProviderCapability, InitializeParams,
    Location as LspLocation, MarkupContent, MarkupKind, OneOf, Position, PrepareRenameResponse,
    Range, RenameOptions, SaveOptions, ServerCapabilities, SymbolInformation, SymbolKind,
    TextDocumentSyncCapability, TextDocumentSyncKind, TextDocumentSyncOptions,
    TextDocumentSyncSaveOptions, TextEdit, TypeDefinitionProviderCapability, Uri, WorkspaceEdit,
    WorkspaceSymbolResponse,
};

use crate::index::{FileId, WorkspaceIndex};
use crate::parse::{DefKind, LineIndex, Pos, Span};
use crate::query;

pub fn server_capabilities() -> ServerCapabilities {
    ServerCapabilities {
        text_document_sync: Some(TextDocumentSyncCapability::Options(
            TextDocumentSyncOptions {
                open_close: Some(true),
                change: Some(TextDocumentSyncKind::FULL),
                save: Some(TextDocumentSyncSaveOptions::SaveOptions(SaveOptions {
                    include_text: Some(false),
                })),
                ..Default::default()
            },
        )),
        definition_provider: Some(OneOf::Left(true)),
        declaration_provider: Some(DeclarationCapability::Simple(true)),
        implementation_provider: Some(ImplementationProviderCapability::Simple(true)),
        type_definition_provider: Some(TypeDefinitionProviderCapability::Simple(true)),
        references_provider: Some(OneOf::Left(true)),
        document_symbol_provider: Some(OneOf::Left(true)),
        workspace_symbol_provider: Some(OneOf::Left(true)),
        hover_provider: Some(HoverProviderCapability::Simple(true)),
        rename_provider: Some(OneOf::Right(RenameOptions {
            prepare_provider: Some(true),
            work_done_progress_options: Default::default(),
        })),
        ..Default::default()
    }
}

#[derive(Debug, Clone, Copy)]
pub struct ServerConfig {
    pub exclude_tests: bool,
}

impl Default for ServerConfig {
    fn default() -> Self {
        Self {
            exclude_tests: true,
        }
    }
}

fn apply_settings(config: &mut ServerConfig, val: &serde_json::Value) {
    let flag = val
        .pointer("/rusant/references/excludeTests")
        .or_else(|| val.pointer("/references/excludeTests"))
        .or_else(|| val.pointer("/excludeTests"))
        .and_then(|v| v.as_bool());
    if let Some(b) = flag {
        config.exclude_tests = b;
    }
}

pub fn run_stdio(mut config: ServerConfig) -> Result<(), Box<dyn std::error::Error>> {
    let (connection, io_threads) = Connection::stdio();
    let init_params: InitializeParams = serde_json::from_value(
        connection.initialize(serde_json::to_value(server_capabilities())?)?,
    )?;
    if let Some(opts) = &init_params.initialization_options {
        apply_settings(&mut config, opts);
    }
    let mut index = extract_workspace_root(&init_params).map(|r| WorkspaceIndex::scan(&r));

    for msg in &connection.receiver {
        match msg {
            Message::Request(req) => {
                if connection.handle_shutdown(&req)? {
                    break;
                }
                let idx = ensure_index(&mut index, extract_doc_path(&req.params).as_deref());
                connection
                    .sender
                    .send(Message::Response(handle_request(idx, &config, req)))?;
            }
            Message::Notification(not) => {
                if not.method == DidChangeConfiguration::METHOD {
                    if let Ok(p) = serde_json::from_value::<lsp_types::DidChangeConfigurationParams>(
                        not.params,
                    ) {
                        apply_settings(&mut config, &p.settings);
                    }
                    continue;
                }
                if let Some(path) = extract_doc_path(&not.params) {
                    let idx = ensure_index(&mut index, Some(&path));
                    handle_notification(idx, &mut config, not);
                } else if let Some(idx) = index.as_mut() {
                    handle_notification(idx, &mut config, not);
                }
            }
            Message::Response(_) => {}
        }
    }
    drop(connection);
    io_threads.join()?;
    Ok(())
}

fn ensure_index<'a>(
    index: &'a mut Option<WorkspaceIndex>,
    doc_path: Option<&Path>,
) -> &'a mut WorkspaceIndex {
    index.get_or_insert_with(|| {
        let cwd = std::env::current_dir().ok();
        let root = cwd
            .as_deref()
            .filter(|d| d.join("Cargo.toml").is_file())
            .map(Path::to_path_buf)
            .or_else(|| doc_path.and_then(find_root_from_file))
            .or(cwd)
            .unwrap_or_else(|| PathBuf::from("."));
        WorkspaceIndex::scan(&root)
    })
}

fn extract_doc_path(params: &serde_json::Value) -> Option<PathBuf> {
    let uri_str = params
        .pointer("/textDocument/uri")
        .and_then(|v| v.as_str())?;
    let uri = Uri::from_str(uri_str).ok()?;
    uri_to_path(&uri)
}

fn find_root_from_file(path: &Path) -> Option<PathBuf> {
    let start = if path.is_dir() { path } else { path.parent()? };
    for dir in start.ancestors() {
        if dir.join("Cargo.toml").is_file() {
            return Some(dir.to_path_buf());
        }
    }
    for dir in start.ancestors() {
        if dir.join(".git").exists() {
            return Some(dir.to_path_buf());
        }
    }
    Some(start.to_path_buf())
}

#[allow(deprecated)]
fn extract_workspace_root(params: &InitializeParams) -> Option<PathBuf> {
    params
        .workspace_folders
        .as_ref()
        .and_then(|fs| fs.first())
        .and_then(|f| uri_to_path(&f.uri))
        .or_else(|| params.root_uri.as_ref().and_then(uri_to_path))
        .or_else(|| params.root_path.as_ref().map(PathBuf::from))
}

fn handle_notification(index: &mut WorkspaceIndex, config: &mut ServerConfig, not: Notification) {
    match not.method.as_str() {
        DidChangeConfiguration::METHOD => {
            if let Ok(p) =
                serde_json::from_value::<lsp_types::DidChangeConfigurationParams>(not.params)
            {
                apply_settings(config, &p.settings);
            }
        }
        DidOpenTextDocument::METHOD => {
            if let Ok(p) =
                serde_json::from_value::<lsp_types::DidOpenTextDocumentParams>(not.params)
                && let Some(path) = uri_to_path(&p.text_document.uri)
            {
                index.set_file_text(&path, p.text_document.text);
            }
        }
        DidChangeTextDocument::METHOD => {
            if let Ok(p) =
                serde_json::from_value::<lsp_types::DidChangeTextDocumentParams>(not.params)
                && let Some(path) = uri_to_path(&p.text_document.uri)
                && let Some(ch) = p.content_changes.into_iter().last()
            {
                index.set_file_text(&path, ch.text);
            }
        }
        DidCloseTextDocument::METHOD => {
            if let Ok(p) =
                serde_json::from_value::<lsp_types::DidCloseTextDocumentParams>(not.params)
                && let Some(path) = uri_to_path(&p.text_document.uri)
            {
                index.close_file(&path);
            }
        }
        DidSaveTextDocument::METHOD => {
            if let Ok(p) =
                serde_json::from_value::<lsp_types::DidSaveTextDocumentParams>(not.params)
                && let Some(path) = uri_to_path(&p.text_document.uri)
            {
                if let Some(text) = p.text {
                    index.set_file_text(&path, text);
                } else {
                    index.reload_file_from_disk(&path);
                }
            }
        }
        DidChangeWatchedFiles::METHOD => {
            if let Ok(p) =
                serde_json::from_value::<lsp_types::DidChangeWatchedFilesParams>(not.params)
            {
                for ev in p.changes {
                    if let Some(path) = uri_to_path(&ev.uri)
                        && path.extension().and_then(|e| e.to_str()) == Some("rs")
                    {
                        index.reload_file_from_disk(&path);
                    }
                }
            }
        }
        _ => {}
    }
}

fn handle_request(index: &mut WorkspaceIndex, config: &ServerConfig, req: Request) -> Response {
    let id = req.id.clone();
    match req.method.as_str() {
        GotoDefinition::METHOD | GotoDeclaration::METHOD => {
            handle_goto(id, req.params, |p, pos| query::definition(index, p, pos))
        }
        GotoImplementation::METHOD => handle_goto(id, req.params, |p, pos| {
            query::implementation(index, p, pos)
        }),
        GotoTypeDefinition::METHOD => handle_goto(id, req.params, |p, pos| {
            query::type_definition(index, p, pos)
        }),
        References::METHOD => {
            let Ok(p) = serde_json::from_value::<lsp_types::ReferenceParams>(req.params) else {
                return invalid_params(id);
            };
            let pos = from_lsp_pos(p.text_document_position.position);
            let locs: Vec<LspLocation> = uri_to_path(&p.text_document_position.text_document.uri)
                .map(|path| {
                    query::references(
                        index,
                        &path,
                        pos,
                        query::RefOptions {
                            include_declaration: p.context.include_declaration,
                            exclude_tests: config.exclude_tests,
                        },
                    )
                })
                .unwrap_or_default()
                .into_iter()
                .filter_map(to_lsp_location)
                .collect();
            ok_response(id, locs)
        }
        DocumentSymbolRequest::METHOD => {
            let Ok(p) = serde_json::from_value::<lsp_types::DocumentSymbolParams>(req.params)
            else {
                return invalid_params(id);
            };
            let syms = uri_to_path(&p.text_document.uri)
                .and_then(|path| index.file_id(&path))
                .map(|fid| build_document_symbols(index, fid))
                .unwrap_or_default();
            ok_response(id, Some(DocumentSymbolResponse::Nested(syms)))
        }
        WorkspaceSymbolRequest::METHOD => {
            let Ok(p) = serde_json::from_value::<lsp_types::WorkspaceSymbolParams>(req.params)
            else {
                return invalid_params(id);
            };
            let items: Vec<SymbolInformation> = query::workspace_symbols(index, &p.query)
                .into_iter()
                .filter_map(|item| {
                    #[allow(deprecated)]
                    Some(SymbolInformation {
                        name: item.name,
                        kind: to_symbol_kind(item.kind),
                        tags: None,
                        deprecated: None,
                        location: to_lsp_location(item.location)?,
                        container_name: item.container,
                    })
                })
                .collect();
            ok_response(id, Some(WorkspaceSymbolResponse::Flat(items)))
        }
        HoverRequest::METHOD => {
            let Ok(p) = serde_json::from_value::<lsp_types::HoverParams>(req.params) else {
                return invalid_params(id);
            };
            let pos = from_lsp_pos(p.text_document_position_params.position);
            let hover = uri_to_path(&p.text_document_position_params.text_document.uri)
                .and_then(|path| query::hover(index, &path, pos))
                .map(|info| Hover {
                    contents: HoverContents::Markup(MarkupContent {
                        kind: MarkupKind::Markdown,
                        value: info.markdown,
                    }),
                    range: info.span.map(to_lsp_range),
                });
            ok_response(id, hover)
        }
        PrepareRenameRequest::METHOD => {
            let Ok(p) = serde_json::from_value::<lsp_types::TextDocumentPositionParams>(req.params)
            else {
                return invalid_params(id);
            };
            let pos = from_lsp_pos(p.position);
            let resp = uri_to_path(&p.text_document.uri)
                .and_then(|path| query::prepare_rename(index, &path, pos))
                .map(
                    |(span, placeholder)| PrepareRenameResponse::RangeWithPlaceholder {
                        range: to_lsp_range(span),
                        placeholder,
                    },
                );
            ok_response(id, resp)
        }
        Rename::METHOD => {
            let Ok(p) = serde_json::from_value::<lsp_types::RenameParams>(req.params) else {
                return invalid_params(id);
            };
            let pos = from_lsp_pos(p.text_document_position.position);
            let Some(path) = uri_to_path(&p.text_document_position.text_document.uri) else {
                return invalid_params(id);
            };
            match query::rename(index, &path, pos, &p.new_name) {
                Ok(file_edits) => {
                    let mut changes = std::collections::HashMap::new();
                    for (fpath, edits) in file_edits {
                        if let Some(uri) = path_to_uri(&fpath) {
                            changes.insert(
                                uri,
                                edits
                                    .into_iter()
                                    .map(|e| TextEdit {
                                        range: to_lsp_range(e.span),
                                        new_text: e.new_text,
                                    })
                                    .collect(),
                            );
                        }
                    }
                    ok_response(
                        id,
                        WorkspaceEdit {
                            changes: Some(changes),
                            ..Default::default()
                        },
                    )
                }
                Err(msg) => Response::new_err(id, ErrorCode::InvalidParams as i32, msg),
            }
        }
        _ => Response::new_err(
            id,
            ErrorCode::MethodNotFound as i32,
            format!("method not supported: {}", req.method),
        ),
    }
}

fn build_document_symbols(index: &WorkspaceIndex, fid: FileId) -> Vec<DocumentSymbol> {
    let file = index.get_file(fid);
    let src = index.file_text(&file.path);
    let line_index = src.as_deref().map(LineIndex::new);
    let mut top_level = Vec::new();
    let mut by_container: rustc_hash::FxHashMap<String, Vec<DocumentSymbol>> = Default::default();

    for def in &file.summary.defs {
        let full_span = match (&src, &line_index) {
            (Some(s), Some(li)) => li.span(s, def.range),
            _ => def.name_span,
        };
        #[allow(deprecated)]
        let sym = DocumentSymbol {
            name: def.name.clone(),
            detail: def.trait_name.as_ref().map(|t| format!("impl {t}")),
            kind: to_symbol_kind(def.kind),
            tags: None,
            deprecated: None,
            range: to_lsp_range(full_span),
            selection_range: to_lsp_range(def.name_span),
            children: None,
        };
        if let Some(c) = &def.container {
            by_container.entry(c.clone()).or_default().push(sym);
        } else {
            top_level.push(sym);
        }
    }
    for sym in &mut top_level {
        if let Some(children) = by_container.remove(&sym.name) {
            sym.children = Some(children);
        }
    }
    for (container, mut orphans) in by_container {
        for sym in &mut orphans {
            sym.name = format!("{container}::{}", sym.name);
        }
        top_level.extend(orphans);
    }
    top_level.sort_by_key(|s| {
        (
            s.selection_range.start.line,
            s.selection_range.start.character,
        )
    });
    top_level
}

fn to_symbol_kind(kind: DefKind) -> SymbolKind {
    match kind {
        DefKind::Struct | DefKind::Union => SymbolKind::STRUCT,
        DefKind::Enum => SymbolKind::ENUM,
        DefKind::Variant => SymbolKind::ENUM_MEMBER,
        DefKind::Trait => SymbolKind::INTERFACE,
        DefKind::TypeAlias => SymbolKind::TYPE_PARAMETER,
        DefKind::Function | DefKind::Macro => SymbolKind::FUNCTION,
        DefKind::Method => SymbolKind::METHOD,
        DefKind::Const => SymbolKind::CONSTANT,
        DefKind::Static => SymbolKind::VARIABLE,
        DefKind::Module => SymbolKind::MODULE,
        DefKind::Field => SymbolKind::FIELD,
    }
}

fn handle_goto(
    id: RequestId,
    raw: serde_json::Value,
    query_fn: impl FnOnce(&Path, Pos) -> Vec<query::Location>,
) -> Response {
    let Ok(p) = serde_json::from_value::<lsp_types::GotoDefinitionParams>(raw) else {
        return invalid_params(id);
    };
    let pos = from_lsp_pos(p.text_document_position_params.position);
    let locs: Vec<LspLocation> = uri_to_path(&p.text_document_position_params.text_document.uri)
        .map(|path| query_fn(&path, pos))
        .unwrap_or_default()
        .into_iter()
        .filter_map(to_lsp_location)
        .collect();
    let resp = match locs.len() {
        0 => None,
        1 => Some(GotoDefinitionResponse::Scalar(
            locs.into_iter().next().unwrap(),
        )),
        _ => Some(GotoDefinitionResponse::Array(locs)),
    };
    ok_response(id, resp)
}

fn to_lsp_location(loc: query::Location) -> Option<LspLocation> {
    Some(LspLocation {
        uri: path_to_uri(&loc.path)?,
        range: to_lsp_range(loc.span),
    })
}
fn from_lsp_pos(p: Position) -> Pos {
    Pos {
        line: p.line,
        col: p.character,
    }
}
fn to_lsp_range(s: Span) -> Range {
    Range {
        start: Position {
            line: s.start.line,
            character: s.start.col,
        },
        end: Position {
            line: s.end.line,
            character: s.end.col,
        },
    }
}
pub fn uri_to_path(uri: &Uri) -> Option<PathBuf> {
    url::Url::parse(uri.as_str()).ok()?.to_file_path().ok()
}
pub fn path_to_uri(path: &Path) -> Option<Uri> {
    Uri::from_str(url::Url::from_file_path(path).ok()?.as_str()).ok()
}

fn ok_response<T: serde::Serialize>(id: RequestId, result: T) -> Response {
    match serde_json::to_value(result) {
        Ok(val) => Response::new_ok(id, val),
        Err(e) => Response::new_err(id, ErrorCode::InternalError as i32, e.to_string()),
    }
}
fn invalid_params(id: RequestId) -> Response {
    Response::new_err(id, ErrorCode::InvalidParams as i32, "invalid params".into())
}
