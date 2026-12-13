use std::path::{Path, PathBuf};
use std::str::FromStr;

use lsp_server::{Connection, ErrorCode, Message, Notification, Request, RequestId, Response};
use lsp_types::notification::{
    DidChangeTextDocument, DidChangeWatchedFiles, DidCloseTextDocument, DidOpenTextDocument,
    DidSaveTextDocument, Notification as LspNotification,
};
use lsp_types::request::{
    DocumentSymbolRequest, GotoDeclaration, GotoDefinition, GotoImplementation, GotoTypeDefinition,
    HoverRequest, References, Request as LspRequest, WorkspaceSymbolRequest,
};
use lsp_types::{
    DeclarationCapability, DocumentSymbol, DocumentSymbolResponse, GotoDefinitionResponse, Hover,
    HoverContents, HoverProviderCapability, ImplementationProviderCapability, InitializeParams,
    Location as LspLocation, MarkupContent, MarkupKind, OneOf, Position, Range, SaveOptions,
    ServerCapabilities, SymbolInformation, SymbolKind, TextDocumentSyncCapability,
    TextDocumentSyncKind, TextDocumentSyncOptions, TextDocumentSyncSaveOptions,
    TypeDefinitionProviderCapability, Uri, WorkspaceSymbolResponse,
};

use crate::index::WorkspaceIndex;
use crate::parse::{DefKind, Pos, Span};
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
        ..Default::default()
    }
}

pub fn run_stdio() -> Result<(), Box<dyn std::error::Error>> {
    let (connection, io_threads) = Connection::stdio();
    let caps = serde_json::to_value(server_capabilities())?;
    let init_value = connection.initialize(caps)?;
    let init_params: InitializeParams = serde_json::from_value(init_value)?;

    let root = extract_workspace_root(&init_params)
        .unwrap_or_else(|| std::env::current_dir().unwrap_or_else(|_| PathBuf::from(".")));
    let mut index = WorkspaceIndex::scan(&root);

    for msg in &connection.receiver {
        match msg {
            Message::Request(req) => {
                if connection.handle_shutdown(&req)? {
                    break;
                }
                let resp = handle_request(&mut index, req);
                connection.sender.send(Message::Response(resp))?;
            }
            Message::Notification(not) => {
                handle_notification(&mut index, not);
            }
            Message::Response(_) => {}
        }
    }

    drop(connection);
    io_threads.join()?;
    Ok(())
}

fn extract_workspace_root(params: &InitializeParams) -> Option<PathBuf> {
    if let Some(folders) = &params.workspace_folders
        && let Some(first) = folders.first()
        && let Some(path) = uri_to_path(&first.uri)
    {
        return Some(path);
    }
    #[allow(deprecated)]
    if let Some(uri) = &params.root_uri
        && let Some(path) = uri_to_path(uri)
    {
        return Some(path);
    }
    #[allow(deprecated)]
    if let Some(path) = &params.root_path {
        return Some(PathBuf::from(path));
    }
    None
}

fn handle_notification(index: &mut WorkspaceIndex, not: Notification) {
    match not.method.as_str() {
        DidOpenTextDocument::METHOD => {
            if let Ok(params) =
                serde_json::from_value::<lsp_types::DidOpenTextDocumentParams>(not.params)
                && let Some(path) = uri_to_path(&params.text_document.uri)
            {
                index.open_file(&path, params.text_document.text);
            }
        }
        DidChangeTextDocument::METHOD => {
            if let Ok(params) =
                serde_json::from_value::<lsp_types::DidChangeTextDocumentParams>(not.params)
                && let Some(path) = uri_to_path(&params.text_document.uri)
                && let Some(change) = params.content_changes.into_iter().last()
            {
                index.change_file(&path, change.text);
            }
        }
        DidCloseTextDocument::METHOD => {
            if let Ok(params) =
                serde_json::from_value::<lsp_types::DidCloseTextDocumentParams>(not.params)
                && let Some(path) = uri_to_path(&params.text_document.uri)
            {
                index.close_file(&path);
            }
        }
        DidSaveTextDocument::METHOD => {
            if let Ok(params) =
                serde_json::from_value::<lsp_types::DidSaveTextDocumentParams>(not.params)
                && let Some(path) = uri_to_path(&params.text_document.uri)
            {
                if let Some(text) = params.text {
                    index.change_file(&path, text);
                } else {
                    index.reload_file_from_disk(&path);
                }
            }
        }
        DidChangeWatchedFiles::METHOD => {
            if let Ok(params) =
                serde_json::from_value::<lsp_types::DidChangeWatchedFilesParams>(not.params)
            {
                for ev in params.changes {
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

fn handle_request(index: &mut WorkspaceIndex, req: Request) -> Response {
    let id = req.id.clone();
    match req.method.as_str() {
        GotoDefinition::METHOD => {
            let Ok(params) =
                serde_json::from_value::<lsp_types::GotoDefinitionParams>(req.params)
            else {
                return invalid_params(id);
            };
            let pos = from_lsp_pos(params.text_document_position_params.position);
            let locs = uri_to_path(&params.text_document_position_params.text_document.uri)
                .map(|p| query::definition(index, &p, pos))
                .unwrap_or_default();
            ok_response(id, to_goto_response(locs))
        }
        GotoDeclaration::METHOD => {
            let Ok(params) =
                serde_json::from_value::<lsp_types::request::GotoDeclarationParams>(req.params)
            else {
                return invalid_params(id);
            };
            let pos = from_lsp_pos(params.text_document_position_params.position);
            let locs = uri_to_path(&params.text_document_position_params.text_document.uri)
                .map(|p| query::declaration(index, &p, pos))
                .unwrap_or_default();
            ok_response(id, to_goto_response(locs))
        }
        GotoImplementation::METHOD => {
            let Ok(params) =
                serde_json::from_value::<lsp_types::request::GotoImplementationParams>(req.params)
            else {
                return invalid_params(id);
            };
            let pos = from_lsp_pos(params.text_document_position_params.position);
            let locs = uri_to_path(&params.text_document_position_params.text_document.uri)
                .map(|p| query::implementation(index, &p, pos))
                .unwrap_or_default();
            ok_response(id, to_goto_response(locs))
        }
        GotoTypeDefinition::METHOD => {
            let Ok(params) =
                serde_json::from_value::<lsp_types::request::GotoTypeDefinitionParams>(req.params)
            else {
                return invalid_params(id);
            };
            let pos = from_lsp_pos(params.text_document_position_params.position);
            let locs = uri_to_path(&params.text_document_position_params.text_document.uri)
                .map(|p| query::type_definition(index, &p, pos))
                .unwrap_or_default();
            ok_response(id, to_goto_response(locs))
        }
        References::METHOD => {
            let Ok(params) = serde_json::from_value::<lsp_types::ReferenceParams>(req.params)
            else {
                return invalid_params(id);
            };
            let pos = from_lsp_pos(params.text_document_position.position);
            let include_decl = params.context.include_declaration;
            let locs: Vec<LspLocation> =
                uri_to_path(&params.text_document_position.text_document.uri)
                    .map(|p| query::references(index, &p, pos, include_decl))
                    .unwrap_or_default()
                    .into_iter()
                    .filter_map(to_lsp_location)
                    .collect();
            ok_response(id, locs)
        }
        DocumentSymbolRequest::METHOD => {
            let Ok(params) =
                serde_json::from_value::<lsp_types::DocumentSymbolParams>(req.params)
            else {
                return invalid_params(id);
            };
            let syms = uri_to_path(&params.text_document.uri)
                .and_then(|p| index.file_id(&p))
                .map(|fid| build_document_symbols(index, fid))
                .unwrap_or_default();
            ok_response(id, Some(DocumentSymbolResponse::Nested(syms)))
        }
        WorkspaceSymbolRequest::METHOD => {
            let Ok(params) =
                serde_json::from_value::<lsp_types::WorkspaceSymbolParams>(req.params)
            else {
                return invalid_params(id);
            };
            let items: Vec<SymbolInformation> = query::workspace_symbols(index, &params.query)
                .into_iter()
                .filter_map(|item| {
                    let uri = path_to_uri(&item.path)?;
                    #[allow(deprecated)]
                    Some(SymbolInformation {
                        name: item.name,
                        kind: to_symbol_kind(item.kind),
                        tags: None,
                        deprecated: None,
                        location: LspLocation {
                            uri,
                            range: to_lsp_range(item.span),
                        },
                        container_name: item.container,
                    })
                })
                .collect();
            ok_response(id, Some(WorkspaceSymbolResponse::Flat(items)))
        }
        HoverRequest::METHOD => {
            let Ok(params) = serde_json::from_value::<lsp_types::HoverParams>(req.params) else {
                return invalid_params(id);
            };
            let pos = from_lsp_pos(params.text_document_position_params.position);
            let hover = uri_to_path(&params.text_document_position_params.text_document.uri)
                .and_then(|p| query::hover(index, &p, pos))
                .map(|info| Hover {
                    contents: HoverContents::Markup(MarkupContent {
                        kind: MarkupKind::Markdown,
                        value: info.markdown,
                    }),
                    range: info.span.map(to_lsp_range),
                });
            ok_response(id, hover)
        }
        _ => Response::new_err(
            id,
            ErrorCode::MethodNotFound as i32,
            format!("method not supported: {}", req.method),
        ),
    }
}

fn build_document_symbols(
    index: &WorkspaceIndex,
    fid: crate::index::FileId,
) -> Vec<DocumentSymbol> {
    let summary = &index.get_file(fid).summary;
    let mut top_level: Vec<DocumentSymbol> = Vec::new();
    let mut children_by_container: rustc_hash::FxHashMap<String, Vec<DocumentSymbol>> =
        Default::default();

    for def in &summary.defs {
        #[allow(deprecated)]
        let sym = DocumentSymbol {
            name: def.name.clone(),
            detail: def.trait_name.as_ref().map(|t| format!("impl {t}")),
            kind: to_symbol_kind(def.kind),
            tags: None,
            deprecated: None,
            range: to_lsp_range(def.full_span),
            selection_range: to_lsp_range(def.name_span),
            children: None,
        };
        if let Some(container) = &def.container {
            children_by_container
                .entry(container.clone())
                .or_default()
                .push(sym);
        } else {
            top_level.push(sym);
        }
    }

    for sym in &mut top_level {
        if let Some(children) = children_by_container.remove(&sym.name) {
            sym.children = Some(children);
        }
    }
    // Any impl methods whose struct/trait lives in another file appear at top level under `Type::method`.
    for (container, mut orphans) in children_by_container {
        for sym in &mut orphans {
            sym.name = format!("{container}::{}", sym.name);
        }
        top_level.extend(orphans);
    }

    top_level.sort_by_key(|s| (s.selection_range.start.line, s.selection_range.start.character));
    top_level
}

fn to_symbol_kind(kind: DefKind) -> SymbolKind {
    match kind {
        DefKind::Struct => SymbolKind::STRUCT,
        DefKind::Enum => SymbolKind::ENUM,
        DefKind::Variant => SymbolKind::ENUM_MEMBER,
        DefKind::Union => SymbolKind::STRUCT,
        DefKind::Trait => SymbolKind::INTERFACE,
        DefKind::TypeAlias => SymbolKind::TYPE_PARAMETER,
        DefKind::Function => SymbolKind::FUNCTION,
        DefKind::Method => SymbolKind::METHOD,
        DefKind::Const => SymbolKind::CONSTANT,
        DefKind::Static => SymbolKind::VARIABLE,
        DefKind::Macro => SymbolKind::FUNCTION,
        DefKind::Module => SymbolKind::MODULE,
        DefKind::Field => SymbolKind::FIELD,
    }
}

fn to_goto_response(locs: Vec<query::Location>) -> Option<GotoDefinitionResponse> {
    let lsp_locs: Vec<LspLocation> = locs.into_iter().filter_map(to_lsp_location).collect();
    match lsp_locs.len() {
        0 => None,
        1 => Some(GotoDefinitionResponse::Scalar(
            lsp_locs.into_iter().next().unwrap(),
        )),
        _ => Some(GotoDefinitionResponse::Array(lsp_locs)),
    }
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
    let parsed = url::Url::parse(uri.as_str()).ok()?;
    parsed.to_file_path().ok()
}

pub fn path_to_uri(path: &Path) -> Option<Uri> {
    let url = url::Url::from_file_path(path).ok()?;
    Uri::from_str(url.as_str()).ok()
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
