use std::path::{Path, PathBuf};
use std::str::FromStr;

use lsp_server::{Connection, ErrorCode, Message, Notification, Request, RequestId, Response};
use lsp_types::notification::{
    DidChangeConfiguration, DidChangeTextDocument, DidChangeWatchedFiles, DidCloseTextDocument,
    DidOpenTextDocument, DidSaveTextDocument, Notification as LspNotification,
};
use lsp_types::request::{
    DocumentSymbolRequest, GotoDeclaration, GotoDefinition, GotoImplementation, GotoTypeDefinition,
    HoverRequest, InlayHintRequest, PrepareRenameRequest, References, Rename,
    Request as LspRequest, WorkspaceSymbolRequest,
};
use lsp_types::{
    DeclarationCapability, DocumentSymbol, DocumentSymbolResponse, GotoDefinitionResponse, Hover,
    HoverContents, HoverProviderCapability, ImplementationProviderCapability, InitializeParams,
    InlayHint, InlayHintKind, InlayHintLabel, Location as LspLocation, MarkupContent, MarkupKind,
    OneOf, Position, PrepareRenameResponse, Range, RenameOptions, SaveOptions, ServerCapabilities,
    SymbolInformation, SymbolKind, TextDocumentSyncCapability, TextDocumentSyncKind,
    TextDocumentSyncOptions, TextDocumentSyncSaveOptions, TextEdit,
    TypeDefinitionProviderCapability, Uri, WorkspaceEdit, WorkspaceSymbolResponse,
};
use serde::de::DeserializeOwned;

use crate::index::{DefRef, FileId, WorkspaceIndex, canonicalize_or_keep, resolve_workspace_root};
use crate::parse::{DefKind, DefOwner, LineIndex, Pos, Span};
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
        inlay_hint_provider: Some(OneOf::Left(true)),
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
    if let Some(b) = [
        "/rusant/references/excludeTests",
        "/references/excludeTests",
        "/excludeTests",
    ]
    .into_iter()
    .find_map(|p| val.pointer(p).and_then(|v| v.as_bool()))
    {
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
    let mut workspaces = WorkspaceSet::default();
    if let Some(root) = extract_workspace_root(&init_params).or_else(|| {
        std::env::current_dir()
            .ok()
            .and_then(|d| find_project_root(&d))
    }) {
        workspaces.add_root(&root);
    }

    for msg in &connection.receiver {
        match msg {
            Message::Request(req) => {
                if connection.handle_shutdown(&req)? {
                    break;
                }
                let doc_path = request_doc_path(&req.params);
                let idx = workspaces.for_doc(doc_path.as_deref());
                connection
                    .sender
                    .send(Message::Response(handle_request(idx, &config, req)))?;
            }
            Message::Notification(not) => handle_notification(&mut workspaces, &mut config, not),
            Message::Response(_) => {}
        }
    }
    drop(connection);
    io_threads.join()?;
    Ok(())
}

fn on_notif<P: DeserializeOwned>(raw: serde_json::Value, f: impl FnOnce(P)) {
    if let Ok(p) = serde_json::from_value(raw) {
        f(p);
    }
}

fn handle_notification(
    workspaces: &mut WorkspaceSet,
    config: &mut ServerConfig,
    not: Notification,
) {
    match not.method.as_str() {
        DidChangeConfiguration::METHOD => {
            on_notif::<lsp_types::DidChangeConfigurationParams>(not.params, |p| {
                apply_settings(config, &p.settings);
            });
        }
        DidChangeWatchedFiles::METHOD => {
            on_notif::<lsp_types::DidChangeWatchedFilesParams>(not.params, |p| {
                for ev in p.changes {
                    if let Some(path) = uri_to_path(&ev.uri)
                        && path.extension().and_then(|e| e.to_str()) == Some("rs")
                        && let Some(idx) = workspaces.existing_for_doc(&path)
                    {
                        idx.reload_from_disk(&path);
                    }
                }
            });
        }
        DidCloseTextDocument::METHOD => {
            if let Some(path) = request_doc_path(&not.params)
                && let Some(idx) = workspaces.existing_for_doc(&path)
            {
                idx.close_file(&path);
            }
        }
        DidOpenTextDocument::METHOD => {
            on_notif::<lsp_types::DidOpenTextDocumentParams>(not.params, |p| {
                if let Some(path) = uri_to_path(&p.text_document.uri) {
                    workspaces
                        .for_doc(Some(&path))
                        .set_file_text(&path, p.text_document.text);
                }
            });
        }
        DidChangeTextDocument::METHOD => {
            on_notif::<lsp_types::DidChangeTextDocumentParams>(not.params, |p| {
                if let Some(path) = uri_to_path(&p.text_document.uri)
                    && let Some(ch) = p.content_changes.into_iter().last()
                {
                    workspaces
                        .for_doc(Some(&path))
                        .set_file_text(&path, ch.text);
                }
            });
        }
        DidSaveTextDocument::METHOD => {
            on_notif::<lsp_types::DidSaveTextDocumentParams>(not.params, |p| {
                if let Some(path) = uri_to_path(&p.text_document.uri) {
                    let idx = workspaces.for_doc(Some(&path));
                    match p.text {
                        Some(text) => {
                            idx.set_file_text(&path, text);
                        }
                        None => idx.reload_from_disk(&path),
                    }
                }
            });
        }
        _ => {}
    }
}

#[derive(Default)]
struct WorkspaceSet {
    workspaces: Vec<WorkspaceIndex>,
    active: Option<usize>,
}

impl WorkspaceSet {
    fn add_root(&mut self, root: &Path) -> usize {
        let resolved = resolve_workspace_root(&canonicalize_or_keep(root));
        if let Some(idx) = self.workspaces.iter().position(|w| w.root == resolved) {
            return idx;
        }
        self.workspaces.push(WorkspaceIndex::scan(&resolved));
        self.workspaces.len() - 1
    }

    fn find_existing(&self, canon: &Path) -> Option<usize> {
        self.workspaces
            .iter()
            .enumerate()
            .filter(|(_, w)| canon.starts_with(&w.root))
            .max_by_key(|(_, w)| w.root.as_os_str().len())
            .map(|(i, _)| i)
            .or_else(|| {
                self.workspaces
                    .iter()
                    .position(|w| w.has_indexed_file(canon))
            })
    }

    fn existing_for_doc(&mut self, doc_path: &Path) -> Option<&mut WorkspaceIndex> {
        let idx = self.find_existing(&canonicalize_or_keep(doc_path))?;
        Some(&mut self.workspaces[idx])
    }

    fn for_doc(&mut self, doc_path: Option<&Path>) -> &mut WorkspaceIndex {
        let idx = match doc_path {
            Some(path) => {
                let canon = canonicalize_or_keep(path);
                self.find_existing(&canon)
                    .or_else(|| self.connect_to_existing(&canon))
                    .unwrap_or_else(|| {
                        let raw = find_project_root(&canon)
                            .or_else(|| canon.parent().map(Path::to_path_buf))
                            .unwrap_or_else(|| PathBuf::from("."));
                        self.add_root(&raw)
                    })
            }
            None => self.active.unwrap_or_else(|| {
                if self.workspaces.is_empty() {
                    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
                    self.add_root(&find_project_root(&cwd).unwrap_or(cwd));
                }
                0
            }),
        };
        self.active = Some(idx);
        &mut self.workspaces[idx]
    }

    fn connect_to_existing(&mut self, canon: &Path) -> Option<usize> {
        let (active, len) = (self.active, self.workspaces.len());
        active
            .into_iter()
            .chain((0..len).filter(|&i| Some(i) != active))
            .find(|&i| self.workspaces[i].connect_external_file(canon))
    }
}

fn request_doc_path(params: &serde_json::Value) -> Option<PathBuf> {
    let uri = Uri::from_str(params.pointer("/textDocument/uri")?.as_str()?).ok()?;
    uri_to_path(&uri)
}

fn find_project_root(path: &Path) -> Option<PathBuf> {
    let start = if path.is_dir() { path } else { path.parent()? };
    ["Cargo.toml", ".git"].into_iter().find_map(|marker| {
        start
            .ancestors()
            .find(|d| d.join(marker).exists())
            .map(Path::to_path_buf)
    })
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

fn with_params<P: DeserializeOwned, T: serde::Serialize>(
    id: RequestId,
    raw: serde_json::Value,
    f: impl FnOnce(P) -> Result<T, String>,
) -> Response {
    let Ok(p) = serde_json::from_value::<P>(raw) else {
        return Response::new_err(id, ErrorCode::InvalidParams as i32, "invalid params".into());
    };
    match f(p) {
        Ok(val) => match serde_json::to_value(val) {
            Ok(v) => Response::new_ok(id, v),
            Err(e) => Response::new_err(id, ErrorCode::InternalError as i32, e.to_string()),
        },
        Err(msg) => Response::new_err(id, ErrorCode::InvalidParams as i32, msg),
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
        References::METHOD => with_params::<lsp_types::ReferenceParams, _>(id, req.params, |p| {
            let opts = query::ReferenceOptions {
                include_declaration: p.context.include_declaration,
                exclude_tests: config.exclude_tests,
            };
            Ok(doc_pos(&p.text_document_position)
                .map(|(path, pos)| query::references(index, &path, pos, opts))
                .unwrap_or_default()
                .into_iter()
                .filter_map(to_lsp_location)
                .collect::<Vec<_>>())
        }),
        DocumentSymbolRequest::METHOD => {
            with_params::<lsp_types::DocumentSymbolParams, _>(id, req.params, |p| {
                let syms = uri_to_path(&p.text_document.uri)
                    .and_then(|path| index.file_id(&path))
                    .map(|fid| build_document_symbols(index, fid))
                    .unwrap_or_default();
                Ok(Some(DocumentSymbolResponse::Nested(syms)))
            })
        }
        WorkspaceSymbolRequest::METHOD => {
            with_params::<lsp_types::WorkspaceSymbolParams, _>(id, req.params, |p| {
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
                Ok(Some(WorkspaceSymbolResponse::Flat(items)))
            })
        }
        HoverRequest::METHOD => with_params::<lsp_types::HoverParams, _>(id, req.params, |p| {
            Ok(doc_pos(&p.text_document_position_params)
                .and_then(|(path, pos)| query::hover(index, &path, pos))
                .map(|c| Hover {
                    contents: HoverContents::Markup(MarkupContent {
                        kind: MarkupKind::Markdown,
                        value: c.markdown,
                    }),
                    range: c.span.map(to_lsp_range),
                }))
        }),
        InlayHintRequest::METHOD => {
            with_params::<lsp_types::InlayHintParams, _>(id, req.params, |p| {
                let range = Span {
                    start: from_lsp_pos(p.range.start),
                    end: from_lsp_pos(p.range.end),
                };
                let hints: Vec<InlayHint> = uri_to_path(&p.text_document.uri)
                    .map(|path| query::inlay_hints(index, &path, range))
                    .unwrap_or_default()
                    .into_iter()
                    .map(|h| InlayHint {
                        position: to_lsp_pos(h.pos),
                        label: InlayHintLabel::String(h.label),
                        kind: Some(InlayHintKind::TYPE),
                        text_edits: None,
                        tooltip: None,
                        padding_left: h.padding_left.then_some(true),
                        padding_right: None,
                        data: None,
                    })
                    .collect();
                Ok(hints)
            })
        }
        PrepareRenameRequest::METHOD => {
            with_params::<lsp_types::TextDocumentPositionParams, _>(id, req.params, |p| {
                Ok(doc_pos(&p)
                    .and_then(|(path, pos)| query::prepare_rename(index, &path, pos))
                    .map(
                        |(span, placeholder)| PrepareRenameResponse::RangeWithPlaceholder {
                            range: to_lsp_range(span),
                            placeholder,
                        },
                    ))
            })
        }
        Rename::METHOD => with_params::<lsp_types::RenameParams, _>(id, req.params, |p| {
            let (path, pos) =
                doc_pos(&p.text_document_position).ok_or_else(|| "invalid params".to_string())?;
            #[allow(clippy::mutable_key_type)]
            let changes = query::rename(index, &path, pos, &p.new_name)?
                .into_iter()
                .filter_map(|(fpath, edits)| {
                    Some((
                        path_to_uri(&fpath)?,
                        edits
                            .into_iter()
                            .map(|e| TextEdit {
                                range: to_lsp_range(e.span),
                                new_text: e.new_text,
                            })
                            .collect(),
                    ))
                })
                .collect();
            Ok(WorkspaceEdit {
                changes: Some(changes),
                ..Default::default()
            })
        }),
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
    let defs = &file.summary.defs;
    let mut def_children: Vec<Vec<DocumentSymbol>> = vec![Vec::new(); defs.len()];
    let mut impl_children: rustc_hash::FxHashMap<String, Vec<DocumentSymbol>> = Default::default();
    let mut top_level = Vec::new();

    // Walk in reverse so every child (`def_idx > parent_idx`) attaches before its parent is finalized.
    for (def_idx, def) in defs.iter().enumerate().rev() {
        let dref = DefRef {
            file_id: fid,
            def_idx: def_idx as u32,
        };
        let full_span = match (&src, &line_index) {
            (Some(s), Some(li)) => li.span(s, def.range),
            _ => def.name_span,
        };
        let mut children = std::mem::take(&mut def_children[def_idx]);
        children.reverse();
        #[allow(deprecated)]
        let sym = DocumentSymbol {
            name: def.name.to_string(),
            detail: index.def_trait_name(dref).map(|t| format!("impl {t}")),
            kind: to_symbol_kind(def.kind),
            tags: None,
            deprecated: None,
            range: to_lsp_range(full_span),
            selection_range: to_lsp_range(def.name_span),
            children: (!children.is_empty()).then_some(children),
        };
        match def.owner {
            DefOwner::Module => top_level.push(sym),
            DefOwner::Def(pidx) => def_children[pidx as usize].push(sym),
            DefOwner::Impl(_) => {
                if let Some(c) = index.def_container(dref) {
                    impl_children.entry(c).or_default().push(sym);
                } else {
                    top_level.push(sym);
                }
            }
        }
    }
    for sym in &mut top_level {
        if let Some(mut methods) = impl_children.remove(&sym.name) {
            methods.reverse();
            sym.children.get_or_insert_with(Vec::new).extend(methods);
        }
    }
    for (container, mut orphans) in impl_children {
        orphans.reverse();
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

fn doc_pos(p: &lsp_types::TextDocumentPositionParams) -> Option<(PathBuf, Pos)> {
    Some((uri_to_path(&p.text_document.uri)?, from_lsp_pos(p.position)))
}

fn handle_goto(
    id: RequestId,
    raw: serde_json::Value,
    query_fn: impl FnOnce(&Path, Pos) -> Vec<query::Location>,
) -> Response {
    with_params::<lsp_types::GotoDefinitionParams, _>(id, raw, |p| {
        let locs: Vec<LspLocation> = doc_pos(&p.text_document_position_params)
            .map(|(path, pos)| query_fn(&path, pos))
            .unwrap_or_default()
            .into_iter()
            .filter_map(to_lsp_location)
            .collect();
        Ok(match locs.len() {
            0 => None,
            1 => Some(GotoDefinitionResponse::Scalar(
                locs.into_iter().next().unwrap(),
            )),
            _ => Some(GotoDefinitionResponse::Array(locs)),
        })
    })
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
fn to_lsp_pos(p: Pos) -> Position {
    Position {
        line: p.line,
        character: p.col,
    }
}
fn to_lsp_range(s: Span) -> Range {
    Range {
        start: to_lsp_pos(s.start),
        end: to_lsp_pos(s.end),
    }
}
pub fn uri_to_path(uri: &Uri) -> Option<PathBuf> {
    url::Url::parse(uri.as_str()).ok()?.to_file_path().ok()
}
pub fn path_to_uri(path: &Path) -> Option<Uri> {
    Uri::from_str(url::Url::from_file_path(path).ok()?.as_str()).ok()
}
