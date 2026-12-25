use std::path::{Path, PathBuf};

use lsp_server::{Connection, ErrorCode, Message, Notification, Request, Response};
use serde_json::{Map, Value, json};

use crate::fs::{FileSystem, OsFileSystem};
use crate::index::{DefRef, FileId, WorkspaceIndex, resolve_workspace_root};
use crate::parse::{DefKind, DefOwner, LineIndex, Position, Span};
use crate::query;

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

fn apply_settings(config: &mut ServerConfig, val: &Value) {
    if let Some(b) = [
        "/rusant/references/excludeTests",
        "/references/excludeTests",
        "/excludeTests",
    ]
    .into_iter()
    .find_map(|p| val.pointer(p).and_then(Value::as_bool))
    {
        config.exclude_tests = b;
    }
}

pub fn run_stdio(mut config: ServerConfig) -> Result<(), Box<dyn std::error::Error>> {
    let (connection, io_threads) = Connection::stdio();
    let init = connection.initialize(json!({
        "textDocumentSync": { "openClose": true, "change": 1, "save": { "includeText": false } },
        "definitionProvider": true,
        "declarationProvider": true,
        "implementationProvider": true,
        "typeDefinitionProvider": true,
        "referencesProvider": true,
        "documentSymbolProvider": true,
        "workspaceSymbolProvider": true,
        "hoverProvider": true,
        "inlayHintProvider": true,
        "callHierarchyProvider": true,
        "renameProvider": { "prepareProvider": true },
    }))?;
    if let Some(opts) = init.get("initializationOptions") {
        apply_settings(&mut config, opts);
    }
    let mut workspaces = Workspaces::default();
    let root = ["/workspaceFolders/0/uri", "/rootUri"]
        .into_iter()
        .find_map(|p| init.pointer(p)?.as_str().and_then(uri_to_path))
        .or_else(|| init.get("rootPath")?.as_str().map(PathBuf::from))
        .or_else(|| {
            std::env::current_dir()
                .ok()
                .and_then(|d| find_project_root(&d))
        });
    if let Some(root) = root {
        workspaces.add_root(&root);
    }
    let has_rust_src = workspaces.workspaces.first_mut().map_or_else(
        || crate::deps::find_sysroot_library_dir(&OsFileSystem).is_some(),
        |ws| ws.external_catalog.has_rust_src(),
    );
    if !has_rust_src {
        let _ = connection.sender.send(Message::Notification(Notification {
            method: "window/logMessage".to_string(),
            params: json!({
                "type": 2,
                "message": "rust-src component not found; run 'rustup component add rust-src' for stdlib navigation and type inference"
            }),
        }));
    }

    for msg in &connection.receiver {
        match msg {
            Message::Request(req) => {
                if connection.handle_shutdown(&req)? {
                    break;
                }
                let file_path = request_file_path(&req.params);
                let idx = workspaces.workspace_for_file(file_path.as_deref());
                idx.refresh_modified_files(file_path.as_deref());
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

fn handle_notification(workspaces: &mut Workspaces, config: &mut ServerConfig, not: Notification) {
    let p = not.params;
    match not.method.as_str() {
        "workspace/didChangeConfiguration" => {
            if let Some(s) = p.get("settings") {
                apply_settings(config, s);
            }
        }
        "workspace/didChangeWatchedFiles" => {
            for path in p
                .get("changes")
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
                .filter_map(|ev| uri_to_path(ev.get("uri")?.as_str()?))
                .filter(|path| path.extension().and_then(|e| e.to_str()) == Some("rs"))
            {
                if let Some(idx) = workspaces.find_workspace_for_file(&path) {
                    idx.reload_from_disk(&path);
                }
            }
        }
        "textDocument/didClose" => {
            if let Some(path) = request_file_path(&p)
                && let Some(idx) = workspaces.find_workspace_for_file(&path)
            {
                idx.close_file(&path);
            }
        }
        m @ ("textDocument/didOpen" | "textDocument/didChange" | "textDocument/didSave") => {
            let Some(path) = request_file_path(&p) else {
                return;
            };
            let text = match m {
                "textDocument/didOpen" => p.pointer("/textDocument/text").and_then(Value::as_str),
                "textDocument/didChange" => p
                    .get("contentChanges")
                    .and_then(|v| v.as_array()?.last()?.get("text")?.as_str()),
                _ => p.get("text").and_then(Value::as_str),
            };
            let idx = workspaces.workspace_for_file(Some(&path));
            match text {
                Some(t) => _ = idx.set_file_text(&path, t.into()),
                None if m == "textDocument/didSave" => idx.reload_from_disk(&path),
                None => {}
            }
        }
        _ => {}
    }
}

#[derive(Default)]
struct Workspaces {
    workspaces: Vec<WorkspaceIndex>,
    active: Option<usize>,
}

impl Workspaces {
    fn add_root(&mut self, root: &Path) -> usize {
        let resolved = resolve_workspace_root(&OsFileSystem, &OsFileSystem.canonicalize(root));
        self.workspaces
            .iter()
            .position(|w| w.root == resolved)
            .unwrap_or_else(|| {
                self.workspaces.push(WorkspaceIndex::scan(&resolved));
                self.workspaces.len() - 1
            })
    }

    fn find_existing(&self, canon: &Path) -> Option<usize> {
        self.workspaces
            .iter()
            .enumerate()
            .filter(|(_, w)| canon.starts_with(&w.root))
            .max_by_key(|(_, w)| w.root.as_os_str().len())
            .map(|(i, _)| i)
            .or_else(|| self.workspaces.iter().position(|w| w.contains_file(canon)))
    }

    fn find_workspace_for_file(&mut self, path: &Path) -> Option<&mut WorkspaceIndex> {
        let idx = self.find_existing(&OsFileSystem.canonicalize(path))?;
        Some(&mut self.workspaces[idx])
    }

    fn workspace_for_file(&mut self, path: Option<&Path>) -> &mut WorkspaceIndex {
        let idx = match path {
            Some(path) => {
                let canon = OsFileSystem.canonicalize(path);
                let (active, len) = (self.active, self.workspaces.len());
                self.find_existing(&canon)
                    .or_else(|| {
                        active
                            .into_iter()
                            .chain((0..len).filter(|&i| Some(i) != active))
                            .find(|&i| self.workspaces[i].try_load_external_file(&canon))
                    })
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

fn handle_request(index: &mut WorkspaceIndex, config: &ServerConfig, req: Request) -> Response {
    let (id, p) = (req.id, req.params);
    let res: Result<Value, (ErrorCode, String)> = match req.method.as_str() {
        m @ ("textDocument/definition"
        | "textDocument/declaration"
        | "textDocument/implementation"
        | "textDocument/typeDefinition"
        | "textDocument/references") => {
            let mut locs: Vec<_> = request_file_position(&p)
                .map(|(path, pos)| match m {
                    "textDocument/implementation" => query::implementation(index, &path, pos),
                    "textDocument/typeDefinition" => query::type_definition(index, &path, pos),
                    "textDocument/references" => query::references(
                        index,
                        &path,
                        pos,
                        query::ReferenceOptions {
                            include_declaration: p
                                .pointer("/context/includeDeclaration")
                                .and_then(Value::as_bool)
                                .unwrap_or(false),
                            exclude_tests: config.exclude_tests,
                        },
                    ),
                    _ => query::definition(index, &path, pos),
                })
                .unwrap_or_default()
                .into_iter()
                .filter_map(location_json)
                .collect();
            Ok(if m == "textDocument/references" {
                Value::Array(locs)
            } else {
                match locs.len() {
                    0 => Value::Null,
                    1 => locs.pop().unwrap(),
                    _ => Value::Array(locs),
                }
            })
        }
        "textDocument/documentSymbol" => Ok(Value::Array(
            request_file_path(&p)
                .and_then(|path| index.file_id(&path))
                .map(|fid| build_document_symbols(index, fid))
                .unwrap_or_default(),
        )),
        "workspace/symbol" => {
            let q = p.get("query").and_then(Value::as_str).unwrap_or("");
            Ok(Value::Array(
                query::workspace_symbols(index, q)
                    .into_iter()
                    .filter_map(|i| {
                        let base = json!({
                            "name": i.name,
                            "kind": symbol_kind(i.kind),
                            "location": location_json(i.location)?,
                        });
                        Some(insert_if_some(base, "containerName", i.container.map(Into::into)))
                    })
                    .collect(),
            ))
        }
        "textDocument/hover" => Ok(request_file_position(&p)
            .and_then(|(path, pos)| query::hover(index, &path, pos))
            .map_or(Value::Null, |c| {
                insert_if_some(
                    json!({ "contents": { "kind": "markdown", "value": c.markdown } }),
                    "range",
                    c.span.map(range_json),
                )
            })),
        "textDocument/prepareCallHierarchy" => {
            let items: Vec<_> = request_file_position(&p)
                .map(|(path, pos)| query::prepare_call_hierarchy(index, &path, pos))
                .unwrap_or_default()
                .into_iter()
                .filter_map(call_hierarchy_item_json)
                .collect();
            Ok(if items.is_empty() {
                Value::Null
            } else {
                Value::Array(items)
            })
        }
        "callHierarchy/incomingCalls" => Ok(Value::Array(
            call_hierarchy_item_position(&p)
                .map(|(path, pos)| query::incoming_calls(index, &path, pos, config.exclude_tests))
                .unwrap_or_default()
                .into_iter()
                .filter_map(|call| {
                    Some(json!({
                        "from": call_hierarchy_item_json(call.from)?,
                        "fromRanges": call.from_ranges.into_iter().map(range_json).collect::<Vec<_>>(),
                    }))
                })
                .collect(),
        )),
        "callHierarchy/outgoingCalls" => Ok(Value::Array(
            call_hierarchy_item_position(&p)
                .map(|(path, pos)| query::outgoing_calls(index, &path, pos))
                .unwrap_or_default()
                .into_iter()
                .filter_map(|call| {
                    Some(json!({
                        "to": call_hierarchy_item_json(call.to)?,
                        "fromRanges": call.from_ranges.into_iter().map(range_json).collect::<Vec<_>>(),
                    }))
                })
                .collect(),
        )),
        "textDocument/inlayHint" => Ok(Value::Array(
            request_file_path(&p)
                .zip(p.get("range").and_then(|r| {
                    Some(Span {
                        start: parse_position(r.get("start")?)?,
                        end: parse_position(r.get("end")?)?,
                    })
                }))
                .map(|(path, range)| query::inlay_hints(index, &path, range))
                .unwrap_or_default()
                .into_iter()
                .map(|h| {
                    insert_if_some(
                        json!({ "position": position_json(h.pos), "label": h.label, "kind": 1 }),
                        "paddingLeft",
                        h.padding_left.then_some(true.into()),
                    )
                })
                .collect(),
        )),
        "textDocument/prepareRename" => Ok(request_file_position(&p)
            .and_then(|(path, pos)| query::prepare_rename(index, &path, pos))
            .map_or(Value::Null, |(span, placeholder)| {
                json!({ "range": range_json(span), "placeholder": placeholder })
            })),
        "textDocument/rename" => (|| {
            let bad = || (ErrorCode::InvalidParams, "invalid params".to_string());
            let (path, pos) = request_file_position(&p).ok_or_else(bad)?;
            let new_name = p.get("newName").and_then(Value::as_str).ok_or_else(bad)?;
            let edits = query::rename(index, &path, pos, new_name)
                .map_err(|e| (ErrorCode::InvalidParams, e))?;
            let changes: Map<String, Value> = edits
                .into_iter()
                .filter_map(|(fpath, file_edits)| {
                    Some((
                        path_to_uri(&fpath)?,
                        Value::Array(
                            file_edits
                                .into_iter()
                                .map(|e| json!({ "range": range_json(e.span), "newText": e.new_text }))
                                .collect(),
                        ),
                    ))
                })
                .collect();
            Ok(json!({ "changes": Value::Object(changes) }))
        })(),
        m => Err((ErrorCode::MethodNotFound, format!("method not supported: {m}"))),
    };
    match res {
        Ok(v) => Response::new_ok(id, v),
        Err((code, msg)) => Response::new_err(id, code as i32, msg),
    }
}

fn build_document_symbols(index: &WorkspaceIndex, fid: FileId) -> Vec<Value> {
    let file = index.get_file(fid);
    let src = index.file_text(&file.path);
    let li = src.as_deref().map(LineIndex::new);
    let defs = &file.summary.defs;
    let mut def_children = vec![Vec::new(); defs.len()];
    let mut impl_children: rustc_hash::FxHashMap<String, Vec<(Position, Value)>> =
        Default::default();
    let mut top: Vec<(Position, Value)> = Vec::new();

    // Walk in reverse so every child (`def_idx > parent_idx`) attaches before its parent is finalized.
    for (def_idx, def) in defs.iter().enumerate().rev() {
        let dref = DefRef {
            file_id: fid,
            def_idx: def_idx as u32,
        };
        let full = src
            .as_deref()
            .zip(li.as_ref())
            .map_or(def.name_span, |(s, l)| l.span(s, def.range));
        let mut children = std::mem::take(&mut def_children[def_idx]);
        children.reverse();
        let mut sym = json!({
            "name": def.name.as_str(),
            "kind": symbol_kind(def.kind),
            "range": range_json(full),
            "selectionRange": range_json(def.name_span),
        });
        if let Some(t) = index.def_trait_name(dref) {
            sym["detail"] = format!("impl {t}").into();
        }
        if !children.is_empty() {
            sym["children"] = Value::Array(children);
        }
        match def.owner {
            DefOwner::Module => top.push((def.name_span.start, sym)),
            DefOwner::Def(pidx) => def_children[pidx as usize].push(sym),
            DefOwner::Impl(_) => match index.def_container(dref) {
                Some(c) => impl_children
                    .entry(c)
                    .or_default()
                    .push((def.name_span.start, sym)),
                None => top.push((def.name_span.start, sym)),
            },
            DefOwner::Local => {}
        }
    }
    for (_, sym) in &mut top {
        if let Some(methods) = sym["name"].as_str().and_then(|n| impl_children.remove(n)) {
            let children = sym
                .as_object_mut()
                .unwrap()
                .entry("children")
                .or_insert_with(|| json!([]))
                .as_array_mut()
                .unwrap();
            children.extend(methods.into_iter().rev().map(|(_, v)| v));
        }
    }
    for (c, orphans) in impl_children {
        for (pos, mut sym) in orphans.into_iter().rev() {
            sym["name"] = format!("{c}::{}", sym["name"].as_str().unwrap_or("")).into();
            top.push((pos, sym));
        }
    }
    top.sort_by_key(|(pos, _)| *pos);
    top.into_iter().map(|(_, v)| v).collect()
}

fn insert_if_some(mut obj: Value, key: &str, val: Option<Value>) -> Value {
    if let Some(v) = val {
        obj[key] = v;
    }
    obj
}

fn symbol_kind(kind: DefKind) -> u32 {
    match kind {
        DefKind::Module => 2,
        DefKind::Method => 6,
        DefKind::Field => 8,
        DefKind::Enum => 10,
        DefKind::Trait => 11,
        DefKind::Function | DefKind::Macro => 12,
        DefKind::Static => 13,
        DefKind::Const => 14,
        DefKind::Variant => 22,
        DefKind::Struct | DefKind::Union => 23,
        DefKind::TypeAlias => 26,
    }
}

fn request_file_path(p: &Value) -> Option<PathBuf> {
    ["/textDocument/uri", "/item/uri"]
        .into_iter()
        .find_map(|ptr| uri_to_path(p.pointer(ptr)?.as_str()?))
}
fn call_hierarchy_item_position(p: &Value) -> Option<(PathBuf, Position)> {
    Some((
        uri_to_path(p.pointer("/item/uri")?.as_str()?)?,
        parse_position(p.pointer("/item/selectionRange/start")?)?,
    ))
}
fn call_hierarchy_item_json(item: query::CallHierarchyItem) -> Option<Value> {
    let base = json!({
        "name": item.name,
        "kind": symbol_kind(item.kind),
        "uri": path_to_uri(&item.path)?,
        "range": range_json(item.span),
        "selectionRange": range_json(item.selection_span),
    });
    Some(insert_if_some(base, "detail", item.detail.map(Into::into)))
}
fn parse_position(v: &Value) -> Option<Position> {
    Some(Position {
        line: v.get("line")?.as_u64()? as u32,
        col: v.get("character")?.as_u64()? as u32,
    })
}
fn request_file_position(p: &Value) -> Option<(PathBuf, Position)> {
    Some((request_file_path(p)?, parse_position(p.get("position")?)?))
}
fn position_json(p: Position) -> Value {
    json!({ "line": p.line, "character": p.col })
}
fn range_json(s: Span) -> Value {
    json!({ "start": position_json(s.start), "end": position_json(s.end) })
}
fn location_json(loc: query::Location) -> Option<Value> {
    Some(json!({ "uri": path_to_uri(&loc.path)?, "range": range_json(loc.span) }))
}
fn uri_to_path(uri: &str) -> Option<PathBuf> {
    url::Url::parse(uri).ok()?.to_file_path().ok()
}
fn path_to_uri(path: &Path) -> Option<String> {
    url::Url::from_file_path(path).ok().map(String::from)
}
