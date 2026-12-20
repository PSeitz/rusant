use std::collections::VecDeque;
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};

use ra_ap_syntax::{AstNode, SyntaxKind};
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::{Value, json};

use crate::index::{DefRef, FileId, WorkspaceIndex};
use crate::parse::{DefKind, DefOwner, LineIndex, Position, parse_source_file};
use crate::query::{
    CallHierarchyItem, ReferenceOptions, definition, incoming_calls, outgoing_calls,
    prepare_call_hierarchy, qualified_def_name, references, workspace_symbols,
};

pub struct AgentResponse {
    pub summary: String,
    pub text: String,
}

/// Persistent newline-delimited JSON query loop for coding agents (e.g. pi extension).
pub fn run_stdio(root: &Path) -> io::Result<()> {
    let mut index = WorkspaceIndex::scan(root);
    let mut stamps: FxHashMap<PathBuf, (u64, u64)> = FxHashMap::default();
    for file in &index.files {
        if !file.is_external
            && let Some(st) = index.fs().modified_stamp(&file.path)
        {
            stamps.insert(file.path.clone(), st);
        }
    }

    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = io::BufWriter::new(stdout.lock());

    for line in stdin.lock().lines() {
        let line = line?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let reply = match serde_json::from_str::<Value>(trimmed) {
            Err(e) => json!({ "ok": false, "error": format!("invalid json: {e}") }),
            Ok(req) => {
                let explicit_file = req
                    .get("file")
                    .and_then(Value::as_str)
                    .map(|f| resolve_path(&index, f));
                refresh_workspace(&mut index, &mut stamps, explicit_file.as_deref());
                match handle_request(&mut index, &req) {
                    Ok(resp) => json!({
                        "ok": true,
                        "summary": resp.summary,
                        "text": resp.text,
                    }),
                    Err(err) => json!({ "ok": false, "error": err }),
                }
            }
        };
        serde_json::to_writer(&mut out, &reply)?;
        out.write_all(b"\n")?;
        out.flush()?;
    }
    Ok(())
}

fn refresh_workspace(
    index: &mut WorkspaceIndex,
    stamps: &mut FxHashMap<PathBuf, (u64, u64)>,
    explicit_file: Option<&Path>,
) {
    let mut removed = Vec::new();
    let mut modified = Vec::new();

    for (path, prev) in stamps.iter() {
        match index.fs().modified_stamp(path) {
            None => removed.push(path.clone()),
            Some(cur) if cur != *prev => modified.push((path.clone(), cur)),
            Some(_) => {}
        }
    }
    for path in removed {
        stamps.remove(&path);
        index.remove_file(&path);
    }
    for (path, cur) in modified {
        stamps.insert(path.clone(), cur);
        index.reload_from_disk(&path);
    }
    if let Some(p) = explicit_file
        && !stamps.contains_key(p)
        && p.extension().is_some_and(|e| e == "rs")
        && let Some(cur) = index.fs().modified_stamp(p)
    {
        stamps.insert(p.to_path_buf(), cur);
        index.reload_from_disk(p);
    }
}

pub fn handle_request(index: &mut WorkspaceIndex, req: &Value) -> Result<AgentResponse, String> {
    let op = req
        .get("op")
        .and_then(Value::as_str)
        .ok_or_else(|| "missing `op` field".to_string())?;

    match op {
        "symbols" => op_symbols(index, req),
        "definition" => op_definition(index, req),
        "references" => op_references(index, req),
        "call_hierarchy" => op_call_hierarchy(index, req),
        "outline" => op_outline(index, req),
        other => Err(format!(
            "unknown op `{other}` (expected symbols, definition, references, call_hierarchy, outline)"
        )),
    }
}

fn op_symbols(index: &WorkspaceIndex, req: &Value) -> Result<AgentResponse, String> {
    let query = req.get("query").and_then(Value::as_str).unwrap_or("");
    let limit = req
        .get("limit")
        .and_then(Value::as_u64)
        .unwrap_or(50)
        .clamp(1, 500) as usize;
    let syms = workspace_symbols(index, query);
    let total = syms.len();
    let shown = &syms[..total.min(limit)];
    let rels: Vec<String> = shown
        .iter()
        .map(|s| display_path(&index.root, &s.location.path))
        .collect();
    let base = common_dir_prefix(&rels);

    let mut lines = Vec::new();
    if !base.is_empty() {
        lines.push(format!("base: {base}"));
    }
    for (s, rel) in shown.iter().zip(&rels) {
        let name = match &s.container {
            Some(c) if !c.is_empty() => format!("{c}::{}", s.name),
            _ => s.name.clone(),
        };
        let short = rel.strip_prefix(&base).unwrap_or(rel);
        lines.push(format!(
            "{} {} ({short}:{})",
            kind_label(s.kind),
            name,
            s.location.span.start.line + 1
        ));
    }
    if total > limit {
        lines.push(format!(
            "... ({} more matches; narrow query or raise limit)",
            total - limit
        ));
    }
    let text = if shown.is_empty() {
        format!("No workspace symbols matching `{query}`.")
    } else {
        lines.join("\n")
    };
    Ok(AgentResponse {
        summary: format!("{total} symbol(s) for \"{query}\""),
        text,
    })
}

fn op_definition(index: &mut WorkspaceIndex, req: &Value) -> Result<AgentResponse, String> {
    let (path, pos) = resolve_target(index, req, true)?;
    let locs = definition(index, &path, pos);
    if locs.is_empty() {
        return Ok(AgentResponse {
            summary: "0 definitions".to_string(),
            text: "No definition found.".to_string(),
        });
    }
    let mut blocks = Vec::new();
    for loc in &locs {
        let rel = display_path(&index.root, &loc.path);
        let (header_span, snippet) = read_definition_snippet(index, &loc.path, loc.span.start);
        if snippet.is_empty() {
            blocks.push(format!("{rel}:{header_span}"));
        } else {
            blocks.push(format!("{rel}:{header_span}\n{snippet}"));
        }
    }
    Ok(AgentResponse {
        summary: format!("{} definition(s)", locs.len()),
        text: blocks.join("\n\n"),
    })
}

fn op_references(index: &mut WorkspaceIndex, req: &Value) -> Result<AgentResponse, String> {
    let include_tests = req
        .get("include_tests")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let limit = req
        .get("limit")
        .and_then(Value::as_u64)
        .unwrap_or(200)
        .clamp(1, 1000) as usize;
    let (path, pos) = resolve_target(index, req, include_tests)?;
    let locs = references(
        index,
        &path,
        pos,
        ReferenceOptions {
            include_declaration: true,
            exclude_tests: !include_tests,
        },
    );
    let total = locs.len();
    let shown = &locs[..total.min(limit)];
    let rels: Vec<String> = shown
        .iter()
        .map(|loc| display_path(&index.root, &loc.path))
        .collect();
    let base = common_dir_prefix(&rels);

    let mut file_cache: FxHashMap<PathBuf, Vec<String>> = FxHashMap::default();
    let mut lines = Vec::new();
    if !base.is_empty() {
        lines.push(format!("base: {base}"));
    }
    let mut last_file: Option<&str> = None;
    for (loc, rel) in shown.iter().zip(&rels) {
        let short = rel.strip_prefix(&base).unwrap_or(rel);
        if last_file != Some(short) {
            lines.push(short.to_string());
            last_file = Some(short);
        }
        let file_lines = file_cache.entry(loc.path.clone()).or_insert_with(|| {
            index
                .file_text(&loc.path)
                .map(|s| s.lines().map(ToString::to_string).collect())
                .unwrap_or_default()
        });
        let line_idx = loc.span.start.line as usize;
        let preview = file_lines.get(line_idx).map(|l| l.trim()).unwrap_or("");
        lines.push(format!("  {}: {preview}", line_idx + 1));
    }
    if total > limit {
        lines.push(format!("... ({} more references omitted)", total - limit));
    }
    let text = if shown.is_empty() {
        "No references found.".to_string()
    } else {
        lines.join("\n")
    };
    Ok(AgentResponse {
        summary: format!("{total} reference(s)"),
        text,
    })
}

fn op_call_hierarchy(index: &mut WorkspaceIndex, req: &Value) -> Result<AgentResponse, String> {
    let direction = req
        .get("direction")
        .and_then(Value::as_str)
        .unwrap_or("both");
    if !matches!(direction, "incoming" | "outgoing" | "both") {
        return Err(format!(
            "invalid direction `{direction}` (expected incoming, outgoing, or both)"
        ));
    }
    let depth = req
        .get("depth")
        .and_then(Value::as_u64)
        .unwrap_or(2)
        .clamp(1, 5) as usize;
    let max_nodes = req
        .get("max_nodes")
        .and_then(Value::as_u64)
        .unwrap_or(60)
        .clamp(1, 200) as usize;
    let include_tests = req
        .get("include_tests")
        .and_then(Value::as_bool)
        .unwrap_or(false);

    let (path, pos) = resolve_target(index, req, include_tests)?;
    let prepared = prepare_call_hierarchy(index, &path, pos);
    let Some(root_item) = prepared.into_iter().next() else {
        return Ok(AgentResponse {
            summary: "no callable at target".to_string(),
            text: "No callable function or method found at target.".to_string(),
        });
    };

    type NodeKey = (PathBuf, u32, u32);
    let key_of = |it: &CallHierarchyItem| -> NodeKey {
        (
            it.path.clone(),
            it.selection_span.start.line,
            it.selection_span.start.col,
        )
    };

    let root_key = key_of(&root_item);
    let mut nodes: FxHashMap<NodeKey, CallHierarchyItem> = FxHashMap::default();
    nodes.insert(root_key.clone(), root_item.clone());

    let mut adj_in: FxHashMap<NodeKey, Vec<(NodeKey, usize)>> = FxHashMap::default();
    let mut adj_out: FxHashMap<NodeKey, Vec<(NodeKey, usize)>> = FxHashMap::default();

    if direction == "incoming" || direction == "both" {
        let mut queue: VecDeque<(NodeKey, usize)> = VecDeque::new();
        let mut expanded: FxHashSet<NodeKey> = FxHashSet::default();
        queue.push_back((root_key.clone(), 0));
        while let Some((cur_key, d)) = queue.pop_front() {
            if d >= depth || !expanded.insert(cur_key.clone()) {
                continue;
            }
            let Some(item) = nodes.get(&cur_key).cloned() else {
                continue;
            };
            let calls =
                incoming_calls(index, &item.path, item.selection_span.start, !include_tests);
            for call in calls {
                let fk = key_of(&call.from);
                let is_new = !nodes.contains_key(&fk);
                if is_new && nodes.len() >= max_nodes {
                    continue;
                }
                if is_new {
                    nodes.insert(fk.clone(), call.from);
                }
                adj_in
                    .entry(cur_key.clone())
                    .or_default()
                    .push((fk.clone(), call.from_ranges.len()));
                if d + 1 < depth && !expanded.contains(&fk) {
                    queue.push_back((fk, d + 1));
                }
            }
        }
    }

    if direction == "outgoing" || direction == "both" {
        let mut queue: VecDeque<(NodeKey, usize)> = VecDeque::new();
        let mut expanded: FxHashSet<NodeKey> = FxHashSet::default();
        queue.push_back((root_key.clone(), 0));
        while let Some((cur_key, d)) = queue.pop_front() {
            if d >= depth || !expanded.insert(cur_key.clone()) {
                continue;
            }
            let Some(item) = nodes.get(&cur_key).cloned() else {
                continue;
            };
            let calls = outgoing_calls(index, &item.path, item.selection_span.start);
            for call in calls {
                let tk = key_of(&call.to);
                let is_new = !nodes.contains_key(&tk);
                if is_new && nodes.len() >= max_nodes {
                    continue;
                }
                let is_external = index
                    .file_id(&call.to.path)
                    .is_some_and(|fid| index.get_file(fid).is_external);
                if is_new {
                    nodes.insert(tk.clone(), call.to);
                }
                adj_out
                    .entry(cur_key.clone())
                    .or_default()
                    .push((tk.clone(), call.from_ranges.len()));
                if !is_external && d + 1 < depth && !expanded.contains(&tk) {
                    queue.push_back((tk, d + 1));
                }
            }
        }
    }

    let all_rels: Vec<String> = nodes
        .values()
        .map(|it| display_path(&index.root, &it.path))
        .collect();
    let base = common_dir_prefix(&all_rels);

    let mut sections = Vec::new();
    if !base.is_empty() {
        sections.push(format!("base: {base}"));
    }
    let format_node = |it: &CallHierarchyItem, parent_path: Option<&Path>| -> String {
        let tag = match it.kind {
            DefKind::Method => "m ",
            DefKind::Function => "fn ",
            DefKind::Macro => "mac ",
            _ => "",
        };
        let line1 = it.selection_span.start.line + 1;
        if parent_path == Some(it.path.as_path()) {
            format!("{tag}{} (:{line1})", it.name)
        } else {
            let rel = display_path(&index.root, &it.path);
            let short = rel.strip_prefix(&base).unwrap_or(&rel);
            format!("{tag}{} ({short}:{line1})", it.name)
        }
    };

    #[allow(clippy::too_many_arguments)]
    fn render_tree(
        key: &NodeKey,
        parent_path: &Path,
        d: usize,
        max_depth: usize,
        adj: &FxHashMap<NodeKey, Vec<(NodeKey, usize)>>,
        nodes: &FxHashMap<NodeKey, CallHierarchyItem>,
        on_path: &mut FxHashSet<NodeKey>,
        seen_globally: &mut FxHashSet<NodeKey>,
        format_node: &dyn Fn(&CallHierarchyItem, Option<&Path>) -> String,
        out: &mut Vec<String>,
    ) {
        let Some(children) = adj.get(key) else {
            return;
        };
        let indent = "  ".repeat(d + 1);
        for (ck, count) in children {
            let Some(item) = nodes.get(ck) else {
                continue;
            };
            let mult = if *count > 1 {
                format!(" ×{count}")
            } else {
                String::new()
            };
            let label = format_node(item, Some(parent_path));
            if on_path.contains(ck) {
                out.push(format!("{indent}{label}{mult} (cycle)"));
            } else if seen_globally.contains(ck) && adj.get(ck).is_some_and(|v| !v.is_empty()) {
                out.push(format!("{indent}{label}{mult} (seen)"));
            } else {
                seen_globally.insert(ck.clone());
                out.push(format!("{indent}{label}{mult}"));
                if d + 1 < max_depth {
                    on_path.insert(ck.clone());
                    render_tree(
                        ck,
                        &item.path,
                        d + 1,
                        max_depth,
                        adj,
                        nodes,
                        on_path,
                        seen_globally,
                        format_node,
                        out,
                    );
                    on_path.remove(ck);
                }
            }
        }
    }

    let mut build_section = |title: &str, adj: &FxHashMap<NodeKey, Vec<(NodeKey, usize)>>| {
        let mut lines = vec![title.to_string(), format_node(&root_item, None)];
        if adj.get(&root_key).is_none_or(Vec::is_empty) {
            lines.push("  (none)".to_string());
        } else {
            let mut on_path = FxHashSet::default();
            on_path.insert(root_key.clone());
            let mut seen = FxHashSet::default();
            seen.insert(root_key.clone());
            render_tree(
                &root_key,
                &root_item.path,
                0,
                depth,
                adj,
                &nodes,
                &mut on_path,
                &mut seen,
                &format_node,
                &mut lines,
            );
        }
        sections.push(lines.join("\n"));
    };

    if direction == "incoming" || direction == "both" {
        build_section("Incoming callers:", &adj_in);
    }
    if direction == "outgoing" || direction == "both" {
        build_section("Outgoing callees:", &adj_out);
    }

    let in_count = adj_in.get(&root_key).map_or(0, Vec::len);
    let out_count = adj_out.get(&root_key).map_or(0, Vec::len);
    let summary = match direction {
        "incoming" => format!(
            "{}: {in_count} direct caller(s), {} total node(s)",
            root_item.name,
            nodes.len()
        ),
        "outgoing" => format!(
            "{}: {out_count} direct callee(s), {} total node(s)",
            root_item.name,
            nodes.len()
        ),
        _ => format!(
            "{}: {in_count} caller(s), {out_count} callee(s), {} total node(s)",
            root_item.name,
            nodes.len()
        ),
    };
    Ok(AgentResponse {
        summary,
        text: sections.join("\n\n"),
    })
}

fn op_outline(index: &mut WorkspaceIndex, req: &Value) -> Result<AgentResponse, String> {
    let raw_file = req
        .get("file")
        .and_then(Value::as_str)
        .ok_or_else(|| "outline requires `file`".to_string())?;
    let path = resolve_path(index, raw_file);
    let Some(src) = index.file_text(&path) else {
        return Err(format!("could not read file: {}", path.display()));
    };
    let Some(fid) = index.file_id(&path) else {
        return Err(format!("file is not indexed: {}", path.display()));
    };
    let li = LineIndex::new(&src);
    let summary = &index.get_file(fid).summary;

    enum Entry {
        Def(u32, u32, usize),
        Impl(u32, u32, usize),
    }

    let mut entries = Vec::new();
    for (i, d) in summary.defs.iter().enumerate() {
        if matches!(d.owner, DefOwner::Module) {
            let s = li.span(&src, d.range);
            entries.push(Entry::Def(s.start.line + 1, s.end.line + 1, i));
        }
    }
    for (i, imp) in summary.impls.iter().enumerate() {
        let s = li.span(&src, imp.range);
        entries.push(Entry::Impl(s.start.line + 1, s.end.line + 1, i));
    }
    entries.sort_by_key(|e| match *e {
        Entry::Def(s, _, _) | Entry::Impl(s, _, _) => s,
    });

    let mut lines = Vec::new();
    for e in entries {
        match e {
            Entry::Def(s, end, idx) => {
                let d = &summary.defs[idx];
                lines.push(format!(
                    "L{s}-L{end:<5} {:<8} {}",
                    kind_label(d.kind),
                    d.name
                ));
                if matches!(d.kind, DefKind::Trait | DefKind::Struct | DefKind::Enum) {
                    for child in &summary.defs {
                        if child.owner == DefOwner::Def(idx as u32) {
                            let cs = li.span(&src, child.range);
                            let k = if child.kind == DefKind::Method && !child.has_self {
                                "fn"
                            } else {
                                kind_label(child.kind)
                            };
                            lines.push(format!(
                                "  L{}-L{:<5} {:<8} {}",
                                cs.start.line + 1,
                                cs.end.line + 1,
                                k,
                                child.name
                            ));
                        }
                    }
                }
            }
            Entry::Impl(s, end, idx) => {
                let imp = &summary.impls[idx];
                let target = imp
                    .target
                    .short_name()
                    .map(|s| s.to_string())
                    .unwrap_or_else(|| "Self".to_string());
                let header = match &imp.trait_name {
                    Some(tr) => format!("impl {tr} for {target}"),
                    None => format!("impl {target}"),
                };
                lines.push(format!("L{s}-L{end:<5} {header}"));
                for child in &summary.defs {
                    if child.owner == DefOwner::Impl(idx as u32) {
                        let cs = li.span(&src, child.range);
                        let k = if child.kind == DefKind::Method && !child.has_self {
                            "fn"
                        } else {
                            kind_label(child.kind)
                        };
                        lines.push(format!(
                            "  L{}-L{:<5} {:<8} {}",
                            cs.start.line + 1,
                            cs.end.line + 1,
                            k,
                            child.name
                        ));
                    }
                }
            }
        }
    }

    let rel = display_path(&index.root, &path);
    let count = lines.len();
    let text = if lines.is_empty() {
        format!("{rel}: (no top-level items)")
    } else {
        format!("{rel}\n{}", lines.join("\n"))
    };
    Ok(AgentResponse {
        summary: format!("{rel}: {count} item(s)"),
        text,
    })
}

fn resolve_target(
    index: &WorkspaceIndex,
    req: &Value,
    include_tests: bool,
) -> Result<(PathBuf, Position), String> {
    let raw_file = req.get("file").and_then(Value::as_str);
    let line = req.get("line").and_then(Value::as_u64);
    let name = req.get("name").and_then(Value::as_str);
    let symbol = req.get("symbol").and_then(Value::as_str);

    if let (Some(raw_file), Some(line1)) = (raw_file, line) {
        if line1 == 0 {
            return Err("`line` is 1-based (must be >= 1)".to_string());
        }
        let path = resolve_path(index, raw_file);
        let src = index
            .file_text(&path)
            .ok_or_else(|| format!("could not read file: {}", path.display()))?;
        let line0 = (line1 - 1) as u32;
        if let Some(ident) = name {
            let occurrence = req
                .get("occurrence")
                .and_then(Value::as_u64)
                .unwrap_or(1)
                .max(1) as usize;
            return find_ident_on_line(&path, &src, line0, ident, occurrence);
        }
        if let Some(col1) = req.get("col").and_then(Value::as_u64) {
            return Ok((
                path,
                Position {
                    line: line0,
                    col: col1.saturating_sub(1) as u32,
                },
            ));
        }
        return Err(
            "provide `name` (identifier on that line) or `col` along with `file` + `line`"
                .to_string(),
        );
    }

    if let Some(sym) = symbol {
        return resolve_symbol_target(index, sym, raw_file, include_tests);
    }

    Err(
        "provide either `symbol` (e.g. \"PrettySample::new\") or `file` + `line` + `name`"
            .to_string(),
    )
}

fn find_ident_on_line(
    path: &Path,
    src: &str,
    line0: u32,
    ident: &str,
    occurrence: usize,
) -> Result<(PathBuf, Position), String> {
    let li = LineIndex::new(src);
    let sf = parse_source_file(src);
    let mut matches = Vec::new();
    let mut line_tokens = Vec::new();

    for tok in sf
        .syntax()
        .descendants_with_tokens()
        .filter_map(|el| el.into_token())
    {
        if !matches!(
            tok.kind(),
            SyntaxKind::IDENT | SyntaxKind::SELF_TYPE_KW | SyntaxKind::SELF_KW
        ) {
            continue;
        }
        let pos = li.position(src, u32::from(tok.text_range().start()));
        if pos.line != line0 {
            continue;
        }
        let text = tok.text().strip_prefix("r#").unwrap_or(tok.text());
        line_tokens.push(text.to_string());
        if text == ident || tok.text() == ident {
            matches.push(pos);
        }
    }

    if let Some(&pos) = matches.get(occurrence - 1) {
        return Ok((path.to_path_buf(), pos));
    }

    let line_text = src.lines().nth(line0 as usize).unwrap_or("<out of range>");
    if !matches.is_empty() {
        Err(format!(
            "`{ident}` appears only {} time(s) on line {} (requested occurrence {occurrence}): `{line_text}`",
            matches.len(),
            line0 + 1
        ))
    } else {
        Err(format!(
            "identifier `{ident}` not found on {}:{} (`{}`). Identifiers on that line: [{}]",
            path.display(),
            line0 + 1,
            line_text.trim(),
            line_tokens.join(", ")
        ))
    }
}

fn resolve_symbol_target(
    index: &WorkspaceIndex,
    symbol: &str,
    file_filter: Option<&str>,
    include_tests: bool,
) -> Result<(PathBuf, Position), String> {
    let sym = symbol.trim();
    let filter_norm = file_filter.map(|f| f.trim_start_matches("./"));

    let collect = |external: bool, allow_tests: bool| -> Vec<(DefRef, String)> {
        let mut exact_qual = Vec::new();
        let mut exact_bare = Vec::new();
        for (fid_idx, file) in index.files.iter().enumerate() {
            if file.is_external != external {
                continue;
            }
            if let Some(f) = filter_norm
                && !file.path.to_string_lossy().ends_with(f)
            {
                continue;
            }
            let fid = FileId(fid_idx as u32);
            for (d_idx, def) in file.summary.defs.iter().enumerate() {
                if !allow_tests && index.is_test_file(fid) {
                    continue;
                }
                let dref = DefRef {
                    file_id: fid,
                    def_idx: d_idx as u32,
                };
                let qual = qualified_def_name(index, dref);
                if qual == sym || qual.ends_with(&format!("::{sym}")) {
                    exact_qual.push((dref, qual));
                } else if def.name == sym {
                    exact_bare.push((dref, qual));
                }
            }
        }
        if !exact_qual.is_empty() {
            exact_qual
        } else {
            exact_bare
        }
    };

    let mut matches = collect(false, include_tests);
    if matches.is_empty() && !include_tests {
        matches = collect(false, true);
    }
    if matches.is_empty() {
        matches = collect(true, true);
    }

    match matches.len() {
        0 => Err(format!(
            "symbol `{sym}` not found in workspace. Try `symbols` with a substring query."
        )),
        1 => {
            let (dref, _) = matches[0];
            let path = index.get_file(dref.file_id).path.clone();
            let pos = index.get_def(dref).name_span.start;
            Ok((path, pos))
        }
        n => {
            let mut list = vec![format!(
                "symbol `{sym}` is ambiguous ({n} matches); specify `Type::method` or `file` + `line` + `name`:"
            )];
            for (dref, qual) in matches.into_iter().take(20) {
                let path = &index.get_file(dref.file_id).path;
                let line = index.get_def(dref).name_span.start.line + 1;
                let rel = display_path(&index.root, path);
                let k = kind_label(index.get_def(dref).kind);
                list.push(format!("  {k:<8} {qual}  {rel}:{line}"));
            }
            if n > 20 {
                list.push(format!("  ... ({} more)", n - 20));
            }
            Err(list.join("\n"))
        }
    }
}

fn read_definition_snippet(index: &WorkspaceIndex, path: &Path, pos: Position) -> (String, String) {
    let line0 = pos.line as usize;
    let Some(src) = index.file_text(path) else {
        return (format!("{}", line0 + 1), String::new());
    };
    let lines: Vec<&str> = src.lines().collect();
    if line0 >= lines.len() {
        return (format!("{}", line0 + 1), String::new());
    }

    // Look up the indexed item's full range so we stop cleanly at its closing brace/semicolon
    // instead of spilling into the next item in the file.
    let li = LineIndex::new(&src);
    let def_end_line0 = index.file_id(path).and_then(|fid| {
        index
            .get_file(fid)
            .summary
            .defs
            .iter()
            .find(|d| d.name_span.start == pos)
            .map(|d| li.span(&src, d.range).end.line as usize)
    });

    // Include up to 3 lines of leading doc comments / attributes directly above the definition.
    let mut start = line0;
    while start > 0 && line0 - start < 3 {
        let prev = lines[start - 1].trim();
        if prev.starts_with("///") || prev.starts_with("#[") {
            start -= 1;
        } else {
            break;
        }
    }

    const MAX_BODY_LINES: usize = 16;
    let item_end = def_end_line0
        .map(|e| (e + 1).min(lines.len()))
        .unwrap_or_else(|| (line0 + 1).min(lines.len()));
    let shown_end = item_end.min(line0 + MAX_BODY_LINES);

    let header_span = match def_end_line0 {
        Some(e) if e > line0 => format!("{}-{}", line0 + 1, e + 1),
        _ => format!("{}", line0 + 1),
    };

    let mut out = Vec::new();
    for (i, l) in lines[start..shown_end].iter().enumerate() {
        out.push(format!("{:>5} | {l}", start + i + 1));
    }
    if item_end > shown_end {
        out.push(format!("      | ... (ends at line {item_end})"));
    }
    (header_span, out.join("\n"))
}

fn resolve_path(index: &WorkspaceIndex, raw: &str) -> PathBuf {
    let cleaned = raw.strip_prefix('@').unwrap_or(raw);
    let p = Path::new(cleaned);
    let joined = if p.is_absolute() {
        p.to_path_buf()
    } else {
        index.root.join(p)
    };
    index.fs().canonicalize(&joined)
}

fn display_path(root: &Path, path: &Path) -> String {
    path.strip_prefix(root)
        .unwrap_or(path)
        .to_string_lossy()
        .into_owned()
}

/// Longest common directory prefix ending with `/` shared by >= 2 paths (empty if none).
fn common_dir_prefix(paths: &[String]) -> String {
    if paths.len() < 2 {
        return String::new();
    }
    let Some(i) = paths[0].rfind('/') else {
        return String::new();
    };
    let mut prefix = &paths[0][..=i];
    for p in &paths[1..] {
        while !p.starts_with(prefix) {
            match prefix[..prefix.len() - 1].rfind('/') {
                Some(j) => prefix = &prefix[..=j],
                None => return String::new(),
            }
        }
    }
    prefix.to_string()
}

fn kind_label(kind: DefKind) -> &'static str {
    match kind {
        DefKind::Struct => "struct",
        DefKind::Union => "union",
        DefKind::Enum => "enum",
        DefKind::Variant => "variant",
        DefKind::Trait => "trait",
        DefKind::Function => "fn",
        DefKind::Method => "method",
        DefKind::Field => "field",
        DefKind::TypeAlias => "type",
        DefKind::Const => "const",
        DefKind::Static => "static",
        DefKind::Module => "mod",
        DefKind::Macro => "macro",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fs::MemoryFileSystem;
    use std::sync::Arc;

    fn test_index() -> WorkspaceIndex {
        let fs = MemoryFileSystem::new("/ws");
        fs.write(
            "/ws/Cargo.toml",
            "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        );
        fs.write(
            "/ws/src/lib.rs",
            r#"pub struct Sample {
    pub value: u32,
}

impl Sample {
    /// Build a sample.
    pub fn new(value: u32) -> Self {
        Self { value }
    }

    pub fn value(&self) -> u32 {
        self.value
    }
}

pub fn entry() -> u32 {
    let s = Sample::new(7);
    s.value()
}
"#,
        );
        WorkspaceIndex::scan_with_fs(Path::new("/ws"), Arc::new(fs))
    }

    #[test]
    fn agent_ops_work_by_symbol_and_by_file_line_name() {
        let mut idx = test_index();

        let syms =
            handle_request(&mut idx, &json!({ "op": "symbols", "query": "Sample" })).unwrap();
        assert!(syms.text.contains("Sample"), "{}", syms.text);

        let def = handle_request(
            &mut idx,
            &json!({ "op": "definition", "file": "src/lib.rs", "line": 17, "name": "new" }),
        )
        .unwrap();
        assert!(def.text.contains("src/lib.rs:7"), "{}", def.text);
        assert!(def.text.contains("/// Build a sample."), "{}", def.text);

        let refs = handle_request(
            &mut idx,
            &json!({ "op": "references", "symbol": "Sample::new" }),
        )
        .unwrap();
        assert!(refs.text.contains("lib.rs"), "{}", refs.text);
        assert!(refs.text.contains("  7: pub fn new"), "{}", refs.text);
        assert!(
            refs.text.contains("  17: let s = Sample::new(7);"),
            "{}",
            refs.text
        );

        let ch = handle_request(
            &mut idx,
            &json!({ "op": "call_hierarchy", "symbol": "Sample::new", "direction": "incoming", "depth": 2 }),
        )
        .unwrap();
        assert!(ch.text.contains("fn Sample::new"), "{}", ch.text);
        assert!(ch.text.contains("fn entry (:16)"), "{}", ch.text);

        let outline =
            handle_request(&mut idx, &json!({ "op": "outline", "file": "src/lib.rs" })).unwrap();
        assert!(outline.text.contains("struct   Sample"), "{}", outline.text);
        assert!(outline.text.contains("impl Sample"), "{}", outline.text);
        assert!(outline.text.contains("fn       new"), "{}", outline.text);
        assert!(outline.text.contains("method   value"), "{}", outline.text);
    }
}
