import { spawn, spawnSync, type ChildProcessWithoutNullStreams } from "node:child_process";
import { existsSync, readFileSync, statSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { createInterface } from "node:readline";
import { StringEnum } from "@earendil-works/pi-ai";
import {
	DEFAULT_MAX_BYTES,
	DEFAULT_MAX_LINES,
	type ExtensionAPI,
	formatSize,
	truncateHead,
} from "@earendil-works/pi-coding-agent";
import { Text } from "@earendil-works/pi-tui";
import { Type } from "typebox";

interface AgentReply {
	ok: boolean;
	summary?: string;
	text?: string;
	error?: string;
}

interface ToolDetails {
	action: string;
	root: string;
	summary: string;
	durationMs: number;
	truncated?: boolean;
	error?: string;
}

class RusantWorker {
	private child: ChildProcessWithoutNullStreams | null = null;
	private pending: Array<{
		resolve: (reply: AgentReply) => void;
		reject: (err: Error) => void;
	}> = [];
	private queue: Promise<void> = Promise.resolve();
	private stderrBuf = "";
	lastUsed = Date.now();

	constructor(readonly root: string) {}

	private ensureStarted(): ChildProcessWithoutNullStreams {
		if (this.child && !this.child.killed && this.child.exitCode === null) {
			return this.child;
		}
		this.stderrBuf = "";
		const bin = process.env.RUSANT_BIN || "rusant";
		const child = spawn(bin, ["agent", "--root", this.root], {
			stdio: ["pipe", "pipe", "pipe"],
		});

		const rl = createInterface({ input: child.stdout, crlfDelay: Infinity });
		rl.on("line", (line) => {
			const next = this.pending.shift();
			if (!next) return;
			try {
				next.resolve(JSON.parse(line) as AgentReply);
			} catch (err) {
				next.reject(new Error(`Invalid JSON from rusant: ${(err as Error).message}`));
			}
		});

		child.stderr.on("data", (chunk: Buffer) => {
			if (this.stderrBuf.length < 4096) {
				this.stderrBuf += chunk.toString("utf8");
			}
		});

		const failAll = (reason: string) => {
			this.child = null;
			const items = this.pending.splice(0);
			for (const p of items) {
				p.reject(new Error(reason));
			}
		};

		child.on("error", (err) => {
			failAll(`Failed to spawn '${bin}': ${err.message}`);
		});
		child.on("exit", (code, sig) => {
			const detail = this.stderrBuf.trim();
			failAll(
				`rusant exited (code=${code}, signal=${sig})${detail ? `: ${detail}` : ""}`,
			);
		});

		this.child = child;
		return child;
	}

	request(payload: Record<string, unknown>, signal?: AbortSignal): Promise<AgentReply> {
		this.lastUsed = Date.now();
		const run = async (): Promise<AgentReply> => {
			if (signal?.aborted) {
				throw new Error("Cancelled");
			}
			const child = this.ensureStarted();
			return new Promise<AgentReply>((res, rej) => {
				const onAbort = () => {
					this.dispose();
					rej(new Error("Cancelled"));
				};
				signal?.addEventListener("abort", onAbort, { once: true });

				this.pending.push({
					resolve: (reply) => {
						signal?.removeEventListener("abort", onAbort);
						res(reply);
					},
					reject: (err) => {
						signal?.removeEventListener("abort", onAbort);
						rej(err);
					},
				});

				child.stdin.write(`${JSON.stringify(payload)}\n`, (err) => {
					if (err) {
						signal?.removeEventListener("abort", onAbort);
						const idx = this.pending.length - 1;
						if (idx >= 0) this.pending.splice(idx, 1);
						rej(err);
					}
				});
			});
		};

		const result = this.queue.then(run, run);
		this.queue = result.then(
			() => undefined,
			() => undefined,
		);
		return result;
	}

	dispose() {
		if (this.child && !this.child.killed) {
			this.child.stdin.end();
			this.child.kill("SIGTERM");
		}
		this.child = null;
	}
}

function stripAt(p: string): string {
	return p.startsWith("@") ? p.slice(1) : p;
}

function findCargoRoot(startPath: string): string {
	let dir = startPath;
	try {
		if (existsSync(dir) && statSync(dir).isFile()) {
			dir = dirname(dir);
		}
	} catch {
		dir = dirname(dir);
	}

	let nearestManifest: string | null = null;
	let workspaceManifest: string | null = null;
	let cur = resolve(dir);

	while (true) {
		const cargoToml = join(cur, "Cargo.toml");
		if (existsSync(cargoToml)) {
			if (!nearestManifest) nearestManifest = cur;
			try {
				const content = readFileSync(cargoToml, "utf8");
				if (/^\s*\[workspace\]/m.test(content)) {
					workspaceManifest = cur;
				}
			} catch {
				// ignore unreadable manifest
			}
		}
		const parent = dirname(cur);
		if (parent === cur) break;
		cur = parent;
	}

	return workspaceManifest ?? nearestManifest ?? resolve(dir);
}

const rusantParams = Type.Object({
	action: StringEnum(
		["symbols", "definition", "references", "call_hierarchy", "outline"] as const,
		{
			description:
				"symbols: search workspace definitions; definition: go to definition (including deps/std); references: semantic usages; call_hierarchy: multi-hop incoming/outgoing callers/callees; outline: top-level items & members with line ranges",
		},
	),
	symbol: Type.Optional(
		Type.String({
			description:
				"Symbol name for definition/references/call_hierarchy (e.g. 'PrettySample::new', '<Worker as Runner>::step', 'WorkspaceIndex')",
		}),
	),
	file: Type.Optional(
		Type.String({
			description:
				"Path to a .rs file (required for outline; optional with line+name to address a call site or disambiguate symbol)",
		}),
	),
	line: Type.Optional(
		Type.Number({
			description: "1-based line number in `file` (used with `name` or `col`)",
		}),
	),
	name: Type.Optional(
		Type.String({
			description:
				"Identifier token on `line` in `file` (preferred over `col`; ignores comments and strings)",
		}),
	),
	occurrence: Type.Optional(
		Type.Number({
			description: "1-based occurrence of `name` on `line` (default: 1)",
		}),
	),
	col: Type.Optional(
		Type.Number({
			description: "1-based column fallback when `name` is omitted",
		}),
	),
	query: Type.Optional(
		Type.String({
			description: "Substring query for `symbols`",
		}),
	),
	direction: Type.Optional(
		StringEnum(["incoming", "outgoing", "both"] as const, {
			description: "Direction for `call_hierarchy` (default: both)",
		}),
	),
	depth: Type.Optional(
		Type.Number({
			description: "Max call graph hops for `call_hierarchy` (1-5, default: 2)",
		}),
	),
	include_tests: Type.Optional(
		Type.Boolean({
			description:
				"Include test modules/functions in `references` and `call_hierarchy` (default: false)",
		}),
	),
	limit: Type.Optional(
		Type.Number({
			description: "Max results for `symbols` (default: 50) or `references` (default: 200)",
		}),
	),
	root: Type.Optional(
		Type.String({
			description:
				"Cargo workspace root directory (auto-detected from `file` or cwd when omitted)",
		}),
	),
});

const MAX_WORKERS = 3;

async function ensureInstalled(ctx: any): Promise<boolean> {
	const bin = process.env.RUSANT_BIN || "rusant";
	const check = spawnSync(bin, ["--version"], { encoding: "utf8" });
	
	if (check.error && (check.error as any).code === "ENOENT") {
		if (!ctx.hasUI) return false;
		
		const shouldInstall = await ctx.ui.confirm(
			"rusant binary not found",
			"Would you like to automatically install it via 'cargo install rusant'?"
		);
		
		if (!shouldInstall) return false;
		
		ctx.ui.setWorkingMessage("Running cargo install rusant...");
		return new Promise<boolean>((resolve) => {
			const child = spawn("cargo", ["install", "rusant"], { stdio: "ignore" });
			child.on("exit", (code) => {
				ctx.ui.setWorkingMessage();
				if (code === 0) {
					resolve(true);
				} else {
					ctx.ui.notify(`Failed to install rusant (exit code ${code})`, "error");
					resolve(false);
				}
			});
			child.on("error", (err) => {
				ctx.ui.setWorkingMessage();
				ctx.ui.notify(`Cargo install failed: ${err.message}`, "error");
				resolve(false);
			});
		});
	}
	return true;
}

export default function (pi: ExtensionAPI) {
	const workers = new Map<string, RusantWorker>();

	function getWorker(root: string): RusantWorker {
		const existing = workers.get(root);
		if (existing) return existing;

		if (workers.size >= MAX_WORKERS) {
			let oldestKey: string | null = null;
			let oldestTime = Infinity;
			for (const [k, w] of workers) {
				if (w.lastUsed < oldestTime) {
					oldestTime = w.lastUsed;
					oldestKey = k;
				}
			}
			if (oldestKey) {
				workers.get(oldestKey)?.dispose();
				workers.delete(oldestKey);
			}
		}

		const worker = new RusantWorker(root);
		workers.set(root, worker);
		return worker;
	}

	pi.on("session_shutdown", () => {
		for (const worker of workers.values()) {
			worker.dispose();
		}
		workers.clear();
	});

	pi.registerTool({
		name: "rusant",
		label: "Rusant",
		description:
			"Fast semantic Rust code navigation backed by a warm rusant index (auto-refreshes modified files from disk). Output is truncated to 2000 lines / 50KB.",
		promptSnippet:
			"Semantic Rust navigation: workspace symbols, go-to-definition (incl. deps/std), semantic references, multi-hop call hierarchy, and file outline",
		promptGuidelines: [
			"Use rusant for semantic Rust navigation (finding references to overloaded names like new/len/get, tracing incoming/outgoing call hierarchies, jumping to trait or external crate definitions, or outlining large .rs files) instead of grepping blindly.",
			"Address rusant targets by `symbol` (e.g. 'PrettySample::new') or 1-based `file` + `line` + `name` rather than computing column offsets.",
		],
		parameters: rusantParams,

		async execute(_toolCallId, params, signal, _onUpdate, ctx) {
			const isInstalled = await ensureInstalled(ctx);
			if (!isInstalled) {
				return {
					content: [{ type: "text", text: "rusant is not installed." }],
					isError: true,
					details: {
						action: params.action,
						root: ctx.cwd,
						summary: "rusant binary not found in PATH",
						durationMs: 0,
						error: "rusant binary not found",
					} satisfies ToolDetails,
				};
			}

			const fileArg = params.file ? resolve(ctx.cwd, stripAt(params.file)) : undefined;
			const root = params.root
				? resolve(ctx.cwd, stripAt(params.root))
				: findCargoRoot(fileArg ?? ctx.cwd);

			const payload: Record<string, unknown> = { op: params.action };
			if (params.symbol !== undefined) payload.symbol = params.symbol;
			if (fileArg !== undefined) payload.file = fileArg;
			if (params.line !== undefined) payload.line = params.line;
			if (params.name !== undefined) payload.name = params.name;
			if (params.occurrence !== undefined) payload.occurrence = params.occurrence;
			if (params.col !== undefined) payload.col = params.col;
			if (params.query !== undefined) payload.query = params.query;
			if (params.direction !== undefined) payload.direction = params.direction;
			if (params.depth !== undefined) payload.depth = params.depth;
			if (params.include_tests !== undefined) payload.include_tests = params.include_tests;
			if (params.limit !== undefined) payload.limit = params.limit;

			const t0 = Date.now();
			const worker = getWorker(root);
			const reply = await worker.request(payload, signal);
			const durationMs = Date.now() - t0;

			if (!reply.ok) {
				const msg = reply.error ?? "rusant query failed";
				return {
					content: [{ type: "text", text: msg }],
					isError: true,
					details: {
						action: params.action,
						root,
						summary: msg.split("\n")[0] ?? msg,
						durationMs,
						error: msg,
					} satisfies ToolDetails,
				};
			}

			const rawText = reply.text ?? "";
			const trunc = truncateHead(rawText, {
				maxLines: DEFAULT_MAX_LINES,
				maxBytes: DEFAULT_MAX_BYTES,
			});
			let finalText = trunc.content;
			if (trunc.truncated) {
				const tempPath = join(tmpdir(), `rusant-${Date.now()}.txt`);
				writeFileSync(tempPath, rawText, "utf8");
				finalText += `\n\n[Output truncated: ${trunc.outputLines} of ${trunc.totalLines} lines (${formatSize(trunc.outputBytes)} of ${formatSize(trunc.totalBytes)}). Full output saved to: ${tempPath}]`;
			}

			return {
				content: [{ type: "text", text: finalText }],
				details: {
					action: params.action,
					root,
					summary: reply.summary ?? "ok",
					durationMs,
					truncated: trunc.truncated,
				} satisfies ToolDetails,
			};
		},

		renderCall(args, theme, context) {
			const text = (context.lastComponent as Text | undefined) ?? new Text("", 0, 0);
			const parts = [theme.fg("toolTitle", theme.bold("rusant")), theme.fg("accent", args.action)];
			if (args.symbol) {
				parts.push(theme.fg("text", args.symbol));
			} else if (args.query) {
				parts.push(theme.fg("text", `"${args.query}"`));
			} else if (args.file) {
				const loc = args.line
					? `${args.file}:${args.line}${args.name ? ` (${args.name})` : ""}`
					: args.file;
				parts.push(theme.fg("muted", loc));
			}
			if (args.action === "call_hierarchy") {
				const meta = [args.direction ?? "both", `depth=${args.depth ?? 2}`].join(" ");
				parts.push(theme.fg("dim", `[${meta}]`));
			}
			text.setText(parts.join(" "));
			return text;
		},

		renderResult(result, { expanded, isPartial }, theme, context) {
			const text = (context.lastComponent as Text | undefined) ?? new Text("", 0, 0);
			if (isPartial) {
				text.setText(theme.fg("muted", "Querying rusant..."));
				return text;
			}
			const details = result.details as ToolDetails | undefined;
			const content = result.content[0]?.type === "text" ? result.content[0].text : "";
			if (details?.error) {
				text.setText(theme.fg("error", details.error));
				return text;
			}
			const timing = details ? theme.fg("dim", ` (${details.durationMs}ms)`) : "";
			const header = theme.fg("success", details?.summary ?? "ok") + timing;
			if (!expanded) {
				const previewLines = content.split("\n").slice(0, 6);
				const hasMore = content.split("\n").length > 6;
				let out = header;
				if (previewLines.length > 0 && previewLines[0] !== "") {
					out += `\n${theme.fg("muted", previewLines.join("\n"))}`;
				}
				if (hasMore) {
					out += `\n${theme.fg("dim", `... (${context.keyHint("app.tools.expand", "to expand")})`)}`;
				}
				text.setText(out);
				return text;
			}
			text.setText(content ? `${header}\n${content}` : header);
			return text;
		},
	});
}
