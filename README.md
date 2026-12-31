# rusant

Lightweight Rust language server for fast code navigation.

## Goal

`rusant` targets 99% of day-to-day Rust code navigation with a fraction of `rust-analyzer`'s memory and no disk footprint. 
Running multiple `rust-analyzer` instances regularly uses all of my RAM, which is unreasonable when you primarily want to jump to definitions, and trace callers.
Incremental builds also regularly exhaust my disk space. They are partially triggered by `rust-analyzer`'s background `cargo check`.

`rusant` aims to be good enough for reading and navigating Rust codebases rather than a full IDE or compiler replacement. 
It focuses on navigation queries and leaves diagnostics, completions, refactorings, and `cargo check` to the compiler or other tools.

It's opinionated, since I have very good opinions:
* It ignores test code by default. Tests just add noise, when you read the code.
* It ignores macro expansion, since you shouldn't use them.
* It enables code navigation for all code, not just the code that happens to compile on your machine.

## `rusant` vs `rust-analyzer`

Measured on [Quickwit](https://github.com/quickwit-oss/quickwit) on Apple M4 Max (64 GiB RAM), comparing `rusant 0.4.0` against `rust-analyzer` (`2026-12-14`, default settings).

| | `rusant` | `rust-analyzer` |
| --- | ---: | ---: |
| Cold startup | 0.66 s | 12.3 s |
| Warm startup | 0.34 s | 9.2 s |
| Warm `references` / `symbol` | 8.1 / 0.48 ms | 6.2 / 3.6 ms |
| Memory | 55.4 MiB | 3.94–5.24 GiB |
| Disk (`target/`) | 0 MiB | 2.73 GiB |

## Supported LSP features

- `textDocument/definition` and `textDocument/declaration` (`gd`)
- `textDocument/typeDefinition` (`gt`)
- `textDocument/implementation` (`gi`)
- `textDocument/references` (`gr`)
- `textDocument/rename` and `textDocument/prepareRename`
- `textDocument/hover` (`K`)
- `textDocument/inlayHint` (inferred binding, closure parameter, and method-chain types)
- `textDocument/prepareCallHierarchy`, `callHierarchy/incomingCalls`, and `callHierarchy/outgoingCalls`
- `textDocument/documentSymbol`
- `workspace/symbol`

## How it works

- **Syntax scan on startup**: parses workspace `.rs` files in parallel with `ra_ap_syntax` into an item, module, and identifier index, then drops the ASTs.
- **On-demand type inference**: re-parses files on query (256-file LRU cache) to infer local types, autoderef, generics, traits, and associated types inside function bodies.
- **Lazy dependencies**: reads `Cargo.toml` and `Cargo.lock`, loading crates from `~/.cargo` and `rust-src` only when a query reaches them.
- **No build step**: skips `cargo check`, `build.rs`, and proc-macro expansion.

## Quickstart

### Install

From crates.io:

```sh
cargo install rusant
```

Prebuilt binaries for macOS, Linux, and Windows are also attached to [GitHub Releases](https://github.com/PSeitz/rusant/releases). To build from a local checkout instead, run `cargo install --path .`.

For standard library navigation (`core`, `alloc`, `std`), install the `rust-src` component:

```sh
rustup component add rust-src
```

### Neovim (0.11+)

```lua
vim.lsp.config("rusant", {
	cmd = { "rusant" },
	filetypes = { "rust" },
})
vim.lsp.enable("rusant")
```

To show inline type annotations (inlay hints) when `rusant` attaches:

```lua
vim.api.nvim_create_autocmd("LspAttach", {
	callback = function(ev)
		local client = vim.lsp.get_client_by_id(ev.data.client_id)
		if client and client:supports_method("textDocument/inlayHint", ev.buf) then
			vim.lsp.inlay_hint.enable(true, { bufnr = ev.buf })
		end
	end,
})
```

### Helix

In `~/.config/helix/languages.toml`:

```toml
[language-server.rusant]
command = "rusant"

[[language]]
name = "rust"
language-servers = ["rusant"]
```

### VS Code

Install from the [VS Code Marketplace](https://marketplace.visualstudio.com/items?itemName=PSeitz.rusant) or [Open VSX](https://open-vsx.org/extension/PSeitz/rusant) (Cursor, Windsurf, VSCodium):

```sh
code --install-extension PSeitz.rusant
```

Prebuilt `.vsix` packages are also attached to [GitHub Releases](https://github.com/PSeitz/rusant/releases).

Disable `rust-analyzer` in workspaces where you use `rusant` to avoid duplicate navigation results.

Settings and commands:
- `rusant.path` — path to the `rusant` binary (defaults to `"rusant"`, searching `PATH` and `~/.cargo/bin` before auto-downloading from GitHub Releases)
- `rusant.references.excludeTests` — exclude test usages from references (defaults to `true`, updates live)
- **rusant: Toggle Test References** (`rusant.toggleTests`) — toggle `excludeTests` without restarting
- **rusant: Restart Server** (`rusant.restart`) — restart the language server

### Using Rusant with Pi (Coding Agent)

Rusant provides a native extension for [pi-coding-agent](https://github.com/earendil-works/pi) that gives the LLM surgical, AST-aware semantic navigation for Rust codebases. 

In our A/B tests on the Quickwit codebase, an agent equipped with `rusant` completed complex call-graph tracing tasks using **~33% fewer tokens** than an agent restricted to standard shell tools (`rg` / `read`). Instead of thrashing the shell with 60+ `grep` commands and polluting its context window with raw file chunks, the `rusant`-equipped agent solved the task with 4 targeted semantic queries, completely eliminating hallucination risks caused by truncation limits.

To install it, simply link or download the extension script into your Pi extensions directory:

```bash
# If you cloned the repository:
ln -s $(pwd)/editors/pi/rusant.ts ~/.pi/agent/extensions/rusant.ts

# Or download it directly:
curl -Lo ~/.pi/agent/extensions/rusant.ts https://raw.githubusercontent.com/PSeitz/rusant/main/editors/pi/rusant.ts
```

Restart your active `pi` sessions. The agent will automatically prompt to install `rusant` via Cargo if the binary is missing, and will immediately begin using it for Rust navigation tasks.

## Configuration

### Filtering test references (`excludeTests`)

Test code is excluded by default.
You can include it by passing `--include-tests` on the command line, or set `excludeTests = false` via LSP settings (`settings` or `initializationOptions`):

```lua
vim.lsp.config("rusant", {
	cmd = { "rusant" },
	filetypes = { "rust" },
	settings = {
		rusant = {
			references = {
				excludeTests = false,
			},
		},
	},
})
```

## CLI options

- `rusant` — run the LSP server over stdio (excludes test references by default)
- `rusant --include-tests` — include test references by default
- `rusant --exclude-tests` — exclude test references by default
- `rusant --bench [dir]` — benchmark workspace scan time, symbol query latency, and RSS
- `rusant agent [--root <dir>]` — run newline-delimited JSON navigation queries over stdio
- `rusant --version` — print version
