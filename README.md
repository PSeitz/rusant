# rusant

Lightweight Rust language server for fast code navigation.

## Goal

`rusant` targets 99% of day-to-day Rust code navigation with a fraction of `rust-analyzer`'s memory and no disk footprint. 
Running multiple `rust-analyzer` instances regular uses all of my RAM, which is unreasonable when you primarily want to jump to definitions, and trace callers.
Incremental builds also regularly exhaust my disk space too. They are partially triggered by `rust-analyzer`'s background `cargo check`.

`rusant` aims to be good enough for reading and navigating Rust codebases rather than a full IDE or compiler replacement. 
It focuses on navigation queries and leaves diagnostics, completions, refactorings, and `cargo check` to the compiler or other tools.

It's opinionated, since I have very good opinions:
* It ignores test code by default. Tests just add noise, when you read the code.
* It ignores macros, since you shouldn't use them.
* It enables code navigation for all code, not just the code that happens to compile on your machine.

## `rusant` vs `rust-analyzer`

Measured on [Quickwit](https://github.com/quickwit-oss/quickwit) `main` (`7e8ddb7e1`, 35 crates, 703 `.rs` files) on Apple M4 Max (64 GiB RAM), comparing `rusant 0.2.0` against `rust-analyzer 0.3.2929-standalone` over stdio LSP. Both servers opened `quickwit-search/src/leaf.rs` and resolved the same cross-crate method definition (`caching_directory.with_memory_reserver` → `quickwit-directories/src/caching_directory.rs:168`).

### At a glance (cold checkout, no `target/`)

| | `rusant` | `rust-analyzer` |
| --- | --- | --- |
| **Steady-state RAM** (after navigation) | **50.8 MiB** | **3.77 GiB** (~76×) |
| **Peak startup RAM** (server + children) | **50.8 MiB** | **7.42 GiB** (~150×) |
| **Disk written to `target/`** | **0 MiB** | **2.74 GiB** |
| **Time to first cross-crate `definition`** | **0.58 s** | **12.1 s** (~21×) |
| **Time until startup work finishes** | **0.58 s** | **110.1 s** (~190×) |
| **Navigation & inlay hints** | Definition, type def, impls, references, rename, hover, inlay hints, symbols | Full navigation + inlay hints |
| **Diagnostics, completions, assists** | Delegated to `cargo` / `rustc` | Built-in (`cargo check` + IDE features) |
| **Macros & build scripts** | Skipped (syntax-level source only) | Full proc-macro & `build.rs` expansion |
| **Disabled `#[cfg]` / other-target code** | Navigable | Only active target configuration |
| **Test references** | Excluded by default (live toggleable) | Included |

### Detailed Quickwit benchmark

#### Cold checkout (fresh worktree, no `target/`)

| Metric | `rusant` | `rust-analyzer` |
| --- | ---: | ---: |
| Time to first working cross-crate `definition` | **0.58 s** | **12.1 s** |
| Time until background indexing / check finishes | **0.58 s** | **110.1 s** |
| Workspace scan RSS (`rusant --bench`) | **27.2 MiB** | — |
| Steady-state RSS after navigation (server + children) | **50.8 MiB** | **3.77 GiB** (3,861 MiB) |
| Peak RSS during startup (server + children) | **50.8 MiB** | **7.42 GiB** (7,602 MiB) |
| Disk written to `target/` | **0 MiB** | **2.74 GiB** (2,807 MiB) |
| Warm `textDocument/definition` | **4.7 ms** | **0.17 ms** |
| Warm `textDocument/hover` | **4.5 ms** | **0.36 ms** |
| Warm `textDocument/inlayHint` (80-line viewport) | **5.9 ms** | — |
| Warm `textDocument/references` (`SearcherContext`) | **13.0 ms** (46 non-test / 115 all) | **6.0 ms** (119) |
| Warm `workspace/symbol` (`"SearcherContext"`) | **0.54 ms** | **3.7 ms** |

#### Warm reopen (`target/` already built)

| Metric | `rusant` | `rust-analyzer` |
| --- | ---: | ---: |
| Time to first working cross-crate `definition` | **0.58 s** | **10.8 s** |
| Time until background indexing / check finishes | **0.58 s** | **12.2 s** |
| Steady-state RSS after navigation (server + children) | **50.8 MiB** | **4.87 GiB** (4,991 MiB) |
| Disk written to `target/` | **0 MiB** | **2.74 GiB** (pre-existing) |

## Supported LSP features

- `textDocument/definition` and `textDocument/declaration` (`gd`)
- `textDocument/typeDefinition` (`gt`)
- `textDocument/implementation` (`gi`)
- `textDocument/references` (`gr`)
- `textDocument/rename` and `textDocument/prepareRename`
- `textDocument/hover` (`K`)
- `textDocument/inlayHint` (inferred binding, closure parameter, and method-chain types)
- `textDocument/documentSymbol`
- `workspace/symbol`

## How it works

- **Parallel syntax-only scan**: parses workspace `.rs` files with `ra_ap_syntax` into a compact item and module index, keeping startup in ~100–250 ms and RSS in tens of MiB.
- **On-demand type resolution**: parses function bodies and lowers AST types lazily with a 64-file LRU AST cache, using local Hindley-Milner unification, autoderef, generic substitution, associated-type projection, and trait/derive resolution.
- **Lazy external dependencies and stdlib**: resolves crate dependencies from `Cargo.toml` and `Cargo.lock`, loading crates from `~/.cargo/registry/src`, `~/.cargo/git/checkouts`, path dependencies, and the `rustup` `rust-src` sysroot only when referenced.
- **Syntax-level only**: skips `cargo check`, proc-macro expansion, and build scripts, so navigation covers code present in source files.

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

Download `rusant-<version>.vsix` from [GitHub Releases](https://github.com/PSeitz/rusant/releases) and install it:

```sh
code --install-extension rusant-0.2.0.vsix
```

Or build the `.vsix` locally from `editors/vscode`:

```sh
cd editors/vscode
npm install
npm run package
code --install-extension rusant-0.2.0.vsix
```

Disable `rust-analyzer` in workspaces where you use `rusant` to avoid duplicate navigation results.

Settings and commands:
- `rusant.path` — path to the `rusant` binary (defaults to `"rusant"`, falling back to `~/.cargo/bin/rusant`)
- `rusant.references.excludeTests` — exclude test usages from references (defaults to `true`, updates live)
- **rusant: Toggle Test References** (`rusant.toggleTests`) — toggle `excludeTests` without restarting
- **rusant: Restart Server** (`rusant.restart`) — restart the language server

## Configuration

### Filtering test references (`excludeTests`)

By default, `textDocument/references` excludes usages inside test code so reading production call graphs stays focused and fast.

Test filtering excludes:
- Integration test files under `<crate_root>/tests/`
- External modules declared with `#[cfg(test)] mod ...;` and their submodules
- Inline `#[cfg(test)]` items and modules (while keeping `#[cfg(not(test))]`)
- Functions with test attributes (`#[test]`, `#[tokio::test]` and any `#[*::test]`, `#[rstest]`, `#[test_case]`, `#[proptest]`, `#[quickcheck]`, `#[*_test]`)

When you request references for a helper defined inside test code, test references remain included so navigation within test suites continues to work.

#### Including tests

Pass `--include-tests` on the command line, or set `excludeTests = false` via LSP settings (`settings` or `initializationOptions`):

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

#### Toggling live in Neovim

`rusant` handles `workspace/didChangeConfiguration`, so you can switch test filtering on and off without restarting the server:

```lua
local exclude_tests = true
vim.api.nvim_create_user_command("RusantToggleTests", function()
	exclude_tests = not exclude_tests
	for _, client in ipairs(vim.lsp.get_clients({ name = "rusant" })) do
		client:notify("workspace/didChangeConfiguration", {
			settings = { rusant = { references = { excludeTests = exclude_tests } } },
		})
	end
	vim.notify("rusant excludeTests = " .. tostring(exclude_tests))
end, {})
```

## CLI options

- `rusant` — run the LSP server over stdio (excludes test references by default)
- `rusant --include-tests` — include test references by default
- `rusant --exclude-tests` — exclude test references by default
- `rusant --bench [dir]` — benchmark workspace scan time, symbol query latency, and RSS
- `rusant --version` — print version
