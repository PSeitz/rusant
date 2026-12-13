# rusant

Lightweight Rust language server for fast code navigation.

## Goal

`rusant` targets 99% of day-to-day Rust code navigation with a fraction of `rust-analyzer`'s memory and disk footprint. 
Running multiple `rust-analyzer` instances across large workspaces regular uses all of my RAM, which is unreasonable when you primarily want to jump to definitions, inspect types, and trace callers.
Incremental builds also regularly exhaust my disk space too. They are partially triggered by `rust-analyzer`'s background `cargo check`.

`rusant` aims to be good enough for reading and navigating Rust codebases rather than a full IDE or compiler replacement. 
It focuses on navigation queries and leaves diagnostics, completions, refactorings, and `cargo check` to the compiler or other tools.

It's opinionated, since I have very good opinions:
* It ignores test code by default. Tests just add noise, when you read the code.
* It ignores proc macros and build scripts, since you shouldn't use them.
* It enables code navigation for all the code, since you should be able to read all code, not just the code that happens to compile on your machine.

## Supported LSP features

- `textDocument/definition` and `textDocument/declaration` (`gd`)
- `textDocument/typeDefinition` (`gt`)
- `textDocument/implementation` (`gi`)
- `textDocument/references` (`gr`)
- `textDocument/rename` and `textDocument/prepareRename`
- `textDocument/hover` (`K`)
- `textDocument/documentSymbol`
- `workspace/symbol`

## How it works

- **Parallel syntax-only scan**: parses workspace `.rs` files with `ra_ap_syntax` into a compact item and module index, keeping startup in ~100–250 ms and RSS in tens of MiB.
- **On-demand type resolution**: parses function bodies and lowers AST types lazily with a bounded AST cache, using local Hindley-Milner unification, autoderef, generic substitution, associated-type projection, and trait/derive resolution.
- **Lazy external dependencies and stdlib**: resolves crate dependencies from `Cargo.toml` and `Cargo.lock`, loading crates from `~/.cargo/registry/src`, `~/.cargo/git/checkouts`, path dependencies, and the `rustup` `rust-src` sysroot only when referenced.
- **No background builds**: skips `cargo check`, proc-macro execution, and build scripts. Code generated solely by complex macros or proc macros may fall outside what syntax-level resolution can see.

## Quickstart

### Install

```sh
cargo install --path .
```

This installs the `rusant` binary to `~/.cargo/bin/rusant`. For standard library navigation (`core`, `alloc`, `std`), install the `rust-src` component:

```sh
rustup component add rust-src
```

### Neovim (0.11+)

```lua
vim.lsp.config("rusant", {
	cmd = { vim.fn.expand("~/.cargo/bin/rusant") },
	filetypes = { "rust" },
	root_dir = function(bufnr, on_dir)
		local fname = vim.api.nvim_buf_get_name(bufnr)
		if
			fname:find("/.cargo/registry/src/", 1, true)
			or fname:find("/.cargo/git/checkouts/", 1, true)
			or fname:find("/.rustup/toolchains/", 1, true)
		then
			local existing = vim.lsp.get_clients({ name = "rusant" })[1]
			if existing and existing.config.root_dir then
				on_dir(existing.config.root_dir)
				return
			end
		end
		local root = vim.fs.root(bufnr, "Cargo.lock")
			or vim.fs.root(bufnr, ".git")
			or vim.fs.root(bufnr, "Cargo.toml")
		if root then
			on_dir(root)
		end
	end,
})
vim.lsp.enable("rusant")
```

Reusing the existing client's `root_dir` for Cargo registry, git checkout, and `rustup` sysroot files keeps navigation working after jumping into external crates or `std`.

### Helix

In `~/.config/helix/languages.toml`:

```toml
[language-server.rusant]
command = "rusant"

[[language]]
name = "rust"
language-servers = ["rusant"]
```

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
	cmd = { vim.fn.expand("~/.cargo/bin/rusant") },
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

## Measured footprint

Measured with `rusant --bench` on Apple Silicon:

| Workspace | Crates | Files | Defs | Cold scan | RSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| `tantivy` | 13 | 523 | 13,688 | ~117 ms | 19.3 MiB |
| `quickwit` | 35 | 703 | 22,779 | ~241 ms | 30.5 MiB |
