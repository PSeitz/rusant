# rusant for VS Code

VS Code client for [`rusant`](https://github.com/PSeitz/rusant), a lightweight Rust language server for fast code navigation.

## Installation

If `rusant` is already on `PATH` or in `~/.cargo/bin`, the extension uses it directly. Otherwise, it automatically downloads and SHA-256-verifies the matching prebuilt binary from [GitHub Releases](https://github.com/PSeitz/rusant/releases) into VS Code's global storage.

You can also install it manually via Cargo:

```sh
cargo install rusant
```

For standard library navigation (`core`, `alloc`, `std`), install the `rust-src` component:

```sh
rustup component add rust-src
```

Disable `rust-analyzer` in workspaces where you use `rusant` to avoid duplicate navigation results.

## Settings

- `rusant.path`: Path to the `rusant` binary (defaults to `"rusant"`, searching `PATH` and `~/.cargo/bin` before auto-downloading from GitHub Releases).
- `rusant.references.excludeTests`: Exclude usages inside test code from Find References results (defaults to `true`, updates live).

## Commands

- **rusant: Toggle Test References** (`rusant.toggleTests`): Toggle `excludeTests` without restarting the server.
- **rusant: Restart Server** (`rusant.restart`): Restart the `rusant` language server.
