# rusant for VS Code

VS Code client for [`rusant`](https://github.com/PSeitz/rusant), a lightweight syntax-based Rust language server for fast code navigation.

## Prerequisites

Install the `rusant` binary:

```sh
cargo install rusant
```

Or download a prebuilt binary from [GitHub Releases](https://github.com/PSeitz/rusant/releases).

For standard library navigation (`core`, `alloc`, `std`), install the `rust-src` component:

```sh
rustup component add rust-src
```

Disable `rust-analyzer` in workspaces where you use `rusant` to avoid duplicate navigation results.

## Settings

- `rusant.path`: Path to the `rusant` binary (defaults to `"rusant"`, falling back to `~/.cargo/bin/rusant`).
- `rusant.references.excludeTests`: Exclude usages inside test code from Find References results (defaults to `true`, updates live).

## Commands

- **rusant: Toggle Test References** (`rusant.toggleTests`): Toggle `excludeTests` without restarting the server.
- **rusant: Restart Server** (`rusant.restart`): Restart the `rusant` language server.
