import { execFile } from "child_process";
import * as crypto from "crypto";
import * as fs from "fs";
import * as https from "https";
import * as os from "os";
import * as path from "path";
import { promisify } from "util";
import * as vscode from "vscode";
import {
  DidChangeConfigurationNotification,
  LanguageClient,
  LanguageClientOptions,
  ServerOptions,
} from "vscode-languageclient/node";

const execFileAsync = promisify(execFile);
const RELEASE_REPO = "PSeitz/rusant";

let client: LanguageClient | undefined;
let outputChannel: vscode.OutputChannel | undefined;
let fileWatcher: vscode.FileSystemWatcher | undefined;

export async function activate(context: vscode.ExtensionContext): Promise<void> {
  outputChannel = vscode.window.createOutputChannel("rusant");
  fileWatcher = vscode.workspace.createFileSystemWatcher("**/*.rs");
  context.subscriptions.push(outputChannel, fileWatcher);

  context.subscriptions.push(
    vscode.commands.registerCommand("rusant.restart", async () => {
      await restartClient(context);
    }),
    vscode.commands.registerCommand("rusant.toggleTests", async () => {
      const config = vscode.workspace.getConfiguration("rusant");
      const current = config.get<boolean>("references.excludeTests", true);
      const next = !current;
      const target = vscode.workspace.workspaceFolders
        ? vscode.ConfigurationTarget.Workspace
        : vscode.ConfigurationTarget.Global;
      await config.update("references.excludeTests", next, target);
      vscode.window.showInformationMessage(`rusant: excludeTests = ${next}`);
    }),
    vscode.workspace.onDidChangeConfiguration(async (event) => {
      if (event.affectsConfiguration("rusant.path")) {
        await restartClient(context);
        return;
      }
      if (event.affectsConfiguration("rusant.references.excludeTests") && client) {
        await client.sendNotification(DidChangeConfigurationNotification.type, {
          settings: buildSettings(),
        });
      }
    }),
  );

  await startClient(context);
  void checkRustSrc(context);
}

export async function deactivate(): Promise<void> {
  await stopClient();
}

async function startClient(context: vscode.ExtensionContext): Promise<void> {
  const command = await resolveServerPath(context);
  if (!command) {
    return;
  }
  const serverOptions: ServerOptions = {
    command,
    args: [],
  };
  const clientOptions: LanguageClientOptions = {
    documentSelector: [{ scheme: "file", language: "rust" }],
    initializationOptions: buildSettings(),
    outputChannel,
    synchronize: {
      fileEvents: fileWatcher,
    },
  };

  client = new LanguageClient("rusant", "rusant", serverOptions, clientOptions);
  await client.start();
}

async function stopClient(): Promise<void> {
  const active = client;
  client = undefined;
  if (active) {
    await active.stop();
  }
}

async function restartClient(context: vscode.ExtensionContext): Promise<void> {
  await stopClient();
  await startClient(context);
}

function buildSettings(): { rusant: { references: { excludeTests: boolean } } } {
  const config = vscode.workspace.getConfiguration("rusant");
  return {
    rusant: {
      references: {
        excludeTests: config.get<boolean>("references.excludeTests", true),
      },
    },
  };
}

async function resolveServerPath(context: vscode.ExtensionContext): Promise<string | undefined> {
  const config = vscode.workspace.getConfiguration("rusant");
  const raw = config.get<string>("path", "rusant").trim() || "rusant";

  if (raw.startsWith("~/") || raw.startsWith("~\\")) {
    return path.join(os.homedir(), raw.slice(2));
  }
  if (raw !== "rusant") {
    return raw;
  }

  const binName = process.platform === "win32" ? "rusant.exe" : "rusant";
  const onPath = findOnPath(binName);
  if (onPath) {
    return onPath;
  }
  const cargoBin = path.join(os.homedir(), ".cargo", "bin", binName);
  if (isExecutable(cargoBin)) {
    return cargoBin;
  }

  const version = String(context.extension.packageJSON.version ?? "");
  const cachedBin = path.join(context.globalStorageUri.fsPath, "bin", `v${version}`, binName);
  if (isExecutable(cachedBin)) {
    return cachedBin;
  }

  return downloadReleaseBinary(context, version, binName, cachedBin);
}

function releaseTarget(): { target: string; ext: "tar.gz" | "zip" } | undefined {
  const key = `${process.platform}-${process.arch}`;
  switch (key) {
    case "darwin-arm64":
      return { target: "aarch64-apple-darwin", ext: "tar.gz" };
    case "darwin-x64":
      return { target: "x86_64-apple-darwin", ext: "tar.gz" };
    case "linux-x64":
      return { target: "x86_64-unknown-linux-gnu", ext: "tar.gz" };
    case "linux-arm64":
      return { target: "aarch64-unknown-linux-gnu", ext: "tar.gz" };
    case "win32-x64":
      return { target: "x86_64-pc-windows-msvc", ext: "zip" };
    default:
      return undefined;
  }
}

async function downloadReleaseBinary(
  context: vscode.ExtensionContext,
  version: string,
  binName: string,
  destBin: string,
): Promise<string | undefined> {
  const platform = releaseTarget();
  if (!platform) {
    vscode.window.showErrorMessage(
      `No prebuilt rusant binary for ${process.platform}/${process.arch}. Run 'cargo install rusant' or set 'rusant.path'.`,
    );
    return undefined;
  }

  const tag = `v${version}`;
  const stem = `rusant-${tag}-${platform.target}`;
  const archiveName = `${stem}.${platform.ext}`;
  const baseUrl = `https://github.com/${RELEASE_REPO}/releases/download/${tag}`;

  try {
    return await vscode.window.withProgress(
      {
        location: vscode.ProgressLocation.Notification,
        title: `Downloading rusant ${tag}...`,
        cancellable: false,
      },
      async () => {
        const binRoot = path.join(context.globalStorageUri.fsPath, "bin");
        const stageDir = path.join(binRoot, `.stage-${Date.now()}`);
        const archivePath = path.join(stageDir, archiveName);
        fs.mkdirSync(stageDir, { recursive: true });

        try {
          const [sumsBuf, archiveBuf] = await Promise.all([
            downloadBuffer(`${baseUrl}/SHA256SUMS.txt`),
            downloadBuffer(`${baseUrl}/${archiveName}`),
          ]);
          verifySha256(archiveBuf, sumsBuf.toString("utf8"), archiveName);

          fs.writeFileSync(archivePath, archiveBuf);
          await extractArchive(archivePath, stageDir, platform.ext);

          const extractedBin = path.join(stageDir, stem, binName);
          if (!fs.existsSync(extractedBin)) {
            throw new Error(`Archive did not contain expected binary ${stem}/${binName}`);
          }

          fs.mkdirSync(path.dirname(destBin), { recursive: true });
          const tmpDest = `${destBin}.tmp-${process.pid}`;
          fs.copyFileSync(extractedBin, tmpDest);
          if (process.platform !== "win32") {
            fs.chmodSync(tmpDest, 0o755);
          }
          fs.renameSync(tmpDest, destBin);

          pruneOldVersions(binRoot, tag);
          outputChannel?.appendLine(`Installed rusant ${tag} to ${destBin}`);
          return destBin;
        } finally {
          fs.rmSync(stageDir, { recursive: true, force: true });
        }
      },
    );
  } catch (err) {
    const message = err instanceof Error ? err.message : String(err);
    outputChannel?.appendLine(`Failed to download rusant ${tag}: ${message}`);
    vscode.window.showErrorMessage(
      `Failed to download rusant ${tag} (${message}). Install via 'cargo install rusant' or set 'rusant.path'.`,
    );
    return undefined;
  }
}

function downloadBuffer(url: string, redirectsLeft = 5): Promise<Buffer> {
  return new Promise((resolve, reject) => {
    const req = https.get(
      url,
      { headers: { "User-Agent": "rusant-vscode" } },
      (res) => {
        const status = res.statusCode ?? 0;
        if (status >= 300 && status < 400 && res.headers.location) {
          res.resume();
          if (redirectsLeft <= 0) {
            reject(new Error(`Too many redirects downloading ${url}`));
            return;
          }
          const nextUrl = new URL(res.headers.location, url).toString();
          downloadBuffer(nextUrl, redirectsLeft - 1).then(resolve, reject);
          return;
        }
        if (status !== 200) {
          res.resume();
          reject(new Error(`HTTP ${status} for ${url}`));
          return;
        }
        const chunks: Buffer[] = [];
        res.on("data", (chunk: Buffer) => chunks.push(chunk));
        res.on("end", () => resolve(Buffer.concat(chunks)));
        res.on("error", reject);
      },
    );
    req.setTimeout(30_000, () => {
      req.destroy(new Error(`Timeout downloading ${url}`));
    });
    req.on("error", reject);
  });
}

function verifySha256(archive: Buffer, sumsText: string, archiveName: string): void {
  const expected = sumsText
    .split(/\r?\n/)
    .map((line) => line.trim().split(/\s+/))
    .find((parts) => parts.length >= 2 && parts[1] === archiveName)?.[0]
    ?.toLowerCase();
  if (!expected) {
    throw new Error(`Checksum for ${archiveName} not found in SHA256SUMS.txt`);
  }
  const actual = crypto.createHash("sha256").update(archive).digest("hex");
  if (actual !== expected) {
    throw new Error(`SHA-256 mismatch for ${archiveName}`);
  }
}

async function extractArchive(
  archivePath: string,
  destDir: string,
  ext: "tar.gz" | "zip",
): Promise<void> {
  if (ext === "tar.gz") {
    await execFileAsync("tar", ["-xzf", archivePath, "-C", destDir]);
    return;
  }
  try {
    await execFileAsync("tar", ["-xf", archivePath, "-C", destDir]);
  } catch {
    await execFileAsync("powershell", [
      "-NoProfile",
      "-Command",
      `Expand-Archive -LiteralPath '${archivePath.replace(/'/g, "''")}' -DestinationPath '${destDir.replace(/'/g, "''")}' -Force`,
    ]);
  }
}

function pruneOldVersions(binRoot: string, keepTag: string): void {
  try {
    for (const entry of fs.readdirSync(binRoot)) {
      if (entry.startsWith("v") && entry !== keepTag) {
        fs.rmSync(path.join(binRoot, entry), { recursive: true, force: true });
      }
    }
  } catch {
    // Best-effort cleanup.
  }
}

function findOnPath(binName: string): string | undefined {
  const envPath = process.env.PATH ?? "";
  for (const dir of envPath.split(path.delimiter)) {
    if (!dir) {
      continue;
    }
    const candidate = path.join(dir, binName);
    if (isExecutable(candidate)) {
      return candidate;
    }
  }
  return undefined;
}

function isExecutable(filePath: string): boolean {
  try {
    fs.accessSync(filePath, fs.constants.X_OK);
    return fs.statSync(filePath).isFile();
  } catch {
    return false;
  }
}

async function checkRustSrc(context: vscode.ExtensionContext): Promise<void> {
  if (context.globalState.get<boolean>("rusant.ignoreMissingRustSrc")) {
    return;
  }
  let sysroot: string;
  try {
    const { stdout } = await execFileAsync("rustc", ["--print", "sysroot"]);
    sysroot = stdout.trim();
  } catch {
    return;
  }
  if (!sysroot) {
    return;
  }
  const coreDir = path.join(sysroot, "lib", "rustlib", "src", "rust", "library", "core");
  if (fs.existsSync(coreDir)) {
    return;
  }

  const choice = await vscode.window.showWarningMessage(
    "rusant: 'rust-src' component not found. Standard library navigation and type inference require it.",
    "Install rust-src",
    "Don't show again",
  );
  if (choice === "Don't show again") {
    await context.globalState.update("rusant.ignoreMissingRustSrc", true);
    return;
  }
  if (choice !== "Install rust-src") {
    return;
  }

  try {
    await vscode.window.withProgress(
      {
        location: vscode.ProgressLocation.Notification,
        title: "Installing rust-src via rustup...",
        cancellable: false,
      },
      async () => {
        await execFileAsync("rustup", ["component", "add", "rust-src"]);
      },
    );
    await restartClient(context);
    vscode.window.showInformationMessage("rusant: Installed rust-src and restarted server.");
  } catch (err) {
    const message = err instanceof Error ? err.message : String(err);
    outputChannel?.appendLine(`Failed to install rust-src: ${message}`);
    vscode.window.showErrorMessage(
      `Failed to install rust-src (${message}). Run 'rustup component add rust-src' manually.`,
    );
  }
}
