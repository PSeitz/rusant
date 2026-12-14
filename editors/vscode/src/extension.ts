import * as fs from "fs";
import * as os from "os";
import * as path from "path";
import * as vscode from "vscode";
import {
  DidChangeConfigurationNotification,
  LanguageClient,
  LanguageClientOptions,
  ServerOptions,
} from "vscode-languageclient/node";

let client: LanguageClient | undefined;
let outputChannel: vscode.OutputChannel | undefined;
let fileWatcher: vscode.FileSystemWatcher | undefined;

export async function activate(context: vscode.ExtensionContext): Promise<void> {
  outputChannel = vscode.window.createOutputChannel("rusant");
  fileWatcher = vscode.workspace.createFileSystemWatcher("**/*.rs");
  context.subscriptions.push(outputChannel, fileWatcher);

  context.subscriptions.push(
    vscode.commands.registerCommand("rusant.restart", async () => {
      await restartClient();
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
        await restartClient();
        return;
      }
      if (event.affectsConfiguration("rusant.references.excludeTests") && client) {
        await client.sendNotification(DidChangeConfigurationNotification.type, {
          settings: buildSettings(),
        });
      }
    }),
  );

  await startClient();
}

export async function deactivate(): Promise<void> {
  await stopClient();
}

async function startClient(): Promise<void> {
  const command = resolveServerPath();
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

async function restartClient(): Promise<void> {
  await stopClient();
  await startClient();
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

function resolveServerPath(): string {
  const config = vscode.workspace.getConfiguration("rusant");
  const raw = config.get<string>("path", "rusant").trim() || "rusant";

  if (raw.startsWith("~/") || raw.startsWith("~\\")) {
    return path.join(os.homedir(), raw.slice(2));
  }

  if (raw === "rusant") {
    const binName = process.platform === "win32" ? "rusant.exe" : "rusant";
    if (!findOnPath(binName)) {
      const cargoBin = path.join(os.homedir(), ".cargo", "bin", binName);
      if (isExecutable(cargoBin)) {
        return cargoBin;
      }
    }
  }

  return raw;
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
