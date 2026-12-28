import * as vscode from "vscode";
import { LanguageClient, TransportKind } from "vscode-languageclient/node";

let client: LanguageClient | undefined;
let lifecycle: Promise<void> = Promise.resolve();
let deactivating = false;

function createClient(): LanguageClient {
  const config = vscode.workspace.getConfiguration("abra");
  const initializationOptions: Record<string, string> = {};
  for (const key of ["rootFile", "standardModulesDir"]) {
    const value = config.get<string>(key);
    if (value) initializationOptions[key] = value;
  }

  return new LanguageClient(
    "abra-lsp",
    "Abra Language Server",
    { command: config.get<string>("lspPath") || "abra-lsp", transport: TransportKind.stdio },
    { documentSelector: [{ scheme: "file", language: "abra" }], initializationOptions }
  );
}

function restartClient(): Promise<void> {
  // Serialize restarts so configuration changes during startup cannot leave
  // multiple server processes running or stop a client that is still starting.
  lifecycle = lifecycle.then(async () => {
    if (deactivating) {
      return;
    }
    await client?.stop();
    client = undefined;
    if (deactivating) {
      return;
    }
    client = createClient();
    await client.start();
  }).catch((error: unknown) => {
    void vscode.window.showErrorMessage(`Unable to start the Abra language server: ${String(error)}`);
  });
  return lifecycle;
}

export function activate(context: vscode.ExtensionContext): Promise<void> {
  deactivating = false;
  context.subscriptions.push(
    vscode.commands.registerCommand("abra.restartLanguageServer", restartClient),
    vscode.workspace.onDidChangeConfiguration((event) => {
      if (["abra.lspPath", "abra.rootFile", "abra.standardModulesDir"].some(
        (setting) => event.affectsConfiguration(setting)
      )) {
        void restartClient();
      }
    })
  );
  return restartClient();
}

export async function deactivate(): Promise<void> {
  deactivating = true;
  await lifecycle;
  const previous = client;
  client = undefined;
  await previous?.stop();
}
