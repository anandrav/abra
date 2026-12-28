const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const test = require("node:test");
const vm = require("node:vm");

function extensionFixture(onStart = async () => {}) {
  const settings = {};
  const clients = [];
  const errors = [];
  const commands = new Map();
  const listeners = new Set();
  const context = { subscriptions: [] };
  const vscode = {
    workspace: {
      getConfiguration: () => ({ get: (key) => settings[key] }),
      onDidChangeConfiguration: (callback) => {
        listeners.add(callback);
        return { dispose: () => listeners.delete(callback) };
      },
    },
    commands: {
      registerCommand: (name, callback) => {
        commands.set(name, callback);
        return { dispose: () => commands.delete(name) };
      },
    },
    window: { showErrorMessage: (message) => errors.push(message) },
  };
  class LanguageClient {
    constructor(id, name, serverOptions, clientOptions) {
      Object.assign(this, { serverOptions, clientOptions, starts: 0, stops: 0 });
      clients.push(this);
    }
    async start() {
      this.starts++;
      this.starting = true;
      try {
        await onStart(this);
      } finally {
        this.starting = false;
      }
    }
    async stop() {
      assert.equal(this.starting, false, "wait for startup before stopping");
      this.stops++;
    }
  }
  const module = { exports: {} };
  vm.runInNewContext(
    fs.readFileSync(path.join(__dirname, "../out/extension.js"), "utf8"),
    {
      module,
      exports: module.exports,
      require: (name) => {
        if (name === "vscode") return vscode;
        if (name === "vscode-languageclient/node") return { LanguageClient, TransportKind: { stdio: 0 } };
        throw new Error(`Unexpected import: ${name}`);
      },
    }
  );
  return {
    extension: module.exports, context, settings, clients, errors, commands,
    change: (key) => {
      for (const listener of listeners) listener({ affectsConfiguration: (setting) => setting === key });
    },
  };
}

const flush = () => new Promise(setImmediate);

test("settings changes restart the server with the new configuration", async () => {
  const f = extensionFixture();
  await f.extension.activate(f.context);
  assert.equal(f.clients[0].serverOptions.command, "abra-lsp");

  for (const [key, value] of [
    ["lspPath", "/tools/abra-lsp"],
    ["rootFile", "main.abra"],
    ["standardModulesDir", "/tools/modules"],
  ]) {
    const previous = f.clients.at(-1);
    f.settings[key] = value;
    f.change(`abra.${key}`);
    await flush();
    const current = f.clients.at(-1);
    assert.notEqual(current, previous);
    assert.equal(previous.stops, 1);
    assert.equal(current.serverOptions.command, f.settings.lspPath);
    if (key !== "lspPath") assert.equal(current.clientOptions.initializationOptions[key], value);
  }

  // Clearing a setting restores the default on the replacement server.
  f.settings.rootFile = "";
  f.change("abra.rootFile");
  await flush();
  assert.equal(f.clients.at(-1).clientOptions.initializationOptions.rootFile, undefined);
  const count = f.clients.length;
  f.change("editor.fontSize");
  await flush();
  assert.equal(f.clients.length, count);

  await f.commands.get("abra.restartLanguageServer")();
  assert.equal(f.clients.length, count + 1);
  await f.extension.deactivate();
  assert.equal(f.clients.at(-1).stops, 1);
  assert.deepEqual(f.errors, []);
  for (const disposable of f.context.subscriptions) disposable.dispose();
  assert.equal(f.commands.size, 0);
});

test("configuration changes during startup serialize restarts", async () => {
  let release;
  const started = new Promise((resolve) => { release = resolve; });
  const f = extensionFixture(async (client) => {
    if (client === f.clients[0]) await started;
  });
  const activation = f.extension.activate(f.context);
  await flush();
  f.settings.lspPath = "/new/abra-lsp";
  f.change("abra.lspPath");
  f.change("abra.rootFile");
  assert.equal(f.clients.length, 1);
  assert.equal(f.clients[0].stops, 0);
  release();
  await activation;
  await flush();
  assert.equal(f.clients.at(-1).serverOptions.command, "/new/abra-lsp");
  assert.ok(f.clients.slice(0, -1).every((client) => client.stops === 1));
  await f.extension.deactivate();
  assert.deepEqual(f.errors, []);
});

test("failed startup can recover after fixing the binary path", async () => {
  const f = extensionFixture(async (client) => {
    if (client.serverOptions.command === "abra-lsp") throw new Error("binary missing");
  });
  await f.extension.activate(f.context);
  assert.match(f.errors[0], /binary missing/);
  f.settings.lspPath = "/installed/abra-lsp";
  f.change("abra.lspPath");
  await flush();
  assert.equal(f.clients.at(-1).serverOptions.command, "/installed/abra-lsp");
  assert.equal(f.errors.length, 1);
  await f.extension.deactivate();
});

test("deactivation waits for startup and prevents queued restarts", async () => {
  let release;
  const started = new Promise((resolve) => { release = resolve; });
  const f = extensionFixture(() => started);
  const activation = f.extension.activate(f.context);
  await flush();
  f.change("abra.rootFile");
  const deactivation = f.extension.deactivate();
  release();
  await Promise.all([activation, deactivation]);
  assert.equal(f.clients.length, 1);
  assert.equal(f.clients[0].stops, 1);
  assert.deepEqual(f.errors, []);
});
