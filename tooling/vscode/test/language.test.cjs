const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const test = require("node:test");
const oniguruma = require("vscode-oniguruma");
const { Registry, parseRawGrammar } = require("vscode-textmate");

const vscodeGrammar = path.join(__dirname, "../syntaxes/abra.tmLanguage.json");
const intellijGrammar = path.join(__dirname, "../../intellij/src/main/resources/textmate/abra.tmbundle/Syntaxes/abra.tmLanguage.json");
const wasm = oniguruma.loadWASM(fs.readFileSync(require.resolve("vscode-oniguruma/release/onig.wasm")));

for (const grammarPath of [vscodeGrammar, intellijGrammar]) {
  test(`strings and task highlighting: ${path.relative(__dirname, grammarPath)}`, async () => {
    const registry = new Registry({
      onigLib: wasm.then(() => ({
        createOnigScanner: oniguruma.createOnigScanner,
        createOnigString: oniguruma.createOnigString,
      })),
      loadGrammar: async () => parseRawGrammar(fs.readFileSync(grammarPath, "utf8"), grammarPath),
    });
    try {
      const grammar = await registry.loadGrammar("source.abra");
      let stack = null;
      function scopesAt(line, needle) {
        const result = grammar.tokenizeLine(line, stack);
        stack = result.ruleStack;
        const index = line.indexOf(needle);
        assert.notEqual(index, -1);
        return result.tokens.find((token) => token.startIndex <= index && token.endIndex > index).scopes;
      }
      for (const line of ["let s = '// hello'", "let s = 'it\\'s // okay'", 'let s = "// hello"']) {
        const scopes = scopesAt(line, "//");
        assert.ok(scopes.some((scope) => scope.startsWith("string.quoted.")));
        assert.ok(scopes.every((scope) => !scope.startsWith("comment.")));
      }
      assert.ok(scopesAt('let s = """hello "world" // text', "world").includes("string.quoted.triple.abra"));
      assert.ok(scopesAt('still "inside" // not a comment', "//").includes("string.quoted.triple.abra"));
      scopesAt('end"""', "end");
      assert.ok(scopesAt("task { 42 }", "task").includes("keyword.control.abra"));
      assert.ok(scopesAt("// a real comment", "//").includes("comment.line.double-slash.abra"));
    } finally {
      registry.dispose();
    }
  });
}

test("indentation follows open delimiters rather than declaration keywords", () => {
  const config = JSON.parse(fs.readFileSync(path.join(__dirname, "../language-configuration.json"), "utf8"));
  const increase = new RegExp(config.indentationRules.increaseIndentPattern);
  const decrease = new RegExp(config.indentationRules.decreaseIndentPattern);
  for (const line of ["fn answer() = 42", "type Person = { name: string }", "if true { 1 } else { 2 }", "for i in 10 { println(i) }", '// comment {', 'let s = "{"']) {
    assert.equal(increase.test(line), false, line);
  }
  for (const line of ["fn answer() {", "if true {", "task {", "let numbers = [", "println(", "if true { // explanation }"]) {
    assert.equal(increase.test(line), true, line);
  }
  for (const line of ["}", "  )", "  ]"]) assert.equal(decrease.test(line), true, line);
});
