const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const test = require("node:test");
const oniguruma = require("vscode-oniguruma");
const { Registry, parseRawGrammar } = require("vscode-textmate");

const vscodeGrammar = path.join(__dirname, "../out/abra.tmLanguage.json");
const sharedGrammar = path.join(__dirname, "../../abra.tmLanguage.json");
const wasm = oniguruma.loadWASM(fs.readFileSync(require.resolve("vscode-oniguruma/release/onig.wasm")));

for (const grammarPath of [sharedGrammar, vscodeGrammar]) {
  test(`syntax highlighting: ${path.relative(__dirname, grammarPath)}`, async () => {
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
      assert.ok(scopesAt("fn answer() = 42", "answer").includes("entity.name.function.abra"));
      assert.ok(scopesAt("answer()", "answer").includes("entity.name.function.call.abra"));
      assert.ok(scopesAt("if (true) {", "if").includes("keyword.control.abra"));
      for (const [operator, scope] of [
        ["<=", "keyword.operator.comparison.abra"],
        [">=", "keyword.operator.comparison.abra"],
        ["<", "keyword.operator.comparison.abra"],
        [">", "keyword.operator.comparison.abra"],
        ["..", "keyword.operator.concat.abra"],
        ["->", "keyword.operator.arrow.abra"],
      ]) {
        const line = `a ${operator} b`;
        const result = grammar.tokenizeLine(line);
        const token = result.tokens.find((token) => token.scopes.includes(scope));
        assert.ok(token, `missing ${scope} for ${operator}`);
        assert.equal(line.slice(token.startIndex, token.endIndex), operator);
      }
    } finally {
      registry.dispose();
    }
  });
}

test("indentation follows open delimiters rather than declaration keywords", () => {
  const config = JSON.parse(fs.readFileSync(path.join(__dirname, "../language-configuration.json"), "utf8"));
  const increase = new RegExp(config.indentationRules.increaseIndentPattern);
  const decrease = new RegExp(config.indentationRules.decreaseIndentPattern);
  // Quotes and block comments are complete tokens, so their delimiters cannot
  // open/close code blocks and // inside a string cannot start a comment.
  for (const line of ["fn answer() = 42", "type Person = { name: string }", "if true { 1 } else { 2 }", "for i in 10 { println(i) }", '// comment {', 'let s = "{"', 'let s = "["', 'let names = ["Alice"]', 'if true { println("hello") }', 'let x = 1 /* { */', 'let s = "// {"']) {
    assert.equal(increase.test(line), false, line);
  }
  for (const line of ["fn answer() {", "if true {", "task {", "let numbers = [", "println(", "if true { // explanation }", 'let names = ["Alice",', "let names = ['Alice',", 'if true { println("hello")', 'if true { println("}")', 'let names = ["//]",', 'let names = ["A\\\"lice",', 'if true { /* } */']) {
    assert.equal(increase.test(line), true, line);
  }
  for (const line of ["}", "  )", "  ]"]) assert.equal(decrease.test(line), true, line);
});
