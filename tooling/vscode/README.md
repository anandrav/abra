# Abra extension

Provides syntax highlighting, diagnostics, hover types, go-to-definition, and
completion for Abra. Install `abra-lsp` and ensure it is on PATH, or set
`abra.lspPath` to the binary.

Use `abra.rootFile` to analyze from a fixed entry point and
`abra.standardModulesDir` to override the standard library location. Changes to
these settings automatically restart the language server. You can also run
**Abra: Restart Language Server** from the Command Palette.

Run `npm test` to check the extension lifecycle, syntax grammars, and indentation.
