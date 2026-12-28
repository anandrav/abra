# Editor integrations

The VS Code and IntelliJ extensions share [abra.tmLanguage.json](abra.tmLanguage.json).
Edit this file to change syntax highlighting. Both builds copy it into their
packages; the copies are build outputs.

## VS Code

From `tooling/vscode`, run `npm ci`, then:

- `npm run compile` copies the grammar and compiles the TypeScript client.
- `npm test` builds the extension and checks highlighting, indentation, and the client lifecycle.
- `npm run package -- --allow-missing-repository` builds and packages a VSIX using the local `vsce` dependency.

Only runtime files are included in the VSIX. The extension configuration,
snippets, and client entry point live in `vscode/`.

## IntelliJ

With JDK 21 available, run `./gradlew buildPlugin` from `tooling/intellij`.
Gradle copies the shared grammar into the TextMate bundle and packages the plugin
under `build/distributions/`.

The Kotlin code registers the TextMate bundle and starts `abra-lsp` for Abra
files. Server analysis is implemented separately in `abra_lsp/` at the repository
root.

`./scripts/install --intellij` honors `JAVA_HOME` or `JDK_HOME`, then tries Java
on PATH and macOS JDK discovery. The launcher requires JDK 21 or newer; Gradle
uses a Java 21 toolchain for compilation. Automatic installation supports the
standard RustRover, IntelliJ IDEA, and CLion directories on macOS, Linux (including
`XDG_CONFIG_HOME` and `XDG_DATA_HOME`), and Windows Bash environments via `APPDATA`.
Custom IDE plugin paths can use **Install Plugin from Disk** with the built ZIP.
