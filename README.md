# The Abra Programming Language

[![Build Status](https://github.com/anandrav/abra/workflows/CI/badge.svg)](https://github.com/anandrav/abra/actions?workflow=CI)

Abra is an embeddable scripting language with a strong type system.

A host program can run untrusted Abra code (plugins, game scripts, mods) without worrying about memory/CPU exhaustion or unsafe memory access.

This repository holds the compiler as well as language tooling.

```rust,f#
fn fib(n) {
  if n < 2 {
    return n
  }
  fib(n - 1) + fib(n - 2)
}


println('The first 10 fibonacci numbers are:')
for i in 10 {
  println(fib(i))
}
```

## Installation

### Homebrew (macOS / Linux)

```
brew install --HEAD anandrav/abra/abra
```

### From source

Requires [Rust and Cargo](https://www.rust-lang.org/tools/install).

```
git clone https://github.com/anandrav/abra.git
cd abra
./scripts/install
```

Optionally install editor extensions:

```
./scripts/install --vim      # Vim syntax highlighting
./scripts/install --vscode   # VS Code extension (requires Node 20+)
./scripts/install --intellij # IntelliJ plugin (requires JDK 21)
```

## Native compilation

Compile an executable for the current machine:

```sh
abra --native --release -o program program.abra
```

Use `--target` to select a target triple and `--linker` to override the linker:

```sh
rustup target add x86_64-unknown-linux-gnu
abra --native --target x86_64-unknown-linux-gnu --linker x86_64-linux-gnu-gcc -o program-linux program.abra
```

Native compilation currently requires `rustc` to compile the runtime and link the
executable. Cross-compilation also requires the selected target's Rust standard
library and a suitable linker with the target's system libraries. The linker name
above assumes that cross toolchain is installed. Targets must be 64-bit,
little-endian platforms supported by Cranelift. `--target` and `--linker` require
`--native`; put compiler options before the source filename.

## Documentation

User guide: [https://anandrav.github.io/abra/about.html](https://anandrav.github.io/abra/about.html)

## License

Abra is distributed under the [Mozilla Public License 2.0](LICENSE.txt).

The MPL is a file-level copyleft license: you can use Abra in your own projects (including closed-source, proprietary ones), as long as any modifications made to Abra's source files are released under MPL 2.0. If you ship Abra as part of a product, include the MPL 2.0 license text and a link to this repository in your third-party notices.
