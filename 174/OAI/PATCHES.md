# Changes to the openai/math files

The 29 files under `OAI/` are from openai/math, commit `0a7d702ba75db81ba09de7600adeefcd637588c1` (directory `lean/`, Apache-2.0; see `LICENSE`), family 172: 28 files from `OAI/Combinatorics/EuclideanRamsey/` and `OAI/Combinatorics/SphericalRamsey/Model.lean`: the import closure of the modules here. openai/math builds them on Lean v4.34.1 with Mathlib `d13f23b7`, and they are not Lean modules there. The Palomar registry requires the Lean module system (profile 4). This package ports each file:

1. `module` is the first line.
2. Each `import X` becomes `public import X`.
3. `@[expose] public section` follows the imports.

Bodies are unchanged; no statement or proof changes. A diff of each file against the upstream copy shows header lines only: a `module` line, `import` changed to `public import`, and an `@[expose] public section` line in each file.

Build: Lean v4.35.0-rc2, Mathlib `065356127b1d`.

`SHA256SUMS.upstream` lists the upstream SHA-256 hashes of the 29 files at commit `0a7d702`. `SHA256SUMS` lists the files as shipped here; check it from the repository root with `shasum -a 256 -c OAI/SHA256SUMS`.
