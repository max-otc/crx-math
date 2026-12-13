# Changes to the openai/math files

The 31 files under `OAI/` are the import closure of `OAI.Combinatorics.CliqueFree.Main` in openai/math, commit `0a7d702ba75db81ba09de7600adeefcd637588c1` (directory `lean/`, family 184, Apache-2.0; see `LICENSE`). They are not Lean modules there. The Palomar registry requires the Lean module system (profile 4), so this package ports each file:

- `module` is the first line;
- each `import X` becomes `public import X`;
- `@[expose] public section` follows the imports.

One further header line: `CliqueFree/FiniteEntropy.lean` adds `import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy`, so that `simp` can unfold `Real.binEntropy` under the module system.

Bodies are unchanged; no statement or proof changes. Build: Lean v4.35.0-rc2, Mathlib `065356127b1d`.

`SHA256SUMS.upstream` lists the upstream SHA-256 hashes of the 31 files at commit `0a7d702`. `SHA256SUMS` lists the files as shipped here; check it from the repository root with `shasum -a 256 -c OAI/SHA256SUMS`.
