# Attribution

This repository: Apache-2.0 (`LICENSE`), except the file of Alpöge's release, which carries no licence (see 2).

## 1. formal-conjectures (statements)

- Origin: github.com/google-deepmind/formal-conjectures, commit `599cfdfc8758de33186b134b3da34563305b7e9c` (2026-12-07).
- Licence: Apache-2.0. Copyright 2026 The Formal Conjectures Authors (`367.lean`); 2025 (`ABC.lean`).
- Copied verbatim: the statement body of `Erdos367.erdos_367.parts.i` (`FormalConjectures/ErdosProblems/367.lean` lines 46–50) and `Erdos367.B` (lines 37–38); `ABC.radical` (`FormalConjectures/Wikipedia/ABC.lean` line 33).
- Copied with binder changes: `ABC.abc.variants.lt_constant_mul` (`ABC.lean` lines 72–74) as `AbcCond.MasserOesterle`; `(ε : ℝ) (hε : 0 < ε)` becomes `∀ ε : ℝ, 0 < ε →`, `∃ K` becomes `∃ K : ℝ`.
- The theorem names and the hypotheses are ours.

## 2. Alpöge, statements-only release (hypothesis)

- Origin: L. Alpöge, `alpo.ge/statements_only.tar.gz`, released 7 Dec 2026, tarball SHA-256 `8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796` (our download; no publisher hash).
- File: `Alpoge/AbcInequalityRationals.lean`, SHA-256 `3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af` as released (`Alpoge/SHA256SUMS`). It is not part of this repository: `fetch-alpoge.sh` downloads it at build time. The module header (`module`, `public import Mathlib`, `@[expose] public section`) replaces `import Mathlib`; the rest is unchanged (`Alpoge/SOURCE.md`). Defines the hypothesis `AbcInequalityRationals.Statement`.
- Licence: **none stated.** The tarball has no LICENSE, README or header. All rights in the file stay with its author (`Alpoge/SOURCE.md`).

## 3. Mathlib and the Lean toolchain

- Mathlib: github.com/leanprover-community/mathlib4, commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, Apache-2.0. Dependency only; not copied. Other packages: `lake-manifest.json`.
- Lean v4.37.0-rc1, Apache-2.0. `lake comparator` and `nanoda_bin` ship with this toolchain.

## 4. Mathematics

- Erdős Problem 367: P. Erdős and R. L. Graham, *Old and new problems and results in combinatorial number theory* (1980); T. F. Bloom, erdosproblems.com/367.
- Prior derivation from abc: S. D. Hughes, erdosproblems.com forum thread 367, 10 Jun 2026; Lean files github.com/scottdhughes/erdos367, commit `6666c2f` (k = 3 from abc; every k from a radical lower bound taken as a hypothesis).
- Result under abc in other notation: B. M. M. de Weger and C. E. van de Woestijne, Acta Arith. 90 (1999) 387–395, Prop. 3.3, doi:10.4064/aa-90-4-387-395.
- Route: T. N. Shorey and R. Tijdeman, arXiv:1612.05438 (2016), Lemma 8.1 and Thm 8.1(b); M. Langevin, C. R. Acad. Sci. Paris Sér. I 317 (1993) 441–444; A. Granville, Int. Math. Res. Not. 1998, no. 19, 991–1009.
- Problem 935 links: T. Feng et al., arXiv:2601.22401 (2026), §4.2. M. V. Prizmic, github.com/markprizmic1-source/oeis-conjecture-proofs: 935(i) from abc (8 Dec 2026, 01:28 ET), Lean for ℓ ≤ 2 (01:40 ET); paper revision `13c484f` (01:58 ET) also derives 367(i) in prose and credits Hughes.
- Part ii and the variants (solved, not claimed here): W. van Doorn, erdosproblems.com forum thread 367. `exists_pell_bound` in `AbcCond/Erdos367Solved.lean` adapts `exists_pell` of D. Veljjanoski (github.com/veljjanoski/erdos935-palomar, commit `80decbdd1cca367db2185caf5e62acefc28a71d6`, Apache-2.0). Variant `higher_full_parts`: S. Kusaba, github.com/kusasyu36/erdos367-higher-full-parts (no licence file; code not copied).
- Bridge from Alpöge's statement to the FC abc, proved independently: R. Brasca, github.com/riccardobrasca/statements_12_07, `Comparison/ABC.lean` (commit `96bcbc69`, 7 Dec 2026 19:43 ET).

## 5. Line counts of the release files (non-blank Lean lines, Mathlib excluded, module headers not counted)

- New: 851. `AbcCond/Erdos367.lean` 105, `AbcCond/Erdos935.lean` 486, `AbcCond/Conjectures.lean` 118, `AbcCond/Release367/` 142 (Challenge 48, Solution 29, Tests 65).
- Of the new lines, 41 are copied text: the FC statement body (5 lines, 5 places), `B` (2 lines, 3 places), `radical` (1 line, 2 places), `MasserOesterle` (4 lines, 2 places).
- Reused: 29 (Alpöge, as released).
