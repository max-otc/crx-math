# Attribution

This repository: Apache-2.0 (`LICENSE`), except the file of Alpöge's release, which carries no licence (see 2).

## 1. formal-conjectures (statements)

- Origin: github.com/google-deepmind/formal-conjectures, commit `599cfdfc8758de33186b134b3da34563305b7e9c` (2026-12-07).
- Licence: Apache-2.0. Copyright 2026 The Formal Conjectures Authors (`935.lean`, `367.lean`); 2025 (`ABC.lean`).
- Copied verbatim: the statement bodies of `Erdos935.erdos_935.parts.i` (`FormalConjectures/ErdosProblems/935.lean` lines 55–56) and `erdos_935.parts.iii` (lines 89–91); `Erdos367.B` (`367.lean` lines 37–38); `ABC.radical` (`FormalConjectures/Wikipedia/ABC.lean` line 33).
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

- Erdős Problem 935: P. Erdős, Problems and results on number theoretic properties of consecutive integers and related questions, Proc. Fifth Manitoba Conf. Numer. Math. (1975), 1976, 25–44, p. 32; T. F. Bloom, erdosproblems.com/935.
- Result under abc in other notation: B. M. M. de Weger and C. E. van de Woestijne, Acta Arith. 90 (1999) 387–395, Prop. 3.3, doi:10.4064/aa-90-4-387-395.
- Route: T. N. Shorey and R. Tijdeman, arXiv:1612.05438 (2016), Lemma 8.1 and Thm 8.1(b); M. Langevin, C. R. Acad. Sci. Paris Sér. I 317 (1993) 441–444.
- Part iii from abc: T. Feng et al., arXiv:2601.22401 (2026), §4.2.
- First record of the abc bound behind part i: S. D. Hughes, erdosproblems.com forum thread 367, 10 Jun 2026; Lean files github.com/scottdhughes/erdos367, commit `6666c2f`.
- Part i from abc for every ℓ, in prose, and Lean for ℓ ≤ 2: M. V. Prizmic, github.com/markprizmic1-source/oeis-conjecture-proofs, commits `68cdf09b` (01:28 ET), `4181ed8c` (01:40 ET), `3d9e871f` (01:41 ET), `13c484f` (01:58 ET, paper revision: all three parts and 367(i) in prose; credits Hughes), 8 Dec 2026.
- Part iii from abc in Lean: Left to Solve, github.com/lefttosolve2/open-math-agents, reductions `Erdos935.erdos_935.parts.iii.R1`, `R1.H2.R1`, `R1.H2.R1.H2.R1` (H1 = FC abc) and their proofs; credits @Oceanswave, @tox5tox5; abc step `R1.H2.R1.H2.R1` committed 4 Dec 2026 (commit `8afb54f7`, 18:59 UTC); leaf proofs 29 Nov to 4 Dec 2026.
- Part ii (solved, not claimed here): van Doorn, erdosproblems.com forum; Feng et al. §4.2; Lean in the Palomar registry, entry `PALOMAR-2026-11-01-000027`. `AbcCond/Erdos935Pell.lean` is D. Veljjanoski's `Solution.lean` (github.com/veljjanoski/erdos935-palomar, commit `80decbdd1cca367db2185caf5e62acefc28a71d6`, 1 Nov 2026, Apache-2.0) with the namespace and imports changed.
- Bridge from Alpöge's statement to the FC abc, proved independently: R. Brasca, github.com/riccardobrasca/statements_12_07, `Comparison/ABC.lean` (commit `96bcbc69`, 7 Dec 2026 19:43 ET).

## 5. Line counts of the release files (non-blank Lean lines, Mathlib excluded, module headers not counted)

- New: 751. `AbcCond/Erdos935.lean` 486, `AbcCond/Conjectures.lean` 118, `AbcCond/Release935/` 147 (Challenge 52, Solution 35, Tests 60).
- Of the new lines, 41 are copied text: part i (2 lines, 5 places), part iii (3 lines, 5 places), `B` (2 lines, 3 places), `radical` (1 line, 2 places), `MasserOesterle` (4 lines, 2 places).
- Reused: 29 (Alpöge, as released).
