module

public import Mathlib
public import Alpoge.ErdosSzemeredi

/-!
# Erdős Problem 52 from L. Alpöge's Erdős–Szemerédi statement

L. Alpöge released Lean statements of results he announced, without their proofs, on 7 December 2026
(https://alpo.ge/statements_only.tar.gz). Each theorem in this file proves an implication from one of
those statements, `ErdosSzemeredi.Statement`, to statements of formal-conjectures
(https://github.com/google-deepmind/formal-conjectures, commit `599cfdf`). No theorem proves
`ErdosSzemeredi.Statement`: it is a hypothesis of each theorem.

`ErdosSzemeredi.Statement` is the conjunction of two explicit sum-product bounds over number
fields. `ManyTerms` says: for all `h ≥ 2`, `d`, `n`, every number field `F` of degree at most `d` over
`ℚ` and every finite nonempty `A ⊆ F` satisfy
`|A| ^ (h - 1 / (n + 1)) ≤ c(h, d, n) · max(|hA|, |A^(h)|)`, where `hA` and `A^(h)` are the sets of
sums and of products of `h` elements of `A`, and `c(h, d, n) = tower 9 (10^9 h^4 (n + 1)^2 + d + 1)`
with `tower 0 x = x`, `tower (h + 1) x = 2 ^ tower h x`. `ThreeSets` is a three-set form of the
same bound for `h = 2`.

`ErdosSzemeredi.Statement` is imported, with the definitions it uses, from `Alpoge/ErdosSzemeredi.lean`: his file
`ErdosSzemeredi.lean` (SHA-256 `2d5088decf56c641885be63a178bd882cf7690d654696a39921437ce50d12384`) with the module header. The file is not part of this
repository; `fetch-alpoge.sh` downloads it and checks the hash. The definitions and statements copied
from formal-conjectures (`FormalConjectures/ErdosProblems/52.lean`) are verbatim; each theorem is named after its formal-conjectures
statement, with the suffix `_of_statement`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

open scoped Pointwise

namespace Erdos52

/-- Erdős Problem 52: for every `0 < ε < 1` there is `C > 0` such that
`max(|A + A|, |A · A|) ≥ C · |A| ^ (2 - ε)` for every finite set `A` of integers.

The conclusion is formal-conjectures `Erdos52.erdos_52`, verbatim; the hypothesis is
`ErdosSzemeredi.Statement`. -/
theorem erdos_52_of_statement (h : ErdosSzemeredi.Statement) :
    ∀ (ε : ℝ), 0 < ε → ε < 1 → ∃ (C : ℝ), 0 < C ∧ ∀ (A : Finset ℤ),
    (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ (2 - ε) :=
  sorry

end Erdos52
