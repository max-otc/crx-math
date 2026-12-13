module

public import AbcCond

/-!
# Proofs of the theorems of `Challenge.lean`

Each theorem is proved from the development in `AbcCond`; `ErdosSzemeredi.Statement` comes from `Alpoge`, the
released file with the module header.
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
  AbcCond.Erdos52.erdos_52_of_statement h

end Erdos52
