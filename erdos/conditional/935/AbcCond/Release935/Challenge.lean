import Mathlib
import Alpoge.AbcInequalityRationals

/-!
# Erdős Problem 935, conditional on abc: comparator challenge

The conclusions are the formal-conjectures statements `Erdos935.erdos_935.parts.i` and
`Erdos935.erdos_935.parts.iii` (google-deepmind/formal-conjectures 599cfdf,
`FormalConjectures/ErdosProblems/935.lean`), copied verbatim, with `Erdos367.B` the verbatim copy
of `Erdos367.B` from `FormalConjectures/ErdosProblems/367.lean`.
The hypothesis of the `_of_abc` theorems is the abc conjecture in the form of formal-conjectures
`ABC.abc.variants.lt_constant_mul` (`FormalConjectures/Wikipedia/ABC.lean`), quantified over `ε`;
`radical` is the verbatim copy of `ABC.radical`. The hypothesis of the `_of_statement` theorems is
`AbcInequalityRationals.Statement` from Alpöge's `statements_only` release, file
`AbcInequalityRationals.lean` (SHA-256 3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af as
released; `Alpoge/` holds it with the module header, see `Alpoge/SOURCE.md`).
-/

open Filter

namespace AbcCond

/-- The radical of `n`: the product of its distinct prime factors (formal-conjectures `ABC.radical`). -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/-- The abc conjecture (Masser–Oesterlé), in the form of formal-conjectures
`ABC.abc.variants.lt_constant_mul`. -/
def MasserOesterle : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ,
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (radical <| a * b * c : ℝ) ^ (1 + ε)

namespace Erdos367

/-- `Erdos367.B`, copied verbatim from formal-conjectures (`ErdosProblems/367.lean`):
`B r n` is the `r`-full part of `n`. -/
def B (r n : ℕ) : ℕ :=
  ∏ i ∈ n.factorization.support with r ≤ n.factorization i, i ^ n.factorization i

end Erdos367

end AbcCond

namespace AbcCond.Release935

theorem erdos_935_parts_i_of_abc (h : AbcCond.MasserOesterle) :
    ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
      ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε) := by
  sorry

theorem erdos_935_parts_iii_of_abc (h : AbcCond.MasserOesterle) :
    ∀ ℓ : ℕ, 2 ≤ ℓ → Tendsto
      (fun n : ℕ ↦ ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1))
      atTop (nhds 0) := by
  sorry

theorem erdos_935_parts_i_of_statement (h : AbcInequalityRationals.Statement) :
    ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
      ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε) := by
  sorry

theorem erdos_935_parts_iii_of_statement (h : AbcInequalityRationals.Statement) :
    ∀ ℓ : ℕ, 2 ≤ ℓ → Tendsto
      (fun n : ℕ ↦ ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1))
      atTop (nhds 0) := by
  sorry

end AbcCond.Release935
