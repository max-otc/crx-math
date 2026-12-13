import Mathlib
import Alpoge.AbcInequalityRationals

/-!
# Erdős Problem 367, conditional on abc: comparator challenge

The conclusion of both theorems is the formal-conjectures statement `Erdos367.erdos_367.parts.i`
(google-deepmind/formal-conjectures 599cfdf, `FormalConjectures/ErdosProblems/367.lean`),
copied verbatim, with `B` the verbatim copy of `Erdos367.B` from the same file.
The hypothesis of the first theorem is the abc conjecture in the form of formal-conjectures
`ABC.abc.variants.lt_constant_mul` (`FormalConjectures/Wikipedia/ABC.lean`), quantified over `ε`;
`radical` is the verbatim copy of `ABC.radical`. The hypothesis of the second theorem is
`AbcInequalityRationals.Statement` from Alpöge's `statements_only` release, file
`AbcInequalityRationals.lean` (SHA-256 3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af as
released; `Alpoge/` holds it with the module header, see `Alpoge/SOURCE.md`).
-/

open Asymptotics Filter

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

namespace AbcCond.Release367

open AbcCond.Erdos367

theorem erdos_367_parts_i_of_abc (h : AbcCond.MasserOesterle) :
    ∀ k : ℕ, 1 ≤ k →
    ∃ e : ℕ → ℝ,
      e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop,
        ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n) := by
  sorry

theorem erdos_367_parts_i_of_statement (h : AbcInequalityRationals.Statement) :
    ∀ k : ℕ, 1 ≤ k →
    ∃ e : ℕ → ℝ,
      e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop,
        ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n) := by
  sorry

end AbcCond.Release367
