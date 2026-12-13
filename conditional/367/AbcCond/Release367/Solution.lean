import Mathlib
import Alpoge.AbcInequalityRationals
import AbcCond.Erdos367

/-!
# Erdős Problem 367, conditional on abc: comparator solution

Same names and types as `AbcCond.Release367.Challenge`. `radical`, `MasserOesterle` and
`masserOesterle_of_statement` come from `AbcCond.Conjectures`, `Erdos367.B` from
`AbcCond.Erdos935`; the proof is `AbcCond.Erdos367.erdos_367_parts_i_of_abc`.
-/

open Asymptotics Filter

namespace AbcCond.Release367

open AbcCond.Erdos367

theorem erdos_367_parts_i_of_abc (h : AbcCond.MasserOesterle) :
    ∀ k : ℕ, 1 ≤ k →
    ∃ e : ℕ → ℝ,
      e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop,
        ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n) :=
  AbcCond.Erdos367.erdos_367_parts_i_of_abc h

theorem erdos_367_parts_i_of_statement (h : AbcInequalityRationals.Statement) :
    ∀ k : ℕ, 1 ≤ k →
    ∃ e : ℕ → ℝ,
      e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop,
        ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n) :=
  AbcCond.Erdos367.erdos_367_parts_i_of_abc (AbcCond.masserOesterle_of_statement h)

#print axioms erdos_367_parts_i_of_abc
#print axioms erdos_367_parts_i_of_statement

end AbcCond.Release367
