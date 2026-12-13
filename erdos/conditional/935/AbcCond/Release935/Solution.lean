import Mathlib
import Alpoge.AbcInequalityRationals
import AbcCond.Erdos935

/-!
# Erdős Problem 935, conditional on abc: comparator solution

Same names and types as `AbcCond.Release935.Challenge`. `radical`, `MasserOesterle` and
`masserOesterle_of_statement` come from `AbcCond.Conjectures`, `Erdos367.B` from
`AbcCond.Erdos935`; the proofs are `AbcCond.Erdos935.erdos_935_parts_i_of_abc` and
`AbcCond.Erdos935.erdos_935_parts_iii_of_abc`.
-/

open Filter

namespace AbcCond.Release935

theorem erdos_935_parts_i_of_abc (h : AbcCond.MasserOesterle) :
    ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
      ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε) :=
  AbcCond.Erdos935.erdos_935_parts_i_of_abc h

theorem erdos_935_parts_iii_of_abc (h : AbcCond.MasserOesterle) :
    ∀ ℓ : ℕ, 2 ≤ ℓ → Tendsto
      (fun n : ℕ ↦ ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1))
      atTop (nhds 0) :=
  AbcCond.Erdos935.erdos_935_parts_iii_of_abc h

theorem erdos_935_parts_i_of_statement (h : AbcInequalityRationals.Statement) :
    ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
      ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε) :=
  AbcCond.Erdos935.erdos_935_parts_i_of_abc (AbcCond.masserOesterle_of_statement h)

theorem erdos_935_parts_iii_of_statement (h : AbcInequalityRationals.Statement) :
    ∀ ℓ : ℕ, 2 ≤ ℓ → Tendsto
      (fun n : ℕ ↦ ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1))
      atTop (nhds 0) :=
  AbcCond.Erdos935.erdos_935_parts_iii_of_abc (AbcCond.masserOesterle_of_statement h)

#print axioms erdos_935_parts_i_of_abc
#print axioms erdos_935_parts_iii_of_abc
#print axioms erdos_935_parts_i_of_statement
#print axioms erdos_935_parts_iii_of_statement

end AbcCond.Release935
