module

public import Mathlib
public import AbcCond.Erdos367
public import AbcCond.Erdos367Solved

@[expose] public section

/-!
# Erdős Problem 367 in full

Every theorem of formal-conjectures `ErdosProblems/367.lean`, copied verbatim:

| formal-conjectures | here | proof |
|---|---|---|
| `erdos_367.parts.i` (open) | `FC_parts_i` | from abc (`AbcCond.Erdos367`) |
| `erdos_367.parts.ii` (solved) | `FC_parts_ii` | unconditional (`AbcCond.Erdos367Solved`) |
| `erdos_367.variants.k_le_two` (solved) | `FC_variants_k_le_two` | unconditional |
| `erdos_367.variants.k_ge_three_lower` (solved) | `FC_variants_k_ge_three_lower` | unconditional |
| `erdos_367.variants.higher_full_parts` (solved) | `FC_variants_higher_full_parts` | unconditional |

`FC_erdos_367` is their conjunction.
-/

open Asymptotics Filter

namespace AbcCond.Erdos367

/-- formal-conjectures `Erdos367.erdos_367.parts.ii`, copied verbatim. -/
def FC_parts_ii : Prop := ¬ ∀ k : ℕ, 1 ≤ k →
    (fun n ↦ ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ)) =O[atTop]
      fun n ↦ (n : ℝ) ^ (2 : ℝ)

/-- formal-conjectures `Erdos367.erdos_367.variants.k_le_two`, copied verbatim. -/
def FC_variants_k_le_two : Prop := ∀ k : ℕ, k ≤ 2 →
    (fun n ↦ ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ)) =O[atTop]
      fun n ↦ (n : ℝ) ^ (2 : ℝ)

/-- formal-conjectures `Erdos367.erdos_367.variants.k_ge_three_lower`, copied verbatim. -/
def FC_variants_k_ge_three_lower : Prop :=
    ∃ c > (0 : ℝ), ∃ᶠ (n : ℕ) in atTop,
      c * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ≤
        ((∏ m ∈ .Ico n (n + 3), B 2 m : ℕ) : ℝ)

/-- formal-conjectures `Erdos367.erdos_367.variants.higher_full_parts`, copied verbatim. -/
def FC_variants_higher_full_parts : Prop :=
    ∀ r k : ℕ, 3 ≤ r → 2 ≤ k → ∃ ε : ℝ, 0 < ε ∧
      atTop.limsup (fun n ↦
        ((∏ m ∈ .Ico n (n + k), B r m : ℕ) / (n : ℝ) ^ (1 + ε) |>.toEReal)) = ⊤

/-- Every theorem of formal-conjectures `ErdosProblems/367.lean`. -/
def FC_erdos_367 : Prop :=
  FC_parts_i ∧ FC_parts_ii ∧ FC_variants_k_le_two ∧ FC_variants_k_ge_three_lower ∧
    FC_variants_higher_full_parts

/-- Erdős 367 part ii (solved), unconditional. -/
theorem erdos_367_parts_ii : FC_parts_ii := parts_ii_proof

/-- Erdős 367, variant `k_le_two` (solved), unconditional. -/
theorem erdos_367_variants_k_le_two : FC_variants_k_le_two := k_le_two_proof

/-- Erdős 367, variant `k_ge_three_lower` (solved), unconditional. -/
theorem erdos_367_variants_k_ge_three_lower : FC_variants_k_ge_three_lower :=
  k_ge_three_lower_proof

/-- Erdős 367, variant `higher_full_parts` (solved), unconditional. -/
theorem erdos_367_variants_higher_full_parts : FC_variants_higher_full_parts :=
  higher_full_parts_proof

/-- abc ⇒ Erdős 367 in full. -/
theorem erdos_367_of_abc (h : MasserOesterle) : FC_erdos_367 :=
  ⟨erdos_367_parts_i_of_abc h, erdos_367_parts_ii, erdos_367_variants_k_le_two,
    erdos_367_variants_k_ge_three_lower, erdos_367_variants_higher_full_parts⟩

/-- Erdős 367 in full, from the released abc statement (carries its `sorry`). -/
theorem erdos_367 : FC_erdos_367 :=
  erdos_367_of_abc (masserOesterle_of_statement AbcInequalityRationals.statement)

end AbcCond.Erdos367
