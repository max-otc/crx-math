module

public import Mathlib
public import AbcCond.Erdos935
public import AbcCond.Erdos935Pell

@[expose] public section

/-!
# Erdős Problem 935 in full

Every theorem of formal-conjectures `ErdosProblems/935.lean`, copied verbatim:

| formal-conjectures | here | proof |
|---|---|---|
| `erdos_935.parts.i` (open) | `FC_parts_i` | from abc (`AbcCond.Erdos935`) |
| `erdos_935.parts.ii` (solved) | `FC_parts_ii` | unconditional (`AbcCond.Erdos935Pell`, D. Veljjanoski) |
| `erdos_935.parts.iii` (open) | `FC_parts_iii` | from abc (`AbcCond.Erdos935`) |
| `erdos_935.variants.mahler` (solved) | `FC_variants_mahler` | unconditional (D. Veljjanoski) |
| `erdos_935.variants.ell_two` (solved) | `FC_variants_ell_two` | unconditional (D. Veljjanoski) |

`FC_erdos_935` is their conjunction.
-/

open Filter

namespace AbcCond.Erdos935

/-- formal-conjectures `Erdos935.erdos_935.parts.ii`, copied verbatim. -/
def FC_parts_ii : Prop :=
    ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ C : ℝ, ∃ᶠ n : ℕ in atTop,
      C * (n : ℝ) ^ 2 < ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ)

/-- formal-conjectures `Erdos935.erdos_935.variants.mahler`, copied verbatim. -/
def FC_variants_mahler : Prop :=
    ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
      (1 - ε) * (n : ℝ) ^ 2 < ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ)

/-- formal-conjectures `Erdos935.erdos_935.variants.ell_two`, copied verbatim. -/
def FC_variants_ell_two : Prop :=
    ∀ C : ℝ, ∃ᶠ n : ℕ in atTop,
      C * (n : ℝ) ^ 2 < ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + 2), m) : ℕ) : ℝ)

/-- Every theorem of formal-conjectures `ErdosProblems/935.lean`. -/
def FC_erdos_935 : Prop :=
  FC_parts_i ∧ FC_parts_ii ∧ FC_parts_iii ∧ FC_variants_mahler ∧ FC_variants_ell_two

/-- Erdős 935 part ii (solved), unconditional. -/
theorem erdos_935_parts_ii : FC_parts_ii := Erdos935Pell.parts_ii

/-- Erdős 935, variant `mahler` (solved), unconditional. -/
theorem erdos_935_variants_mahler : FC_variants_mahler := Erdos935Pell.mahler

/-- Erdős 935, variant `ell_two` (solved), unconditional. -/
theorem erdos_935_variants_ell_two : FC_variants_ell_two := Erdos935Pell.ell_two

/-- abc ⇒ Erdős 935 in full. -/
theorem erdos_935_of_abc (h : MasserOesterle) : FC_erdos_935 :=
  ⟨erdos_935_parts_i_of_abc h, erdos_935_parts_ii, erdos_935_parts_iii_of_abc h,
    erdos_935_variants_mahler, erdos_935_variants_ell_two⟩

/-- Erdős 935 in full, from the released abc statement (carries its `sorry`). -/
theorem erdos_935 : FC_erdos_935 :=
  erdos_935_of_abc (masserOesterle_of_statement AbcInequalityRationals.statement)

end AbcCond.Erdos935
