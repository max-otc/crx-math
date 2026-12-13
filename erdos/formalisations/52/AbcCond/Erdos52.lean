module

public import Mathlib
public import Alpoge.ErdosSzemeredi

@[expose] public section

/-!
# Erdős Problem 52 from the released Erdős–Szemerédi statement

`erdos_52_of_statement` derives the formal-conjectures statement of Erdős Problem 52
(formal-conjectures 599cfdf, `Erdos52.erdos_52`) from `ErdosSzemeredi.Statement`
(statements_only release, 7 Dec 2026, SHA-256 2d5088de…).

The proof specialises `ManyTerms` to the field `ℚ`, `h = 2`, `d = 1`, and an `n` with
`1 / (n + 1) < ε`.
-/

open Finset
open scoped Pointwise

namespace AbcCond.Erdos52

open ErdosSzemeredi.Corollaries.SumProduct
open ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm

/-- The formal-conjectures statement `Erdos52.erdos_52`, copied verbatim. -/
def FCStatement : Prop :=
  ∀ (ε : ℝ), 0 < ε → ε < 1 → ∃ (C : ℝ), 0 < C ∧ ∀ (A : Finset ℤ),
    (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ (2 - ε)

lemma sums_two {F : Type} [AddCommMonoid F] [DecidableEq F] (A : Finset F) :
    sums 2 A = A + A := by
  classical
  ext y
  simp only [sums, Finset.mem_image, Fintype.mem_piFinset, Fin.sum_univ_two, Finset.mem_add]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x 0, hx 0, x 1, hx 1, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨![a, b], ?_, by simp⟩
    intro i
    fin_cases i <;> simpa

lemma prods_two {F : Type} [CommMonoid F] [DecidableEq F] (A : Finset F) :
    prods 2 A = A * A := by
  classical
  ext y
  simp only [prods, Finset.mem_image, Fintype.mem_piFinset, Fin.prod_univ_two, Finset.mem_mul]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x 0, hx 0, x 1, hx 1, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨![a, b], ?_, by simp⟩
    intro i
    fin_cases i <;> simpa

lemma card_add_cast (A : Finset ℤ) :
    ((A.image (Int.cast : ℤ → ℚ)) + (A.image (Int.cast : ℤ → ℚ))).card = (A + A).card := by
  have h : (A + A).image (Int.castRingHom ℚ) =
      A.image (Int.castRingHom ℚ) + A.image (Int.castRingHom ℚ) := Finset.image_add _
  rw [Int.coe_castRingHom] at h
  have hinj : Function.Injective (Int.cast : ℤ → ℚ) := Int.cast_injective
  rw [← h, Finset.card_image_of_injective _ hinj]

lemma card_mul_cast (A : Finset ℤ) :
    ((A.image (Int.cast : ℤ → ℚ)) * (A.image (Int.cast : ℤ → ℚ))).card = (A * A).card := by
  have h : (A * A).image (Int.castRingHom ℚ) =
      A.image (Int.castRingHom ℚ) * A.image (Int.castRingHom ℚ) := Finset.image_mul _
  rw [Int.coe_castRingHom] at h
  have hinj : Function.Injective (Int.cast : ℤ → ℚ) := Int.cast_injective
  rw [← h, Finset.card_image_of_injective _ hinj]

lemma tower_succ_pos (h x : ℕ) : 0 < ErdosSzemeredi.AbcStatement.tower (h + 1) x := by
  simp only [ErdosSzemeredi.AbcStatement.tower]
  positivity

/-- The released Erdős–Szemerédi statement implies Erdős Problem 52. -/
theorem erdos_52_of_statement (hES : ErdosSzemeredi.Statement) : FCStatement := by
  classical
  intro ε hε _hε1
  obtain ⟨-, hMany⟩ := hES
  -- choose `n` with `1 / (n + 1) < ε`
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨c, hc⟩ : ∃ c : ℕ,
      ErdosSzemeredi.AbcStatement.tower 9 (10 ^ 9 * 2 ^ 4 * (n + 1) ^ 2 + 1 + 1) = c := ⟨_, rfl⟩
  have hcpos : 0 < c := hc ▸ tower_succ_pos 8 _
  have hcR : (0 : ℝ) < c := by exact_mod_cast hcpos
  refine ⟨1 / c, by positivity, ?_⟩
  intro A
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have h2 : (2 : ℝ) - ε ≠ 0 := by linarith
    simp [Real.zero_rpow h2]
  set A' : Finset ℚ := A.image (Int.cast : ℤ → ℚ) with hA'
  have hA'ne : A'.Nonempty := hA.image _
  have hcardA' : A'.card = A.card := Finset.card_image_of_injective _ Int.cast_injective
  have key := hMany 2 1 n le_rfl ℚ (by simp) A' hA'ne
  rw [sums_two, prods_two, card_add_cast, card_mul_cast, hcardA'] at key
  beta_reduce at key
  rw [hc] at key
  -- `key : |A| ^ (2 - 1/(n+1)) ≤ c * max |A+A| |A*A|`
  have hA1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hA.card_pos
  have hexp : (2 : ℝ) - ε ≤ (2 : ℕ) - 1 / ((n : ℝ) + 1) := by
    push_cast
    linarith
  have hmono : (A.card : ℝ) ^ (2 - ε) ≤ (A.card : ℝ) ^ (((2 : ℕ) : ℝ) - 1 / ((n : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hA1 hexp
  have hmax : (max (A + A).card (A * A).card : ℝ) = max ((A + A).card : ℝ) ((A * A).card : ℝ) := by
    rfl
  rw [ge_iff_le, hmax]
  calc 1 / (c : ℝ) * (A.card : ℝ) ^ (2 - ε)
      ≤ 1 / (c : ℝ) * (A.card : ℝ) ^ (((2 : ℕ) : ℝ) - 1 / ((n : ℝ) + 1)) := by gcongr
    _ ≤ 1 / (c : ℝ) * ((c : ℝ) * max ((A + A).card : ℝ) ((A * A).card : ℝ)) := by
        gcongr
    _ = max ((A + A).card : ℝ) ((A * A).card : ℝ) := by field_simp

/-- Unconditional form. It carries `sorryAx` until the proof of `ErdosSzemeredi.statement`
is released; it then needs no change. -/
theorem erdos_52 : FCStatement := erdos_52_of_statement ErdosSzemeredi.statement

end AbcCond.Erdos52
