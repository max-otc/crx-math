import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import FixedCover
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

namespace Erdos213
open scoped ComplexConjugate

/-- A single quadratic generator works for all three normalized points. -/
theorem common_quadratic {u : Fin 3 → ℂ} (hu : OnCover u) :
    ∃ a : ℂ, conj a = -a ∧ (∃ r : ℚ, a ^ 2 = (r : ℂ)) ∧
      ∀ i, ∃ b c : ℚ, u i = (b : ℂ) + (c : ℂ) * a := by
  obtain ⟨tr, cross⟩ := invariant_values hu
  choose s hs using tr
  choose m hm using cross
  by_cases real : ∀ i, u i = conj (u i)
  · refine ⟨0, by simp, ⟨0, by simp⟩, ?_⟩
    intro i
    refine ⟨s i / 2, 0, ?_⟩
    push_cast
    rw [← hs]
    linear_combination (real i) / 2
  push Not at real
  obtain ⟨j,hj⟩ := real
  let a := u j - conj (u j)
  have ha : a ≠ 0 := sub_ne_zero.mpr hj
  let r (i : Fin 3) := s i * s j - 2 * m i j
  have prod (i) : (u i - conj (u i)) * a = (r i : ℂ) := by
    dsimp [r, a]
    push_cast
    rw [← hs, ← hs, ← hm]
    ring
  have sq : a ^ 2 = (r j : ℂ) := by rw [sq]; exact prod j
  refine ⟨a, by simp [a], ⟨r j, sq⟩, ?_⟩
  intro i
  refine ⟨s i / 2, r i / (2 * r j), ?_⟩
  push_cast
  rw [← hs, ← prod i, ← sq]
  field_simp
  ring

#print axioms common_quadratic
end Erdos213

namespace Erdos213
open Polynomial IntermediateField
open scoped ComplexConjugate

theorem degree_two {u : Fin 3 → ℂ} (hu : OnCover u) :
    ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧ Module.finrank ℚ E ≤ 2 ∧
      ∀ i, u i ∈ E ∧ conj (u i) ∈ E := by
  obtain ⟨a,hc,⟨r,hr⟩,rep⟩ := common_quadratic hu
  have mon : (X^2 - C r).Monic := monic_X_pow_sub_C r (by decide)
  have root : aeval a (X^2 - C r) = 0 := by simp [hr]
  have hint : IsIntegral ℚ a := ⟨_,mon,root⟩
  let E := IntermediateField.adjoin ℚ ({a} : Set ℂ)
  refine ⟨E, IntermediateField.adjoin.finiteDimensional hint, ?_, ?_⟩
  · dsimp [E]
    rw [IntermediateField.adjoin.finrank hint]
    exact (natDegree_le_natDegree (minpoly.min ℚ a mon root)).trans natDegree_X_pow_sub_C.le
  · intro i
    obtain ⟨b,c,h⟩ := rep i
    have ha : a ∈ E := mem_adjoin_simple_self ℚ a
    have hb : (b : ℂ) ∈ E := SubfieldClass.ratCast_mem E b
    have hq : (c : ℂ) ∈ E := SubfieldClass.ratCast_mem E c
    rw [h,map_add,map_mul,map_ratCast,map_ratCast,hc]
    exact ⟨E.add_mem hb (E.mul_mem hq ha), E.add_mem hb (E.mul_mem hq (E.neg_mem ha))⟩

#print axioms degree_two
end Erdos213
