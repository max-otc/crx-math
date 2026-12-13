import OpenImage
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

noncomputable section
namespace Erdos213

def invShape (z : ℂ) := 2*z/(z+1)

theorem invShape_spec {z : ℂ} (h : z + 1 ≠ 0) :
    invShape z ≠ 2 ∧ normalize 0 1 2 (invShape z) = z := by
  have h2 : invShape z ≠ 2 := by
    unfold invShape
    intro he
    rw [div_eq_iff h] at he
    have bad : (0 : ℂ) = 2 := by linear_combination he
    norm_num at bad
  refine ⟨h2, ?_⟩
  unfold normalize
  simp only [sub_zero, mul_one]
  rw [div_eq_iff (sub_ne_zero.mpr h2)]
  unfold invShape
  field_simp
  ring

theorem ambient : OpenShapes Set.univ := by
  let U : Set (Fin 3 → ℂ) :=
    (⋂ i, {u | u i ≠ 0 ∧ u i ≠ 1 ∧ u i + 1 ≠ 0}) ∩
    (⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {u | u i ≠ u j})
  refine ⟨U, ?_, ?_, ?_⟩
  · apply IsOpen.inter
    · apply isOpen_iInter_of_finite
      intro i
      exact (isOpen_ne_fun (continuous_apply i) continuous_const).inter
        ((isOpen_ne_fun (continuous_apply i) continuous_const).inter
          (isOpen_ne_fun ((continuous_apply i).add continuous_const) continuous_const))
    · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  · refine ⟨![2,3,4], ?_⟩
    simp only [U, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro i
      fin_cases i <;> norm_num
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num
  · intro u hu
    simp only [U, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hu
    let a : Fin 3 → ℂ := ![0,1,2]
    let w := fun i => invShape (u i)
    have hv (i) : normalize 0 1 2 (w i) = u i := (invShape_spec (hu.1 i).2.2).2
    have hi : Function.Injective (Fin.append a w) := by
      apply Fin.append_injective_iff.mpr
      refine ⟨?_, ?_, ?_⟩
      · intro i j
        fin_cases i <;> fin_cases j <;> norm_num [a]
      · intro i j h
        by_contra hne
        apply hu.2 i j hne
        rw [← hv i, ← hv j, h]
      · intro i j he
        have he' := hv j
        rw [← he] at he'
        fin_cases i
        · apply (hu.1 j).1
          simpa [a, normalize] using he'.symm
        · apply (hu.1 j).2.1
          norm_num [a, normalize] at he'
          exact he'.symm
        · exact (invShape_spec (hu.1 j).2.2).1 he.symm
    refine ⟨point.symm ∘ Fin.append a w, fun _ => Set.mem_univ _, point.symm.injective.comp hi, ?_⟩
    funext i
    simp only [shape, Function.comp_apply, point.apply_symm_apply, Fin.append_right]
    exact hv i

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The geometric conditions still needed for a cleared numerator. -/
structure PlaneData (P : Equation) (F : Relation) (D : ℕ) where
  clears : ∀ t, Function.Injective t → (F t = 0 ↔ value P (shape t) = 0)
  diag : ∀ t, ¬ Function.Injective t → F t = 0
  curve : Set Plane → Prop
  degree : Set Plane → ℕ
  factor : ∀ p, Slice F Set.univ p → ∃ cs : Finset (Set Plane),
    (∀ C ∈ cs, curve C) ∧ (∑ C ∈ cs, degree C) ≤ D ∧
      ∀ x, p x = 0 → ∃ C ∈ cs, x ∈ C
  alternative : ∀ C, curve C →
    (∀ S, Admissible S → (S ∩ C).ncard ≤ degree C * (D + 3)) ∨ OpenShapes C
  bezout : ∀ C, curve C → ∀ p, Slice F C p →
    ∀ T : Set Plane, T.Finite → T ⊆ C → (∀ x ∈ T, p x = 0) → T.ncard ≤ degree C * D

theorem curve_step_of_plane_data
    (geo : ∀ P : Equation, P ≠ 0 → ∃ F D, Nonempty (PlaneData P F D)) : CurveStep := by
  intro P hp
  obtain ⟨F, D, ⟨a⟩⟩ := geo P hp
  have nz (A) (h : OpenShapes A) := nonzero_on_curve h P hp F fun t hi => (a.clears t hi).mp
  refine ⟨F, D, ⟨⟨a.curve, a.degree, a.factor, ?_, a.bezout⟩⟩, nz _ ambient,
    a.diag, fun t hi => (a.clears t hi).mpr⟩
  exact fun C hC => (a.alternative C hC).imp_right (nz C)

#print axioms ambient
#print axioms curve_step_of_plane_data
end Erdos213
