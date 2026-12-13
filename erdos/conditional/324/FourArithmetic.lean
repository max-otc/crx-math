module

public import OAI.NumberTheory.Vojta.Unbounded.Four.ExceptionalLocus
public import OAI.NumberTheory.Vojta.Unbounded.Four.EvaluationField
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.LocalLoss
public import OAI.NumberTheory.Vojta.Unbounded.RadicalExtension
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
public import OAI.NumberTheory.Transcendence.Arith.Place.Product
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
public import Mathlib.Tactic.LinearCombination
public import FourPowers

@[expose] public section

namespace OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry

/-- Discreteness of the local logarithms, as in Switch.LocalSteps. -/
private lemma gap_step {v : Place ℚ} {x y : ℚ}
    (hx : x ≠ 0) (h : v.abv x < v.abv y) :
    Real.log (v.abv x) + ArithmeticJacobian.step v ≤ Real.log (v.abv y) := by
  have hx' := v.abv.pos hx
  cases v with
  | inf v => exact (add_zero _).trans_le (Real.log_le_log hx' h.le)
  | fin v =>
    simp only [Place.abv_fin] at hx' h ⊢
    have hdiv : v.step ≤ v.abv (y / x) := by
      rw [← not_lt, v.abv_lt_step_iff, not_le, map_div₀, one_lt_div hx']
      exact h
    rw [map_div₀, le_div_iff₀' hx'] at hdiv
    rw [ArithmeticJacobian.step_eq_log, ← Real.log_mul hx'.ne' v.step_pos.ne']
    exact Real.log_le_log (mul_pos hx' v.step_pos) hdiv

open LinearForms in
private lemma rad_bound (a : Fin 4 → ℚ) (ha : ∀ i, a i ≠ 0) :
    radical a ≤ 4 * Height.logHeight a := by
  have hh : (Fintype.card (Fin 4) : ℝ) * projectiveHeight a = 4 * Height.logHeight a := by
    rw [← tupleHeight_eq]
    simp [tupleHeight]
  rw [← hh]
  refine (hasMean_localRad ha).le (hasMean_sum_lam a) fun v => ?_
  have nonneg := lam_nonneg ha v
  by_cases h : ∀ i j, v.abv (a i) = v.abv (a j)
  · rw [localRad_eq_zero h]
    exact Finset.sum_nonneg (fun i _ => nonneg i)
  rw [localRad_eq_step h]
  push Not at h
  obtain ⟨i, j, hne⟩ := h
  have aux (k l : Fin 4) (hlt : v.abv (a k) < v.abv (a l)) :
      ArithmeticJacobian.step v ≤ ∑ t, lam a v t := by
    refine le_trans ?_ (Finset.single_le_sum (f := lam a v) (fun t _ => nonneg t)
      (Finset.mem_univ k))
    unfold lam
    have hh' := (gap_step (ha k) hlt).trans
      (Real.log_le_log (v.abv.pos (ha l)) (v.le_abvMax (Set.finite_range a) l))
    linarith
  exact hne.lt_or_gt.elim (aux i j) (aux j i)

/-- A nonzero power leaves the radical unchanged. -/
private lemma rad_pow {ι : Type} (x : ι → ℚ) {n : ℕ} (hn : n ≠ 0) :
    radical (x ^ n) = radical x := by
  classical
  apply finsum_congr
  intro v
  refine if_congr ?_ rfl rfl
  refine forall₂_congr fun i j => ?_
  rw [Pi.pow_apply, Pi.pow_apply, map_pow, map_pow]
  exact pow_left_inj₀ zero_le zero_le hn

namespace Four

private lemma normalized_bound (c C : ℝ) (hc : 1 < c) (E : Num) [NumberField E]
    (hu : ∀ x : Fin 2 → K, U x → (∀ i : Fin 4, i ≠ 0 → 1 + coords x i ≠ 0) →
      (∀ i, coords x i ∈ E) → hgt (coords x) ≤ c * rad E (coords x) + C)
    (a : Fin 4 → ℚ) (ha : ∀ i, a i ≠ 0) (hs : ∑ i, a i = 0)
    (hoff : ∀ i : Fin 4, i ≠ 0 → a 0 + a i ≠ 0) :
    Height.logHeight a ≤ c * radical a + C := by
  let b := (a 0)⁻¹ • a
  have h0 : (a 0)⁻¹ ≠ 0 := inv_ne_zero (ha 0)
  have hb0 : b 0 = 1 := inv_mul_cancel₀ (ha 0)
  have hb (i) : b i ≠ 0 := mul_ne_zero h0 (ha i)
  have hb3 : b 3 = -1 - b 1 - b 2 := by
    have hsum : ∑ i, b i = 0 := by
      simp only [b, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hs, mul_zero]
    rw [Fin.sum_univ_four, hb0] at hsum
    linear_combination hsum
  let j := algebraMap ℚ K
  let x : Fin 2 → K := ![j (b 1), j (b 2)]
  have he (i) : coords x i = j (b i) := by
    fin_cases i <;> simp [coords, x, hb0, hb3]
  have hx : U x := fun i => by rw [he]; exact (map_ne_zero _).mpr (hb i)
  have hf : ∀ i : Fin 4, i ≠ 0 → 1 + coords x i ≠ 0 := by
    intro i hi
    rw [he, ← map_one j, ← map_add, map_ne_zero, ← hb0]
    change (a 0)⁻¹ * a 0 + (a 0)⁻¹ * a i ≠ 0
    rw [← mul_add]
    exact mul_ne_zero h0 (hoff i hi)
  let t := algebraMap ℚ E
  have ht (i) : coords x i = (t (b i) : E) := by
    rw [he]
    exact (IsScalarTower.algebraMap_apply ℚ E K (b i))
  have hm (i) : coords x i ∈ E := by rw [ht]; exact (t (b i)).property
  have eq : (fun i => (⟨coords x i, hm i⟩ : E)) = fun i => t (b i) :=
    funext fun i => Subtype.ext (ht i)
  have bound := hu x hx hf hm
  rw [hgt_eq hm, rad_eq hm, eq, tupleHeight_map, tupleHeight_smul a h0] at bound
  have hr := radical_map_le t hb
  rw [radical_smul a h0] at hr
  have heq : tupleHeight a = Height.logHeight a := by simp [tupleHeight]
  rw [heq] at bound
  exact bound.trans (add_le_add (mul_le_mul_of_nonneg_left hr (by linarith)) le_rfl)

theorem four_power_bound (h : ∀ c : ℝ, 1 < c → Smallest c)
    (hl : ∃ c : ℝ, 1 < c ∧ ∀ x : Fin 2 → K,
      (∀ i : Fin 4, i ≠ 0 → 1 + coords x i ≠ 0) → x ∉ exceptional c) :
    Erdos324.FourPowerBound := by
  obtain ⟨c, hc, hx⟩ := hl
  obtain ⟨C, hu⟩ := (h c hc).upper 1 (by norm_num)
  let E : Num := ⊥
  let : NumberField E := NumberField.of_module_finite ℚ E
  refine ⟨c * 4, C * cost 1 E, ?_⟩
  intro n hn y hy hs hoff
  have hh := normalized_bound c (C * cost 1 E) hc E
    (fun x hU hf hm => hu E x hU (hx x hf) hm) (y ^ n)
    (fun i => pow_ne_zero n (hy i)) hs hoff
  rw [Height.logHeight_pow, rad_pow y hn] at hh
  rw [mul_assoc]
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left (rad_bound y hy) (by linarith)) le_rfl)

#print axioms four_power_bound
end Four
end OAI.NumberTheory.Vojta.Unbounded
