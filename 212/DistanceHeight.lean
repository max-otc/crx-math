module

public import DistanceLocal
public import Mathlib.Algebra.Polynomial.Inductions

@[expose] public section

noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open Filter Polynomial Real

namespace Erdos212
variable {K : Type} [Field K] [NumberField K]

private def loc (v : Place K) (x : K) := Real.log (max (v.abv x) 1)

private lemma nn (v : Place K) (x : K) : 0 ≤ loc v x := log_nonneg (le_max_right _ _)

private lemma loc_mul (v : Place K) (x y : K) : loc v (x*y) ≤ loc v x + loc v y := by
  unfold loc
  rw [map_mul, ← log_mul (by positivity) (by positivity)]
  exact log_le_log (by positivity) (max_le
    (mul_le_mul (le_max_left _ _) (le_max_left _ _) (v.abv.nonneg _) (by positivity))
    (one_le_mul_of_one_le_of_one_le (le_max_right _ _) (le_max_right _ _)))

private lemma loc_shift (a : K) :
    ∃ e : Place K → ℝ, Gauge.Light e ∧ ∀ v, 0 ≤ e v ∧
      ∀ x : K, loc v (x - a) ≤ loc v x + e v := by
  classical
  let e (v : Place K) := if ¬v.IsInf ∧ v.abv a ≤ 1 then 0 else log (1 + v.abv a)
  refine ⟨e, ?_, ?_⟩
  · rw [Gauge.light_iff_eventually]
    filter_upwards [Place.eventually_not_isInf, Place.eventually_le_one a] with v hv ha
    exact ite_eq_left (show ¬v.IsInf ∧ v.abv a ≤ 1 from ⟨hv, ha⟩)
  intro v
  have ha : 1 ≤ 1 + v.abv a := le_add_of_nonneg_right (v.abv.nonneg _)
  unfold e
  split
  · rename_i h
    refine ⟨le_rfl, fun x => ?_⟩
    rw [add_zero]
    refine log_le_log (by positivity) (max_le ?_ (le_max_right _ _))
    rw [sub_eq_add_neg]
    refine (v.isNonarchimedean h.1 _ _).trans ?_
    rw [map_neg_eq_map]
    exact max_le_max le_rfl h.2
  · refine ⟨log_nonneg ha, fun x => ?_⟩
    unfold loc
    rw [← log_mul (by positivity) (by linarith)]
    refine log_le_log (by positivity) (max_le ?_ (one_le_mul_of_one_le_of_one_le (le_max_right _ _) ha))
    rw [sub_eq_add_neg]
    refine (v.abv.add_le _ _).trans ?_
    rw [map_neg_eq_map, mul_add, mul_one]
    exact add_le_add (le_max_left _ _) (le_mul_of_one_le_left (v.abv.nonneg _) (le_max_right _ _))

private lemma horner (P : K[X]) (x : K) :
    x * P.divX.eval x + P.coeff 0 = P.eval x := by
  simpa only [eval_mul, eval_X, eval_add, eval_C] using congrArg (Polynomial.eval x) (X_mul_divX_add P)

lemma poly_upper (P : K[X]) :
    ∃ C : ℝ, ∀ x, height (P.eval x) ≤ P.natDegree * height x + C := by
  by_cases hd : P.natDegree = 0
  · refine ⟨height (P.coeff 0), fun x => ?_⟩
    rw [hd, eq_C_of_natDegree_eq_zero hd]
    simp
  have hdeg := natDegree_divX_eq_natDegree_tsub_one (p := P)
  obtain ⟨C, hC⟩ := poly_upper P.divX
  refine ⟨log 2 + C + height (P.coeff 0), fun x => ?_⟩
  have eq : (P.natDegree : ℝ) = (P.divX.natDegree : ℝ) + 1 := by
    exact_mod_cast (show P.natDegree = P.divX.natDegree + 1 by omega)
  rw [← horner, eq]
  linarith only [height_add_le (x * P.divX.eval x) (P.coeff 0), height_mul_le x (P.divX.eval x), hC x]
termination_by P.natDegree
decreasing_by omega

private lemma aux_lower (v : Place K) (x y : K) (d : ℕ) (hd : 1 ≤ d)
    (e : ℝ) (he : 0 ≤ e) (hb : d * loc v x ≤ loc v y + e) :
    ((d : ℝ) + 1) * loc v x ≤ loc v (x*y) + 2*e := by
  by_cases hx : v.abv x ≤ 1
  · have h0 : loc v x = 0 := by simp [loc, max_eq_right hx]
    rw [h0, mul_zero]
    linarith [nn v (x*y)]
  by_cases hy : v.abv y ≤ 1
  · have h0 : loc v y = 0 := by simp [loc, max_eq_right hy]
    have hs : loc v x ≤ (d : ℝ) * loc v x :=
      le_mul_of_one_le_left (nn _ _) (by exact_mod_cast hd)
    linarith [nn v (x*y)]
  have hx' := (lt_of_not_ge hx).le
  have hy' := (lt_of_not_ge hy).le
  have eq : loc v (x*y) = loc v x + loc v y := by
    unfold loc
    rw [map_mul, max_eq_left (one_le_mul_of_one_le_of_one_le hx' hy'), max_eq_left hx',
      max_eq_left hy', log_mul (by linarith) (by linarith)]
  linarith

private lemma local_lower (P : K[X]) :
    ∃ e : Place K → ℝ, Gauge.Light e ∧ ∀ v, 0 ≤ e v ∧ ∀ x,
      P.natDegree * loc v x ≤ loc v (P.eval x) + e v := by
  by_cases hd : P.natDegree = 0
  · exact ⟨_, Gauge.light_zero, fun v => ⟨le_rfl, fun x => by simp [hd, nn]⟩⟩
  have hdeg := natDegree_divX_eq_natDegree_tsub_one (p := P)
  obtain ⟨e, he, hb⟩ := local_lower P.divX
  obtain ⟨f, hf, hs⟩ := loc_shift (P.coeff 0)
  let c := P.divX.coeff 0
  let t (v : Place K) := loc v c⁻¹
  have ht : Gauge.Light t := (mean_height c⁻¹).light
  refine ⟨fun v => 2 * e v + f v + t v, ((he.const_mul 2).add hf).add ht,
    fun v => ⟨add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hb v).1) (hs v).1) (nn _ _), ?_⟩⟩
  intro x
  have hc := (hs v).2 (P.eval x)
  rw [show P.eval x - P.coeff 0 = x * P.divX.eval x by rw [← horner, add_sub_cancel_right]] at hc
  have eq : (P.natDegree : ℝ) = (P.divX.natDegree : ℝ) + 1 := by
    exact_mod_cast (show P.natDegree = P.divX.natDegree + 1 by omega)
  rw [eq]
  by_cases hq : P.divX.natDegree = 0
  · have hq' : P.divX = Polynomial.C c := eq_C_of_natDegree_eq_zero hq
    have hn : c ≠ 0 := by
      intro hz
      rw [hz, map_zero, divX_eq_zero_iff] at hq'
      exact hd (by rw [hq', natDegree_C])
    have hmul := loc_mul v (x*c) c⁻¹
    rw [mul_inv_cancel_right₀ hn] at hmul
    rw [hq', eval_C] at hc
    rw [hq, Nat.cast_zero]
    unfold t
    linarith only [hmul, hc, (hb v).1]
  have h := aux_lower v x (P.divX.eval x) _ (Nat.one_le_iff_ne_zero.mpr hq)
    (e v) (hb v).1 ((hb v).2 x)
  have ht' : 0 ≤ t v := nn _ _
  linarith only [h, hc, ht']
termination_by P.natDegree
decreasing_by omega

lemma poly_lower (P : K[X]) :
    ∃ C : ℝ, ∀ x, P.natDegree * height x ≤ height (P.eval x) + C := by
  obtain ⟨e, he, hb⟩ := local_lower P
  exact ⟨Gauge.mean e, fun x => ((mean_height x).const_mul _).le
    ((mean_height _).add he.hasMean) (fun v => (hb v).2 x)⟩

#print axioms poly_upper
#print axioms poly_lower
end Erdos212
