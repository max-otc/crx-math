module

public import DistanceArithmetic
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
public import OAI.NumberTheory.Transcendence.Arith.Place.Product
public import OAI.NumberTheory.ABC.HeightBounds

@[expose] public section

noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open Filter Polynomial

namespace Erdos212
variable {K : Type} [Field K] [NumberField K]

def integralAt (P : K[X]) (v : Place K) : Prop :=
  ∀ x : K, v.abv x ≤ 1 → v.abv (P.eval x) ≤ 1

lemma eventually_integral (P : K[X]) : ∀ᶠ v in cofinite, integralAt P v := by
  induction P using Polynomial.induction_on with
  | C a =>
    filter_upwards [Place.eventually_le_one a] with v hv
    intro x _
    rwa [eval_C]
  | add p q hp hq =>
    filter_upwards [hp, hq, Place.eventually_not_isInf] with v h1 h2 hv
    intro x hx
    rw [eval_add]
    exact (v.isNonarchimedean hv _ _).trans (max_le (h1 x hx) (h2 x hx))
  | monomial n a hp =>
    filter_upwards [hp] with v hv
    intro x hx
    rw [pow_succ, ← mul_assoc, eval_mul, eval_X, map_mul]
    exact (mul_le_of_le_one_right (v.abv.nonneg _) hx).trans (hv _ hx)

/-- Discreteness applied to the pole of x. -/
private lemma pole_cost (v : Place K) (x : K) (h : 1 < v.abv x) :
    step v ≤ Real.log (max (v.abv x) 1) := by
  rw [max_eq_left h.le]
  cases v with
  | inf v => exact Real.log_nonneg h.le
  | fin v =>
    rw [Place.abv_fin] at h ⊢
    rw [step_eq_log]
    exact Real.log_le_log v.step_pos (not_lt.mp (fun hl => h.not_ge ((v.abv_lt_step_iff x).mp hl)))

lemma mean_height (x : K) :
    Gauge.HasMean (fun v : Place K => Real.log (max (v.abv x) 1)) (height x) := by
  simpa only [map_one, div_one] using OAI.NumberTheory.ABC.hasMean_height_div x 1

private lemma detects {R E L : K[X]} {n : ℕ} (he : E^n = R * (R-1) * L)
    {v : Place K} (hr : integralAt R v) (ht : integralAt (1-R) v)
    (hl : integralAt L v) {x : K} (hx : v.abv x ≤ 1)
    (hb : ¬ (v.abv (R.eval x) = 1 ∧ v.abv (1-R.eval x) = 1)) :
    v.abv (E.eval x) < 1 := by
  have hr' := hr x hx
  have ht' := ht x hx
  rw [eval_sub, eval_one] at ht'
  have lt : v.abv (R.eval x) * v.abv (1-R.eval x) < 1 := by
    by_cases h : v.abv (R.eval x) = 1
    · rw [h, one_mul]
      exact lt_of_le_of_ne ht' (fun h' => hb ⟨h, h'⟩)
    · exact (mul_le_of_le_one_right (v.abv.nonneg _) ht').trans_lt (lt_of_le_of_ne hr' h)
  by_contra! hn
  have hm := one_le_pow₀ hn (n := n)
  rw [← map_pow, ← eval_pow, he, eval_mul, eval_mul, eval_sub, eval_one,
    ← neg_sub (1 : K), map_mul, map_mul, map_neg_eq_map] at hm
  exact lt.not_ge (hm.trans (mul_le_of_le_one_right
    (mul_nonneg (v.abv.nonneg _) (v.abv.nonneg _)) (hl x hx)))

private lemma small_w {e f p q w : K} (v : Place K)
    (he : v.abv e ≤ 1) (hf : v.abv f ≤ 1) (hp : v.abv p ≤ 1) (hq : v.abv q ≤ 1)
    (hw : w^2 = e*f*(p*q)) (hs : v.abv e < 1 ∨ v.abv f < 1) :
    v.abv w < 1 := by
  have h : v.abv e * v.abv f < 1 :=
    hs.elim (fun h => (mul_le_of_le_one_right (v.abv.nonneg _) hf).trans_lt h)
      (fun h => (mul_le_of_le_one_left (v.abv.nonneg _) he).trans_lt h)
  by_contra! hn
  have hm := one_le_pow₀ hn (n := 2)
  rw [← map_pow, hw, map_mul, map_mul, map_mul] at hm
  exact h.not_ge (hm.trans (mul_le_of_le_one_right
    (mul_nonneg (v.abv.nonneg _) (v.abv.nonneg _)) ((mul_le_of_le_one_right (v.abv.nonneg _) hq).trans hp)))

/-- A counted prime is a pole of a coordinate or a zero of w, up to a fixed finite set. -/
theorem joint_le_aux (R E P Q : K[X]) {n : ℕ} (hv : R*(R-1) ∣ E^n) :
    ∃ B : ℝ, ∀ x : Pair → K, ∀ w : K, w ≠ 0 →
      w^2 = E.eval (x 0) * E.eval (x 1) * (P.eval (x 0) * Q.eval (x 1)) →
      (∀ i, R.eval (x i) ≠ 0) → (∀ i, R.eval (x i) ≠ 1) →
      Gauge.mean (jointRad (fun i => R.eval (x i))) ≤
        height (x 0) + height (x 1) + height w + B := by
  classical
  obtain ⟨L, hL⟩ := hv
  let good (v : Place K) := integralAt R v ∧ integralAt (1-R) v ∧ integralAt L v ∧
    integralAt E v ∧ integralAt P v ∧ integralAt Q v
  let b (v : Place K) := if good v then (0 : ℝ) else step v
  have hb : Gauge.Light b := by
    rw [Gauge.light_iff_eventually]
    filter_upwards [eventually_integral R, eventually_integral (1-R), eventually_integral L,
      eventually_integral E, eventually_integral P, eventually_integral Q] with v h1 h2 h3 h4 h5 h6
    exact ite_eq_left (show good v from ⟨h1,h2,h3,h4,h5,h6⟩)
  refine ⟨Gauge.mean b, ?_⟩
  intro x w hw he h0 h1
  rw [← height_inv w]
  refine (light_jointRad (z := fun i => R.eval (x i)) h0 h1).hasMean.le
    ((((mean_height (x 0)).add (mean_height (x 1))).add (mean_height w⁻¹)).add hb.hasMean) ?_
  intro v
  have nn (t : K) : 0 ≤ Real.log (max (v.abv t) 1) := Real.log_nonneg (le_max_right _ _)
  have bn : 0 ≤ b v := by unfold b; split; exact le_rfl; exact step_nonneg v
  have hnn := nn (x 0)
  have hnn' := nn (x 1)
  have hnn'' := nn w⁻¹
  unfold jointRad
  split
  · linarith
  rename_i hbad
  by_cases hg : good v
  case neg => rw [show b v = step v by exact ite_eq_right hg]; linarith
  by_cases hx : v.abv (x 0) ≤ 1
  case neg => linarith [pole_cost v (x 0) (lt_of_not_ge hx)]
  by_cases hy : v.abv (x 1) ≤ 1
  case neg => linarith [pole_cost v (x 1) (lt_of_not_ge hy)]
  obtain ⟨hr,ht,hl,he',hp,hq⟩ := hg
  have hs : v.abv (E.eval (x 0)) < 1 ∨ v.abv (E.eval (x 1)) < 1 := by
    by_contra! hs
    apply hbad
    intro i
    fin_cases i
    · exact of_not_not (fun h => hs.1.not_gt (detects hL hr ht hl hx h))
    · exact of_not_not (fun h => hs.2.not_gt (detects hL hr ht hl hy h))
  have hw' := small_w v (he' _ hx) (he' _ hy) (hp _ hx) (hq _ hy) he hs
  have hwi : 1 < v.abv w⁻¹ := by
    rw [map_inv₀]
    exact (one_lt_inv₀ (v.abv.pos hw)).mpr hw'
  linarith [pole_cost v w⁻¹ hwi]

#print axioms joint_le_aux
end Erdos212
