module

public import Mathlib

@[expose] public section

open Filter Metric
open scoped Topology
noncomputable section
namespace Erdos770

def agrees {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → (m : ℝ) ≤ X → χ m = 1

def tailC := 2 * ∑' n : ℕ, 1 / (n : ℝ) ^ (5 / 4 : ℝ)

lemma tailC_nonneg : 0 ≤ tailC := by
  unfold tailC
  exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)

lemma inner_re {s : ℂ} (hs : s ∈ closedBall (2 : ℂ) (1/2)) : 3/2 ≤ s.re := by
  have h := (Complex.abs_re_le_norm (s-2)).trans (show ‖s-2‖ ≤ 1/2 by
    simpa [mem_closedBall,dist_eq_norm] using hs)
  norm_num at h
  linarith [(abs_le.mp h).1]

lemma tail {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {X : ℝ} (hX : 1 ≤ X)
    (ha : agrees χ X) {s : ℂ} (hs : s ∈ closedBall (2 : ℂ) (1/2)) :
    ‖riemannZeta s - χ.LFunction s‖ ≤ tailC * X ^ (-(1/4:ℝ)) := by
  have hsr := inner_re hs
  have h1 : 1 < s.re := by linarith
  rw [← LSeries_one_eq_riemannZeta h1, χ.LFunction_eq_LSeries h1,
    ← LSeries_sub (LSeriesSummable_one_iff.mpr h1) (χ.LSeriesSummable_of_one_lt_re h1)]
  let f : ℕ → ℂ := 1 - (fun n : ℕ => χ n)
  have hxp : 0 < X := by linarith
  let b := fun n : ℕ => 1 / (n:ℝ)^(5/4:ℝ)
  have hb : Summable b := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hb' := hb.mul_left (2*X^(-(1/4:ℝ)))
  have h (n : ℕ) : ‖LSeries.term f s n‖ ≤ 2*X^(-(1/4:ℝ))*b n := by
    rw [LSeries.norm_term_eq]
    have bn : 0 ≤ b n := by unfold b; positivity
    split
    · positivity
    next hn =>
      by_cases nx : (n : ℝ) ≤ X
      · simp only [f,Pi.sub_apply,Pi.one_apply,ha n (Nat.pos_of_ne_zero hn) nx,sub_self,norm_zero,
          zero_div]
        positivity
      have np : 0 < (n:ℝ) := by linarith
      have hn1 : 1 ≤ (n:ℝ) := by linarith
      have hfn : ‖f n‖ ≤ 2 := by
        change ‖1 - χ n‖ ≤ 2
        exact (norm_sub_le _ _).trans (by simp only [norm_one]; linarith [χ.norm_le_one (n : ZMod q)])
      calc
        _ ≤ 2 / (n:ℝ)^((1/4:ℝ)+5/4) :=
          div_le_div₀ (by norm_num) hfn (by positivity) (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
        _ = 2 * (n:ℝ)^(-(1/4:ℝ)) * b n := by
          rw [Real.rpow_add np,Real.rpow_neg np.le]; unfold b; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hxp (le_of_not_ge nx) (by norm_num)) (by norm_num)) bn
  have hf := Summable.of_nonneg_of_le (fun n => norm_nonneg _) h hb'
  change ‖∑' n, LSeries.term f s n‖ ≤ _
  refine (norm_tsum_le_tsum_norm hf).trans ((hf.tsum_le_tsum h hb').trans_eq ?_)
  rw [tsum_mul_left]
  unfold tailC b
  ring

lemma log_center : ∃ A > (0:ℝ), ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, ∀ [NeZero q],
    ∀ χ : DirichletCharacter ℂ q, agrees χ X → ‖Complex.log (χ.LFunction 2)‖ ≤ A := by
  have hz : 0 < (riemannZeta 2).re := by
    simpa using riemannZeta_re_pos_of_one_lt (by norm_num : (1:ℝ) < 2)
  have hc := (continuousAt_clog (x := riemannZeta 2) (Or.inl hz)).norm
  let A := ‖Complex.log (riemannZeta 2)‖ + 1
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
  have hh : Tendsto (fun X : ℝ => tailC * X ^ (-(1/4:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).const_mul tailC
  refine ⟨A, by unfold A; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1,hh.eventually (gt_mem_nhds hδ)] with X hx hu
  intro q _ χ ha
  have d : dist (χ.LFunction 2) (riemannZeta 2) < δ := by
    rw [dist_comm,dist_eq_norm]
    exact lt_of_le_of_lt (tail χ hx ha (mem_closedBall_self (by norm_num))) hu
  have e := hd d
  simp only [Real.dist_eq] at e
  unfold A
  linarith [(abs_lt.mp e).2]
#print axioms tail
#print axioms log_center
end Erdos770
