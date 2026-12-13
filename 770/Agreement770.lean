module

public import Row770_070
public import Disk770

@[expose] public section
set_option backward.privateInPublic true

open Filter Metric OAI.LargePrimeGaps OAI.SevenEighths.LogarithmicControl
open scoped Topology
noncomputable section
namespace Erdos770

private def F {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) :=
  1 + (s-1) * (zetaRegular s - χ.LFunction s)

private lemma F_diff {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (F χ) (ball (2:ℂ) (7/4)) := by
  intro z hz
  have hr := (closedBall_two_re_norm (ball_subset_closedBall hz)).1
  exact ((differentiableAt_const (c := (1:ℂ))).add
    ((differentiableAt_id.sub_const 1).mul ((zetaRegular_differentiableAt (by linarith : 0 < z.re)).sub
      (DirichletCharacter.differentiable_LFunction hχ z)))).differentiableWithinAt

private lemma F_inner {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {X : ℝ}
    (hX : 1 ≤ X) (ha : agrees χ X) (z : ℂ) (hz : z ∈ closedBall (2:ℂ) (1/2)) :
    ‖F χ z‖ ≤ 2 * tailC * X ^ (-(1/4:ℝ)) := by
  have hr : 1 < z.re := by linarith [inner_re hz]
  have hn : z-1 ≠ 0 := sub_ne_zero.mpr (by intro h; rw [h,Complex.one_re] at hr; exact lt_irrefl _ hr)
  have he : F χ z = (z-1) * (riemannZeta z - χ.LFunction z) := by
    unfold F
    rw [zetaRegular_eq_of_one_lt_re hr]
    field_simp
    <;> ring
  have h : ‖z-1‖ ≤ 2 := by
    have hh : ‖z-2‖ ≤ 1/2 := by simpa [mem_closedBall,dist_eq_norm] using hz
    have h' := norm_add_le (z-2) 1
    rw [show z-2+1 = z-1 by ring,norm_one] at h'
    linarith
  rw [he,norm_mul,mul_assoc]
  exact mul_le_mul h (tail χ hX ha hz) (norm_nonneg _) (by norm_num)

private lemma F_outer {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {X K δ : ℝ}
    (hX : 1 ≤ X) (hδ : 0 < δ) (z : ℂ) (hz : z ∈ closedBall (2:ℂ) (51/50))
    (hu : ‖χ.LFunction z‖ ≤ K*X^δ) : ‖F χ z‖ ≤ (86+5*K)*X^δ := by
  have hb := large_ball hz (by norm_num)
  have ht := (norm_sub_le z 1).trans (by rw [norm_one]; linarith [(closedBall_two_re_norm hb).2] :
    ‖z‖+‖(1:ℂ)‖ ≤ 5)
  have he := (norm_sub_le (zetaRegular z) (χ.LFunction z)).trans
    (add_le_add (zetaRegular_norm_le_seventeen hb) hu)
  unfold F
  apply (norm_add_le _ _).trans
  rw [norm_one,norm_mul]
  linarith [mul_le_mul ht he (norm_nonneg _) (by norm_num),Real.one_le_rpow hX hδ.le]

private def t := (Real.log 1 - Real.log (1/2)) / (Real.log (51/50) - Real.log (1/2))

private lemma t_bounds : 0 < t ∧ t < 1 := by
  have h := Real.log_lt_log (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) < 1)
  have h' := Real.log_lt_log one_pos (by norm_num : (1:ℝ) < 51/50)
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem from_zeroFree (hf : zeroFree) (r : ℕ) : ∀ᶠ X : ℝ in atTop,
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → (q : ℝ) ≤ X^r →
      (∀ m : ℕ, 0 < m → (m : ℝ) ≤ X → χ m = 1) → False := by
  obtain ⟨h0,h1⟩ := t_bounds
  let δ := (1-t)/8
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨K,hK,h⟩ := subpower hf r hd
  let γ := -((-(1/4:ℝ))*(1-t)+δ*t)
  have hg : 0 < γ := by unfold γ; nlinarith [mul_pos hd (sub_pos.mpr h1),show δ=(1-t)/8 from rfl]
  let C := (2*tailC)^(1-t) * (86+5*K)^t
  have hh : Tendsto (fun X : ℝ => C * X ^ (-γ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hg).const_mul C
  filter_upwards [h,hh.eventually (gt_mem_nhds one_pos),eventually_ge_atTop 1] with X hx hu hX
  intro q _ χ hχ hq ha
  have hxp : 0 < X := by linarith
  have hn : ‖(1:ℂ) - 2‖ = 1 := by norm_num
  have hc := three_circles (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) < 51/50)
    (by norm_num) (F_diff hχ) (F_inner hX ha)
    (fun z hz => F_outer hX hd z hz (hx q χ hχ hq ha z hz))
    (by rw [hn]; norm_num : 1/2 ≤ ‖(1:ℂ)-2‖) (by rw [hn]; norm_num)
  rw [hn,show F χ 1 = 1 by simp [F],norm_one] at hc
  change 1 ≤ (2*tailC*X^(-(1/4:ℝ)))^(1-t) * ((86+5*K)*X^δ)^t at hc
  have ht := tailC_nonneg
  rw [Real.mul_rpow (by positivity : 0 ≤ 2*tailC) (by positivity),
    Real.mul_rpow (by positivity : 0 ≤ 86+5*K) (by positivity),
    ← Real.rpow_mul hxp.le,← Real.rpow_mul hxp.le,mul_mul_mul_comm,← Real.rpow_add hxp] at hc
  change C * X ^ (-γ) < 1 at hu
  unfold γ at hu
  rw [neg_neg] at hu
  exact (not_lt_of_ge hc) hu

def no_long_agreement := from_zeroFree (show zeroFree from @OAI.ShortDraft.dirichlet_LFunction_ne_zero)
#print axioms no_long_agreement
end Erdos770
