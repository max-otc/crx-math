module

public import Row770_006
public import Tail770

@[expose] public section

open Filter Metric OAI.LargePrimeGaps OAI.SevenEighths.LogarithmicControl
open scoped Topology
noncomputable section
namespace Erdos770

def zeroFree : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    (23/24:ℝ) < s.re → ¬ (χ = 1 ∧ s = 1) → χ.LFunction s ≠ 0

lemma large_ball {s : ℂ} {r : ℝ} (h : s ∈ closedBall (2 : ℂ) r) (hr : r ≤ 7/4) :
    s ∈ closedBall (2 : ℂ) (7/4) := closedBall_subset_closedBall hr h

lemma zeta_inner {s : ℂ} (hs : s ∈ closedBall (2 : ℂ) (1/2)) : ‖riemannZeta s‖ ≤ 19 := by
  have hr := inner_re hs
  have h := zetaRegular_norm_le_seventeen (large_ball hs (by norm_num))
  rw [zetaRegular_eq_of_one_lt_re (by linarith)] at h
  have lo : 1/2 ≤ ‖s-1‖ := by
    have he := Complex.re_le_norm (s-1)
    simp only [Complex.sub_re,Complex.one_re] at he
    linarith
  have u : ‖1/(s-1)‖ ≤ 2 := by
    rw [norm_div,norm_one,div_le_iff₀ (by linarith)]
    linarith
  exact (norm_le_norm_sub_add (riemannZeta s) (1/(s-1))).trans (by linarith)

lemma small_log {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {X A : ℝ} (hX : 1 ≤ X) (ha : agrees χ X) (ht : tailC*X^(-(1/4:ℝ)) ≤ 1)
    (hA : 0 < A) (hc : ‖Complex.log (χ.LFunction 2)‖ ≤ A) :
    ∃ E : ℂ → ℂ, DifferentiableOn ℂ E (ball 2 (1/2)) ∧
      Set.EqOn (Complex.exp ∘ E) χ.LFunction (ball 2 (1/2)) ∧
      ∀ z ∈ closedBall (2:ℂ) (49/100), ‖E z‖ ≤ 2000 + 100*A := by
  have hn (z : ℂ) (hz : z ∈ ball (2 : ℂ) (1/2)) : χ.LFunction z ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (.inl hχ) (by linarith [inner_re (ball_subset_closedBall hz)])
  obtain ⟨g,hg,he,hg0⟩ := exists_holomorphic_log_normalized (by norm_num : (0:ℝ) < 1/2)
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn hn
    (Complex.exp_log (hn 2 (mem_ball_self (by norm_num))))
  have hre : ∀ z ∈ ball (2:ℂ) (1/2), (g z).re ≤ 20 := by
    intro z hz
    have h := ball_subset_closedBall hz
    have hb := (tail χ hX ha h).trans ht
    rw [norm_sub_rev] at hb
    have hu : ‖χ.LFunction z‖ ≤ 20 :=
      (norm_le_norm_sub_add _ (riemannZeta z)).trans (by linarith [zeta_inner h])
    have hz' : Complex.exp (g z) = χ.LFunction z := he hz
    rw [← hz', Complex.norm_exp] at hu
    linarith [Real.add_one_le_exp (g z).re]
  refine ⟨g,hg,he,fun z hz => ?_⟩
  have hh := borel_caratheodory_closedBall (by norm_num : (0:ℝ) ≤ 49/100)
    (by norm_num : (49/100:ℝ) < 1/2) (by norm_num : (0:ℝ) < 20) hA.le hg hre
    (hg0.symm ▸ hc : ‖g 2‖ ≤ A) hz
  norm_num at hh
  linarith

lemma subpower (hf : zeroFree) (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K > (0:ℝ), ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ ≠ 1 → (q:ℝ) ≤ X^r → agrees χ X →
    ∀ z ∈ closedBall (2:ℂ) (51/50), ‖χ.LFunction z‖ ≤ K * X^δ := by
  obtain ⟨A,hA,hc⟩ := log_center
  let ε := δ / ((r:ℝ)+1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨D,hD,h⟩ := logarithmic_control (by norm_num : (0:ℝ) < 1/2000)
    (by norm_num) (show 1 ≤ 2000 + 100*A by linarith) (le_refl 1) hε
  have hh : Tendsto (fun X : ℝ => tailC * X ^ (-(1/4:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).const_mul tailC
  refine ⟨D * 32^ε,by positivity,?_⟩
  filter_upwards [hc,hh.eventually (gt_mem_nhds one_pos),eventually_ge_atTop 1] with X hx ht hX
  intro q _ χ hχ hq ha z hz
  obtain ⟨E,hE,he,hb⟩ := small_log hχ hX ha (le_of_lt ht) hA (hx q χ ha)
  let C := 32 * X^(r+1)
  have hpow : 1 ≤ X^(r+1) := one_le_pow₀ hX
  have hq' := hq.trans (pow_le_pow_right₀ hX (Nat.le_succ r))
  change (q:ℝ) ≤ X^(r+1) at hq'
  have hr : Real.exp 1 ≤ C := by unfold C; linarith [Real.exp_one_lt_three]
  have hm := h (23/24) C χ.LFunction E 2 (by norm_num) (by norm_num) hr
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
    (fun w hw => hf q χ w (by
      have hn : ‖w-2‖ < 2-23/24-2*(1/2000:ℝ) := by simpa [mem_ball,dist_eq_norm] using hw
      have ha' := Complex.abs_re_le_norm (w-2)
      norm_num at ha'
      linarith [(abs_le.mp ha').1]) (fun h0 => hχ h0.1))
    (fun w hw => by
      rw [Real.rpow_one]
      apply (LFunction_norm_polynomial hχ (large_ball (ball_subset_closedBall hw) (by norm_num))).trans
      unfold C
      linarith) hE he hb
  have hu := (le_add_of_nonneg_right (norm_nonneg _)).trans
    (hm.1 z (closedBall_subset_closedBall (by norm_num) hz))
  have hxp : 0 < X := by linarith
  have heq : ((r+1 : ℕ):ℝ)*ε = δ := by
    unfold ε
    push_cast
    exact mul_div_cancel₀ _ (by positivity)
  unfold C at hu
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul hxp.le, heq, ← mul_assoc] at hu
  exact hu
end Erdos770
