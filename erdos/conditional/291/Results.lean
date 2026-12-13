module

public import Digit

@[expose] public section

open Filter

namespace Erdos291

theorem wu_yan_of_gap
    (gap : ∀ K B : ℕ, 2 ≤ K → ∃ m : ℕ, B ≤ m ∧ ∀ n : ℕ, m ≤ n → n ≤ K*m →
      Nat.gcd (a n) (L n) > 1) :
    atTop.limsup (fun N : ℕ ↦
      ((((Finset.Icc 1 N).filter (fun n ↦ Nat.gcd (a n) (L n) > 1)).card : ℝ) /
        (N : ℝ) : EReal)) = 1 := by
  let bad (N : ℕ) := (Finset.Icc 1 N).filter (fun n ↦ Nat.gcd (a n) (L n) > 1)
  apply le_antisymm
  · apply limsup_le_of_le (by isBoundedDefault)
    filter_upwards [eventually_ge_atTop 1] with N hN
    change ((↑((bad N).card : ℝ) / (N : ℝ) : ℝ) : EReal) ≤ 1
    rw [← EReal.coe_one, EReal.coe_le_coe_iff, div_le_iff₀ (by positivity : 0 < (N : ℝ)), one_mul]
    have h : (bad N).card ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc] at h
    exact_mod_cast (show (bad N).card ≤ N by omega)
  · rw [le_limsup_iff]
    intro y hy
    obtain ⟨r, hyr, hr⟩ := EReal.exists_between_coe_real hy
    rw [← EReal.coe_one, EReal.coe_lt_coe_iff] at hr
    obtain ⟨K, hK⟩ := exists_nat_gt (max 2 (1 / (1 - r)))
    obtain ⟨hK₂, hKr⟩ := max_lt_iff.mp hK
    have hK' : 2 ≤ K := by exact_mod_cast hK₂.le
    rw [div_lt_iff₀ (by linarith)] at hKr
    rw [frequently_atTop]
    intro B
    obtain ⟨m, hm, hg⟩ := gap K (max B 1) hK'
    have hm' : 1 ≤ m := by omega
    have hle : m ≤ K*m := Nat.le_mul_of_pos_left m (by omega)
    refine ⟨K*m, by omega, hyr.trans ?_⟩
    change (r : EReal) < (((bad (K*m)).card : ℝ) / (↑(K*m) : ℝ) : ℝ)
    rw [EReal.coe_lt_coe_iff, lt_div_iff₀ (by positivity)]
    have hsub : Finset.Icc m (K*m) ⊆ bad (K*m) := by
      intro n hn
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm'.trans hl, hu⟩, hg n hl hu⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    have hc' : (↑(K*m) : ℝ) ≤ ((bad (K*m)).card : ℝ) + (m : ℝ) := by
      exact_mod_cast (show K*m ≤ (bad (K*m)).card + m by omega)
    rw [Nat.cast_mul] at hc' ⊢
    linarith [mul_lt_mul_of_pos_right hKr (by positivity : 0 < (m : ℝ))]

theorem not_shiu_of_gap
    (gap : ∀ K B : ℕ, 2 ≤ K → ∃ m : ℕ, B ≤ m ∧ ∀ n : ℕ, m ≤ n → n ≤ K*m →
      Nat.gcd (a n) (L n) > 1) :
    ¬ Asymptotics.IsTheta atTop
      (fun x : ℕ ↦ ((((Finset.Icc 1 x).filter (fun n ↦ Nat.gcd (a n) (L n) = 1)).card : ℝ)))
      (fun x : ℕ ↦ (x : ℝ) / Real.log x) := by
  intro h
  let good (N : ℕ) := (Finset.Icc 1 N).filter (fun n ↦ Nat.gcd (a n) (L n) = 1)
  obtain ⟨C, hC, hup⟩ := h.isBigO.exists_pos
  obtain ⟨D, hD, hlo⟩ := h.isBigO_symm.exists_pos
  obtain ⟨B, hB⟩ := eventually_atTop.1 (hup.bound.and hlo.bound)
  obtain ⟨K, hK⟩ := exists_nat_gt (max 2 (2 * D * C))
  obtain ⟨hK₂, hKc⟩ := max_lt_iff.mp hK
  have hK' : 2 ≤ K := by exact_mod_cast hK₂.le
  obtain ⟨m, hm, hg⟩ := gap K (max B K) hK'
  have hle : m ≤ K*m := Nat.le_mul_of_pos_left m (by omega)
  have hsub : good (K*m) ⊆ good m := by
    intro n hn
    obtain ⟨hn', he⟩ := Finset.mem_filter.mp hn
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn'
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, le_of_not_ge fun hnm ↦
      (hg n hnm hu).ne' he⟩, he⟩
  have hlm := Real.log_pos (show 1 < (m : ℝ) by exact_mod_cast (show 1 < m by omega))
  have hln := Real.log_pos (show 1 < (↑(K*m) : ℝ) by exact_mod_cast (show 1 < K*m by omega))
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hk0 : 0 < (K : ℝ) := by linarith
  have hl : Real.log (↑(K*m) : ℝ) ≤ 2 * Real.log m := by
    rw [Nat.cast_mul, Real.log_mul hk0.ne' hm0.ne', two_mul]
    exact add_le_add_left (Real.log_le_log hk0 (by exact_mod_cast (show K ≤ m by omega))) _
  have u := (hB m (by omega)).1
  have l := (hB (K*m) (by omega)).2
  change ‖((good m).card : ℝ)‖ ≤ C * ‖(m : ℝ) / Real.log m‖ at u
  change ‖(↑(K*m) : ℝ) / Real.log (↑(K*m) : ℝ)‖ ≤ D * ‖((good (K*m)).card : ℝ)‖ at l
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at u l
  have hcard : ((good (K*m)).card : ℝ) ≤ ((good m).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hfinal := l.trans (mul_le_mul_of_nonneg_left (hcard.trans u) hD.le)
  rw [div_le_iff₀ hln] at hfinal
  have hh := hfinal.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [Nat.cast_mul] at hh
  field_simp at hh
  linarith

end Erdos291

#print axioms Erdos291.wu_yan_of_gap
#print axioms Erdos291.not_shiu_of_gap
