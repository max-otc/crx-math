module

public import Moments

@[expose] public section

namespace Erdos145
open Filter Finset

private lemma count_A (x : ℝ) : (A x).card ≤ ⌊x⌋₊ + 1 := by
  classical
  have h : (A x).card ≤ (Icc 0 ⌊x⌋₊).card := by
    unfold A
    rw [Finset.card_preimage]
    exact card_filter_le _ _
  simpa using h

private lemma A_floor (x : ℝ) : A (⌊x⌋₊ : ℝ) = A x := by
  ext n
  simp [A]

theorem local_of_count
    (h : ∀ (r X t : ℕ), 1 ≤ r → 16*(40+r) ≤ t → ((t^(r+1))^2)^r ≤ X →
      (((A (X : ℝ)).filter fun n => gap n = t).card : ℝ) ≤
        (2 * 1024^r + 2) * X / (t : ℝ)^r) : LocalSieve := by
  intro B hB
  let r := ⌈B⌉₊
  have hBr : B ≤ (r : ℝ) := Nat.le_ceil _
  have hr : 1 ≤ r := by exact_mod_cast (show (1 : ℝ) ≤ r by linarith)
  let e := (r+1)*(2*r)
  have he : 0 < e := by unfold e; positivity
  let m := 16*(40+r)
  let c := 2 * (1024 : ℝ)^r + 2
  let C := max c (2 * (m : ℝ)^r)
  have hC : 0 ≤ C := le_trans (by unfold c; positivity) (le_max_left _ _)
  refine ⟨(e : ℝ)⁻¹, C, by positivity, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  intro t ht htx
  have htp : 0 < (t : ℝ) := by positivity
  have hxp : 0 < x := by linarith
  have hfloor := Nat.floor_le hxp.le
  have hpow : (t : ℝ)^B ≤ (t : ℝ)^r := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ht) hBr
  apply le_trans (b := C / (t : ℝ)^r) _ (div_le_div_of_nonneg_left hC (by positivity) hpow)
  rw [frequency, one_div, inv_mul_eq_div, div_le_div_iff₀ hxp (by positivity)]
  by_cases hmt : m ≤ t
  · have hsize : ((t^(r+1))^2)^r ≤ ⌊x⌋₊ := by
      rw [← pow_mul, ← pow_mul]
      apply Nat.le_floor
      rw [Nat.cast_pow]
      exact (pow_le_pow_left₀ htp.le htx e).trans_eq
        (Real.rpow_inv_natCast_pow hxp.le he.ne')
    have hb := h r ⌊x⌋₊ t hr hmt hsize
    rw [A_floor] at hb
    exact ((le_div_iff₀ (by positivity)).mp hb).trans
      (mul_le_mul (le_max_left c _) hfloor (by positivity) hC)
  · have hsmall : (t : ℝ)^r ≤ (m : ℝ)^r :=
      pow_le_pow_left₀ htp.le (Nat.cast_le.mpr (le_of_not_ge hmt)) _
    have hcard : (((A x).filter fun n => gap n = t).card : ℝ) ≤ 2*x := by
      have hn := (card_filter_le (A x) (fun n => gap n = t)).trans (count_A x)
      have hn' := Nat.cast_le (α := ℝ) |>.mpr hn
      rw [Nat.cast_add,Nat.cast_one] at hn'
      linarith
    exact (mul_le_mul hcard hsmall (by positivity) (by positivity)).trans
      (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hxp.le)

#print axioms local_of_count
end Erdos145
