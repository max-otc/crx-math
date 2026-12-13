module

public import Digit

@[expose] public section

namespace Erdos291

/-- The logarithmic interval lies in the leading digit p−1 interval. -/
theorem band (p : Nat.Primes) (ho : 2 < p.val) (n : ℕ) (hn : 0 < n) (e : ℤ)
    (he : 2 ≤ e)
    (hl : (e : ℝ) * Real.log (p : ℝ) - 1 / (p : ℝ) ≤ Real.log n)
    (hu : Real.log n < (e : ℝ) * Real.log (p : ℝ)) :
    Nat.gcd (a n) (L n) > 1 := by
  let k := (e - 1).toNat
  have hk : 1 ≤ k := by omega
  have hek : (e : ℝ) = (k : ℝ) + 1 := by
    exact_mod_cast (show e = (k : ℤ) + 1 by omega)
  rw [hek] at hl hu
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  have hm : 0 < (p.val : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast p.property.one_lt)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.log_le_sub_one_of_pos (div_pos hm hp)
  have hr : ((p.val : ℝ) - 1) / p.val - 1 = -(1 / (p.val : ℝ)) := by
    field_simp
    <;> ring
  rw [Real.log_div hm.ne' hp.ne', hr] at hlog
  apply bad_digit n p.val k p.property ho hk
  · have h : ((p.val : ℝ) - 1) * (p.val : ℝ)^k ≤ (n : ℝ) := by
      apply (Real.log_le_log_iff (mul_pos hm (pow_pos hp k)) hn').mp
      rw [Real.log_mul hm.ne' (pow_pos hp k).ne', Real.log_pow]
      linarith only [hlog, hl]
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ p.val)] at h
    exact_mod_cast h
  · have h : (n : ℝ) < (p.val : ℝ)^(k + 1) := by
      apply (Real.log_lt_log_iff hn' (pow_pos hp _)).mp
      rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
      exact hu
    exact_mod_cast h

end Erdos291

#print axioms Erdos291.band
