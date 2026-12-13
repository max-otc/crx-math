module

public import Band
public import Stack
public import Place

@[expose] public section

namespace Erdos291

open Real

theorem gap_of_indep
    (h : LinearIndependent ℚ (fun p : Nat.Primes ↦ 1 / Real.log (p : ℝ)))
    (K B : ℕ) (hK : 2 ≤ K) :
    ∃ m : ℕ, B ≤ m ∧ ∀ n : ℕ, m ≤ n → n ≤ K*m → Nat.gcd (a n) (L n) > 1 := by
  obtain ⟨s, ho, hs⟩ := wide (log (2 * (K : ℝ)))
  obtain ⟨b, hb⟩ := layout s
  obtain ⟨t, ht, hp⟩ := place h s b (B : ℝ)
  let m := ⌊exp t⌋₊ + 1
  have hm : exp t < (m : ℝ) := by
    unfold m
    push_cast
    exact Nat.lt_floor_add_one _
  have ht1 : 1 ≤ exp t := Real.one_le_exp_iff.mpr (le_trans (by positivity) ht)
  have hm2 : (m : ℝ) ≤ 2 * exp t := by
    unfold m
    push_cast
    linarith [Nat.floor_le (exp_pos t).le]
  have hBm : (B : ℝ) ≤ (m : ℝ) := by linarith [Real.add_one_le_exp t]
  refine ⟨m, by exact_mod_cast hBm, ?_⟩
  intro n hmn hnk
  have hl : exp t < (n : ℝ) := hm.trans_le (by exact_mod_cast hmn)
  have hn : 0 < (n : ℝ) := (exp_pos t).trans hl
  have hx : 0 < log n - t := sub_pos.mpr ((Real.lt_log_iff_exp_lt hn).mpr hl)
  have hu : (n : ℝ) ≤ exp (log (2 * (K : ℝ)) + t) := by
    rw [Real.exp_add, Real.exp_log (by positivity)]
    calc
      _ ≤ (K : ℝ) * m := by exact_mod_cast hnk
      _ ≤ K * (2 * exp t) := mul_le_mul_of_nonneg_left hm2 (by positivity)
      _ = _ := by ring
  have hx' : log n - t ≤ log (2 * (K : ℝ)) :=
    sub_le_iff_le_add.mpr ((Real.log_le_iff_le_exp hn).mpr hu)
  obtain ⟨p, pm, hlp, hup⟩ := hb _ hx (hx'.trans hs.le)
  obtain ⟨e, he, h1, h2⟩ := hp p pm
  unfold width at hup
  exact band p (ho p pm) n (by exact_mod_cast hn) e he (by linarith) (by linarith)

end Erdos291
#print axioms Erdos291.gap_of_indep
