module

public import Flow

@[expose] public section

namespace Erdos291

private lemma place_bound (t b r L : ℝ) (e : ℤ) (hL : 0 < L) (hr : 0 < r)
    (ht : 2 * L - b ≤ t)
    (he : |t * (1 / L) - -((b + 3 * r / 4) / L) - e| < r / 4 / L) :
    2 ≤ e ∧ t + b + r / 2 < (e : ℝ) * L ∧ (e : ℝ) * L < t + b + r := by
  rw [show t * (1 / L) - -((b + 3 * r / 4) / L) - e =
    (t + b + 3 * r / 4 - e * L) / L by field_simp; ring,
    abs_div, abs_of_pos hL, div_lt_div_iff_of_pos_right hL] at he
  obtain ⟨hlo, hhi⟩ := abs_lt.mp he
  have lower : t + b + r / 2 < (e : ℝ) * L := by linarith
  have he2 : (2 : ℝ) ≤ e := (mul_le_mul_iff_left₀ hL).mp (by linarith)
  exact ⟨by exact_mod_cast he2, lower, by linarith⟩

/-- Choose a common shift by targeting the midpoint of each open interval. -/
theorem place (h : LinearIndependent ℚ (fun p : Nat.Primes ↦ 1 / Real.log (p : ℝ)))
    (s : Finset Nat.Primes) (b : Nat.Primes → ℝ) (B : ℝ) :
    ∃ t : ℝ, B ≤ t ∧ ∀ p ∈ s, ∃ e : ℤ, 2 ≤ e ∧
      t + b p + (1 / (p : ℝ)) / 2 < (e : ℝ) * Real.log (p : ℝ) ∧
      (e : ℝ) * Real.log (p : ℝ) < t + b p + 1 / (p : ℝ) := by
  classical
  by_cases hs : s.Nonempty
  · let L := fun p : Nat.Primes => Real.log (p : ℝ)
    let r := fun p : Nat.Primes => 1 / (p : ℝ)
    have hL (p : Nat.Primes) : 0 < L p := Real.log_pos (by exact_mod_cast p.property.one_lt)
    have hr (p : Nat.Primes) : 0 < r p := one_div_pos.mpr (by exact_mod_cast p.property.pos)
    obtain ⟨p₀, _, hmin⟩ := s.exists_min_image (fun p => r p / 4 / L p) hs
    obtain ⟨p₁, _, hmax⟩ := s.exists_max_image (fun p => 2 * L p - b p) hs
    have hi : LinearIndependent ℚ (fun p : s => 1 / L p) :=
      h.comp (fun p : s => p.val) Subtype.val_injective
    obtain ⟨t, ht, happrox⟩ := flow _ hi (fun p : s => -((b p + 3 * r p / 4) / L p))
      (r p₀ / 4 / L p₀) (div_pos (div_pos (hr _) (by norm_num)) (hL _))
      (max B (2 * L p₁ - b p₁))
    obtain ⟨hB, hth⟩ := max_le_iff.mp ht
    refine ⟨t, hB, fun p hp => ?_⟩
    obtain ⟨e, he⟩ := happrox ⟨p, hp⟩
    exact ⟨e, place_bound t (b p) (r p) (L p) e (hL p) (hr p)
      ((hmax p hp).trans hth) (he.trans_le (hmin p hp))⟩
  · exact ⟨B, le_rfl, fun p hp => (hs ⟨p, hp⟩).elim⟩

#print axioms place
end Erdos291
