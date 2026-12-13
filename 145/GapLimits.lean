module

public import Densities

@[expose] public section

namespace Erdos145
open Finset Filter
open scoped Topology Classical

noncomputable section

private lemma pattern_error (t n D : ℕ) (hD : 0 < D) (hn : D ≤ n) :
    |(Nat.count (starts Squarefree t) n : ℝ) - Nat.count (starts (rough D) t) n| ≤
      (t+1 : ℝ) * ((n+t : ℝ) / D) := by
  let B := bad D (n+t)
  let F := fun j : ℕ => (range n).filter (fun a => a+j ∈ B)
  let S := (range (t+1)).biUnion F
  have hc : S.card ≤ (t+1)*B.card := by
    refine (card_biUnion_le_card_mul _ _ _ ?_).trans_eq (by rw [card_range])
    intro j _
    apply card_le_card_of_injOn (fun a => a+j)
    · exact fun a ha => (mem_filter.mp ha).2
    · exact fun _ _ _ _ h => Nat.add_right_cancel h
  refine (count_difference _ _ n S ?_).trans ?_
  · intro a ha hs
    have he (j : ℕ) (hj : j ≤ t) : rough D (a+1+j) ↔ Squarefree (a+1+j) := by
      rw [add_right_comm a 1 j]
      apply rough_iff (L := n+t) (by omega)
      exact fun h => hs (mem_biUnion.mpr ⟨j, mem_range.mpr (by omega),
        mem_filter.mpr ⟨mem_range.mpr ha, h⟩⟩)
    have he0 : rough D (a+1) ↔ Squarefree (a+1) := he 0 (Nat.zero_le _)
    unfold starts
    rw [he0, he t le_rfl]
    exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' (fun j =>
      forall_congr' (fun _ => forall_congr' (fun hj => not_congr (he j hj.le).symm)))
  · have hr := Nat.cast_le (α := ℝ) |>.mpr hc
    rw [Nat.cast_mul, Nat.cast_succ] at hr
    refine hr.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simpa only [Nat.cast_add] using tail_squares hD (show D ≤ n+t by omega)

private lemma approx (t D : ℕ) (hD : 0 < D) :
    ∃ c : ℝ, ∀ᶠ n : ℕ in atTop,
      |(Nat.count (starts Squarefree t) n : ℝ) / n - c| ≤
        (2*(t+1) : ℝ) / D + (↑((Nat.factorial D)^2) : ℝ) / n := by
  let M := (Nat.factorial D)^2
  let Q := starts (rough D) t
  let c := (Nat.count Q M : ℝ) / M
  refine ⟨c, ?_⟩
  filter_upwards [eventually_ge_atTop D, eventually_ge_atTop t] with n hn hnt
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd' : 0 < (D : ℝ) := by positivity
  have hp := periodic_error Q (pow_pos (Nat.factorial_pos D) 2) (periodic D t) n
  have he := pattern_error t n D hD hn
  have hu : |(Nat.count (starts Squarefree t) n : ℝ) - c * n| ≤
      (t+1 : ℝ) * ((n+t : ℝ) / D) + M :=
    (abs_sub_le _ (Nat.count Q n : ℝ) _).trans (add_le_add he hp)
  rw [div_sub' hn'.ne', mul_comm (n : ℝ) c, abs_div, abs_of_pos hn', div_le_iff₀ hn', add_mul,
    div_mul_cancel₀ _ hn'.ne']
  refine hu.trans (add_le_add_left ?_ _)
  have htn : (t : ℝ) ≤ n := Nat.cast_le.mpr hnt
  field_simp
  nlinarith


theorem fixed_gap_densities : FixedGapDensities := by
  intro t ht
  let f (n : ℕ) := (Nat.count (starts Squarefree t) n : ℝ) / n
  have hc : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have he : (0 : ℝ) < ε/4 := by positivity
    obtain ⟨D, hD, hd⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      ((tendsto_const_div_atTop_nhds_zero_nat (2*(t+1) : ℝ)).eventually_lt_const he)).exists
    obtain ⟨c, h⟩ := approx t D hD
    have hclose : ∀ᶠ n : ℕ in atTop, dist (f n) c < ε/2 := by
      filter_upwards [h, (tendsto_const_div_atTop_nhds_zero_nat
        (((Nat.factorial D)^2 : ℕ) : ℝ)).eventually_lt_const he] with n hn hsmall
      rw [Real.dist_eq]
      exact hn.trans_lt (by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hclose
    refine ⟨N, fun m hm n hn => (dist_triangle_right _ _ c).trans_lt ?_⟩
    linarith [hN m hm, hN n hn]
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨b, ?_⟩
  have hh := (hb.comp (tendsto_nat_floor_atTop (α := ℝ))).mul
    (tendsto_nat_floor_div_atTop (R := ℝ))
  rw [mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [frequency_count x ht]
  have hn : (⌊x⌋₊ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
  dsimp only [Function.comp_apply, f]
  rw [← mul_div_assoc, div_mul_cancel₀ _ hn]

theorem moments_of_local_sieve (hl : LocalSieve) :
    ∀ α ≥ (0 : ℝ), ∃ β : ℝ,
      atTop.Tendsto (fun x : ℝ ↦ 1 / x * ∑ n ∈ A x, (s (n + 1) - s n : ℝ) ^ α) (𝓝 β) :=
  moments_of_sieve fixed_gap_densities hl

#print axioms fixed_gap_densities
#print axioms moments_of_local_sieve
end
end Erdos145
