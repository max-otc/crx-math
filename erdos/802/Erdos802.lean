module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Erdős 802
The statement and rational average degree follow Formal Conjectures 80b5e12,
ErdosProblems/802.lean and Combinatorics/SimpleGraph/Degrees.lean (Apache 2.0).
Copyright 2026 The Formal Conjectures Authors.
-/

namespace SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def averageDegree (G : SimpleGraph α) [DecidableRel G.Adj] : ℚ :=
  (∑ v, (G.degree v : ℚ)) / (Fintype.card α : ℚ)
end SimpleGraph

namespace Erdos802
open Real SimpleGraph
open scoped Classical

/-- Definitionally equal to OAI.CliqueFreeLog.averageDegree. -/
noncomputable def realAverage {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)

private lemma real_degree {n : ℕ} (G : SimpleGraph (Fin n)) :
    (G.averageDegree : ℝ) = realAverage G := by
  have hs : (∑ v, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  unfold SimpleGraph.averageDegree realAverage
  push_cast
  rw [hs]

private lemma sparse {n : ℕ} (G : SimpleGraph (Fin n))
    (hd : realAverage G < 2) :
    (n : ℝ) / 3 ≤ G.indepNum := by
  by_cases hn : n = 0
  · subst n
    simp
  have hnp : (0 : ℝ) < n := by positivity
  haveI : NeZero n := ⟨hn⟩
  have hp : 1 ≤ G.indepNum := by
    rw [← G.cliqueNum_compl]
    exact Nat.one_le_iff_ne_zero.mpr Gᶜ.cliqueNum_ne_zero_of_finite
  have hf : Gᶜ.CliqueFree (G.indepNum + 1) := by
    intro s hs
    have h := hs.isClique.card_le_cliqueNum
    rw [hs.card_eq, G.cliqueNum_compl] at h
    omega
  have ht := (Nat.mul_le_mul_left (2 * G.indepNum) hf.card_edgeFinset_le).trans
    (SimpleGraph.mul_turanNumber_le)
  rw [Fintype.card_fin] at ht
  have ht' : 2 * (G.indepNum : ℝ) * Gᶜ.edgeFinset.card ≤
      ((G.indepNum - 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 := by exact_mod_cast ht
  rw [Nat.cast_sub hp, Nat.cast_one] at ht'
  have hs : 2 * G.edgeFinset.card + 2 * Gᶜ.edgeFinset.card + n = n ^ 2 := by
    have hh : (∑ v : Fin n, (G.degree v + Gᶜ.degree v + 1)) = ∑ _v : Fin n, n := by
      apply Finset.sum_congr rfl
      intro v _
      have h := G.degree_lt_card_verts v
      rw [Fintype.card_fin] at h
      rw [G.degree_compl, Fintype.card_fin]
      omega
    simpa only [Finset.sum_add_distrib, G.sum_degrees_eq_twice_card_edges,
      Gᶜ.sum_degrees_eq_twice_card_edges, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, sq] using hh
  have hs' : 2 * (G.edgeFinset.card : ℝ) + 2 * Gᶜ.edgeFinset.card + n = (n : ℝ)^2 :=
    by exact_mod_cast hs
  unfold realAverage at hd
  rw [Fintype.card_fin, div_lt_iff₀ hnp] at hd
  have hlow : (n : ℝ)^2 - 3 * n ≤ 2 * (Gᶜ.edgeFinset.card : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (α := ℝ) G.indepNum)
  apply le_of_mul_le_mul_right _ hnp
  linarith

theorem transfer (bound : ∀ r : ℕ, 4 ≤ r →
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        G.CliqueFree r → 2 ≤ realAverage G →
        c * (Fintype.card V : ℝ) * Real.log (realAverage G) /
          realAverage G ≤ (G.indepNum : ℝ)) :
    ∀ r : ℕ, ∃ c > (0 : ℝ), ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    G.CliqueFree r →
      c * (log G.averageDegree / G.averageDegree) * n ≤ G.indepNum := by
  intro r
  obtain ⟨C,hC,H⟩ := bound (max r 4) (le_max_right ..)
  refine ⟨min C (1/3), by positivity, ?_⟩
  intro n G hf
  rw [real_degree]
  let d := realAverage G
  have hd : 0 ≤ d := by unfold d realAverage; positivity
  by_cases hd1 : d ≤ 1
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hd hd1) hd))
      (by positivity)) (by positivity)
  have hpos : 0 < d := by linarith
  have hlog : 0 ≤ log d := Real.log_nonneg (by linarith)
  change min C (1/3) * (log d / d) * n ≤ _
  by_cases h2 : 2 ≤ d
  · have h := H G (hf.mono (le_max_left ..)) h2
    rw [Fintype.card_fin] at h
    calc
      _ ≤ C * (log d / d) * n := by gcongr; exact min_le_left .. 
      _ = C * (n : ℝ) * log d / d := by ring
      _ ≤ _ := h
  · have hlt : log d / d ≤ 1 := (div_le_one hpos).mpr
      (by linarith [Real.log_le_sub_one_of_pos hpos])
    calc
      _ ≤ 1/3 * 1 * (n : ℝ) := by gcongr; exact min_le_right ..
      _ = (n : ℝ) / 3 := by ring
      _ ≤ _ := sparse G (lt_of_not_ge h2)

end Erdos802
