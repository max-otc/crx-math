/- FC 80b5e12, ErdosProblems/213 and FormalConjecturesForMathlib/{Data/Set/Triplewise,Geometry/2d}.
   Copyright 2025 The Formal Conjectures Authors. Apache-2.0. -/
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Set.Card

namespace Set
protected def Triplewise {α : Type*} (s : Set α) (r : α → α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z
end Set

namespace EuclideanGeometry
def NonTrilinear {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (A : Set P) : Prop :=
  A.Triplewise (fun x y z ↦ ¬ Collinear ℝ {x, y, z})
end EuclideanGeometry

open EuclideanGeometry
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
namespace Erdos213

def Erdos213For (n : ℕ) : Prop := ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧
    NonTrilinear S ∧
    (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ EuclideanGeometry.Cospherical Q) ∧
    (S.Pairwise fun p₁ p₂ => dist p₁ p₂ ∈ Set.range Int.cast)

/-- The finite-set conclusion of Ascher–Braune–Turchet, arXiv:1901.02616v2, Theorem 1.1. -/
def ABTBound : Prop := ∃ B : ℕ, ∀ S : Set ℝ², S.Finite →
    (∀ T ⊆ S, T.ncard = S.ncard - 4 → ¬ Collinear ℝ T) →
    (∀ T ⊆ S, T.ncard = S.ncard - 3 → ¬ Cospherical T) →
    (S.Pairwise fun x y => dist x y ∈ Set.range Rat.cast) → S.ncard ≤ B

theorem transfer (h : ABTBound) : ¬ (∀ n : ℕ, n ≥ 4 → Erdos213For n) := by
  obtain ⟨B, hb⟩ := h
  intro hall
  obtain ⟨S, hf, hn, hl, hc, hd⟩ := hall (B + 7) (by omega)
  have main : S.ncard ≤ B := by
    apply hb S hf
    · intro T ht hcard hline
      obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ :=
        (Set.two_lt_ncard_iff (hf.subset ht)).mp (by omega)
      apply hl (ht hx) (ht hy) (ht hz) hxy hyz hxz
      exact hline.subset (by intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp; rcases hp with rfl | rfl | rfl <;> assumption)
    · intro T ht hcard hsphere
      obtain ⟨Q,hq,h4⟩ := Set.exists_subset_card_eq (show 4 ≤ T.ncard by omega)
      exact hc Q ⟨hq.trans ht, h4⟩ (hsphere.subset hq)
    · intro x hx y hy hxy
      obtain ⟨m,hm⟩ := hd hx hy hxy
      exact ⟨(m : ℚ), by simpa using hm⟩
  omega

#print axioms transfer
end Erdos213
