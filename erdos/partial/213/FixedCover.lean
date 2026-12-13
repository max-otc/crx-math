import SixPoint
import Normalize
import Mathlib.Tactic.LinearCombination

noncomputable section
open scoped ComplexConjugate
namespace Erdos213
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def point : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

/-- The finite normalized labels are 0, 1 and three free complex points. -/
def OnCover (u : Fin 3 → ℂ) : Prop :=
  Function.Injective u ∧ (∀ i, u i ≠ 0 ∧ u i ≠ 1) ∧
    (∀ i, ratNorm (u i) ∧ ratNorm (1 - u i)) ∧ ∀ i j, ratNorm (u i - u j)

def shape (t : Fin 6 → Plane) (i : Fin 3) : ℂ :=
  normalize (point (t 0)) (point (t 1)) (point (t 2)) (point (t (Fin.natAdd 3 i)))

theorem norm_pair {S : Set Plane} (hS : Admissible S) :
    ∀ u ∈ point '' S, ∀ v ∈ point '' S, ratNorm (u - v) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  by_cases h : x = y
  · subst y
    exact ⟨0, by simp⟩
  obtain ⟨n, hn⟩ := hS.2.2.2 hx hy h
  exact ⟨n, by rw [← dist_eq_norm, point.isometry.dist_eq, ← hn, Rat.cast_intCast]⟩

theorem lift_shape {S : Set Plane} (hS : Admissible S) (t : Fin 6 → Plane)
    (ht : ∀ i, t i ∈ S) (hinj : Function.Injective t) : OnCover (shape t) := by
  let z := fun i => point (t i)
  have hm (i) : z i ∈ point '' S := ⟨_, ht i, rfl⟩
  have hj : Function.Injective z := point.injective.comp hinj
  have hba := hj.ne (show (1 : Fin 6) ≠ 0 by decide)
  have hac := hj.ne (show (0 : Fin 6) ≠ 2 by decide)
  have hbc := hj.ne (show (1 : Fin 6) ≠ 2 by decide)
  have free (i : Fin 3) (k : Fin 6) (hk : k.val < 3) : z (Fin.natAdd 3 i) ≠ z k :=
    hj.ne (by intro eq; have ev : 3 + i.val = k.val := congrArg Fin.val eq; omega)
  have hn := normalize_injOn hba hac hbc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j he
    have e := hj (hn (free i 2 (by decide)) (free j 2 (by decide)) he)
    have ev : 3 + i.val = 3 + j.val := congrArg Fin.val e
    exact Fin.ext (Nat.add_left_cancel ev)
  · intro i
    constructor
    · intro he
      exact free i 0 (by decide) (hn (free i 2 (by decide)) hac
        (he.trans (normalize_zero (a := z 0) (b := z 1) (c := z 2)).symm))
    · intro he
      exact free i 1 (by decide) (hn (free i 2 (by decide)) hbc
        (he.trans (normalize_one hba hbc).symm))
  · intro i
    exact ⟨normalize_ratNorm (norm_pair hS) (hm 0) (hm 1) (hm 2) (hm _),
      one_sub_normalize_ratNorm (norm_pair hS) (hm 0) (hm 1) (hm 2)
        hba hbc (hm _) (free i 2 (by decide))⟩
  · intro i j
    exact normalize_pair (norm_pair hS) (hm 0) (hm 1) (hm 2) hba
      (hm _) (hm _) (free i 2 (by decide)) (free j 2 (by decide))

theorem square_norm {z : ℂ} (h : ratNorm z) : ∃ q : ℚ, z * conj z = (q : ℂ)^2 := by
  obtain ⟨q, hq⟩ := h
  exact ⟨q, by rw [Complex.mul_conj', hq]; norm_cast⟩

/-- Coordinates for the simultaneous exchange quotient. -/
theorem invariant_values {u : Fin 3 → ℂ} (hu : OnCover u) :
    (∀ i, ∃ q : ℚ, u i + conj (u i) = (q : ℂ)) ∧
    (∀ i j, ∃ q : ℚ, u i * conj (u j) + u j * conj (u i) = (q : ℂ)) := by
  constructor
  · intro i
    obtain ⟨a, ha⟩ := square_norm (hu.2.2.1 i).1
    obtain ⟨b, hb⟩ := square_norm (hu.2.2.1 i).2
    rw [map_sub, map_one] at hb
    refine ⟨1 + a^2 - b^2, ?_⟩
    push_cast
    linear_combination ha - hb
  · intro i j
    obtain ⟨a, ha⟩ := square_norm (hu.2.2.1 i).1
    obtain ⟨b, hb⟩ := square_norm (hu.2.2.1 j).1
    obtain ⟨c, hc⟩ := square_norm (hu.2.2.2 i j)
    rw [map_sub] at hc
    refine ⟨a^2 + b^2 - c^2, ?_⟩
    push_cast
    linear_combination ha + hb - hc

/-- The relation is now needed only on one fixed set of triples. -/
theorem transfer_fixed {F : Relation} {D : ℕ} (data : CoverData F D)
    (hF : NonzeroOn F Set.univ) (P : (Fin 3 → ℂ) → ℝ)
    (cover : ∀ u, OnCover u → P u = 0)
    (diag : ∀ t, ¬ Function.Injective t → F t = 0)
    (pull : ∀ t, Function.Injective t → P (shape t) = 0 → F t = 0) :
    ¬ (∀ n : ℕ, n ≥ 4 → Erdos213For n) := by
  apply no_arbitrary_size data hF
  intro S hS t ht
  by_cases h : Function.Injective t
  · exact pull t h (cover _ (lift_shape hS t ht h))
  · exact diag t h

#print axioms invariant_values
#print axioms transfer_fixed
end Erdos213
