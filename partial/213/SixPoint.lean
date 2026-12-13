import Erdos213
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Erdos213

open EuclideanGeometry
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
abbrev Relation := (Fin 6 → Plane) → ℝ

def Admissible (S : Set Plane) : Prop :=
  S.Finite ∧ NonTrilinear S ∧
  (∀ Q : Set Plane, Q ⊆ S → Q.ncard = 4 → ¬ Cospherical Q) ∧
  S.Pairwise (fun p q => dist p q ∈ Set.range Int.cast)

def NonzeroOn (F : Relation) (A : Set Plane) : Prop :=
  ∃ t, (∀ i, t i ∈ A) ∧ F t ≠ 0

def Slice (F : Relation) (A : Set Plane) (p : Plane → ℝ) : Prop :=
  ∃ t, (∀ i, t i ∈ A) ∧ F t ≠ 0 ∧ ∃ i, p = fun x => F (Function.update t i x)

theorem extract_slice {F : Relation} {A S : Set Plane}
    (hs : S ⊆ A) (hA : NonzeroOn F A)
    (hz : ∀ t, (∀ i, t i ∈ S) → F t = 0) :
    ∃ p, Slice F A p ∧ ∀ x ∈ S, p x = 0 := by
  classical
  by_contra h
  have step (s : Finset (Fin 6)) :
      ∃ t, (∀ i, t i ∈ A) ∧ F t ≠ 0 ∧ ∀ i ∈ s, t i ∈ S := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨t, ht, hn⟩ := hA
      exact ⟨t, ht, hn, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨t, ht, hn, hts⟩ := ih
      have ex : ∃ x ∈ S, F (Function.update t i x) ≠ 0 := by
        by_contra! hzero
        exact h ⟨_, ⟨t, ht, hn, i, rfl⟩, hzero⟩
      obtain ⟨x, hx, hnew⟩ := ex
      refine ⟨_, ?_, hnew, ?_⟩
      · intro j
        by_cases hj : j = i
        · subst j
          simpa using hs hx
        · simpa [hj] using ht j
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · simpa using hx
        · have ne : j ≠ i := fun e => hi (e ▸ hj')
          simpa [ne] using hts j hj'
  obtain ⟨t, _, hn, ht⟩ := step Finset.univ
  exact hn (hz t (fun i => ht i (Finset.mem_univ _)))

/-- Separate the fixed relation from the real curve arguments. -/
structure CoverData (F : Relation) (D : ℕ) where
  curve : Set Plane → Prop
  degree : Set Plane → ℕ
  factor : ∀ p, Slice F Set.univ p → ∃ cs : Finset (Set Plane),
    (∀ C ∈ cs, curve C) ∧ (∑ C ∈ cs, degree C) ≤ D ∧
      ∀ x, p x = 0 → ∃ C ∈ cs, x ∈ C
  classify : ∀ C, curve C →
    (∀ S, Admissible S → (S ∩ C).ncard ≤ degree C * (D + 3)) ∨ NonzeroOn F C
  intersect : ∀ C, curve C → ∀ p, Slice F C p →
    ∀ T : Set Plane, T.Finite → T ⊆ C → (∀ x ∈ T, p x = 0) → T.ncard ≤ degree C * D

private theorem count_cover (S : Set Plane)
    (cs : Finset (Set Plane)) (weight : Set Plane → ℕ)
    (hc : ∀ C ∈ cs, (S ∩ C).ncard ≤ weight C) :
    {x ∈ S | ∃ C ∈ cs, x ∈ C}.ncard ≤ ∑ C ∈ cs, weight C := by
  classical
  induction cs using Finset.induction_on with
  | empty => simp
  | @insert C cs hC ih =>
    have he : {x ∈ S | ∃ A ∈ insert C cs, x ∈ A} =
        (S ∩ C) ∪ {x ∈ S | ∃ A ∈ cs, x ∈ A} := by
      ext x
      simp [and_or_left]
    rw [he, Finset.sum_insert hC]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add
      (hc C (Finset.mem_insert_self _ _))
      (ih fun A hA => hc A (Finset.mem_insert_of_mem hA)))

theorem six_bound {F : Relation} {D : ℕ} (data : CoverData F D)
    (hF : NonzeroOn F Set.univ) {S : Set Plane} (hS : Admissible S)
    (hz : ∀ t, (∀ i, t i ∈ S) → F t = 0) : S.ncard ≤ D * (D + 3) := by
  classical
  obtain ⟨p, hp, hzero⟩ := extract_slice (Set.subset_univ S) hF hz
  obtain ⟨cs, hc, hd, hcover⟩ := data.factor p hp
  have each : ∀ C ∈ cs, (S ∩ C).ncard ≤ data.degree C * (D + 3) := by
    intro C hC
    rcases data.classify C (hc C hC) with hsmall | hr
    · exact hsmall S hS
    obtain ⟨q, hq, hqz⟩ := extract_slice (Set.inter_subset_right (s := S) (t := C)) hr
      (fun t ht => hz t fun i => (ht i).1)
    exact (data.intersect C (hc C hC) q hq _ (hS.1.inter_of_left _) Set.inter_subset_right
      hqz).trans (Nat.mul_le_mul_left _ (by omega))
  have count := count_cover S cs (fun C => data.degree C * (D + 3)) each
  have he : {x ∈ S | ∃ C ∈ cs, x ∈ C} = S :=
    Set.ext fun x => ⟨fun h => h.1, fun hx => ⟨hx, hcover x (hzero x hx)⟩⟩
  rw [he, ← Finset.sum_mul] at count
  exact count.trans (Nat.mul_le_mul_right _ hd)

theorem no_arbitrary_size {F : Relation} {D : ℕ} (data : CoverData F D)
    (hF : NonzeroOn F Set.univ)
    (hz : ∀ S, Admissible S → ∀ t, (∀ i, t i ∈ S) → F t = 0) :
    ¬ (∀ n : ℕ, n ≥ 4 → Erdos213For n) := by
  intro hall
  obtain ⟨S, hf, hn, hl, hc, hd⟩ := hall (D * (D + 3) + 4) (by omega)
  have hS : Admissible S := ⟨hf, hl, fun Q hq hn' => hc Q ⟨hq, hn'⟩, hd⟩
  have := six_bound data hF hS (hz S hS)
  omega

#print axioms no_arbitrary_size
end Erdos213
