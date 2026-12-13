module

public import OAI.Combinatorics.EuclideanRamsey.Model
public import OAI.Combinatorics.SphericalRamsey.Model

/- FC 80b5e12, ErdosProblems/174. Apache-2.0.
   Copyright 2026 The Formal Conjectures Authors. Adapted definition. -/

@[expose] public section

namespace Erdos174

open OAI.EuclideanRamsey (Space FieldCriterion Ramsey)

def IsRamsey {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  A.Finite ∧ ∀ k : ℕ, 1 ≤ k → ∃ d : ℕ, ∀ c : EuclideanSpace ℝ (Fin d) → Fin k,
    ∃ p : A → EuclideanSpace ℝ (Fin d),
      Congruent (fun a : A ↦ (a : EuclideanSpace ℝ (Fin n))) p ∧ ∃ i, ∀ a, c (p a) = i

/-- The field criterion is tested in the affine span of a congruent representative. -/
def erdos_174.answer (n : ℕ) : Set (Set (EuclideanSpace ℝ (Fin n))) :=
  {A | A.Finite ∧ (A = ∅ ∨ ∃ s : ℕ, 0 < s ∧ ∃ e : Fin s ≃ A,
    s = 1 ∨ ∃ d : ℕ, 1 ≤ d ∧ ∃ b : Fin s → Space d,
      Function.Injective b ∧ OAI.EuclideanRamsey.Congruent (fun i => (e i).val) b ∧
      affineSpan ℝ (Set.range b) = ⊤ ∧ FieldCriterion b)}

def Classification : Prop := ∀ {s D : ℕ} (a : Fin s → Space D),
    0 < s → Function.Injective a →
    (Ramsey a ↔ s = 1 ∨ ∃ d : ℕ, 1 ≤ d ∧ ∃ b : Fin s → Space d,
      Function.Injective b ∧ OAI.EuclideanRamsey.Congruent a b ∧
      affineSpan ℝ (Set.range b) = ⊤ ∧ FieldCriterion b)

variable {n s : ℕ} {A : Set (Space n)}

/-- A copy in dimension zero has all distances zero and lifts to a constant copy. -/
theorem positive_dimension (h : IsRamsey A) : OAI.GrahamSpherical.EuclideanRamsey A := by
  intro k hk
  obtain ⟨d, hd⟩ := h.2 k hk
  by_cases hzero : d = 0
  · subst d
    obtain ⟨p, hp, _⟩ := hd (fun _ => ⟨0, hk⟩)
    refine ⟨1, by decide, fun c => ⟨fun _ => 0, isometry_iff_dist_eq.mpr ?_, c 0, fun _ => rfl⟩⟩
    intro x y
    have he : p x = p y := by
      ext i
      exact Fin.elim0 i
    change dist (0 : Space 1) 0 = dist x.val y.val
    rw [congruent_iff_dist_eq.mp hp x y, he, dist_self, dist_self]
  · refine ⟨d, Nat.pos_of_ne_zero hzero, fun c => ?_⟩
    obtain ⟨p, hp, hi⟩ := hd c
    exact ⟨p, isometry_iff_dist_eq.mpr (fun x y => (congruent_iff_dist_eq.mp hp x y).symm), hi⟩

theorem reindex (hA : A.Finite) (e : Fin s ≃ A) :
    IsRamsey A ↔ Ramsey (fun i => (e i).val) := by
  constructor
  · intro h k hk
    obtain ⟨d, hd, hc⟩ := positive_dimension h k (by omega)
    refine ⟨d, hd, fun c => ?_⟩
    obtain ⟨p, hp, j, hj⟩ := hc c
    exact ⟨p ∘ e, fun i l => hp.dist_eq (e i) (e l), j, fun i => hj (e i)⟩
  · intro h
    refine ⟨hA, fun k hk => ?_⟩
    by_cases h1 : k = 1
    · subst k
      exact ⟨n, fun c => ⟨Subtype.val, congruent_iff_dist_eq.mpr (fun _ _ => rfl),
        0, fun _ => Subsingleton.elim _ _⟩⟩
    obtain ⟨d, _, hc⟩ := h k (by omega)
    refine ⟨d, fun c => ?_⟩
    obtain ⟨b, hb, j, hj⟩ := hc c
    refine ⟨b ∘ e.symm, congruent_iff_dist_eq.mpr ?_, j, fun x => hj (e.symm x)⟩
    intro x y
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      (hb (e.symm x) (e.symm y)).symm

theorem transfer (hc : Classification) (n : ℕ) :
    {A : Set (EuclideanSpace ℝ (Fin n)) | IsRamsey A} = erdos_174.answer n := by
  ext A
  constructor
  · intro h
    change IsRamsey A at h
    refine ⟨h.1, ?_⟩
    rcases A.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · exact Or.inl he
    let := h.1.fintype
    let e := (Fintype.equivFin A).symm
    have hs : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
    exact Or.inr ⟨_, hs, e,
      (hc (fun i => (e i).val) hs (Subtype.val_injective.comp e.injective)).mp
        ((reindex h.1 e).mp h)⟩
  · rintro ⟨ha, he | ⟨s, hs, e, hb⟩⟩
    · subst A
      refine ⟨ha, fun k hk => ⟨n, fun c => ⟨Subtype.val,
        congruent_iff_dist_eq.mpr (fun _ _ => rfl), ⟨0, hk⟩, fun x => ?_⟩⟩⟩
      exact False.elim x.property
    · exact (reindex ha e).mpr
        ((hc (fun i => (e i).val) hs (Subtype.val_injective.comp e.injective)).mpr hb)

end Erdos174
