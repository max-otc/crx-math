module

public import Defs

/-
Erdős Problem 20 derived from the fixed-base Erdős–Rado sunflower theorem in openai/math (0a7d702).
-/

@[expose] public section

open scoped Classical

namespace Erdos20

/-- The statement of `OAI.Combinatorics.Sunflower.erdosRadoSunflower` (universe `0`). -/
def FixedBase : Prop := ∀ (r : ℕ), 3 ≤ r →
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ) (α : Type) (F : Finset (Finset α)),
      (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset α,
        ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K

/-- Transfer of `erdos_20` from `FixedBase`. -/
theorem transfer (h : FixedBase) :
    ∃ (c : ℕ → ℕ), ∀ n k, n > 0 → f n k < (c k) ^ n := by
  choose C _ hC using fun k => h (max k 3) (le_max_right _ _)
  refine ⟨fun k => C k + 2, fun n k hn => ?_⟩
  have h1 : C k ^ n < (C k + 1) ^ n := Nat.pow_lt_pow_left (by omega) hn.ne'
  have h2 : (C k + 1) ^ n < (C k + 2) ^ n := Nat.pow_lt_pow_left (by omega) hn.ne'
  refine lt_of_le_of_lt (b := C k ^ n + 1) ?_ (lt_of_le_of_lt h1 h2)
  apply Nat.sInf_le
  intro α F hF
  let j : Finset α → Set α := fun A => ↑A
  have inj : Function.Injective j := Finset.coe_injective
  have hf : F.Finite := Set.finite_of_ncard_ne_zero (by have := hF.2; omega)
  have hr : F ⊆ Set.range j := by
    intro A ha
    have ha' : A.Finite := Set.finite_of_ncard_ne_zero (by rw [hF.1 A ha]; omega)
    exact ⟨ha'.toFinset, ha'.coe_toFinset⟩
  have hp := hf.preimage inj.injOn
  let D := hp.toFinset
  have hc : D.card = F.ncard :=
    (Set.ncard_eq_toFinset_card _ hp).symm.trans
      (Set.ncard_preimage_of_injective_subset_range inj hr)
  have mem : ∀ A ∈ D, j A ∈ F := fun A ha => hp.mem_toFinset.mp ha
  obtain ⟨G, hg, hcard, K, hk⟩ := hC k n α D
    (fun A ha => by simpa [j] using hF.1 _ (mem A ha)) (by rw [hc]; exact hF.2)
  obtain ⟨S, hs, hsize⟩ := Finset.exists_subset_card_eq
    (show k ≤ G.card by rw [hcard]; exact le_max_left _ _)
  refine ⟨j '' (S : Set (Finset α)), ?_, ?_, (K : Set α), ?_⟩
  · rintro _ ⟨A, ha, rfl⟩
    exact mem A (hg (hs ha))
  · rw [Set.ncard_image_of_injective _ inj, Set.ncard_coe_finset, hsize]
  · rintro _ ⟨A, ha, rfl⟩ _ ⟨B, hb, rfl⟩ hab
    rw [← hk A (hs ha) B (hs hb) (fun e => hab (congrArg j e))]
    exact (Finset.coe_inter A B).symm

end Erdos20
