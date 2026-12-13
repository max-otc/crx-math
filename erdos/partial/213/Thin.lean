import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

namespace Erdos213
open Module
variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]

def Common (ev : X → V →ₗ[K] K) (S : Finset X) : Prop :=
  ∀ f g : V, (∃ x ∈ S, ev x f ≠ 0) → (∃ y ∈ S, ev y g ≠ 0) →
    ∃ z ∈ S, ev z f ≠ 0 ∧ ev z g ≠ 0

def vanish (ev : X → V →ₗ[K] K) (S : Finset X) : Submodule K V where
  carrier := {f | ∀ x ∈ S, ev x f = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg x hx
    simp [map_add, hf x hx, hg x hx]
  smul_mem' := by
    intro a f hf x hx
    simp [hf x hx]

theorem thin [FiniteDimensional K V] (ev : X → V →ₗ[K] K) (S : Finset X) :
    ∃ T ⊆ S, S.card ≤ T.card * 2 ^ finrank K V ∧ Common ev T := by
  classical
  suffices step : ∀ n : ℕ, ∀ U : Finset X, finrank K V ≤ finrank K (vanish ev U) + n →
      ∃ T ⊆ U, U.card ≤ T.card * 2 ^ n ∧ Common ev T from
    step _ S (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hu
    by_cases hc : Common ev U
    · exact ⟨U, Finset.Subset.refl _, Nat.le_mul_of_pos_right _ (by positivity), hc⟩
    unfold Common at hc
    push Not at hc
    obtain ⟨f, g, hf, hg, he⟩ := hc
    let Z (p : V) := U.filter fun x => ev x p = 0
    have cover : U ⊆ Z f ∪ Z g := by
      intro x hx
      by_cases h : ev x f = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, he x hx h⟩)
    have sum := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    have pick : ∃ p, (∃ x ∈ U, ev x p ≠ 0) ∧ U.card ≤ 2 * (Z p).card := by
      by_cases h : U.card ≤ 2 * (Z f).card
      · exact ⟨f,hf,h⟩
      · exact ⟨g,hg,by omega⟩
    obtain ⟨p, ⟨x,hx,hp⟩, hcard⟩ := pick
    have hs : Z p ⊆ U := Finset.filter_subset _ _
    have hlt : vanish ev U < vanish ev (Z p) := by
      refine lt_of_le_not_ge (fun q hq y hy => hq y (hs hy)) ?_
      intro h
      exact hp (h (show p ∈ vanish ev (Z p) from fun y hy => (Finset.mem_filter.mp hy).2) x hx)
    have gain := Submodule.finrank_lt_finrank_of_lt hlt
    have cap := (vanish ev (Z p)).finrank_le
    have pos : 0 < n := by omega
    obtain ⟨T,hT,hb,ht⟩ := ih (n-1) (by omega) (Z p) (by omega)
    refine ⟨T,hT.trans hs,hcard.trans ?_,ht⟩
    calc
      _ ≤ 2 * (T.card * 2 ^ (n-1)) := Nat.mul_le_mul_left _ hb
      _ = T.card * 2 ^ n := by
        conv => rhs; rw [← Nat.sub_add_cancel pos, pow_succ]
        ring

#print axioms thin
end Erdos213
