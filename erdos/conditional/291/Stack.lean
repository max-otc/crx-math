module

public import Mathlib

@[expose] public section

noncomputable section
namespace Erdos291
open Finset

def width (p : Nat.Primes) : ℝ := (1 / (p : ℝ)) / 2

lemma wide (C : ℝ) : ∃ s : Finset Nat.Primes,
    (∀ p ∈ s, 2 < p.val) ∧ C < ∑ p ∈ s, width p := by
  classical
  by_contra! h
  apply Nat.Primes.not_summable_one_div
  apply summable_of_sum_le (c := 2*C + 1) (fun p => by positivity)
  intro u
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  have he : ∀ p ∈ u.erase q, 2 < p.val := by
    intro p hp
    have hne : p.val ≠ 2 := fun e => (mem_erase.mp hp).1 (Subtype.ext e)
    exact lt_of_le_of_ne p.property.two_le (Ne.symm hne)
  have hs := h (u.erase q) he
  simp only [width, ← Finset.sum_div] at hs
  by_cases hq : q ∈ u
  · rw [← Finset.sum_erase_add _ _ hq]
    have hq2 : (q : ℝ) = 2 := by norm_num [q]
    rw [hq2]
    linarith
  · rw [Finset.erase_eq_of_notMem hq] at hs
    linarith

lemma layout (s : Finset Nat.Primes) : ∃ b : Nat.Primes → ℝ,
    ∀ x : ℝ, 0 < x → x ≤ ∑ p ∈ s, width p →
      ∃ p ∈ s, b p ≤ x ∧ x ≤ b p + width p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, fun x hx h => False.elim (hx.not_ge (by simpa using h))⟩
  | @insert p s hp ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨Function.update b p (∑ q ∈ s, width q), ?_⟩
    intro x hx hu
    rw [Finset.sum_insert hp] at hu
    by_cases he : x ≤ ∑ q ∈ s, width q
    · obtain ⟨q, hq, h1, h2⟩ := hb x hx he
      have hn : q ≠ p := by rintro rfl; contradiction
      exact ⟨q, mem_insert_of_mem hq, by rw [Function.update_of_ne hn]; exact h1,
        by rw [Function.update_of_ne hn]; exact h2⟩
    · exact ⟨p, mem_insert_self _ _, by rw [Function.update_self]; linarith,
        by rw [Function.update_self]; linarith⟩

end Erdos291
