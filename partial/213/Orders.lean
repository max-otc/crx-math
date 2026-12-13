import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases

namespace Erdos213.Orders

/-- Pair order at one level of one residue tree. -/
def cost (s : ℕ) : ℤ := 8 * (s.choose 2 : ℤ)
def gain (s : ℕ) : ℤ := 20 * ((s : ℤ) - 1) - cost s

theorem cluster (s : ℕ) (lo : 2 ≤ s) (hi : s ≤ 4) : 12 ≤ gain s := by
  interval_cases s <;> decide

/-- A cross ratio and its partner have even total order. -/
def Parity {ι : Type} (d : ι → ι → ℤ) : Prop :=
  ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    (2 : ℤ) ∣ d i j + d k l - d i k - d j l

/-- The Möbius correction is a sum of one contribution per endpoint. -/
theorem parity_from_squares {ι : Type} {d : ι → ι → ℤ}
    (u : ι → ℤ) (h : ∀ i j, i ≠ j → (2 : ℤ) ∣ d i j - u i - u j) :
    Parity d := by
  intro i j k l hij hik _ _ hjl hkl
  have a := h i j hij
  have b := h k l hkl
  have c := h i k hik
  have e := h j l hjl
  omega

theorem no_single {ι : Type} {d : ι → ι → ℤ} (hp : Parity d)
    (C : Set ι) [DecidablePred (· ∈ C)] (hd : ∀ i j, i ≠ j → d i j = if i ∈ C ∧ j ∈ C then 1 else 0)
    {i j k l : ι} (hi : i ∈ C) (hj : j ∈ C) (hk : k ∉ C) (hl : l ∉ C)
    (hij : i ≠ j) (hkl : k ≠ l) : False := by
  have h := hp i j k l hij (fun e => hk (e ▸ hi)) (fun e => hl (e ▸ hi))
    (fun e => hk (e ▸ hj)) (fun e => hl (e ▸ hj)) hkl
  rw [hd i j hij, hd k l hkl, hd i k (fun e => hk (e ▸ hi)), hd j l (fun e => hl (e ▸ hj))] at h
  simp [hi, hj, hk, hl] at h

/-- Wedge lower bound for the order of Ω after the three possible inertia replacements. -/
def wedgeBound {ι : Type} (t : Finset ι) (s : ι → ℕ) (e : ℤ) : ℤ :=
  (∑ k ∈ t, ((s k : ℤ) - 1)) + 3 * (e - 1) - (if t.card = 0 ∧ e = 1 then 0 else 1)

theorem regular {ι : Type} (t : Finset ι) (s : ι → ℕ)
    (hs : ∀ k ∈ t, 2 ≤ s k ∧ s k ≤ 4) (hp : t.card ≠ 1)
    {e w : ℤ} (he : e = 1 ∨ e = 2) (hw : wedgeBound t s e ≤ w) :
    20 * (e - 1) + 2 * (t.card : ℤ) ≤ 20 * w - ∑ k ∈ t, cost (s k) := by
  have h : ∑ _k ∈ t, (12 : ℤ) ≤ ∑ k ∈ t, gain (s k) :=
    Finset.sum_le_sum fun k hk => cluster _ (hs k hk).1 (hs k hk).2
  simp only [gain, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul] at h
  unfold wedgeBound at hw
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hw
  split at hw <;> omega

#print axioms no_single
#print axioms regular
end Erdos213.Orders
