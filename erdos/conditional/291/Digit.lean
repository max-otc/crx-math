module

public import Mathlib

/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
Definitions L and a from FormalConjectures/ErdosProblems/291.lean.
-/

@[expose] public section

namespace Erdos291

def L (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).lcm (fun x ↦ x)

def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, L n / k

private lemma pair_sum (p : ℕ) (hp : p.Prime) (ho : 2 < p)
    (f : ℕ → ZMod p) (c : ZMod p)
    (hf : ∀ i ∈ Finset.Icc 1 (p - 1), (i : ZMod p) * f i = c) :
    ∑ i ∈ Finset.Icc 1 (p - 1), f i = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hmem : ∀ i ∈ Finset.Icc 1 (p - 1), p - i ∈ Finset.Icc 1 (p - 1) := by
    simp only [Finset.mem_Icc]
    omega
  refine Finset.sum_involution (fun i _ ↦ p - i) ?_ ?_ hmem ?_
  · intro i hi
    have hi' := Finset.mem_Icc.mp hi
    have hne : (i : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hi'.1 (by omega)
    have hj := hf (p - i) (hmem i hi)
    rw [Nat.cast_sub (by omega : i ≤ p), ZMod.natCast_self, zero_sub, neg_mul] at hj
    apply mul_left_cancel₀ hne
    rw [mul_add, hf i hi, ← hj, neg_add_cancel, mul_zero]
  · intro i hi _h
    have hi' := Finset.mem_Icc.mp hi
    have hodd := hp.eq_two_or_odd.resolve_left ho.ne'
    omega
  · intro i hi
    have hi' := Finset.mem_Icc.mp hi
    omega

/-- A leading digit p−1 with at least two digits forces cancellation modulo p. -/
theorem bad_digit (n p k : ℕ) (hp : p.Prime) (ho : 2 < p) (hk : 1 ≤ k)
    (hl : (p-1)*p^k ≤ n) (hu : n < p^(k+1)) : Nat.gcd (a n) (L n) > 1 := by
  let q := p ^ k
  have hq : 0 < q := pow_pos hp.pos _
  have hL : ∀ j ∈ Finset.Icc 1 n, j ∣ L n :=
    fun _ hj ↦ Finset.dvd_lcm (f := fun x : ℕ ↦ x) hj
  have hqL : q ∣ L n := hL q (Finset.mem_Icc.mpr
    ⟨hq, (Nat.le_mul_of_pos_left q (by omega : 0 < p - 1)).trans hl⟩)
  have hpL : p ∣ L n := (dvd_pow_self p (by omega : k ≠ 0)).trans hqL
  have hpos : 0 < L n := by
    rw [Nat.pos_iff_ne_zero, L, Finset.lcm_ne_zero_iff]
    exact fun _ hj ↦ Nat.ne_of_gt (Finset.mem_Icc.mp hj).1
  refine lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hpos)
    (Nat.dvd_gcd ?_ hpL))
  let s := Finset.Icc 1 (p - 1)
  have inside (i : ℕ) (hi : i ∈ s) : q * i ∈ Finset.Icc 1 n := by
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hq hi₁,
      (Nat.mul_le_mul_left q hi₂).trans ((Nat.mul_comm q (p - 1)).le.trans hl)⟩
  have hsub : s.image (fun i ↦ q * i) ⊆ Finset.Icc 1 n := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact inside i hi
  have hvanish (j : ℕ) (hj : j ∈ Finset.Icc 1 n)
      (hout : j ∉ s.image (fun i ↦ q * i)) : ((L n / j : ℕ) : ZMod p) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    by_contra h
    have hcop : q.Coprime (L n / j) := (hp.coprime_iff_not_dvd.mpr h).pow_left k
    have hd : q ∣ j * (L n / j) := by rw [Nat.mul_div_cancel' (hL j hj)]; exact hqL
    obtain ⟨i, rfl⟩ := hcop.dvd_of_dvd_mul_right hd
    apply hout
    refine Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · exact (Nat.mul_pos_iff_of_pos_left hq).mp (Finset.mem_Icc.mp hj).1
    · rw [pow_succ] at hu
      have hi : i < p := Nat.lt_of_mul_lt_mul_left ((Finset.mem_Icc.mp hj).2.trans_lt hu)
      omega
  rw [← ZMod.natCast_eq_zero_iff, a, Nat.cast_sum, ← Finset.sum_subset hsub hvanish,
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.mul_left_cancel hq h)]
  apply pair_sum p hp ho _ ((L n / q : ℕ) : ZMod p)
  intro i hi
  rw [← Nat.cast_mul]
  apply congrArg (fun x : ℕ ↦ (x : ZMod p))
  apply Nat.mul_left_cancel hq
  rw [← Nat.mul_assoc, Nat.mul_div_cancel' (hL _ (inside i hi)), Nat.mul_div_cancel' hqL]

end Erdos291

#print axioms Erdos291.bad_digit
