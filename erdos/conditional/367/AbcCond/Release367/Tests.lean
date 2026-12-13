import Mathlib

/-!
# Erdős Problem 367: definition unit tests

Small cases run against verbatim copies of the definitions in `Challenge.lean`. `B 2` keeps the
prime powers of exponent at least 2: four values, and the product of the statement at `n = 8`,
`k = 3`. The abc hypothesis: one triple meets every premise, so the hypothesis is not vacuous;
two triples break premises.
-/

namespace AbcCond.Release367.Tests

/-- `Erdos367.B` as in `Challenge.lean` (formal-conjectures text). -/
def B (r n : ℕ) : ℕ :=
  ∏ i ∈ n.factorization.support with r ≤ n.factorization i, i ^ n.factorization i

lemma factorization_12 : Nat.factorization 12 = Finsupp.single 2 2 + Finsupp.single 3 1 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]

lemma factorization_10 : Nat.factorization 10 = Finsupp.single 2 1 + Finsupp.single 5 1 := by
  rw [show (10 : ℕ) = 2 ^ 1 * 5 ^ 1 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.prime_two.factorization_pow, Nat.prime_five.factorization_pow]

/-- Must hold: `B 2 1 = 1` (empty product). -/
example : B 2 1 = 1 := by simp [B]

/-- Must hold: `B 2 8 = 8`, since `8 = 2 ^ 3`. -/
example : B 2 8 = 8 := by
  rw [B, show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.prime_two.factorization_pow]
  simp [Finset.filter_singleton]

/-- Must hold: `B 2 12 = 4`: the prime `3` divides `12` once and is dropped. -/
example : B 2 12 = 4 := by
  rw [B, factorization_12, Finsupp.support_add_eq (by simp)]
  simp [Finset.filter_insert, Finset.filter_singleton, Finsupp.single_apply]

/-- Must hold: `B 2 10 = 1`: `10` is squarefree. -/
example : B 2 10 = 1 := by
  rw [B, factorization_10, Finsupp.support_add_eq (by simp)]
  simp [Finset.filter_insert, Finset.filter_singleton, Finsupp.single_apply]

/-- Must hold: at `n = 8`, `k = 3` the product of the statement is `B 2 8 * B 2 9 * B 2 10 = 72`. -/
example : ∏ m ∈ Finset.Ico 8 (8 + 3), B 2 m = 72 := by
  have h8 : B 2 8 = 8 := by
    rw [B, show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.prime_two.factorization_pow]
    simp [Finset.filter_singleton]
  have h9 : B 2 9 = 9 := by
    rw [B, show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.prime_three.factorization_pow]
    simp [Finset.filter_singleton]
  have h10 : B 2 10 = 1 := by
    rw [B, factorization_10, Finsupp.support_add_eq (by simp)]
    simp [Finset.filter_insert, Finset.filter_singleton, Finsupp.single_apply]
  rw [show Finset.Ico 8 (8 + 3) = {8, 9, 10} by decide]
  simp [h8, h9, h10]

/-- The premises of the abc hypothesis `MasserOesterle` in `Challenge.lean`. -/
def Premises (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧ a + b = c

/-- Must hold: `(1, 8, 9)` meets every premise. -/
example : Premises 1 8 9 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  intro x hx y hy _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact absurd rfl ‹_› | norm_num

/-- Must fail: `(2, 4, 6)` is not pairwise coprime. -/
example : ¬ Premises 2 4 6 := by
  rintro ⟨-, -, -, h, -⟩
  have := h (by simp : (2 : ℕ) ∈ ({2, 4, 6} : Set ℕ)) (by simp) (by norm_num : (2 : ℕ) ≠ 4)
  norm_num at this

/-- Must fail: `(1, 8, 11)` breaks only `a + b = c`. -/
example : ¬ Premises 1 8 11 := by
  rintro ⟨-, -, -, -, h⟩
  norm_num at h

end AbcCond.Release367.Tests
