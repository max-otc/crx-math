module

public import Mathlib
public import AbcCond.Conjectures
public import AbcCond.FCDefs

@[expose] public section

/-!
# Erdős Problem 936 from the abc conjecture

The four formal-conjectures variants of Erdős Problem 936
(`FormalConjectures/ErdosProblems/936.lean`): each of `2 ^ n + 1`, `2 ^ n - 1`, `n ! + 1`,
`(n !) - 1` is powerful for only finitely many `n`.

Method (CrowdMath 2020, arXiv:2005.07321; Cushing–Pascoe 2016, arXiv:1611.01192): a nonzero
powerful `m` has `radical m ^ 2 ≤ m`. Apply abc with `ε = 1 / 2` to `1 + 2 ^ n = 2 ^ n + 1`,
`(2 ^ n - 1) + 1 = 2 ^ n`, `1 + n ! = n ! + 1`, `((n !) - 1) + 1 = n !`, with
`radical (2 ^ n) ≤ 2` and `radical (n !) ≤ n# ≤ 4 ^ n`. This bounds `c` by a constant
(powers of two) or by `K * 4096 ^ n` (factorials); `n !` outgrows the latter.
-/

open Filter Nat

namespace AbcCond.Erdos936

/-- formal-conjectures `Erdos936.EventuallyNotPowerful`, copied verbatim. -/
def EventuallyNotPowerful (a : ℕ → ℕ) : Prop := atTop.Eventually (fun n => ¬ (a n).Powerful)

/-- formal-conjectures `Erdos936.erdos_936.variants.two_pow_add_one`, copied verbatim. -/
def FC_two_pow_add_one : Prop := EventuallyNotPowerful (2 ^ · + 1)

/-- formal-conjectures `Erdos936.erdos_936.variants.two_pow_sub_one`, copied verbatim. -/
def FC_two_pow_sub_one : Prop := EventuallyNotPowerful (2 ^ · - 1)

/-- formal-conjectures `Erdos936.erdos_936.variants.factorial_add_one`, copied verbatim. -/
def FC_factorial_add_one : Prop := EventuallyNotPowerful (·! + 1)

/-- formal-conjectures `Erdos936.erdos_936.variants.factorial_sub_one`, copied verbatim. -/
def FC_factorial_sub_one : Prop := EventuallyNotPowerful (·! - 1)

/-- A nonzero powerful number is at least the square of its radical. -/
lemma radical_sq_le_of_powerful {m : ℕ} (hm : m ≠ 0) (hp : m.Powerful) : radical m ^ 2 ≤ m := by
  unfold radical
  rw [← Finset.prod_pow]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_le_prod (fun p hp' => ?_)
  have hpr := Nat.prime_of_mem_primeFactors hp'
  have h2 : 2 ≤ m.factorization p := (hpr.pow_dvd_iff_le_factorization hm).1 (hp p hp')
  simpa using Nat.pow_le_pow_right hpr.pos h2

lemma radical_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    radical (a * b) ≤ radical a * radical b := by
  classical
  unfold radical
  rw [Nat.primeFactors_mul ha hb]
  have h := Finset.prod_union_inter (s₁ := a.primeFactors) (s₂ := b.primeFactors) (f := id)
  have h1 : 0 < (a.primeFactors ∩ b.primeFactors).prod id :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos
  calc (a.primeFactors ∪ b.primeFactors).prod id
      ≤ (a.primeFactors ∪ b.primeFactors).prod id * (a.primeFactors ∩ b.primeFactors).prod id :=
        Nat.le_mul_of_pos_right _ h1
    _ = a.primeFactors.prod id * b.primeFactors.prod id := h

lemma radical_two_pow_le (n : ℕ) : radical (2 ^ n) ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [radical]
  · unfold radical
    rw [Nat.primeFactors_prime_pow hn.ne' Nat.prime_two]
    simp

lemma radical_factorial_le (n : ℕ) : radical n ! ≤ 4 ^ n := by
  unfold radical
  have hsub : (n !).primeFactors ⊆ (primorial n).primeFactors := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [Nat.mem_primeFactors]
    exact ⟨hpr, hpr.dvd_primorial_iff.2 (hpr.dvd_factorial.1 (Nat.dvd_of_mem_primeFactors hp)),
      primorial_ne_zero n⟩
  calc (n !).primeFactors.prod id ≤ primorial n :=
        Nat.le_of_dvd (primorial_pos n)
          ((Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _))
    _ ≤ 4 ^ n := primorial_le_four_pow n

lemma pairwise_of_coprime_add {a b c : ℕ} (hab : a.Coprime b) (habc : a + b = c) :
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
  have hac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.2 hab
  have hbc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.2 hab.symm
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | assumption
    | exact Nat.Coprime.symm (by assumption)

/-- abc with `ε = 1 / 2`: if `radical (a * b * c) ^ 2 ≤ M * c` then `c < K ^ 4 * M ^ 3`. -/
lemma abc_sq_bound (h : MasserOesterle) : ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    a.Coprime b → a + b = c → ∀ M : ℝ, ((radical (a * b * c) : ℕ) : ℝ) ^ 2 ≤ M * c →
    (c : ℝ) < K ^ 4 * M ^ 3 := by
  obtain ⟨K, hK⟩ := h (1 / 2) (by norm_num)
  refine ⟨K, fun a b c ha hb hc hab habc M hM => ?_⟩
  have hlt := hK a b c ha hb hc (pairwise_of_coprime_add hab habc) habc
  have hx1 : (1 : ℝ) ≤ (radical (a * b * c) : ℝ) := by exact_mod_cast one_le_radical
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hy0 : (0 : ℝ) < (radical (a * b * c) : ℝ) ^ ((1 : ℝ) + 1 / 2) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hy4 : ((radical (a * b * c) : ℝ) ^ ((1 : ℝ) + 1 / 2)) ^ 4 =
      ((radical (a * b * c) : ℝ) ^ 2) ^ 3 := by
    rw [← Real.rpow_mul_natCast (by linarith), ← pow_mul, ← Real.rpow_natCast]
    norm_num
  generalize (radical (a * b * c) : ℝ) ^ ((1 : ℝ) + 1 / 2) = y at hlt hy0 hy4
  generalize (radical (a * b * c) : ℝ) = x at hx1 hy4 hM
  have hK0 : 0 < K := by
    by_contra hK0
    replace hK0 := not_lt.1 hK0
    nlinarith
  have hMc : 0 < M * c := lt_of_lt_of_le (by positivity) hM
  have hc4 : (c : ℝ) ^ 4 < (K * y) ^ 4 := pow_lt_pow_left₀ hlt hc0.le (by norm_num)
  have hKy : (K * y) ^ 4 ≤ K ^ 4 * (M * c) ^ 3 := by
    rw [mul_pow, hy4]
    gcongr
  have h3 : (c : ℝ) ^ 3 * c < (c : ℝ) ^ 3 * (K ^ 4 * M ^ 3) := by
    have : (c : ℝ) ^ 4 < K ^ 4 * (M * c) ^ 3 := hc4.trans_le hKy
    nlinarith
  exact lt_of_mul_lt_mul_left h3 (by positivity)

lemma pow16_cube (n : ℕ) : ((16 : ℝ) ^ n) ^ 3 = 4096 ^ n := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

/-- abc implies `2 ^ n + 1` is powerful for only finitely many `n`. -/
theorem erdos_936_two_pow_add_one_of_abc (h : MasserOesterle) : FC_two_pow_add_one := by
  obtain ⟨K, hK⟩ := abc_sq_bound h
  unfold FC_two_pow_add_one EventuallyNotPowerful
  rw [Filter.eventually_atTop]
  refine ⟨⌈K ^ 4 * 4 ^ 3⌉₊, fun n hn hpow => ?_⟩
  simp only at hpow
  have hc0 : 2 ^ n + 1 ≠ 0 := Nat.succ_ne_zero _
  have hrad : radical (1 * 2 ^ n * (2 ^ n + 1)) ≤ 2 * radical (2 ^ n + 1) := by
    rw [one_mul]
    calc _ ≤ radical (2 ^ n) * radical (2 ^ n + 1) := radical_mul_le (by positivity) hc0
      _ ≤ 2 * radical (2 ^ n + 1) := Nat.mul_le_mul_right _ (radical_two_pow_le n)
  have hsq : radical (2 ^ n + 1) ^ 2 ≤ 2 ^ n + 1 := radical_sq_le_of_powerful hc0 hpow
  have hMn : radical (1 * 2 ^ n * (2 ^ n + 1)) ^ 2 ≤ 4 * (2 ^ n + 1) :=
    calc _ ≤ (2 * radical (2 ^ n + 1)) ^ 2 := Nat.pow_le_pow_left hrad 2
      _ = 4 * radical (2 ^ n + 1) ^ 2 := by ring
      _ ≤ 4 * (2 ^ n + 1) := Nat.mul_le_mul_left _ hsq
  have hM : ((radical (1 * 2 ^ n * (2 ^ n + 1)) : ℕ) : ℝ) ^ 2 ≤ 4 * ((2 ^ n + 1 : ℕ) : ℝ) := by
    exact_mod_cast hMn
  have hlt := hK 1 (2 ^ n) (2 ^ n + 1) one_pos (by positivity) (Nat.succ_pos _)
    (Nat.coprime_one_left _) (by ring) 4 hM
  have hn2 : n < 2 ^ n + 1 := (Nat.lt_two_pow_self).trans (Nat.lt_succ_self _)
  have hn2' : (n : ℝ) < ((2 ^ n + 1 : ℕ) : ℝ) := by exact_mod_cast hn2
  have hceil := Nat.le_ceil (K ^ 4 * 4 ^ 3)
  have hnn : (⌈K ^ 4 * 4 ^ 3⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- abc implies `2 ^ n - 1` is powerful for only finitely many `n`. -/
theorem erdos_936_two_pow_sub_one_of_abc (h : MasserOesterle) : FC_two_pow_sub_one := by
  obtain ⟨K, hK⟩ := abc_sq_bound h
  unfold FC_two_pow_sub_one EventuallyNotPowerful
  rw [Filter.eventually_atTop]
  refine ⟨⌈K ^ 4 * 4 ^ 3⌉₊ + 1, fun n hn hpow => ?_⟩
  simp only at hpow
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have ha0 : 2 ^ n - 1 ≠ 0 := Nat.sub_ne_zero_of_lt h2n
  have hrad : radical ((2 ^ n - 1) * 1 * 2 ^ n) ≤ radical (2 ^ n - 1) * 2 := by
    rw [mul_one]
    calc _ ≤ radical (2 ^ n - 1) * radical (2 ^ n) := radical_mul_le ha0 (by positivity)
      _ ≤ radical (2 ^ n - 1) * 2 := Nat.mul_le_mul_left _ (radical_two_pow_le n)
  have hsq : radical (2 ^ n - 1) ^ 2 ≤ 2 ^ n - 1 := radical_sq_le_of_powerful ha0 hpow
  have hMn : radical ((2 ^ n - 1) * 1 * 2 ^ n) ^ 2 ≤ 4 * 2 ^ n :=
    calc _ ≤ (radical (2 ^ n - 1) * 2) ^ 2 := Nat.pow_le_pow_left hrad 2
      _ = 4 * radical (2 ^ n - 1) ^ 2 := by ring
      _ ≤ 4 * 2 ^ n := Nat.mul_le_mul_left _ (hsq.trans (Nat.sub_le _ _))
  have hM : ((radical ((2 ^ n - 1) * 1 * 2 ^ n) : ℕ) : ℝ) ^ 2 ≤ 4 * ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast hMn
  have hlt := hK (2 ^ n - 1) 1 (2 ^ n) (Nat.pos_of_ne_zero ha0) one_pos (by positivity)
    (Nat.coprime_one_right _) (Nat.sub_add_cancel Nat.one_le_two_pow) 4 hM
  have hn2' : (n : ℝ) < ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
  have hceil := Nat.le_ceil (K ^ 4 * 4 ^ 3)
  have hnn : ((⌈K ^ 4 * 4 ^ 3⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at hnn
  linarith

/-- abc implies `n ! + 1` is powerful for only finitely many `n`. -/
theorem erdos_936_factorial_add_one_of_abc (h : MasserOesterle) : FC_factorial_add_one := by
  obtain ⟨K, hK⟩ := abc_sq_bound h
  unfold FC_factorial_add_one EventuallyNotPowerful
  filter_upwards [FloorSemiring.eventually_mul_pow_lt_factorial_sub (K ^ 4 : ℝ) 4096 0]
    with n hfac hpow
  simp only [Nat.sub_zero] at hfac hpow
  have hc0 : n ! + 1 ≠ 0 := by omega
  have hrad : radical (1 * n ! * (n ! + 1)) ≤ 4 ^ n * radical (n ! + 1) := by
    rw [one_mul]
    calc _ ≤ radical n ! * radical (n ! + 1) := radical_mul_le (Nat.factorial_ne_zero n) hc0
      _ ≤ 4 ^ n * radical (n ! + 1) := Nat.mul_le_mul_right _ (radical_factorial_le n)
  have hsq : radical (n ! + 1) ^ 2 ≤ n ! + 1 := radical_sq_le_of_powerful hc0 hpow
  have hMn : radical (1 * n ! * (n ! + 1)) ^ 2 ≤ 16 ^ n * (n ! + 1) :=
    calc _ ≤ (4 ^ n * radical (n ! + 1)) ^ 2 := Nat.pow_le_pow_left hrad 2
      _ = 16 ^ n * radical (n ! + 1) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
        norm_num
      _ ≤ 16 ^ n * (n ! + 1) := Nat.mul_le_mul_left _ hsq
  have hM : ((radical (1 * n ! * (n ! + 1)) : ℕ) : ℝ) ^ 2 ≤
      (16 : ℝ) ^ n * ((n ! + 1 : ℕ) : ℝ) := by
    exact_mod_cast hMn
  have hlt := hK 1 n ! (n ! + 1) one_pos (Nat.factorial_pos n) (by omega)
    (Nat.coprime_one_left _) (by ring) _ hM
  rw [pow16_cube] at hlt
  push_cast at hlt
  linarith

/-- abc implies `(n !) - 1` is powerful for only finitely many `n`. -/
theorem erdos_936_factorial_sub_one_of_abc (h : MasserOesterle) : FC_factorial_sub_one := by
  obtain ⟨K, hK⟩ := abc_sq_bound h
  unfold FC_factorial_sub_one EventuallyNotPowerful
  filter_upwards [FloorSemiring.eventually_mul_pow_lt_factorial_sub (K ^ 4 : ℝ) 4096 0,
    Filter.eventually_ge_atTop 2] with n hfac hn2 hpow
  simp only [Nat.sub_zero] at hfac hpow
  have h2f : 2 ≤ n ! := by
    calc 2 = 2 ! := rfl
      _ ≤ n ! := Nat.factorial_le hn2
  have ha0 : (n !) - 1 ≠ 0 := by omega
  have hrad : radical (((n !) - 1) * 1 * n !) ≤ radical ((n !) - 1) * 4 ^ n := by
    rw [mul_one]
    calc _ ≤ radical ((n !) - 1) * radical n ! := radical_mul_le ha0 (Nat.factorial_ne_zero n)
      _ ≤ radical ((n !) - 1) * 4 ^ n := Nat.mul_le_mul_left _ (radical_factorial_le n)
  have hsq : radical ((n !) - 1) ^ 2 ≤ (n !) - 1 := radical_sq_le_of_powerful ha0 hpow
  have hMn : radical (((n !) - 1) * 1 * n !) ^ 2 ≤ 16 ^ n * n ! :=
    calc _ ≤ (radical ((n !) - 1) * 4 ^ n) ^ 2 := Nat.pow_le_pow_left hrad 2
      _ = 16 ^ n * radical ((n !) - 1) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, mul_comm]
        norm_num
      _ ≤ 16 ^ n * n ! := Nat.mul_le_mul_left _ (hsq.trans (Nat.sub_le _ _))
  have hM : ((radical (((n !) - 1) * 1 * n !) : ℕ) : ℝ) ^ 2 ≤ (16 : ℝ) ^ n * ((n ! : ℕ) : ℝ) := by
    exact_mod_cast hMn
  have hlt := hK ((n !) - 1) 1 n ! (by omega) one_pos (Nat.factorial_pos n)
    (Nat.coprime_one_right _) (by omega) _ hM
  rw [pow16_cube] at hlt
  linarith

/-- Unconditional form from the released explicit abc statement. -/
theorem erdos_936_two_pow_add_one : FC_two_pow_add_one :=
  erdos_936_two_pow_add_one_of_abc
    (AbcCond.masserOesterle_of_statement AbcInequalityRationals.statement)

/-- Unconditional form from the released explicit abc statement. -/
theorem erdos_936_two_pow_sub_one : FC_two_pow_sub_one :=
  erdos_936_two_pow_sub_one_of_abc
    (AbcCond.masserOesterle_of_statement AbcInequalityRationals.statement)

/-- Unconditional form from the released explicit abc statement. -/
theorem erdos_936_factorial_add_one : FC_factorial_add_one :=
  erdos_936_factorial_add_one_of_abc
    (AbcCond.masserOesterle_of_statement AbcInequalityRationals.statement)

/-- Unconditional form from the released explicit abc statement. -/
theorem erdos_936_factorial_sub_one : FC_factorial_sub_one :=
  erdos_936_factorial_sub_one_of_abc
    (AbcCond.masserOesterle_of_statement AbcInequalityRationals.statement)

end AbcCond.Erdos936
