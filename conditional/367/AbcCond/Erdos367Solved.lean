/-
`exists_pell_bound` adapts `exists_pell` from Daniel Veljjanoski, `veljjanoski/erdos935-palomar`,
`Solution.lean`, commit 80decbdd1cca367db2185caf5e62acefc28a71d6 (1 November 2026). That work is
licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0),
distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND. Change: the
added bound `2 * x ≤ 6 ^ 3 ^ k`.
-/
module

public import Mathlib
public import AbcCond.Erdos367

@[expose] public section

/-!
# Erdős Problem 367: the solved parts (unconditional)

* `k_ge_three_lower_proof` (`erdos_367.variants.k_ge_three_lower`). Take the Pell solutions
  $x^2 = 8y^2 + 1$ obtained from $(3, 1)$ by cubing $x + y\sqrt 8$: then $3^{k+1} \mid x$ and
  $2x \leq 6^{3^k}$. For $n = x - 1$ we have $n(n+2) = 8y^2$, so no odd prime divides $n$ or
  $n + 2$ exactly once, and $n \leq 2 B_2(n)$, $n + 2 \leq 2 B_2(n+2)$. Also
  $B_2(n+1) \geq 3^{k+1} \geq \frac{3}{5}\log n$. Hence
  $B_2(n) B_2(n+1) B_2(n+2) \geq \frac18 n^2 \log n$.
* `parts_ii_proof` (`erdos_367.parts.ii`): the case $k = 3$ of the above, since $\log n \to \infty$.
* `k_le_two_proof` (`erdos_367.variants.k_le_two`): $B_2(m) \leq m$.
* `higher_full_parts_proof` (`erdos_367.variants.higher_full_parts`): the argument in the
  formal-conjectures docstring, $\varepsilon = 1/(2r)$, $x = 2^j + 1$, $n = x^r - 1$.
-/

open Asymptotics Filter

namespace AbcCond.Erdos367

/-! ### `r`-full parts -/

lemma Br_eq_prod (r n : ℕ) :
    B r n = (Finsupp.filter (fun i => r ≤ n.factorization i) n.factorization).prod (· ^ ·) := by
  classical
  unfold B
  rw [Finsupp.prod, Finsupp.support_filter]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finsupp.filter_apply, ite_eq_left (Finset.mem_filter.mp hi).2]

lemma Br_pos (r n : ℕ) : 0 < B r n := by
  unfold B
  exact Finset.prod_pos fun i hi => pow_pos (Nat.prime_of_mem_primeFactors
    (by rw [← Nat.support_factorization]; exact (Finset.mem_filter.mp hi).1)).pos _

lemma factorization_Br (r n p : ℕ) :
    (B r n).factorization p = if r ≤ n.factorization p then n.factorization p else 0 := by
  classical
  rw [Br_eq_prod, Nat.factorization_prod_pow_eq_self, Finsupp.filter_apply]
  intro q hq
  rw [Finsupp.support_filter] at hq
  exact Nat.prime_of_mem_primeFactors
    (by rw [← Nat.support_factorization]; exact (Finset.mem_filter.mp hq).1)

/-- An `r`-full divisor `d` of `N ≠ 0` is at most the `r`-full part of `N`. -/
lemma le_Br_of_dvd {r N d : ℕ} (hN : N ≠ 0) (hd : d ∣ N)
    (hfull : ∀ p, d.factorization p = 0 ∨ r ≤ d.factorization p) : d ≤ B r N := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hN hd
  have hle := (Nat.factorization_le_iff_dvd hd0 hN).2 hd
  refine Nat.le_of_dvd (Br_pos r N) ((Nat.factorization_le_iff_dvd hd0 (Br_pos r N).ne').1 ?_)
  rw [Finsupp.le_def] at hle ⊢
  intro p
  rw [factorization_Br]
  have h1 := hle p
  rcases hfull p with h | h
  · rw [h]; exact Nat.zero_le _
  · rw [ite_eq_left (h.trans h1)]; exact h1

lemma Br_le (r : ℕ) {n : ℕ} (hn : n ≠ 0) : B r n ≤ n := by
  refine Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
    ((Nat.factorization_le_iff_dvd (Br_pos r n).ne' hn).1 ?_)
  rw [Finsupp.le_def]
  intro p
  rw [factorization_Br]
  split_ifs <;> omega

/-- If no odd prime divides `m` exactly once, then `m ≤ 2 B₂(m)`. -/
lemma le_two_mul_B {m : ℕ} (hm : m ≠ 0) (h : ∀ p, p ≠ 2 → m.factorization p ≠ 1) :
    m ≤ 2 * B 2 m := by
  have h0 : 2 * B 2 m ≠ 0 := by have := Br_pos 2 m; omega
  refine Nat.le_of_dvd (Nat.pos_of_ne_zero h0) ((Nat.factorization_le_iff_dvd hm h0).1 ?_)
  rw [Finsupp.le_def]
  intro p
  rw [Nat.factorization_mul two_ne_zero (Br_pos 2 m).ne', Finsupp.add_apply, factorization_Br,
    Nat.prime_two.factorization, Finsupp.single_apply]
  by_cases hp : p = 2
  · subst hp
    split_ifs <;> omega
  · have := h p hp
    rw [ite_eq_right (Ne.symm hp)]
    split_ifs <;> omega

/-- If `a b = 8 y²` and every common prime factor of `a` and `b` is `2`, then no odd prime
divides `a` exactly once. -/
lemma factorization_ne_one_of_mul_eq {a b y p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a * b = 2 ^ 3 * y ^ 2) (hcop : ∀ q, q.Prime → q ∣ a → q ∣ b → q = 2)
    (hp : p ≠ 2) : a.factorization p ≠ 1 := by
  intro h1
  have hpr : p.Prime := by
    by_contra hnp
    rw [Nat.factorization_eq_zero_of_not_prime _ hnp] at h1
    exact absurd h1 (by norm_num)
  have hy : y ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, mul_zero] at hab
    rcases Nat.mul_eq_zero.1 hab with h | h
    exacts [ha h, hb h]
  have hf : (a * b).factorization p = (2 ^ 3 * y ^ 2).factorization p := by rw [hab]
  rw [Nat.factorization_mul ha hb, Nat.factorization_mul (by norm_num) (pow_ne_zero 2 hy),
    Nat.factorization_pow, Nat.factorization_pow, Nat.prime_two.factorization] at hf
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
    ite_eq_right (Ne.symm hp)] at hf
  have hbp : b.factorization p ≠ 0 := by omega
  exact hp (hcop p hpr (Nat.dvd_of_factorization_pos (by omega))
    (Nat.dvd_of_factorization_pos hbp))

/-! ### Pell solutions with a size bound -/

/-- Solutions of $x^2 = 8y^2 + 1$ with $3^{k+1} \mid x$, $y > k$ and $2x \leq 6^{3^k}$. -/
theorem exists_pell_bound (k : ℕ) :
    ∃ x y : ℕ, x ^ 2 = 8 * y ^ 2 + 1 ∧ 3 ^ (k + 1) ∣ x ∧ k < y ∧ 2 * x ≤ 6 ^ 3 ^ k := by
  induction k with
  | zero => exact ⟨3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  | succ k ih =>
    obtain ⟨x, y, h, hx, hy, hb⟩ := ih
    refine ⟨x * (x ^ 2 + 24 * y ^ 2), y * (3 * x ^ 2 + 8 * y ^ 2), ?_, ?_, ?_, ?_⟩
    · have hz : (x : ℤ) ^ 2 = 8 * (y : ℤ) ^ 2 + 1 := by exact_mod_cast h
      -- the norm of $(x + y\sqrt 8)^3$ is the cube of the norm of $x + y\sqrt 8$
      have : ((x : ℤ) * (x ^ 2 + 24 * y ^ 2)) ^ 2 =
          8 * ((y : ℤ) * (3 * x ^ 2 + 8 * y ^ 2)) ^ 2 + 1 := by
        linear_combination (((x : ℤ) ^ 2 - 8 * y ^ 2) ^ 2 + ((x : ℤ) ^ 2 - 8 * y ^ 2) + 1) * hz
      exact_mod_cast this
    · have h3 : 3 ∣ x := (dvd_pow_self 3 k.succ_ne_zero).trans hx
      rw [pow_succ]
      exact mul_dvd_mul hx
        (Nat.dvd_add (dvd_pow h3 two_ne_zero) (Dvd.dvd.mul_right (by norm_num) _))
    · have hy2 : 1 ≤ y ^ 2 := Nat.one_le_pow _ _ (by omega)
      have h8 : 8 ≤ 3 * x ^ 2 + 8 * y ^ 2 := by omega
      exact (by omega : k + 1 < y * 8).trans_le (Nat.mul_le_mul_left y h8)
    · have h24 : 24 * y ^ 2 ≤ 3 * x ^ 2 := by omega
      have hm := Nat.mul_le_mul_left x h24
      calc 2 * (x * (x ^ 2 + 24 * y ^ 2)) ≤ (2 * x) ^ 3 := by nlinarith
        _ ≤ (6 ^ 3 ^ k) ^ 3 := Nat.pow_le_pow_left hb 3
        _ = 6 ^ 3 ^ (k + 1) := by rw [← pow_mul, pow_succ]

/-! ### The solved parts -/

/-- formal-conjectures `erdos_367.variants.k_ge_three_lower`. -/
theorem k_ge_three_lower_proof :
    ∃ c > (0 : ℝ), ∃ᶠ (n : ℕ) in atTop,
      c * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ≤
        ((∏ m ∈ .Ico n (n + 3), B 2 m : ℕ) : ℝ) := by
  refine ⟨1 / 8, by norm_num, ?_⟩
  rw [frequently_atTop]
  intro N
  obtain ⟨x, y, h, hx, hy, hb⟩ := exists_pell_bound (N + 1)
  have hyx : y < x := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (by omega)
  obtain ⟨n, rfl⟩ : ∃ n, x = n + 1 := ⟨x - 1, by omega⟩
  have hn2 : n * (n + 2) = 2 ^ 3 * y ^ 2 := by nlinarith [h]
  refine ⟨n, by omega, ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hcop : ∀ q, q.Prime → q ∣ n → q ∣ n + 2 → q = 2 := fun q hq h1 h2 =>
    (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 ((Nat.dvd_add_right h1).1 h2)
  have hB0 : n ≤ 2 * B 2 n := le_two_mul_B hn0 fun p hp =>
    factorization_ne_one_of_mul_eq hn0 (by omega) hn2 hcop hp
  have hB2 : n + 2 ≤ 2 * B 2 (n + 2) := le_two_mul_B (by omega) fun p hp =>
    factorization_ne_one_of_mul_eq (by omega) hn0 (by rw [mul_comm]; exact hn2)
      (fun q hq h1 h2 => hcop q hq h2 h1) hp
  have hB1 : 3 ^ (N + 1 + 1) ≤ B 2 (n + 1) := le_Br_of_dvd (by omega) hx fun p => by
    rw [Nat.factorization_pow, Nat.prime_three.factorization]
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    split_ifs <;> omega
  have hprod : ∏ m ∈ Finset.Ico n (n + 3), B 2 m = B 2 n * B 2 (n + 1) * B 2 (n + 2) := by
    rw [Finset.prod_Ico_eq_prod_range, show n + 3 - n = 3 by omega]
    simp [Finset.prod_range_succ]
  have hpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hlog : Real.log n ≤ 5 * 3 ^ (N + 1) := by
    have hn6 : (n : ℝ) ≤ 6 ^ 3 ^ (N + 1) := by exact_mod_cast (by omega : n ≤ 6 ^ 3 ^ (N + 1))
    calc Real.log n ≤ Real.log (6 ^ 3 ^ (N + 1)) := Real.log_le_log hpos hn6
      _ = ((3 ^ (N + 1) : ℕ) : ℝ) * Real.log 6 := by rw [Real.log_pow]
      _ ≤ ((3 ^ (N + 1) : ℕ) : ℝ) * 5 := by
          gcongr
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)]
      _ = 5 * 3 ^ (N + 1) := by push_cast; ring
  have ha : (n : ℝ) ≤ 2 * B 2 n := by exact_mod_cast hB0
  have hc : (n : ℝ) ≤ 2 * B 2 (n + 2) := by exact_mod_cast (by omega : n ≤ 2 * B 2 (n + 2))
  have hb' : (3 : ℝ) * 3 ^ (N + 1) ≤ B 2 (n + 1) := by
    have : 3 * 3 ^ (N + 1) ≤ B 2 (n + 1) := by rw [← pow_succ']; exact hB1
    exact_mod_cast this
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have habc : (0 : ℝ) ≤ B 2 n * B 2 (n + 1) * B 2 (n + 2) := by positivity
  rw [hprod]
  push_cast
  calc 1 / 8 * ((n : ℝ) ^ 2 * Real.log n) ≤ 1 / 8 * ((n : ℝ) ^ 2 * (5 * 3 ^ (N + 1))) := by
        gcongr
    _ = 5 / 24 * ((n : ℝ) * n) * (3 * 3 ^ (N + 1)) := by ring
    _ ≤ 5 / 24 * ((2 * B 2 n) * (2 * B 2 (n + 2))) * B 2 (n + 1) := by gcongr
    _ ≤ (B 2 n : ℝ) * B 2 (n + 1) * B 2 (n + 2) := by nlinarith

/-- formal-conjectures `erdos_367.parts.ii`. -/
theorem parts_ii_proof : ¬ ∀ k : ℕ, 1 ≤ k →
    (fun n ↦ ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ)) =O[atTop]
      fun n ↦ (n : ℝ) ^ (2 : ℝ) := by
  intro h
  obtain ⟨C, hC⟩ := (h 3 (by norm_num)).bound
  obtain ⟨c, hc, hfreq⟩ := k_ge_three_lower_proof
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hP, ⟨hA, hB⟩, hD⟩ := (hfreq.and_eventually
    ((hC.and (hlog.eventually_gt_atTop (C / c))).and (eventually_ge_atTop 1))).exists
  simp only [Real.norm_eq_abs, Nat.abs_cast, Real.rpow_two, abs_pow] at hA
  have hn : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hD
    positivity
  have h1 : c * Real.log n * (n : ℝ) ^ 2 ≤ C * (n : ℝ) ^ 2 := by
    have := hP.trans hA
    linarith
  have h2 := le_of_mul_le_mul_right h1 hn
  have h3 := (div_lt_iff₀ hc).1 hB
  linarith

/-- formal-conjectures `erdos_367.variants.k_le_two`. -/
theorem k_le_two_proof : ∀ k : ℕ, k ≤ 2 →
    (fun n ↦ ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ)) =O[atTop]
      fun n ↦ (n : ℝ) ^ (2 : ℝ) := by
  intro k hk
  refine IsBigO.of_bound 4 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hle : ∏ m ∈ Finset.Ico n (n + k), B 2 m ≤ (n + 1) ^ 2 := by
    calc ∏ m ∈ Finset.Ico n (n + k), B 2 m ≤ ∏ m ∈ Finset.Ico n (n + k), (n + 1) :=
          Finset.prod_le_prod fun m hm => by
            rw [Finset.mem_Ico] at hm
            exact (Br_le 2 (by omega)).trans (by omega)
      _ = (n + 1) ^ k := by rw [Finset.prod_const, Nat.card_Ico]; congr 1; omega
      _ ≤ (n + 1) ^ 2 := Nat.pow_le_pow_right (by omega) hk
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [Real.norm_eq_abs, Nat.abs_cast, Real.rpow_two, abs_pow]
  calc ((∏ m ∈ Finset.Ico n (n + k), B 2 m : ℕ) : ℝ) ≤ ((n + 1) ^ 2 : ℕ) := by exact_mod_cast hle
    _ = ((n : ℝ) + 1) ^ 2 := by push_cast; ring
    _ ≤ 4 * (n : ℝ) ^ 2 := by nlinarith

/-- For `r ≥ 3`, `k ≥ 2`: the ratio with `ε = 1/(2r)` exceeds every `M` infinitely often. -/
lemma frequently_lower (r k : ℕ) (hr : 3 ≤ r) (hk : 2 ≤ k) (M : ℝ) :
    ∃ᶠ n : ℕ in atTop,
      M ≤ ((∏ m ∈ .Ico n (n + k), B r m : ℕ) : ℝ) / (n : ℝ) ^ (1 + 1 / (2 * (r : ℝ))) := by
  rw [frequently_atTop]
  intro N
  set L : ℝ := max M 1 with hL
  have hL0 : 0 < L := lt_max_of_lt_right one_pos
  set j : ℕ := N + r + ⌈4 * L ^ 2⌉₊ with hj
  set x : ℕ := 2 ^ j + 1 with hx
  have hjlt : j < 2 ^ j := Nat.lt_two_pow_self
  have hxr : x ≤ x ^ r := Nat.le_self_pow (by omega) x
  set n : ℕ := x ^ r - 1 with hn
  have hn1 : n + 1 = x ^ r := by omega
  refine ⟨n, by omega, ?_⟩
  have hxmod : x ≡ 1 [MOD 2 ^ j] := Nat.add_mod_left _ _
  have hdvd : 2 ^ j ∣ n := by
    have := (hxmod.pow r).symm
    rw [one_pow] at this
    exact (Nat.modEq_iff_dvd' (by omega)).1 this
  have hn0 : n ≠ 0 := by omega
  have hBn : 2 ^ j ≤ B r n := le_Br_of_dvd hn0 hdvd fun p => by
    rw [Nat.factorization_pow, Nat.prime_two.factorization]
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    split_ifs <;> omega
  have hBn1 : x ^ r ≤ B r (n + 1) := by
    rw [hn1]
    refine le_Br_of_dvd (by positivity) dvd_rfl fun p => ?_
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    rcases Nat.eq_zero_or_pos (x.factorization p) with h | h
    · left; rw [h, mul_zero]
    · right; exact Nat.le_mul_of_pos_right r h
  have hP : 2 ^ j * x ^ r ≤ ∏ m ∈ Finset.Ico n (n + k), B r m := by
    have hsub : ({n, n + 1} : Finset ℕ) ⊆ Finset.Ico n (n + k) := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rw [Finset.mem_Ico]
      omega
    calc 2 ^ j * x ^ r ≤ B r n * B r (n + 1) := Nat.mul_le_mul hBn hBn1
      _ = ∏ m ∈ ({n, n + 1} : Finset ℕ), B r m := (Finset.prod_pair (by omega)).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hsub fun i _ _ => Br_pos r i
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hX : (x : ℝ) = 2 ^ j + 1 := by simp [hx]
  have hXpos : (0 : ℝ) < x := by positivity
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hnle : (n : ℝ) ≤ (x : ℝ) ^ r := by exact_mod_cast (by omega : n ≤ x ^ r)
  have hD : (n : ℝ) ^ (1 + 1 / (2 * (r : ℝ))) ≤ (x : ℝ) ^ r * Real.sqrt x := by
    calc (n : ℝ) ^ (1 + 1 / (2 * (r : ℝ))) ≤ ((x : ℝ) ^ r) ^ (1 + 1 / (2 * (r : ℝ))) :=
          Real.rpow_le_rpow hnpos.le hnle (by positivity)
      _ = (x : ℝ) ^ ((r : ℝ) * (1 + 1 / (2 * (r : ℝ)))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
      _ = (x : ℝ) ^ ((r : ℝ) + 1 / 2) := by
          congr 1
          field_simp
      _ = (x : ℝ) ^ r * Real.sqrt x := by
          rw [Real.rpow_add hXpos, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hsqrt : 2 * L ≤ Real.sqrt x := by
    have h4 : (2 * L) ^ 2 ≤ (x : ℝ) := by
      have hc : 4 * L ^ 2 ≤ (⌈4 * L ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have hjx : (j : ℝ) < x := by exact_mod_cast (by omega : j < x)
      have hjc : (⌈4 * L ^ 2⌉₊ : ℝ) ≤ j := by exact_mod_cast (by omega : ⌈4 * L ^ 2⌉₊ ≤ j)
      nlinarith
    calc 2 * L = Real.sqrt ((2 * L) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt h4
  have hPr : (2 : ℝ) ^ j * (x : ℝ) ^ r ≤ ((∏ m ∈ Finset.Ico n (n + k), B r m : ℕ) : ℝ) := by
    exact_mod_cast hP
  have hDpos : (0 : ℝ) < (n : ℝ) ^ (1 + 1 / (2 * (r : ℝ))) := Real.rpow_pos_of_pos hnpos _
  have h2j : (x : ℝ) / 2 ≤ 2 ^ j := by
    rw [hX]
    have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    linarith
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hXpos.le
  refine (le_max_left M 1).trans ?_
  rw [le_div_iff₀ hDpos]
  calc L * (n : ℝ) ^ (1 + 1 / (2 * (r : ℝ))) ≤ L * ((x : ℝ) ^ r * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left hD hL0.le
    _ = (x : ℝ) ^ r * (L * Real.sqrt x) := by ring
    _ ≤ (x : ℝ) ^ r * (x / 2) := by
        gcongr
        nlinarith [mul_le_mul_of_nonneg_right hsqrt hs0]
    _ ≤ (x : ℝ) ^ r * 2 ^ j := by gcongr
    _ = 2 ^ j * (x : ℝ) ^ r := by ring
    _ ≤ _ := hPr

/-- formal-conjectures `erdos_367.variants.higher_full_parts`. -/
theorem higher_full_parts_proof :
    ∀ r k : ℕ, 3 ≤ r → 2 ≤ k → ∃ ε : ℝ, 0 < ε ∧
      atTop.limsup (fun n ↦
        ((∏ m ∈ .Ico n (n + k), B r m : ℕ) / (n : ℝ) ^ (1 + ε) |>.toEReal)) = ⊤ := by
  intro r k hr hk
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  refine ⟨1 / (2 * (r : ℝ)), by positivity, ?_⟩
  rw [EReal.eq_top_iff_forall_lt]
  intro b
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (lt_add_one b)) (le_limsup_of_frequently_le ?_)
  exact (frequently_lower r k hr hk (b + 1)).mono fun n hn => EReal.coe_le_coe_iff.2 hn

end AbcCond.Erdos367
