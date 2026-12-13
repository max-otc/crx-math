module

public import Mathlib
public import AbcCond.Conjectures

@[expose] public section

/-!
# Erdős Problem 935, parts i and iii, from the abc conjecture

Statements: formal-conjectures `ErdosProblems/935.lean` (`erdos_935.parts.i`,
`erdos_935.parts.iii`), copied verbatim as `FC_parts_i`, `FC_parts_iii`, with the helper
`Erdos367.B` copied verbatim from `ErdosProblems/367.lean`.

Route (Shorey–Tijdeman, arXiv:1612.05438, Lemma 8.1); the result is de Weger–van de Woestijne,
Acta Arith. 90 (1999), Prop. 3.3. For `ℓ = k + 1` put
`P₊ = ∏_{i even} (X + i)^(ℓ choose i)` and `P₋ = ∏_{i odd} (X + i)^(ℓ choose i)`, built by the
Pascal recursion `P₊' = P₊ · P₋(X+1)`, `P₋' = P₋ · P₊(X+1)`. Both have degree `2^k`, and
`deg (P₋ - P₊) ≤ 2^k - ℓ`. One abc application to `P₊(n), P₋(n)` (no gcd bound needed: the gcd
cancels) gives `rad (n ⋯ (n+ℓ)) ≫ n^(ℓ-ε)` (`radical_consecutive_lower`). With
`Q₂(N) · rad(N)^2 ≤ N^2` this gives `Q₂ ≪ n^(2+ε)` (`powerful_part_consecutive_upper`),
hence part i; part iii follows from part i.
-/

open Filter Polynomial

namespace AbcCond

namespace Erdos367

/-- `Erdos367.B`, copied verbatim from formal-conjectures (`ErdosProblems/367.lean`):
`B r n` is the `r`-full part of `n`. -/
def B (r n : ℕ) : ℕ :=
  ∏ i ∈ n.factorization.support with r ≤ n.factorization i, i ^ n.factorization i

end Erdos367

namespace Erdos935

/-- formal-conjectures `Erdos935.erdos_935.parts.i`, copied verbatim. -/
def FC_parts_i : Prop :=
    ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
      ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε)

/-- formal-conjectures `Erdos935.erdos_935.parts.iii`, copied verbatim. -/
def FC_parts_iii : Prop :=
    ∀ ℓ : ℕ, 2 ≤ ℓ → Tendsto
      (fun n : ℕ ↦ ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1))
      atTop (nhds 0)

/-! ### Radical and powerful part -/

lemma radical_zero : radical 0 = 1 := by simp [radical]

lemma radical_le_self {n : ℕ} (hn : n ≠ 0) : radical n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

lemma radical_mono {m n : ℕ} (h : m.primeFactors ⊆ n.primeFactors) : radical m ≤ radical n :=
  Finset.prod_le_prod_of_subset_of_one_le h
    (fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le)

lemma radical_mul_le (a b : ℕ) : radical (a * b) ≤ radical a * radical b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_mul, radical_zero, one_mul]; exact one_le_radical
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [mul_zero, radical_zero, mul_one]; exact one_le_radical
  have h1 : 0 < ∏ x ∈ a.primeFactors ∩ b.primeFactors, id x :=
    Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_inter_left hp)).pos
  calc radical (a * b) = ∏ x ∈ a.primeFactors ∪ b.primeFactors, id x := by
        rw [radical, Nat.primeFactors_mul ha.ne' hb.ne']
    _ ≤ (∏ x ∈ a.primeFactors ∪ b.primeFactors, id x) *
          ∏ x ∈ a.primeFactors ∩ b.primeFactors, id x := Nat.le_mul_of_pos_right _ h1
    _ = radical a * radical b := Finset.prod_union_inter

/-- `Q₂(N) · rad(N)^2 ≤ N^2`. -/
lemma B_two_mul_radical_sq_le {N : ℕ} (hN : N ≠ 0) :
    Erdos367.B 2 N * radical N ^ 2 ≤ N ^ 2 := by
  classical
  have hN' := Nat.prod_factorization_pow_eq_self hN
  simp only [Finsupp.prod, Nat.support_factorization] at hN'
  unfold Erdos367.B radical
  rw [Nat.support_factorization, Finset.prod_filter]
  conv_rhs => rw [← hN']
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  intro p hp
  have hp1 : N.factorization p ≠ 0 := by
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp
  have hpp : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
  split_ifs with h2
  · rw [sq (p ^ _)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpp h2)
  · have h1 : N.factorization p = 1 := by omega
    rw [h1]; simp

/-! ### abc for a pair at a given distance -/

/-- abc without coprimality: for `0 < u < v`, `v < K (rad(uv) (v - u))^(1+δ)`. -/
theorem abc_gap (h : MasserOesterle) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ u v : ℕ, 0 < u → u < v →
      (v : ℝ) < K * ((radical (u * v) : ℝ) * ((v - u : ℕ) : ℝ)) ^ (1 + δ) := by
  obtain ⟨K, hK⟩ := h δ hδ
  refine ⟨max K 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro u v hu huv
  obtain ⟨u', v', hcop, hu', hv'⟩ := Nat.exists_coprime u v
  obtain ⟨g, hgdef⟩ : ∃ g, g = Nat.gcd u v := ⟨_, rfl⟩
  rw [← hgdef] at hu' hv'
  have hg : 0 < g := hgdef ▸ Nat.gcd_pos_of_pos_left v hu
  have hu'pos : 0 < u' := by
    rcases Nat.eq_zero_or_pos u' with h0 | h0
    · rw [h0, zero_mul] at hu'; omega
    · exact h0
  have huv' : u' < v' := by
    rw [hu', hv'] at huv; exact Nat.lt_of_mul_lt_mul_right huv
  obtain ⟨w', hw'⟩ : ∃ w', v' = u' + w' := ⟨v' - u', by omega⟩
  have hw'pos : 0 < w' := by omega
  have hc1 : Nat.Coprime u' w' := by
    rw [hw'] at hcop; exact Nat.coprime_self_add_right.mp hcop
  have hc2 : Nat.Coprime w' v' := by
    rw [hw']; exact Nat.coprime_add_self_right.mpr hc1.symm
  have hc3 : Nat.Coprime u' v' := hcop
  have hpair : ({u', w', v'} : Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy
      | assumption
      | exact Nat.Coprime.symm ‹_›
  have habc := hK u' w' v' hu'pos hw'pos (by omega) hpair hw'.symm
  have huv0 : u * v ≠ 0 := Nat.mul_ne_zero hu.ne' (by omega)
  have hdvd : u' * v' ∣ u * v := ⟨g * g, by rw [hu', hv']; ring⟩
  have hrad : radical (u' * w' * v') ≤ radical (u * v) * w' := by
    calc radical (u' * w' * v') = radical (u' * v' * w') := by rw [mul_right_comm]
      _ ≤ radical (u' * v') * radical w' := radical_mul_le _ _
      _ ≤ radical (u * v) * w' :=
          Nat.mul_le_mul (radical_mono (Nat.primeFactors_mono hdvd huv0))
            (radical_le_self hw'pos.ne')
  have hradR : (radical (u' * w' * v') : ℝ) ≤ (radical (u * v) : ℝ) * w' := by
    exact_mod_cast hrad
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hX0 : (0 : ℝ) ≤ (radical (u * v) : ℝ) * w' := by positivity
  have h1 : (v' : ℝ) < max K 1 * ((radical (u * v) : ℝ) * w') ^ (1 + δ) := by
    calc (v' : ℝ) < K * (radical (u' * w' * v') : ℝ) ^ (1 + δ) := habc
      _ ≤ max K 1 * (radical (u' * w' * v') : ℝ) ^ (1 + δ) := by
          gcongr; exact le_max_left _ _
      _ ≤ max K 1 * ((radical (u * v) : ℝ) * w') ^ (1 + δ) := by gcongr
  have hgpow : (g : ℝ) ≤ (g : ℝ) ^ (1 + δ) := by
    calc (g : ℝ) = (g : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (g : ℝ) ^ (1 + δ) := Real.rpow_le_rpow_of_exponent_le hgR (by linarith)
  have hvu : v - u = w' * g := by
    rw [hu', hv', hw', Nat.add_mul, Nat.add_sub_cancel_left]
  have hvR : (v : ℝ) = v' * g := by rw [hv']; push_cast; ring
  rw [hvu, hvR]
  push_cast
  rw [← mul_assoc, Real.mul_rpow hX0 (by positivity)]
  have hgpos : (0 : ℝ) < g := by linarith
  calc (v' : ℝ) * g < max K 1 * ((radical (u * v) : ℝ) * w') ^ (1 + δ) * g := by gcongr
    _ ≤ max K 1 * ((radical (u * v) : ℝ) * w') ^ (1 + δ) * (g : ℝ) ^ (1 + δ) := by gcongr
    _ = max K 1 * (((radical (u * v) : ℝ) * w') ^ (1 + δ) * (g : ℝ) ^ (1 + δ)) := by ring

/-! ### The polynomials `P₊`, `P₋` -/

/-- `pab k = (P₊, P₋)` for `ℓ = k + 1`. -/
noncomputable def pab : ℕ → ℤ[X] × ℤ[X]
  | 0 => (X, X + 1)
  | k + 1 => ((pab k).1 * (pab k).2.comp (X + 1), (pab k).2 * (pab k).1.comp (X + 1))

/-- Values of `pab k` at natural numbers. -/
def nab : ℕ → ℕ → ℕ × ℕ
  | 0, n => (n, n + 1)
  | k + 1, n => ((nab k n).1 * (nab k (n + 1)).2, (nab k n).2 * (nab k (n + 1)).1)

lemma eval_pab (k n : ℕ) :
    (pab k).1.eval (n : ℤ) = ((nab k n).1 : ℤ) ∧ (pab k).2.eval (n : ℤ) = ((nab k n).2 : ℤ) := by
  induction k generalizing n with
  | zero => simp [pab, nab]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih n
    obtain ⟨h3, h4⟩ := ih (n + 1)
    push_cast at h3 h4
    simp only [pab, nab, eval_mul, eval_comp, eval_add, eval_X, eval_one, Nat.cast_mul]
    rw [h1, h2, h3, h4]
    exact ⟨rfl, rfl⟩

lemma pow_le_nab (k n : ℕ) : n ^ 2 ^ k ≤ (nab k n).1 ∧ n ^ 2 ^ k ≤ (nab k n).2 := by
  induction k generalizing n with
  | zero => simp [nab]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih n
    obtain ⟨h3, h4⟩ := ih (n + 1)
    have h5 : n ^ 2 ^ k ≤ (n + 1) ^ 2 ^ k := Nat.pow_le_pow_left (Nat.le_succ n) _
    have e : n ^ 2 ^ (k + 1) = n ^ 2 ^ k * n ^ 2 ^ k := by rw [pow_succ, pow_mul, sq]
    simp only [nab]
    rw [e]
    exact ⟨Nat.mul_le_mul h1 (h5.trans h4), Nat.mul_le_mul h2 (h5.trans h3)⟩

lemma nab_zero_fst (k : ℕ) : (nab k 0).1 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [nab, ih]

lemma nab_zero_snd_pos (k : ℕ) : 0 < (nab k 0).2 := by
  induction k with
  | zero => simp [nab]
  | succ k ih =>
    simp only [nab]
    have h := (pow_le_nab k 1).1
    rw [one_pow] at h
    exact Nat.mul_pos ih h

lemma dvd_of_dvd_nab {k n p : ℕ} (hp : p.Prime) (h : p ∣ (nab k n).1 ∨ p ∣ (nab k n).2) :
    ∃ i ≤ k + 1, p ∣ n + i := by
  induction k generalizing n with
  | zero =>
    rcases h with h | h
    · exact ⟨0, by omega, by simpa [nab] using h⟩
    · exact ⟨1, le_rfl, by simpa [nab] using h⟩
  | succ k ih =>
    simp only [nab] at h
    rcases h with h | h <;> rcases (Nat.Prime.dvd_mul hp).mp h with h' | h'
    · obtain ⟨i, hi, hd⟩ := ih (n := n) (Or.inl h'); exact ⟨i, by omega, hd⟩
    · obtain ⟨i, hi, hd⟩ := ih (n := n + 1) (Or.inr h')
      exact ⟨i + 1, by omega, by rw [show n + (i + 1) = n + 1 + i by omega]; exact hd⟩
    · obtain ⟨i, hi, hd⟩ := ih (n := n) (Or.inr h'); exact ⟨i, by omega, hd⟩
    · obtain ⟨i, hi, hd⟩ := ih (n := n + 1) (Or.inl h')
      exact ⟨i + 1, by omega, by rw [show n + (i + 1) = n + 1 + i by omega]; exact hd⟩

lemma prod_Icc_ne_zero {n l : ℕ} (hn : 1 ≤ n) : (∏ m ∈ Finset.Icc n (n + l), m) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun m hm => by
    have := (Finset.mem_Icc.mp hm).1; omega

lemma primeFactors_nab_subset (k n : ℕ) (hn : 1 ≤ n) :
    ((nab k n).1 * (nab k n).2).primeFactors ⊆
      (∏ m ∈ Finset.Icc n (n + (k + 1)), m).primeFactors := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨i, hi, hd⟩ := dvd_of_dvd_nab hpp ((Nat.Prime.dvd_mul hpp).mp hdvd)
  refine Nat.mem_primeFactors.mpr ⟨hpp, hd.trans (Finset.dvd_prod_of_mem _ ?_),
    prod_Icc_ne_zero hn⟩
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-! ### Degree of `P₋ - P₊` -/

lemma natDegree_X_add_one : (X + 1 : ℤ[X]).natDegree = 1 := by
  rw [show (X + 1 : ℤ[X]) = X + C 1 by simp]; exact natDegree_X_add_C 1

lemma natDegree_comp_X_add_one (q : ℤ[X]) : (q.comp (X + 1)).natDegree = q.natDegree := by
  rw [natDegree_comp, natDegree_X_add_one, mul_one]

lemma shift_sub_eq_zero {p : ℤ[X]} (hp : p.natDegree = 0) : p.comp (X + 1) - p = 0 := by
  rw [eq_C_of_natDegree_eq_zero hp, C_comp, sub_self]

lemma natDegree_shift_sub_lt {p : ℤ[X]} (hp : p.natDegree ≠ 0) :
    (p.comp (X + 1) - p).natDegree < p.natDegree := by
  have hdeg := natDegree_comp_X_add_one p
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hq0 : p.comp (X + 1) ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hdeg; exact hp hdeg.symm
  have hlc : (p.comp (X + 1)).leadingCoeff = p.leadingCoeff := by
    rw [leadingCoeff_comp (by rw [natDegree_X_add_one]; exact one_ne_zero),
      show (X + 1 : ℤ[X]) = X + C 1 by simp, leadingCoeff_X_add_C, one_pow, mul_one]
  have hd : (p.comp (X + 1)).degree = p.degree := by
    rw [degree_eq_natDegree hq0, degree_eq_natDegree hp0, hdeg]
  by_cases h0 : p.comp (X + 1) - p = 0
  · rw [h0, natDegree_zero]; omega
  · have := degree_sub_lt_left hd hq0 hlc
    rw [degree_eq_natDegree h0, degree_eq_natDegree hq0, hdeg] at this
    exact_mod_cast this

lemma natDegree_shift_sub_le (p : ℤ[X]) :
    (p.comp (X + 1) - p).natDegree ≤ p.natDegree - 1 := by
  by_cases h : p.natDegree = 0
  · rw [shift_sub_eq_zero h]; simp
  · have := natDegree_shift_sub_lt h; omega

lemma step_natDegree (a b : ℤ[X]) (k : ℕ) (ha : a.natDegree ≤ 2 ^ k)
    (hb : b.natDegree ≤ 2 ^ k) (hd : (b - a).natDegree + k + 1 ≤ 2 ^ k) :
    (a * b.comp (X + 1)).natDegree ≤ 2 ^ (k + 1) ∧
      (b * a.comp (X + 1)).natDegree ≤ 2 ^ (k + 1) ∧
      (b * a.comp (X + 1) - a * b.comp (X + 1)).natDegree + (k + 1) + 1 ≤ 2 ^ (k + 1) := by
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  have h1k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  refine ⟨?_, ?_, ?_⟩
  · have := natDegree_mul_le (p := a) (q := b.comp (X + 1))
    rw [natDegree_comp_X_add_one] at this
    omega
  · have := natDegree_mul_le (p := b) (q := a.comp (X + 1))
    rw [natDegree_comp_X_add_one] at this
    omega
  · have hid : b * a.comp (X + 1) - a * b.comp (X + 1) =
        (b - a) * (b.comp (X + 1) - b) - b * ((b - a).comp (X + 1) - (b - a)) := by
      rw [sub_comp]; ring
    rw [hid]
    have hb' := natDegree_shift_sub_le b
    by_cases hD0 : (b - a).natDegree = 0
    · rw [shift_sub_eq_zero hD0, mul_zero, sub_zero]
      have := natDegree_mul_le (p := b - a) (q := b.comp (X + 1) - b)
      omega
    · have hD' := natDegree_shift_sub_le (b - a)
      have h1 := natDegree_mul_le (p := b - a) (q := b.comp (X + 1) - b)
      have h2 := natDegree_mul_le (p := b) (q := (b - a).comp (X + 1) - (b - a))
      have h3 := natDegree_sub_le ((b - a) * (b.comp (X + 1) - b))
        (b * ((b - a).comp (X + 1) - (b - a)))
      omega

lemma pab_natDegree (k : ℕ) :
    (pab k).1.natDegree ≤ 2 ^ k ∧ (pab k).2.natDegree ≤ 2 ^ k ∧
      ((pab k).2 - (pab k).1).natDegree + k + 1 ≤ 2 ^ k := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simp [pab]
    · simp [pab]
    · simp [pab]
  | succ k ih =>
    obtain ⟨ha, hb, hd⟩ := ih
    exact step_natDegree _ _ k ha hb hd

lemma abs_eval_le (p : ℤ[X]) {n : ℕ} (hn : 1 ≤ n) :
    |p.eval (n : ℤ)| ≤
      (∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|) * (n : ℤ) ^ p.natDegree := by
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast hn) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    (abs_nonneg _)

/-! ### Real-number steps -/

lemma rad_lower_real {x r K C δ ε : ℝ} {B d k : ℕ} (hx : 1 ≤ x) (hK : 0 < K) (hC : 0 < C)
    (hδ : 0 < δ) (hε : 0 < ε) (hδB : δ * (B : ℝ) = ε) (hdk : d + k + 1 ≤ B) (hr : 0 ≤ r)
    (hmain : x ^ B < K * (r * (C * x ^ d)) ^ (1 + δ)) :
    (K * C ^ (1 + δ)) ^ (-(1 / (1 + δ))) * x ^ ((k : ℝ) + 1 - ε) ≤ r := by
  have hx0 : 0 < x := by linarith
  have hδ1 : 0 < 1 + δ := by linarith
  obtain ⟨L, hLdef⟩ : ∃ L, L = K * C ^ (1 + δ) := ⟨_, rfl⟩
  have hL : 0 < L := by rw [hLdef]; positivity
  rw [← hLdef]
  obtain ⟨c, hcdef⟩ : ∃ c, c = L ^ (-(1 / (1 + δ))) := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; positivity
  rw [← hcdef]
  have hcL : L * c ^ (1 + δ) = 1 := by
    rw [hcdef, ← Real.rpow_mul hL.le, show -(1 / (1 + δ)) * (1 + δ) = -1 by field_simp,
      Real.rpow_neg_one, mul_inv_cancel₀ hL.ne']
  by_contra hlt
  rw [not_le] at hlt
  have hexp : ((k : ℝ) + 1 + d - ε) * (1 + δ) ≤ B := by
    have h1 : (k : ℝ) + 1 + d ≤ B := by exact_mod_cast (by omega : k + 1 + d ≤ B)
    nlinarith [mul_le_mul_of_nonneg_right h1 hδ1.le, mul_pos hε hδ]
  have e0 : (c * x ^ ((k : ℝ) + 1 - ε)) * (C * x ^ d) = (c * C) * x ^ ((k : ℝ) + 1 + d - ε) := by
    rw [← Real.rpow_natCast x d, mul_mul_mul_comm, ← Real.rpow_add hx0]
    congr 2; ring
  have e1 : K * ((c * C) * x ^ ((k : ℝ) + 1 + d - ε)) ^ (1 + δ) =
      (L * c ^ (1 + δ)) * x ^ (((k : ℝ) + 1 + d - ε) * (1 + δ)) := by
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ c * C)
        (by positivity : (0 : ℝ) ≤ x ^ ((k : ℝ) + 1 + d - ε)),
      Real.mul_rpow hc.le hC.le, ← Real.rpow_mul hx0.le, hLdef]
    ring
  have key : K * (r * (C * x ^ d)) ^ (1 + δ) ≤ x ^ B := by
    calc K * (r * (C * x ^ d)) ^ (1 + δ)
        ≤ K * ((c * x ^ ((k : ℝ) + 1 - ε)) * (C * x ^ d)) ^ (1 + δ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hr (by positivity))
            (mul_le_mul_of_nonneg_right hlt.le (by positivity)) hδ1.le) hK.le
      _ = x ^ (((k : ℝ) + 1 + d - ε) * (1 + δ)) := by rw [e0, e1, hcL, one_mul]
      _ ≤ x ^ (B : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hexp
      _ = x ^ B := Real.rpow_natCast x B
  linarith

lemma Q_upper_real {x Q r N c ε : ℝ} {k : ℕ} (hx : 1 ≤ x) (hc : 0 < c) (hQ : 0 ≤ Q)
    (hr : c * x ^ ((k : ℝ) + 1 - ε) ≤ r) (hQr : Q * r ^ 2 ≤ N ^ 2) (hN0 : 0 ≤ N)
    (hN : N ≤ (2 * x) ^ (k + 2)) :
    Q ≤ ((2 : ℝ) ^ (k + 2)) ^ 2 / c ^ 2 * x ^ (2 + 2 * ε) := by
  have hx0 : 0 < x := by linarith
  have hP : 0 < x ^ ((k : ℝ) + 1 - ε) := Real.rpow_pos_of_pos hx0 _
  have hY : 0 < x ^ (2 + 2 * ε) := Real.rpow_pos_of_pos hx0 _
  have e : (x ^ ((k : ℝ) + 1 - ε)) ^ 2 * x ^ (2 + 2 * ε) = (x ^ (k + 2)) ^ 2 := by
    rw [← Real.rpow_natCast (x ^ ((k : ℝ) + 1 - ε)) 2, ← Real.rpow_mul hx0.le,
      ← Real.rpow_add hx0, ← pow_mul, ← Real.rpow_natCast]
    congr 1; push_cast; ring
  have h1 : Q * (c * x ^ ((k : ℝ) + 1 - ε)) ^ 2 ≤ Q * r ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 2) hQ
  have h2 : N ^ 2 ≤ ((2 * x) ^ (k + 2)) ^ 2 := pow_le_pow_left₀ hN0 hN 2
  have h3 : ((2 * x) ^ (k + 2)) ^ 2 =
      ((2 : ℝ) ^ (k + 2)) ^ 2 * ((x ^ ((k : ℝ) + 1 - ε)) ^ 2 * x ^ (2 + 2 * ε)) := by
    rw [e, mul_pow, mul_pow]
  have h4 : (Q * c ^ 2) * (x ^ ((k : ℝ) + 1 - ε)) ^ 2 ≤
      (((2 : ℝ) ^ (k + 2)) ^ 2 * x ^ (2 + 2 * ε)) * (x ^ ((k : ℝ) + 1 - ε)) ^ 2 := by
    calc (Q * c ^ 2) * (x ^ ((k : ℝ) + 1 - ε)) ^ 2 = Q * (c * x ^ ((k : ℝ) + 1 - ε)) ^ 2 := by
          ring
      _ ≤ Q * r ^ 2 := h1
      _ ≤ N ^ 2 := hQr
      _ ≤ ((2 * x) ^ (k + 2)) ^ 2 := h2
      _ = _ := by rw [h3]; ring
  have h5 := le_of_mul_le_mul_right h4 (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-! ### Core lemmas: radical and powerful part of `n (n+1) ⋯ (n+ℓ)` under abc -/

/-- abc ⇒ for `ℓ = k + 1` and `ε > 0`: `rad (n (n+1) ⋯ (n+ℓ)) ≥ c · n^(ℓ - ε)` for large `n`. -/
theorem radical_consecutive_lower (h : MasserOesterle) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((k : ℝ) + 1 - ε) ≤ (radical (∏ m ∈ Finset.Icc n (n + (k + 1)), m) : ℝ) := by
  obtain ⟨-, -, hdeg⟩ := pab_natDegree k
  obtain ⟨D, hD⟩ : ∃ D, D = (pab k).2 - (pab k).1 := ⟨_, rfl⟩
  rw [← hD] at hdeg
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ε / ((2 ^ k : ℕ) : ℝ) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hδB : δ * ((2 ^ k : ℕ) : ℝ) = ε := by rw [hδdef]; field_simp
  obtain ⟨K, hK, hKabc⟩ := abc_gap h hδ
  obtain ⟨Cs, hCsdef⟩ : ∃ Cs : ℝ, Cs = ∑ i ∈ Finset.range (D.natDegree + 1), |(D.coeff i : ℝ)| :=
    ⟨_, rfl⟩
  have hCs0 : 0 ≤ Cs := by rw [hCsdef]; exact Finset.sum_nonneg fun i _ => abs_nonneg _
  have hC : 0 < Cs + 1 := by linarith
  refine ⟨(K * (Cs + 1) ^ (1 + δ)) ^ (-(1 / (1 + δ))), by positivity, ?_⟩
  have hD0 : D ≠ 0 := by
    intro h0
    have h1 := congrArg (eval (0 : ℤ)) h0
    have e0 := eval_pab k 0
    simp only [Nat.cast_zero] at e0
    rw [hD, eval_sub, e0.1, e0.2, nab_zero_fst, eval_zero] at h1
    have h2 := nab_zero_snd_pos k
    push_cast at h1
    omega
  have hev : ∀ᶠ n : ℕ in atTop, ¬ D.IsRoot (n : ℤ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_atTop_not_isRoot hD0)
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨hu, hv⟩ := pow_le_nab k n
  obtain ⟨he1, he2⟩ := eval_pab k n
  have hDn : D.eval (n : ℤ) = ((nab k n).2 : ℤ) - (nab k n).1 := by rw [hD, eval_sub, he1, he2]
  have hne : (nab k n).1 ≠ (nab k n).2 := by
    intro heq; apply hn; rw [IsRoot, hDn, heq, sub_self]
  have hbound := abs_eval_le D hn1
  rw [hDn] at hbound
  have hbR : |((nab k n).2 : ℝ) - (nab k n).1| ≤ (Cs + 1) * (n : ℝ) ^ D.natDegree := by
    have h' : |((nab k n).2 : ℝ) - (nab k n).1| ≤
        (∑ i ∈ Finset.range (D.natDegree + 1), |(D.coeff i : ℝ)|) * (n : ℝ) ^ D.natDegree := by
      exact_mod_cast hbound
    rw [← hCsdef] at h'
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ n) D.natDegree]
  have hrad : (radical ((nab k n).1 * (nab k n).2) : ℝ) ≤
      (radical (∏ m ∈ Finset.Icc n (n + (k + 1)), m) : ℝ) := by
    exact_mod_cast radical_mono (primeFactors_nab_subset k n hn1)
  have hpow0 : 0 < n ^ 2 ^ k := pow_pos (by omega) _
  have huR : (n : ℝ) ^ 2 ^ k ≤ (nab k n).1 := by exact_mod_cast hu
  have hvR : (n : ℝ) ^ 2 ^ k ≤ (nab k n).2 := by exact_mod_cast hv
  have hmain : (n : ℝ) ^ 2 ^ k < K *
      ((radical (∏ m ∈ Finset.Icc n (n + (k + 1)), m) : ℝ) * ((Cs + 1) * (n : ℝ) ^ D.natDegree))
        ^ (1 + δ) := by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have habc := hKabc _ _ (lt_of_lt_of_le hpow0 hu) hlt
      have hgap : (((nab k n).2 - (nab k n).1 : ℕ) : ℝ) ≤ (Cs + 1) * (n : ℝ) ^ D.natDegree := by
        rw [Nat.cast_sub hlt.le]; exact (le_abs_self _).trans hbR
      calc (n : ℝ) ^ 2 ^ k ≤ (nab k n).2 := hvR
        _ < _ := habc
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
            (mul_le_mul hrad hgap (by positivity) (by positivity)) (by linarith)) hK.le
    · have habc := hKabc _ _ (lt_of_lt_of_le hpow0 hv) hlt
      have hgap : (((nab k n).1 - (nab k n).2 : ℕ) : ℝ) ≤ (Cs + 1) * (n : ℝ) ^ D.natDegree := by
        rw [Nat.cast_sub hlt.le, ← abs_neg, neg_sub] at *; exact (le_abs_self _).trans hbR
      rw [mul_comm ((nab k n).2) ((nab k n).1)] at habc
      calc (n : ℝ) ^ 2 ^ k ≤ (nab k n).1 := huR
        _ < _ := habc
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
            (mul_le_mul hrad hgap (by positivity) (by positivity)) (by linarith)) hK.le
  exact rad_lower_real (B := 2 ^ k) hx hK hC hδ hε hδB hdeg (by positivity) hmain

/-- abc ⇒ for `ℓ = k + 1` and `ε > 0`: `Q₂ (n (n+1) ⋯ (n+ℓ)) ≤ C · n^(2 + 2ε)` for large `n`. -/
theorem powerful_part_consecutive_upper (h : MasserOesterle) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + (k + 1)), m) : ℕ) : ℝ) ≤
        C * (n : ℝ) ^ (2 + 2 * ε) := by
  obtain ⟨c, hc, hev⟩ := radical_consecutive_lower h k hε
  refine ⟨((2 : ℝ) ^ (k + 2)) ^ 2 / c ^ 2, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (k + 1)] with n hn hnk
  have hn1 : 1 ≤ n := by omega
  have hN0 := prod_Icc_ne_zero (l := k + 1) hn1
  have hQr := B_two_mul_radical_sq_le hN0
  have hNle : (∏ m ∈ Finset.Icc n (n + (k + 1)), m) ≤ (2 * n) ^ (k + 2) := by
    calc (∏ m ∈ Finset.Icc n (n + (k + 1)), m)
        ≤ (n + (k + 1)) ^ (Finset.Icc n (n + (k + 1))).card :=
          Finset.prod_le_pow_card _ _ _ fun m hm => (Finset.mem_Icc.mp hm).2
      _ = (n + (k + 1)) ^ (k + 2) := by rw [Nat.card_Icc]; congr 1; omega
      _ ≤ (2 * n) ^ (k + 2) := Nat.pow_le_pow_left (by omega) _
  have hQrR : ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + (k + 1)), m) : ℕ) : ℝ) *
      (radical (∏ m ∈ Finset.Icc n (n + (k + 1)), m) : ℝ) ^ 2 ≤
        ((∏ m ∈ Finset.Icc n (n + (k + 1)), m : ℕ) : ℝ) ^ 2 := by exact_mod_cast hQr
  have hNleR : ((∏ m ∈ Finset.Icc n (n + (k + 1)), m : ℕ) : ℝ) ≤ (2 * (n : ℝ)) ^ (k + 2) := by
    exact_mod_cast hNle
  exact Q_upper_real (by exact_mod_cast hn1) hc (by positivity) hn hQrR (by positivity) hNleR

/-! ### Erdős 935 -/

/-- abc ⇒ Erdős 935 part i. -/
theorem erdos_935_parts_i_of_abc (h : MasserOesterle) : FC_parts_i := by
  intro ε hε ℓ hℓ
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  obtain ⟨C, hC⟩ := powerful_part_consecutive_upper h k (ε := ε / 4) (by positivity)
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hC, hlim.eventually_gt_atTop C, eventually_ge_atTop 1] with n hn hbig hn1
  have hx0 : (0 : ℝ) < n := by exact_mod_cast hn1
  calc _ ≤ C * (n : ℝ) ^ (2 + 2 * (ε / 4)) := hn
    _ < (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (2 + 2 * (ε / 4)) :=
        mul_lt_mul_of_pos_right hbig (by positivity)
    _ = (n : ℝ) ^ (2 + ε) := by rw [← Real.rpow_add hx0]; congr 1; ring

/-- abc ⇒ Erdős 935 part iii. -/
theorem erdos_935_parts_iii_of_abc (h : MasserOesterle) : FC_parts_iii := by
  intro ℓ hℓ
  have hi := erdos_935_parts_i_of_abc h (1 / 2) (by norm_num) ℓ (by omega)
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun n => by positivity
  · filter_upwards [hi, eventually_ge_atTop 1] with n hn hn1
    have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hx0 : (0 : ℝ) < n := by linarith
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ (n : ℝ) ^ (2 + 1 / 2 : ℝ) := hn.le
      _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hx0]; norm_num
      _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (ℓ + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by omega)) (by positivity)

/-- Erdős 935 part i, from the released abc statement (carries its `sorry`). -/
theorem erdos_935_parts_i : FC_parts_i :=
  erdos_935_parts_i_of_abc (masserOesterle_of_statement AbcInequalityRationals.statement)

/-- Erdős 935 part iii, from the released abc statement (carries its `sorry`). -/
theorem erdos_935_parts_iii : FC_parts_iii :=
  erdos_935_parts_iii_of_abc (masserOesterle_of_statement AbcInequalityRationals.statement)

end Erdos935

end AbcCond
