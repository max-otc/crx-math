module

public import Mathlib
public import AbcCond.Erdos935

@[expose] public section

/-!
# Erdős Problem 367, part i, from the abc conjecture

Statement: formal-conjectures `ErdosProblems/367.lean` (`erdos_367.parts.i`), copied verbatim as
`FC_parts_i`; `B` is `AbcCond.Erdos367.B` from `AbcCond.Erdos935` (verbatim FC copy).

Route. `∏_{m ∈ [n, n+k)} B₂(m) ∣ ∏_{m ∈ [n, n+k]} B₂(m) ∣ B₂(∏_{m ∈ [n, n+k]} m)`, and the last is
`< n^(2+ε)` for large `n` by Erdős 935 part i (`ℓ = k`). The exponent
`e(n) = max 0 (log f(n) / log n - 2)` then satisfies `f(n) ≤ n^(2 + e(n))` for `n ≥ 2` and
`e(n) → 0`.
-/

open Asymptotics Filter

namespace AbcCond.Erdos367

/-- formal-conjectures `Erdos367.erdos_367.parts.i`, copied verbatim. -/
def FC_parts_i : Prop := ∀ k : ℕ, 1 ≤ k →
    ∃ e : ℕ → ℝ,
      e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop,
        ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n)

lemma B_pos (n : ℕ) : 0 < B 2 n := by
  unfold B
  exact Finset.prod_pos fun i hi => pow_pos (Nat.prime_of_mem_primeFactors
    (by rw [← Nat.support_factorization]; exact (Finset.mem_filter.mp hi).1)).pos _

lemma B_eq_prod (n : ℕ) :
    B 2 n = (Finsupp.filter (fun i => 2 ≤ n.factorization i) n.factorization).prod (· ^ ·) := by
  classical
  unfold B
  rw [Finsupp.prod, Finsupp.support_filter]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finsupp.filter_apply, ite_eq_left (Finset.mem_filter.mp hi).2]

lemma factorization_B (n p : ℕ) :
    (B 2 n).factorization p = if 2 ≤ n.factorization p then n.factorization p else 0 := by
  classical
  rw [B_eq_prod, Nat.factorization_prod_pow_eq_self, Finsupp.filter_apply]
  intro q hq
  rw [Finsupp.support_filter] at hq
  exact Nat.prime_of_mem_primeFactors
    (by rw [← Nat.support_factorization]; exact (Finset.mem_filter.mp hq).1)

lemma B_mul_dvd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : B 2 a * B 2 b ∣ B 2 (a * b) := by
  rw [← Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (B_pos a).ne' (B_pos b).ne')
    (B_pos _).ne', Finsupp.le_def]
  intro p
  rw [Nat.factorization_mul (B_pos a).ne' (B_pos b).ne', Finsupp.add_apply, factorization_B,
    factorization_B, factorization_B, Nat.factorization_mul ha hb, Finsupp.add_apply]
  split_ifs <;> omega

lemma prod_B_dvd (s : Finset ℕ) (hs : ∀ m ∈ s, m ≠ 0) :
    ∏ m ∈ s, B 2 m ∣ B 2 (∏ m ∈ s, m) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hs' : ∀ m ∈ s, m ≠ 0 := fun m hm => hs m (Finset.mem_insert_of_mem hm)
    exact (Nat.mul_dvd_mul_left _ (ih hs')).trans
      (B_mul_dvd (hs a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.mpr hs'))

/-- If `0 < f n` and `f n ≤ n^(2+ε)` eventually for every `ε > 0`, then `f n ≤ n^(2 + e n)`
eventually for some `e = o(1)`. -/
lemma exists_exponent (f : ℕ → ℝ) (hpos : ∀ n, 0 < f n)
    (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, f n ≤ (n : ℝ) ^ (2 + ε)) :
    ∃ e : ℕ → ℝ, e =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ n in atTop, f n ≤ (n : ℝ) ^ (2 + e n) := by
  refine ⟨fun n => max 0 (Real.log (f n) / Real.log n - 2), ?_, ?_⟩
  · rw [show (1 : ℕ → ℝ) = fun _ => (1 : ℝ) from rfl, isLittleO_one_iff, tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun n => lt_of_lt_of_le ha (le_max_left _ _),
      fun a ha => ?_⟩
    filter_upwards [hf (a / 2) (by positivity), eventually_ge_atTop 2] with n hn hn2
    have hx : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hlog : 0 < Real.log n := Real.log_pos hx
    have h1 : Real.log (f n) ≤ (2 + a / 2) * Real.log n := by
      calc Real.log (f n) ≤ Real.log ((n : ℝ) ^ (2 + a / 2)) := Real.log_le_log (hpos n) hn
        _ = (2 + a / 2) * Real.log n := Real.log_rpow (by linarith) _
    have h2 : Real.log (f n) / Real.log n ≤ 2 + a / 2 := by rwa [div_le_iff₀ hlog]
    exact max_lt ha (by linarith)
  · filter_upwards [eventually_ge_atTop 2] with n hn2
    have hx : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hx0 : (0 : ℝ) < n := by linarith
    have hlog : 0 < Real.log n := Real.log_pos hx
    calc f n = Real.exp (Real.log (f n)) := (Real.exp_log (hpos n)).symm
      _ = (n : ℝ) ^ (Real.log (f n) / Real.log n) := by
          rw [Real.rpow_def_of_pos hx0, mul_div_cancel₀ _ hlog.ne']
      _ ≤ (n : ℝ) ^ (2 + max 0 (Real.log (f n) / Real.log n - 2)) :=
          Real.rpow_le_rpow_of_exponent_le hx.le
            (by linarith [le_max_right 0 (Real.log (f n) / Real.log n - 2)])

/-- abc ⇒ Erdős 367 part i. -/
theorem erdos_367_parts_i_of_abc (h : MasserOesterle) : FC_parts_i := by
  intro k hk
  refine exists_exponent (fun n => ((∏ m ∈ Finset.Ico n (n + k), B 2 m : ℕ) : ℝ)) ?_ ?_
  · intro n
    exact_mod_cast Finset.prod_pos fun m _ => B_pos m
  · intro ε hε
    filter_upwards [Erdos935.erdos_935_parts_i_of_abc h ε hε k hk, eventually_ge_atTop 1]
      with n hn hn1
    have hsub : Finset.Ico n (n + k) ⊆ Finset.Icc n (n + k) := by
      intro m hm
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hm ⊢
      omega
    have hne : ∀ m ∈ Finset.Icc n (n + k), m ≠ 0 := by
      intro m hm
      have := (Finset.mem_Icc.mp hm).1
      omega
    refine le_trans ?_ hn.le
    exact_mod_cast Nat.le_of_dvd (B_pos _)
      ((Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (prod_B_dvd _ hne))

/-- Erdős 367 part i, from the released abc statement (carries its `sorry`). -/
theorem erdos_367_parts_i : FC_parts_i :=
  erdos_367_parts_i_of_abc (masserOesterle_of_statement AbcInequalityRationals.statement)

end AbcCond.Erdos367
