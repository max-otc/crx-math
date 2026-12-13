module

public import Mathlib

/-!
# The abc conjecture implies Erdős Problem 373

`AbcCond.MasserOesterle` is the constant form of the abc conjecture
(formal-conjectures `ABC.abc.variants.lt_constant_mul`). `AbcCond.Erdos373.erdos_373_of_abc`
derives Erdős Problem 373 from it.
-/

@[expose] public section

namespace AbcCond
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/-- The abc conjecture (Masser–Oesterlé), in the form of formal-conjectures
`ABC.abc.variants.lt_constant_mul`. -/
def MasserOesterle : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ,
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (radical <| a * b * c : ℝ) ^ (1 + ε)

lemma one_le_radical {n : ℕ} : 1 ≤ radical n := by
  unfold radical
  exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).ne_zero)

end AbcCond

section Part373

/-!
# Erdős Problem 373 from the abc conjecture

Statement: formal-conjectures `ErdosProblems/373.lean`. The set `S` is copied verbatim and
`FC_erdos_373` is the statement of `erdos_373` (`S.Finite`).

Credit. F. Luca (Math. Proc. Cambridge Philos. Soc. 143 (2007)) proved that the abc conjecture
implies that `n! = a₁! ⋯ aₖ!` with `n - 1 > a₁ ≥ ⋯ ≥ aₖ ≥ 2` has only finitely many solutions.
The averaging of radicals over consecutive pairs follows Luca, Saradha and Shorey. The list and
finiteness helpers are adapted from synsis/CanonLeanBridge
(`proofs/Erdos373_MaxPrimeFac_PaperLib/Bridge_Erdos373_MaxPrimeFac.lean`, Apache-2.0).

Route. Write `a = a₁`, `b = a₂`, `n = a + d` with `d ≥ 2`, and
`Q = a₂! ⋯ aₖ! = (a + 1) ⋯ (a + d)`.
1. Every prime factor of `(a + 1) ⋯ (a + d)` is at most `b`; Bertrand gives `n ≤ 2a + 1`.
2. `v₂(Q) ≤ d + log₂ a + 1`, and `log m! ≤ v₂(m!) (log b - 1/2)` for `2 ≤ m ≤ b` once
   `b ≥ 4096 ^ 4097`. With `Q ≥ (a + 1) ^ d` this gives `d ≤ 4 (log a) ^ 2`.
3. abc on `x + 1 = x + 1` for the `d - 1` consecutive pairs in `(a, n]`, multiplied together,
   with `∏ rad(a + i) ∣ b# · d!`, gives `(d - 1) log a ≤ (d - 1) log K + 4 (b log 4 + log d!)`.
4. `b! ∣ Q ≤ n ^ d`. Steps 2-4 bound `log a` (`final_bound`). If `b < 4096 ^ 4097`, abc on
   `(n - 1) + 1 = n` bounds `n`.
-/

open scoped Nat
open Finset

namespace AbcCond.Erdos373

/-- formal-conjectures `Erdos373.S`, copied verbatim. -/
abbrev S : Set (ℕ × List ℕ) :=
  {(n, l) | n ! = (l.map Nat.factorial).prod ∧ l.Pairwise (· ≥ ·)
    ∧ l.headI < (n - 1 : ℕ) ∧ ∀ a ∈ l, 1 < a }

/-- formal-conjectures `Erdos373.erdos_373`: `S` is finite. -/
def FC_erdos_373 : Prop := S.Finite

/-- The worked example of formal-conjectures `erdos_373.variants.maximal_solution`. -/
example : ((16, [14, 5, 2]) : ℕ × List ℕ) ∈ S := by decide

/-! ### Factorial bounds -/

lemma log_factorial_le (m : ℕ) : Real.log (m ! : ℝ) ≤ m * Real.log m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hle : m ! ≤ m ^ m := Nat.factorial_le_pow m
  calc Real.log (m ! : ℝ) ≤ Real.log ((m : ℝ) ^ m) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hle)
    _ = m * Real.log m := Real.log_pow _ _

lemma mul_log_sub_one_le_log_factorial {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * (Real.log m - 1) ≤ Real.log (m ! : ℝ) := by
  have h := Stirling.le_log_factorial_stirling (n := m) (by omega)
  have h1 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have h2 : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  nlinarith

/-- Upper Stirling bound from the monotonicity of the Stirling sequence. -/
lemma log_factorial_le_stirling {m : ℕ} (hm : 1 ≤ m) :
    Real.log (m ! : ℝ) ≤ m * Real.log m - m + Real.log m / 2 + 1 := by
  have hanti := Stirling.stirlingSeq'_antitone (Nat.zero_le (m - 1))
  simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add, Nat.sub_add_cancel hm,
    Stirling.stirlingSeq_one] at hanti
  have hpos : 0 < Stirling.stirlingSeq m := by
    have := Stirling.stirlingSeq'_pos (m - 1)
    rwa [Nat.sub_add_cancel hm] at this
  have hlog := Real.log_le_log hpos hanti
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Stirling.log_stirlingSeq_formula, Real.log_div (Real.exp_pos 1).ne' (by positivity),
    Real.log_exp, Real.log_sqrt (by norm_num), Real.log_mul (by norm_num) hm0.ne',
    Real.log_div hm0.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog
  nlinarith

/-! ### The 2-adic valuation of factorials -/

lemma v2_factorial_add_digits (m : ℕ) :
    (m !).factorization 2 + (Nat.digits 2 m).sum = m := by
  have h := Nat.prime_two.sub_one_mul_multiplicity_factorial (n := m)
  rw [Nat.multiplicity_eq_factorization (n := m !) Nat.prime_two] at h
  have hle := Nat.digit_sum_le 2 m
  have h' : (m !).factorization 2 = m - (Nat.digits 2 m).sum := by
    rw [← h]
    simp
  omega

lemma digits_two_sum_le (m : ℕ) : (Nat.digits 2 m).sum ≤ Nat.log 2 m + 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rw [← Nat.length_digits 2 m (by norm_num) hm]
  have h := List.sum_le_length_nsmul (Nat.digits 2 m) 1 (fun x hx => by
    have := Nat.digits_lt_base (by norm_num : 1 < 2) hx
    omega)
  simpa using h

lemma natLog_two_le (m : ℕ) (hm : m ≠ 0) :
    (Nat.log 2 m : ℝ) ≤ Real.log m / Real.log 2 := by
  rw [le_div_iff₀ (Real.log_pos one_lt_two)]
  have h : (2 : ℝ) ^ Nat.log 2 m ≤ m := by exact_mod_cast Nat.pow_log_le_self 2 hm
  have := Real.log_le_log (by positivity) h
  rwa [Real.log_pow] at this

lemma inv_log_two_le : 1 / Real.log 2 ≤ 1.45 := by
  rw [div_le_iff₀ (Real.log_pos one_lt_two)]
  have := Real.log_two_gt_d9
  norm_num at this ⊢
  linarith

/-- The threshold `4096 ^ 4097` above which the 2-adic bound holds for every factorial. -/
irreducible_def B0 : ℕ := 4096 ^ 4097

lemma B0_pos : 0 < B0 := by
  rw [B0_def]
  positivity

lemma log_B0 : 4097 * Real.log 4096 ≤ Real.log (B0 : ℝ) := by
  rw [B0_def, Nat.cast_pow, Real.log_pow]
  norm_num

set_option maxHeartbeats 800000 in
lemma log_factorial_le_v2 {m b : ℕ} (hm2 : 2 ≤ m) (hmb : m ≤ b) (hb : B0 ≤ b) :
    Real.log (m ! : ℝ) ≤ ((m !).factorization 2 : ℝ) * (Real.log b - 1 / 2) := by
  have hl2 := Real.log_two_gt_d9
  have hl4096 : 8 ≤ Real.log (4096 : ℝ) := by
    have h : Real.log (4096 : ℝ) = 12 * Real.log 2 := by
      rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow]
      norm_num
    rw [h]
    norm_num at hl2
    linarith
  have hlogb : 4097 * Real.log 4096 ≤ Real.log b :=
    log_B0.trans (Real.log_le_log (by exact_mod_cast B0_pos) (by exact_mod_cast hb))
  clear hb
  have hv1 : 1 ≤ (m !).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (Nat.factorial_ne_zero m)).1
      (Nat.dvd_factorial (by norm_num) hm2)
  have hv1' : (1 : ℝ) ≤ ((m !).factorization 2 : ℝ) := by exact_mod_cast hv1
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  rcases lt_or_ge m 4096 with hsmall | hbig
  · have h1 := log_factorial_le m
    have hm' : (m : ℝ) ≤ 4096 := by exact_mod_cast hsmall.le
    have hlm : Real.log m ≤ Real.log 4096 := Real.log_le_log (by positivity) hm'
    have hlm0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
    have h2 : (m : ℝ) * Real.log m ≤ 4096 * Real.log 4096 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hv1') (show 0 ≤ Real.log b - 1 / 2 by linarith)]
  · have hst := log_factorial_le_stirling (m := m) (by omega)
    have hdig := v2_factorial_add_digits m
    have hsum := digits_two_sum_le m
    have hlog2 := natLog_two_le m (by omega)
    have hinv := inv_log_two_le
    have hlb : Real.log (m : ℝ) ≤ Real.log b :=
      Real.log_le_log (by positivity) (by exact_mod_cast hmb)
    have hu8 : 8 ≤ Real.log (m : ℝ) :=
      le_trans hl4096 (Real.log_le_log (by norm_num) (by exact_mod_cast hbig))
    have hus : Real.log (m : ℝ) ≤ 4 * (m : ℝ) ^ ((1 : ℝ) / 4) := by
      have := Real.log_le_rpow_div (x := (m : ℝ)) (by positivity)
        (show (0 : ℝ) < 1 / 4 by norm_num)
      have e : (m : ℝ) ^ ((1 : ℝ) / 4) / (1 / 4) = 4 * (m : ℝ) ^ ((1 : ℝ) / 4) := by ring
      linarith
    have hs4 : ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = m := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    set u := Real.log (m : ℝ) with hu_def
    set s : ℝ := (m : ℝ) ^ ((1 : ℝ) / 4) with hs_def
    set v : ℝ := ((m !).factorization 2 : ℝ) with hv_def
    have hdig' : v + ((Nat.digits 2 m).sum : ℝ) = m := by
      rw [hv_def]
      exact_mod_cast hdig
    have hsum' : ((Nat.digits 2 m).sum : ℝ) ≤ (Nat.log 2 m : ℝ) + 1 := by exact_mod_cast hsum
    have hu0 : 0 ≤ u := by linarith
    have hdivu : u / Real.log 2 ≤ 1.45 * u := by
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_right hinv hu0
    have hv : (m : ℝ) - 1.45 * u - 1 ≤ v := by linarith
    have hs0 : 0 ≤ s := by positivity
    have hs8 : 8 ≤ s := by
      by_contra hlt
      push Not at hlt
      have : s ^ 4 < 8 ^ 4 := pow_lt_pow_left₀ hlt hs0 (by norm_num)
      have : (4096 : ℝ) ≤ m := by exact_mod_cast hbig
      nlinarith
    have hs2 : 64 ≤ s ^ 2 := by nlinarith
    have hs4' : 64 * s ^ 2 ≤ s ^ 4 := by nlinarith
    have hu2 : u ^ 2 ≤ 16 * s ^ 2 := by nlinarith
    have hkey : 1.45 * u ^ 2 + 0.775 * u + 1 / 2 ≤ (m : ℝ) / 2 := by nlinarith
    have hv0 : 0 ≤ v := by positivity
    have hA : ((m : ℝ) - 1.45 * u - 1) * (u - 1 / 2) ≤ v * (u - 1 / 2) :=
      mul_le_mul_of_nonneg_right hv (by linarith)
    have hB : v * (u - 1 / 2) ≤ v * (Real.log b - 1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hv0
    nlinarith [hst, hkey, hA, hB]

/-! ### Lists of factorials (adapted from synsis/CanonLeanBridge, Apache-2.0) -/

lemma list_prod_factorial_pos (l : List ℕ) : 0 < (l.map Nat.factorial).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.prod_cons]
      exact Nat.mul_pos (Nat.factorial_pos a) ih

lemma factorization_prod_map_factorial (l : List ℕ) :
    (l.map Nat.factorial).prod.factorization 2 = (l.map fun a ↦ (a !).factorization 2).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [Nat.factorization_mul (Nat.factorial_ne_zero a) (list_prod_factorial_pos t).ne',
        Finsupp.add_apply, ih]

lemma log_prod_map_factorial (l : List ℕ) :
    Real.log (((l.map Nat.factorial).prod : ℕ) : ℝ) =
      (l.map fun a ↦ Real.log (a ! : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_mul]
      have hne : ((t.map Nat.factorial).prod : ℝ) ≠ 0 := by
        exact_mod_cast (list_prod_factorial_pos t).ne'
      rw [Real.log_mul (by positivity) hne, ih]

lemma sum_log_factorial_le {t : List ℕ} {b : ℕ} (hb : B0 ≤ b) (ht2 : ∀ x ∈ t, 2 ≤ x)
    (htb : ∀ x ∈ t, x ≤ b) :
    (t.map fun x ↦ Real.log (x ! : ℝ)).sum ≤
      ((t.map fun x ↦ (x !).factorization 2).sum : ℝ) * (Real.log b - 1 / 2) := by
  induction t with
  | nil => simp
  | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      have hx := log_factorial_le_v2 (ht2 x List.mem_cons_self) (htb x List.mem_cons_self) hb
      have hr := ih (fun y hy ↦ ht2 y (List.mem_cons_of_mem _ hy))
        (fun y hy ↦ htb y (List.mem_cons_of_mem _ hy))
      linarith

lemma prime_le_of_dvd_prod_map_factorial {p : ℕ} (hp : p.Prime) {t : List ℕ}
    (hdvd : p ∣ (t.map Nat.factorial).prod) : ∃ a ∈ t, p ≤ a := by
  induction t with
  | nil =>
      simp only [List.map_nil, List.prod_nil] at hdvd
      exact absurd (Nat.dvd_one.mp hdvd) hp.ne_one
  | cons a rest ih =>
      simp only [List.map_cons, List.prod_cons] at hdvd
      rcases hp.dvd_mul.mp hdvd with ha | hrest
      · exact ⟨a, List.mem_cons_self, (hp.dvd_factorial).mp ha⟩
      · obtain ⟨c, hc, hpc⟩ := ih hrest
        exact ⟨c, List.mem_cons_of_mem _ hc, hpc⟩

lemma factorial_add_eq (a k : ℕ) : (a + k) ! = a ! * ∏ i ∈ range k, (a + 1 + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.prod_range_succ, ← Nat.add_assoc, Nat.factorial_succ, ih]
      ring

/-! ### Radicals -/

lemma rad_mul_le (a b : ℕ) : radical (a * b) ≤ radical a * radical b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_mul]
    have h0 : radical 0 = 1 := by simp [radical]
    rw [h0]
    exact Nat.le_mul_of_pos_right _ one_le_radical
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [mul_zero]
    have h0 : radical 0 = 1 := by simp [radical]
    rw [h0]
    exact Nat.le_mul_of_pos_left _ one_le_radical
  have h1 : 0 < ∏ x ∈ a.primeFactors ∩ b.primeFactors, id x :=
    Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_inter_left hp)).pos
  calc radical (a * b) = ∏ x ∈ a.primeFactors ∪ b.primeFactors, id x := by
        rw [radical, Nat.primeFactors_mul ha.ne' hb.ne']
    _ ≤ (∏ x ∈ a.primeFactors ∪ b.primeFactors, id x) *
          ∏ x ∈ a.primeFactors ∩ b.primeFactors, id x := Nat.le_mul_of_pos_right _ h1
    _ = radical a * radical b := Finset.prod_union_inter

lemma radical_le_four_pow {y b : ℕ} (hy : ∀ p, p.Prime → p ∣ y → p ≤ b) :
    radical y ≤ 4 ^ b := by
  unfold radical
  have hsub : y.primeFactors ⊆ (primorial b).primeFactors := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [Nat.mem_primeFactors]
    exact ⟨hpr, hpr.dvd_primorial_iff.2 (hy p hpr (Nat.dvd_of_mem_primeFactors hp)),
      (primorial_pos b).ne'⟩
  calc y.primeFactors.prod id ≤ primorial b :=
        Nat.le_of_dvd (primorial_pos b)
          ((Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _))
    _ ≤ 4 ^ b := primorial_le_four_pow b

lemma factorization_radical {x p : ℕ} :
    (radical x).factorization p = if p ∈ x.primeFactors then 1 else 0 := by
  show (∏ q ∈ x.primeFactors, q).factorization p = _
  rw [Nat.factorization_prod (fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero),
    Finsupp.finsetSum_apply]
  have h : ∀ q ∈ x.primeFactors, q.factorization p = if q = p then 1 else 0 := by
    intro q hq
    rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']

lemma card_filter_dvd_le (a d p : ℕ) :
    #{i ∈ range d | p ∣ a + 1 + i} ≤ d / p + 1 := by
  have hinj : Set.InjOn (fun i => i / p) (({i ∈ range d | p ∣ a + 1 + i} : Finset ℕ) : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
    simp only at hij
    have h1 : (a + 1 + i) % p = (a + 1 + j) % p := by
      rw [Nat.mod_eq_zero_of_dvd hi.2, Nat.mod_eq_zero_of_dvd hj.2]
    have hmod : i % p = j % p := Nat.ModEq.add_left_cancel' (a + 1) h1
    have e1 := Nat.div_add_mod i p
    have e2 := Nat.div_add_mod j p
    rw [hij, hmod] at e1
    exact e1.symm.trans e2
  calc #{i ∈ range d | p ∣ a + 1 + i} ≤ #(range (d / p + 1)) := by
        refine Finset.card_le_card_of_injOn (fun i => i / p) ?_ hinj
        intro i hi
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, Finset.coe_range,
          Set.mem_Iio] at hi ⊢
        exact Nat.lt_succ_of_le (Nat.div_le_div_right hi.1.le)
    _ = d / p + 1 := Finset.card_range _

/-- The product of the radicals of `a + 1, …, a + d` divides `b# · d!` when every prime factor
of these numbers is at most `b`. -/
lemma prod_radical_dvd {a d b : ℕ}
    (hprime : ∀ i < d, ∀ p, p.Prime → p ∣ a + 1 + i → p ≤ b) :
    ∏ i ∈ range d, radical (a + 1 + i) ∣ primorial b * d ! := by
  have hne : ∀ i ∈ range d, radical (a + 1 + i) ≠ 0 := fun i _ => Nat.one_le_iff_ne_zero.mp one_le_radical
  have hL : ∏ i ∈ range d, radical (a + 1 + i) ≠ 0 := Finset.prod_ne_zero_iff.2 hne
  have hR : primorial b * d ! ≠ 0 :=
    Nat.mul_ne_zero (primorial_pos b).ne' (Nat.factorial_ne_zero d)
  rw [← Nat.factorization_le_iff_dvd hL hR]
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  simp_rw [factorization_radical]
  rw [Finset.sum_boole, Nat.cast_id,
    Nat.factorization_mul (primorial_pos b).ne' (Nat.factorial_ne_zero d), Finsupp.add_apply]
  by_cases hpb : p ≤ b
  · have h1 : 1 ≤ (primorial b).factorization p :=
      (hp.dvd_iff_one_le_factorization (primorial_pos b).ne').1 (hp.dvd_primorial_iff.2 hpb)
    have h2 : d / p ≤ (d !).factorization p := by
      rw [Nat.factorization_factorial hp (show Nat.log p d < Nat.log p d + 2 by omega)]
      have := Finset.single_le_sum (f := fun i => d / p ^ i) (fun _ _ => Nat.zero_le _)
        (show 1 ∈ Ico 1 (Nat.log p d + 2) by simp)
      simpa using this
    have h3 : #{i ∈ range d | p ∈ (a + 1 + i).primeFactors} ≤ #{i ∈ range d | p ∣ a + 1 + i} :=
      Finset.card_le_card (fun i hi => by
        simp only [Finset.mem_filter] at hi ⊢
        exact ⟨hi.1, Nat.dvd_of_mem_primeFactors hi.2⟩)
    have h4 := card_filter_dvd_le a d p
    omega
  · have h0 : #{i ∈ range d | p ∈ (a + 1 + i).primeFactors} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi hpi
      exact hpb (hprime i (Finset.mem_range.1 hi) p hp (Nat.dvd_of_mem_primeFactors hpi))
    omega

/-! ### abc on consecutive integers -/

lemma pairwise_coprime_of_add {a b c : ℕ} (hab : a.Coprime b) (habc : a + b = c) :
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

/-- abc with `ε = 1` on `x + 1 = x + 1`. -/
lemma abc_pair (h : MasserOesterle) : ∃ K : ℝ, 0 < K ∧ ∀ x : ℕ, 1 ≤ x →
    ((x + 1 : ℕ) : ℝ) < K * ((radical x * radical (x + 1) : ℕ) : ℝ) ^ 2 := by
  obtain ⟨K, hK⟩ := h 1 one_pos
  have base : ∀ x : ℕ, 1 ≤ x →
      ((x + 1 : ℕ) : ℝ) < K * ((radical (x * 1 * (x + 1)) : ℕ) : ℝ) ^ 2 := by
    intro x hx
    have hlt := hK x 1 (x + 1) (by omega) one_pos (by omega)
      (pairwise_coprime_of_add (Nat.coprime_one_right x) rfl) rfl
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] at hlt
    exact_mod_cast hlt
  have hK0 : 0 < K := by
    have h1 := base 1 le_rfl
    by_contra hK0
    push Not at hK0
    have : K * ((radical (1 * 1 * (1 + 1)) : ℕ) : ℝ) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hK0 (sq_nonneg _)
    have : (0 : ℝ) < ((1 + 1 : ℕ) : ℝ) := by positivity
    linarith
  refine ⟨K, hK0, fun x hx => ?_⟩
  have hrad : radical (x * 1 * (x + 1)) ≤ radical x * radical (x + 1) := by
    rw [mul_one]
    exact rad_mul_le x (x + 1)
  have hcast : ((radical (x * 1 * (x + 1)) : ℕ) : ℝ) ≤ ((radical x * radical (x + 1) : ℕ) : ℝ) := by
    exact_mod_cast hrad
  calc ((x + 1 : ℕ) : ℝ) < K * ((radical (x * 1 * (x + 1)) : ℕ) : ℝ) ^ 2 := base x hx
    _ ≤ K * ((radical x * radical (x + 1) : ℕ) : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcast 2) hK0.le

/-- Multiply abc over the `e` consecutive pairs in `a + 1, …, a + e + 1`. -/
lemma step_A {K : ℝ} (hK0 : 0 < K)
    (hK : ∀ x : ℕ, 1 ≤ x → ((x + 1 : ℕ) : ℝ) < K * ((radical x * radical (x + 1) : ℕ) : ℝ) ^ 2)
    {a e b : ℕ} (ha : 1 ≤ a) (hprime : ∀ i < e + 1, ∀ p, p.Prime → p ∣ a + 1 + i → p ≤ b) :
    (e : ℝ) * Real.log a ≤ e * Real.log K + 4 * (b * Real.log 4 + Real.log ((e + 1) ! : ℝ)) := by
  set r : ℕ → ℕ := fun i => radical (a + 1 + i) with hr
  have hr1 : ∀ i, 1 ≤ r i := fun i => one_le_radical
  set P : ℕ := ∏ i ∈ range (e + 1), r i with hP
  have hPle : P ≤ 4 ^ b * (e + 1) ! := by
    have hdvd : P ∣ primorial b * (e + 1) ! := prod_radical_dvd hprime
    calc P ≤ primorial b * (e + 1) ! :=
          Nat.le_of_dvd (Nat.mul_pos (primorial_pos b) (Nat.factorial_pos _)) hdvd
      _ ≤ 4 ^ b * (e + 1) ! := Nat.mul_le_mul_right _ (primorial_le_four_pow b)
  have hP1 : ∏ i ∈ range e, r i ≤ P := by
    rw [hP, Finset.prod_range_succ]
    exact Nat.le_mul_of_pos_right _ (hr1 e)
  have hP2 : ∏ i ∈ range e, r (i + 1) ≤ P := by
    rw [hP, Finset.prod_range_succ']
    exact Nat.le_mul_of_pos_right _ (hr1 0)
  have hpair : ∀ i ∈ range e,
      (a : ℝ) ≤ K * ((r i : ℝ) ^ 2 * (r (i + 1) : ℝ) ^ 2) := by
    intro i _
    have h := hK (a + 1 + i) (by omega)
    have hri : r (i + 1) = radical (a + 1 + i + 1) := by
      simp only [hr, ← Nat.add_assoc]
    have h2 : (a : ℝ) ≤ ((a + 1 + i + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : a ≤ a + 1 + i + 1)
    rw [hri]
    push_cast at h ⊢
    nlinarith
  have hprod : ∏ i ∈ range e, (a : ℝ) ≤
      ∏ i ∈ range e, (K * ((r i : ℝ) ^ 2 * (r (i + 1) : ℝ) ^ 2)) :=
    Finset.prod_le_prod₀ (fun _ _ => by positivity) hpair
  rw [Finset.prod_const, Finset.card_range, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow] at hprod
  have hP1' : ∏ i ∈ range e, (r i : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP1
  have hP2' : ∏ i ∈ range e, (r (i + 1) : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP2
  have hPle' : (P : ℝ) ≤ (4 : ℝ) ^ b * ((e + 1) ! : ℝ) := by exact_mod_cast hPle
  have hX0 : (0 : ℝ) < (4 : ℝ) ^ b * ((e + 1) ! : ℝ) := by positivity
  have hbound : (a : ℝ) ^ e ≤ K ^ e * ((4 : ℝ) ^ b * ((e + 1) ! : ℝ)) ^ 4 := by
    have h0 : 0 ≤ ∏ i ∈ range e, (r i : ℝ) := by positivity
    have h0' : 0 ≤ ∏ i ∈ range e, (r (i + 1) : ℝ) := by positivity
    have hq1 : (∏ i ∈ range e, (r i : ℝ)) ^ 2 ≤ ((4 : ℝ) ^ b * ((e + 1) ! : ℝ)) ^ 2 :=
      pow_le_pow_left₀ h0 (hP1'.trans hPle') 2
    have hq2 : (∏ i ∈ range e, (r (i + 1) : ℝ)) ^ 2 ≤ ((4 : ℝ) ^ b * ((e + 1) ! : ℝ)) ^ 2 :=
      pow_le_pow_left₀ h0' (hP2'.trans hPle') 2
    calc (a : ℝ) ^ e ≤ K ^ e * ((∏ i ∈ range e, (r i : ℝ)) ^ 2 *
          (∏ i ∈ range e, (r (i + 1) : ℝ)) ^ 2) := hprod
      _ ≤ K ^ e * (((4 : ℝ) ^ b * ((e + 1) ! : ℝ)) ^ 2 * ((4 : ℝ) ^ b * ((e + 1) ! : ℝ)) ^ 2) := by
          gcongr
      _ = K ^ e * ((4 : ℝ) ^ b * ((e + 1) ! : ℝ)) ^ 4 := by ring
  have ha0 : (0 : ℝ) < (a : ℝ) ^ e := by
    have : (0 : ℝ) < a := by exact_mod_cast ha
    positivity
  have hlog := Real.log_le_log ha0 hbound
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-! ### The real-variable endgame -/

lemma final_bound (κ : ℝ) (hκ : 0 ≤ κ) : ∃ L0 : ℝ, ∀ L e b : ℝ, 2 ≤ L → 1 ≤ e → 1 ≤ b →
    e + 1 ≤ 4 * L ^ 2 →
    e * L ≤ e * κ + 6 * b + 4 * ((e + 1) * Real.log (e + 1)) →
    b * (Real.log b - 1) ≤ (e + 1) * (L + 2) → L ≤ L0 := by
  refine ⟨2 * κ + 250 + 12 * Real.exp 49, fun L e b hL he hb hde hA hB => ?_⟩
  have hL0 : 0 < L := by linarith
  have hexp := Real.exp_pos 49
  have hlog_e1 : 0 ≤ Real.log (e + 1) := Real.log_nonneg (by linarith)
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  by_cases hX : e * (L - κ) ≤ 8 * ((e + 1) * Real.log (e + 1))
  · have hE : 8 * ((e + 1) * Real.log (e + 1)) ≤ e * (16 * Real.log (e + 1)) := by
      nlinarith [mul_nonneg (sub_nonneg.2 he) hlog_e1]
    have h1 : L - κ ≤ 16 * Real.log (e + 1) :=
      le_of_mul_le_mul_left (hX.trans hE) (by linarith)
    have h2 : Real.log (e + 1) ≤ Real.log 4 + 2 * Real.log L := by
      have := Real.log_le_log (by linarith) hde
      rwa [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat] at this
    have h3 : Real.log L ≤ L / 64 + Real.log 64 - 1 := by
      have := Real.log_le_sub_one_of_pos (show 0 < L / 64 by positivity)
      rw [Real.log_div hL0.ne' (by norm_num)] at this
      linarith
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have h5 : Real.log 64 = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
      norm_num
    norm_num at hl2 hl2'
    linarith
  · push Not at hX
    have hY : e * (L - κ) < 12 * b := by linarith
    by_cases hLk : L ≤ 2 * κ + 4
    · linarith
    push Not at hLk
    have hLk' : L + 2 ≤ 2 * (L - κ) := by linarith
    have hpos : 0 < L - κ := by linarith
    have hmul : (e + 1) * (L + 2) ≤ (2 * e) * (2 * (L - κ)) :=
      mul_le_mul (by linarith) hLk' (by linarith) (by linarith)
    have hb1 : b * (Real.log b - 1) < b * 48 := by nlinarith
    have hlogb : Real.log b - 1 < 48 := lt_of_mul_lt_mul_left hb1 (by linarith)
    have hbexp : b < Real.exp 49 := by
      rw [← Real.exp_log (by linarith : 0 < b)]
      exact Real.exp_lt_exp.2 (by linarith)
    have hLe : L - κ ≤ e * (L - κ) := by nlinarith
    linarith

/-! ### Every solution is bounded -/

theorem bound_of_abc (h : MasserOesterle) : ∃ N : ℕ, ∀ x ∈ S, x.1 ≤ N := by
  obtain ⟨K, hK0, hK⟩ := abc_pair h
  set K1 := max K 1 with hK1_def
  have hK1 : 1 ≤ K1 := le_max_right _ _
  have hKK1 : Real.log K ≤ Real.log K1 := Real.log_le_log hK0 (le_max_left _ _)
  have hκ : 0 ≤ Real.log K1 := Real.log_nonneg hK1
  obtain ⟨L0, hL0⟩ := final_bound (Real.log K1) hκ
  refine ⟨⌈K * 256 ^ B0⌉₊ + 2 * ⌈Real.exp L0⌉₊ + 20, ?_⟩
  rintro ⟨n, l⟩ ⟨hfact, hpair, hhead, hgt1⟩
  show n ≤ _
  -- unpack `l = a :: b :: rest`
  rcases l with _ | ⟨a, t⟩
  · simp at hhead hfact
    omega
  simp only [List.headI_cons] at hhead
  have hpa : ∀ x ∈ t, x ≤ a := fun x hx => (List.pairwise_cons.mp hpair).1 x hx
  have ha2 : 2 ≤ a := hgt1 a List.mem_cons_self
  rcases t with _ | ⟨b, rest⟩
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hfact
    have hlt : a ! < n ! := (Nat.factorial_lt (by omega : 0 < a)).mpr (by omega)
    omega
  set t := b :: rest with ht_def
  have hbt : b ∈ t := List.mem_cons_self
  have htb : ∀ x ∈ t, x ≤ b := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_rfl
    · exact (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).1 x hx'
  have ht2 : ∀ x ∈ t, 2 ≤ x := fun x hx => hgt1 x (List.mem_cons_of_mem _ hx)
  have hba : b ≤ a := hpa b hbt
  have hb2 : 2 ≤ b := ht2 b hbt
  -- `n = a + (e + 1)` with `e ≥ 1`
  obtain ⟨e, rfl⟩ : ∃ e, n = a + (e + 1) := ⟨n - a - 1, by omega⟩
  have he : 1 ≤ e := by omega
  set Q := (t.map Nat.factorial).prod with hQ_def
  have hfact' : (a + (e + 1)) ! = a ! * Q := by
    rw [hfact]
    simp [hQ_def, ht_def]
  have hQprod : Q = ∏ i ∈ range (e + 1), (a + 1 + i) :=
    Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos a) (hfact'.symm.trans (factorial_add_eq a _))
  have hprime : ∀ i < e + 1, ∀ p, p.Prime → p ∣ a + 1 + i → p ≤ b := by
    intro i hi p hp hpd
    have hdvd : p ∣ Q := by
      rw [hQprod]
      exact hpd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hi))
    obtain ⟨x, hx, hpx⟩ := prime_le_of_dvd_prod_map_factorial hp hdvd
    exact hpx.trans (htb x hx)
  -- Bertrand: `n ≤ 2 a + 1`
  have hn2a : a + (e + 1) ≤ 2 * a + 1 := by
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul ((a + (e + 1)) / 2) (by omega)
    by_contra hcon
    have hpa' : a < p := by omega
    have := hprime (p - a - 1) (by omega) p hp (by rw [show a + 1 + (p - a - 1) = p by omega])
    omega
  by_cases hbB : b < B0
  · -- abc on `(n - 1) + 1 = n`
    have h1 := hK (a + e) (by omega)
    have hr1 : radical (a + e) ≤ 4 ^ b :=
      radical_le_four_pow (fun p hp hd => hprime (e - 1) (by omega) p hp
        (by rw [show a + 1 + (e - 1) = a + e by omega]; exact hd))
    have hr2 : radical (a + e + 1) ≤ 4 ^ b :=
      radical_le_four_pow (fun p hp hd => hprime e (by omega) p hp
        (by rw [show a + 1 + e = a + e + 1 by omega]; exact hd))
    have hr : radical (a + e) * radical (a + e + 1) ≤ 4 ^ B0 * 4 ^ B0 :=
      Nat.mul_le_mul (hr1.trans (Nat.pow_le_pow_right (by norm_num) hbB.le))
        (hr2.trans (Nat.pow_le_pow_right (by norm_num) hbB.le))
    have hr' : ((radical (a + e) * radical (a + e + 1) : ℕ) : ℝ) ≤ (4 : ℝ) ^ B0 * 4 ^ B0 := by
      exact_mod_cast hr
    have hsq : ((radical (a + e) * radical (a + e + 1) : ℕ) : ℝ) ^ 2 ≤ (256 : ℝ) ^ B0 := by
      calc ((radical (a + e) * radical (a + e + 1) : ℕ) : ℝ) ^ 2
          ≤ ((4 : ℝ) ^ B0 * 4 ^ B0) ^ 2 := pow_le_pow_left₀ (by positivity) hr' 2
        _ = (256 : ℝ) ^ B0 := by
          rw [← mul_pow, ← pow_mul, mul_comm B0 2, pow_mul]
          norm_num
    have hn : ((a + (e + 1) : ℕ) : ℝ) < K * 256 ^ B0 := by
      have : ((a + e + 1 : ℕ) : ℝ) = ((a + (e + 1) : ℕ) : ℝ) := by push_cast; ring
      rw [← this]
      exact h1.trans_le (mul_le_mul_of_nonneg_left hsq hK0.le)
    have := Nat.le_ceil (K * 256 ^ B0)
    have : a + (e + 1) ≤ ⌈K * 256 ^ B0⌉₊ := by exact_mod_cast (hn.le.trans this)
    omega
  push Not at hbB
  by_cases ha8 : a ≤ 7
  · omega
  push Not at ha8
  -- real data
  have haR : (8 : ℝ) ≤ a := by exact_mod_cast ha8
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  norm_num at hl2 hl2'
  set L := Real.log (a : ℝ) with hL_def
  have hL2 : 2 ≤ L := by
    have : Real.log 8 ≤ L := Real.log_le_log (by norm_num) haR
    have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    linarith
  -- Step 2: `e + 1 ≤ 4 L ^ 2`
  have hV : Q.factorization 2 ≤ (e + 1) + Nat.log 2 a + 1 := by
    have h1 := v2_factorial_add_digits (a + (e + 1))
    have h2 := v2_factorial_add_digits a
    have h3 := digits_two_sum_le a
    have h4 : ((a + (e + 1)) !).factorization 2 = (a !).factorization 2 + Q.factorization 2 := by
      rw [hfact', Nat.factorization_mul (Nat.factorial_ne_zero a)
        (list_prod_factorial_pos t).ne', Finsupp.add_apply]
    omega
  have hVsum : Q.factorization 2 = (t.map fun x ↦ (x !).factorization 2).sum :=
    factorization_prod_map_factorial t
  have hlogQ : Real.log (Q : ℝ) ≤ (Q.factorization 2 : ℝ) * (Real.log b - 1 / 2) := by
    rw [hQ_def, log_prod_map_factorial, hVsum]
    exact sum_log_factorial_le hbB ht2 htb
  have hQlow : (a + 1) ^ (e + 1) ≤ Q := by
    rw [hQprod]
    calc (a + 1) ^ (e + 1) = ∏ _i ∈ range (e + 1), (a + 1) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ range (e + 1), (a + 1 + i) :=
          Finset.prod_le_prod (fun i _ => Nat.le_add_right _ _)
  have hlogQlow : ((e + 1 : ℕ) : ℝ) * L ≤ Real.log (Q : ℝ) := by
    have h1 : ((a : ℝ)) ^ (e + 1) ≤ (Q : ℝ) := by
      have : (a : ℝ) ^ (e + 1) ≤ ((a + 1 : ℕ) : ℝ) ^ (e + 1) :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ a) _
      exact this.trans (by exact_mod_cast hQlow)
    have := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow] at this
  have hlb : Real.log b ≤ L := Real.log_le_log (by exact_mod_cast (by omega : 0 < b))
    (by exact_mod_cast hba)
  have hVR : (Q.factorization 2 : ℝ) ≤ (e : ℝ) + 2 + 1.45 * L := by
    have h1 : (Q.factorization 2 : ℝ) ≤ ((e + 1 + Nat.log 2 a + 1 : ℕ) : ℝ) := by
      exact_mod_cast hV
    have h2 := natLog_two_le a (by omega)
    have h3 := inv_log_two_le
    have h4 : L / Real.log 2 ≤ 1.45 * L := by
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_right h3 (by linarith)
    push_cast at h1
    linarith
  have hde : (e : ℝ) + 1 ≤ 4 * L ^ 2 := by
    have hV0 : (0 : ℝ) ≤ (Q.factorization 2 : ℝ) := by positivity
    have h1 : (Q.factorization 2 : ℝ) * (Real.log b - 1 / 2) ≤
        (Q.factorization 2 : ℝ) * (L - 1 / 2) := mul_le_mul_of_nonneg_left (by linarith) hV0
    have h2 : (Q.factorization 2 : ℝ) * (L - 1 / 2) ≤ ((e : ℝ) + 2 + 1.45 * L) * (L - 1 / 2) :=
      mul_le_mul_of_nonneg_right hVR (by linarith)
    push_cast at hlogQlow
    nlinarith
  -- Step 3
  have hA := step_A hK0 hK (by omega : 1 ≤ a) hprime
  have hfe := log_factorial_le (e + 1)
  have hl4 : Real.log 4 ≤ 1.5 := by
    have : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hA' : (e : ℝ) * L ≤ e * Real.log K1 + 6 * b +
      4 * (((e : ℝ) + 1) * Real.log ((e : ℝ) + 1)) := by
    have he0 : (0 : ℝ) ≤ e := by positivity
    have hb0 : (0 : ℝ) ≤ b := by positivity
    have : (e : ℝ) * Real.log K ≤ e * Real.log K1 := mul_le_mul_of_nonneg_left hKK1 he0
    push_cast at hfe
    nlinarith
  -- Step 4
  have hB : (b : ℝ) * (Real.log b - 1) ≤ ((e : ℝ) + 1) * (L + 2) := by
    have h1 := mul_log_sub_one_le_log_factorial (m := b) (by omega)
    have hbQ : b ! ≤ Q := Nat.le_of_dvd (list_prod_factorial_pos t)
      (List.dvd_prod (List.mem_map_of_mem hbt))
    have hQn : Q ≤ (a + (e + 1)) ^ (e + 1) := by
      rw [hQprod]
      calc ∏ i ∈ range (e + 1), (a + 1 + i) ≤ ∏ _i ∈ range (e + 1), (a + (e + 1)) :=
            Finset.prod_le_prod (fun i hi => by
              have := Finset.mem_range.1 hi
              omega)
        _ = (a + (e + 1)) ^ (e + 1) := by rw [Finset.prod_const, Finset.card_range]
    have h2 : ((b ! : ℕ) : ℝ) ≤ ((a + (e + 1) : ℕ) : ℝ) ^ (e + 1) := by
      exact_mod_cast hbQ.trans hQn
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have h4 : ((a + (e + 1) : ℕ) : ℝ) ≤ 3 * a := by
      have : a + (e + 1) ≤ 3 * a := by omega
      exact_mod_cast this
    have h5 : Real.log ((a + (e + 1) : ℕ) : ℝ) ≤ Real.log 3 + L := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) h4
    have h6 : Real.log (3 : ℝ) ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    have he0 : (0 : ℝ) ≤ (e : ℝ) + 1 := by positivity
    have h7 : ((e + 1 : ℕ) : ℝ) * Real.log ((a + (e + 1) : ℕ) : ℝ) ≤ ((e : ℝ) + 1) * (L + 2) := by
      have hc : ((e + 1 : ℕ) : ℝ) = (e : ℝ) + 1 := by push_cast; ring
      rw [hc]
      exact mul_le_mul_of_nonneg_left (by linarith) he0
    linarith
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have heR : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hLL0 := hL0 L e b hL2 heR hbR hde hA' hB
  -- conclude `n ≤ 2 a + 1 ≤ 2 exp L0 + 1`
  have haexp : (a : ℝ) ≤ Real.exp L0 := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < a)]
    exact Real.exp_le_exp.2 hLL0
  have hceil : a ≤ ⌈Real.exp L0⌉₊ := by exact_mod_cast haexp.trans (Nat.le_ceil _)
  omega

/-! ### Finiteness (adapted from synsis/CanonLeanBridge, Apache-2.0) -/

lemma finite_of_bound {N₀ : ℕ} (hN₀ : ∀ x ∈ S, x.1 ≤ N₀) : S.Finite := by
  let B : Set (ℕ × List ℕ) :=
    ⋃ n ≤ N₀, ⋃ k ≤ N₀ !,
      (fun f : Fin k → Fin (N₀ + 1) ↦ (n, (List.ofFn fun i ↦ (f i : ℕ)))) '' Set.univ
  have hB_fin : B.Finite := by
    refine (Set.finite_le_nat N₀).biUnion fun n _ ↦ ?_
    refine (Set.finite_le_nat (N₀ !)).biUnion fun k _ ↦ ?_
    exact Set.finite_univ.image _
  refine hB_fin.subset ?_
  rintro ⟨n, l⟩ hmem
  have hn_le : n ≤ N₀ := hN₀ (n, l) hmem
  rcases hmem with ⟨hfact, _, _, hgt1⟩
  have hlen_le : l.length ≤ N₀ ! := by
    have hpow : ∀ m : List ℕ, (∀ a ∈ m, 1 < a) → 2 ^ m.length ≤ (m.map Nat.factorial).prod := by
      intro m
      induction m with
      | nil => intro _; simp
      | cons a t ih =>
          intro hm
          simp only [List.length_cons, pow_succ, List.map_cons, List.prod_cons]
          have ha : 2 ≤ a ! := Nat.factorial_le (hm a List.mem_cons_self)
          have ht := ih (fun x hx ↦ hm x (List.mem_cons_of_mem _ hx))
          calc
            2 ^ t.length * 2 = 2 * 2 ^ t.length := mul_comm _ _
            _ ≤ a ! * (t.map Nat.factorial).prod := Nat.mul_le_mul ha ht
    have h0 : 2 ^ l.length ≤ n ! := by rw [hfact]; exact hpow l hgt1
    have h1 : l.length ≤ 2 ^ l.length := Nat.lt_two_pow_self.le
    have h2 : n ! ≤ N₀ ! := Nat.factorial_le hn_le
    omega
  have hall_le : ∀ a ∈ l, a ≤ N₀ := fun a ha ↦ by
    have hdvd : a ! ∣ (l.map Nat.factorial).prod :=
      List.dvd_prod (List.mem_map_of_mem ha)
    rw [← hfact] at hdvd
    have hle : a ! ≤ n ! := Nat.le_of_dvd (Nat.factorial_pos n) hdvd
    by_contra hgt
    push Not at hgt
    have hn_lt_a : n < a := by omega
    have hlt : n ! < a ! := by
      rcases eq_or_ne n 0 with rfl | hn0
      · have : 2 ≤ a ! := Nat.factorial_le (hgt1 a ha)
        simp at hle
        omega
      · exact (Nat.factorial_lt (Nat.pos_of_ne_zero hn0)).mpr hn_lt_a
    omega
  simp only [B, Set.mem_iUnion, Set.mem_image, Set.mem_univ, true_and]
  refine ⟨n, hn_le, l.length, hlen_le,
    fun i ↦ ⟨l.get i, Nat.lt_succ_of_le (hall_le (l.get i) (List.get_mem l i))⟩, ?_⟩
  ext1
  · rfl
  · simp

/-! ### Main theorems -/

/-- Erdős 373 from the abc conjecture: `S` is finite. -/
theorem erdos_373_of_abc (h : MasserOesterle) : FC_erdos_373 := by
  obtain ⟨N, hN⟩ := bound_of_abc h
  exact finite_of_bound hN

end AbcCond.Erdos373

end Part373
