module

public import Mathlib
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JointRadical
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
public import OAI.NumberTheory.Transcendence.Arith.Gauge.Basic
public import OAI.NumberTheory.Transcendence.Arith.Place.Value
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic

/-!
# Divisors of `n` just above `√n`, from the joint radical bound

`OAI.NumberTheory.Vojta.Unbounded.LinearForms.JointRadicalBound` is the joint radical bound of
openai/math (https://github.com/openai/math, commit `0a7d702`): for a finite index type `ι` and
`η > 0` there is a nonzero polynomial `P` such that, for every number field `K` and every
`z : ι → K` off `P = 0` with no coordinate `0` or `1`,
`(1 - η) * ∑ i, height (z i) ≤ mean (jointRad z) + C * cost u K`.

`Erdos886Route.main` derives from it: for `ε > 0` there is `K` such that, for all large `n`, every
set of divisors `d` of `n` with `√n < d < √n + n ^ (1/2 - ε)` has at most `K` elements.

Proof. Let `d₀` be the least such divisor and `d₁, …, d_k` others, `k = ⌈4/ε⌉₊ + 1`. Put
`z_i = d_i / d₀ = A_i / B_i` in lowest terms. Then `A_i ∣ n`, `B_i ∣ n`, and
`A_i / (A_i - B_i) = d_i / (d_i - d₀) > n ^ ε`. Every prime of `z_i (1 - z_i)` divides
`M = n ∏ (A_i - B_i)`, so `mean (jointRad z) ≤ log M`. With `height z_i ≥ log A_i` and
`log A_i ≤ log n`, the bound gives `log n < C'`, false for large `n`. The polynomial `P`
excludes at most `deg P` values of each coordinate (`MvPolynomial.eq_zero_of_eval_zero_at_prod_finset`),
so more than `deg P + 1` divisors give a point off `P = 0`.
-/

@[expose] public section

noncomputable section

namespace Erdos886Route

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Unbounded.LinearForms
open scoped NumberField

lemma roi_natCast (m : ℕ) : ((m : 𝓞 ℚ) : ℚ) = m :=
  map_natCast (algebraMap (𝓞 ℚ) ℚ) m

lemma inf_abv_natCast (w : NumberField.InfinitePlace ℚ) (m : ℕ) :
    (Place.inf w).abv (m : ℚ) = m := by
  rw [Place.abv_inf]
  first
  | (show w (m : ℚ) = (m : ℝ); rw [Rat.infinitePlace_apply]; simp)
  | (have h := Rat.infinitePlace_apply w (m : ℚ); simp at h; exact h)

lemma fin_abv_natCast_eq_one (v : FinPlace ℚ) {m : ℕ} (h : ¬ v.resPrime.val ∣ m) :
    v.abv (m : ℚ) = 1 := by
  have h1 := (v.abv_eq_one_iff (m : 𝓞 ℚ)).mpr (fun hm => h ((v.natCast_mem m).mp hm))
  rwa [roi_natCast] at h1

lemma fin_log_abv_le (v : FinPlace ℚ) {m : ℕ} (hm : m ≠ 0) (h : v.resPrime.val ∣ m) :
    Real.log (v.abv (m : ℚ)) ≤ -(Real.log (v.resPrime.val : ℝ) / v.e) := by
  have h1 := (v.mem_pow_iff (m : 𝓞 ℚ) 1).mp (by rw [pow_one]; exact (v.natCast_mem m).mpr h)
  rw [roi_natCast] at h1
  have hpos : 0 < v.abv (m : ℚ) := v.abv.pos (by exact_mod_cast hm)
  have h2 := Real.log_le_log hpos h1
  have hp : (0 : ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.prop.pos
  have h4 : Real.log v.step = Real.log (v.resPrime.val : ℝ) / v.e := by
    unfold FinPlace.step
    rw [Real.log_rpow hp, div_eq_inv_mul]
  have h3 : Real.log (v.step ^ (-((1 : ℕ) : ℤ))) = -(Real.log (v.resPrime.val : ℝ) / v.e) := by
    rw [Real.log_zpow, h4]; push_cast; ring
  first
  | exact h2.trans_eq h3
  | (calc Real.log (v.abv (m : ℚ)) ≤ Real.log (v.step ^ (-((1 : ℕ) : ℤ))) := h2
      _ = -(Real.log (v.resPrime.val : ℝ) / v.e) := h3)
  | (rw [h3] at h2; exact h2)
  | (have h1' : v.abv (m : ℚ) ≤ v.step⁻¹ := by simpa using h1
     have h2' := Real.log_le_log hpos h1'
     rw [Real.log_inv, h4] at h2'
     exact h2')

lemma jointRad_le_pt {ι : Type} [Fintype ι] (z : ι → ℚ) (M : ℕ) (hM : M ≠ 0)
    (hz : ∀ v : FinPlace ℚ, ¬ v.resPrime.val ∣ M → ∀ i, v.abv (z i) = 1 ∧ v.abv (1 - z i) = 1)
    (v : Place ℚ) :
    jointRad z v ≤ -Real.log (Gauge.abv v (M : ℚ)) + Gauge.arch v (Real.log M) := by
  cases v with
  | inf w =>
    have e1 : jointRad z (Place.inf w) = 0 := by
      unfold jointRad; split_ifs <;> rfl
    have e2 : Gauge.abv (Place.inf w) (M : ℚ) = (M : ℝ) := inf_abv_natCast w M
    have e3 : Gauge.arch (Place.inf w) (Real.log M) = Real.log M :=
      Gauge.arch_eq (Place.isInf_inf w) _
    rw [e1, e2, e3]; linarith
  | fin u =>
    have e3 : Gauge.arch (Place.fin u) (Real.log M) = 0 := Gauge.arch_eq_zero (Place.not_isInf_fin u) _
    have e2 : Gauge.abv (Place.fin u) (M : ℚ) = u.abv (M : ℚ) := rfl
    rw [e3, e2, add_zero]
    by_cases hp : u.resPrime.val ∣ M
    · have hl := fin_log_abv_le u hM hp
      have hs : jointRad z (Place.fin u) ≤ Real.log (u.resPrime.val : ℝ) / u.e := by
        unfold jointRad
        split_ifs
        · first
          | positivity
          | exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
        · exact le_rfl
      linarith
    · have e1 : jointRad z (Place.fin u) = 0 := by
        unfold jointRad
        split_ifs with hc
        · rfl
        · exact (hc (fun i => hz u hp i)).elim
      simp [e1, fin_abv_natCast_eq_one u hp]

theorem mean_jointRad_le {ι : Type} [Fintype ι] (z : ι → ℚ) (h0 : ∀ i, z i ≠ 0)
    (h1 : ∀ i, z i ≠ 1) (M : ℕ) (hM : M ≠ 0)
    (hz : ∀ v : FinPlace ℚ, ¬ v.resPrime.val ∣ M → ∀ i, v.abv (z i) = 1 ∧ v.abv (1 - z i) = 1) :
    Gauge.mean (jointRad z) ≤ Real.log M := by
  have hJ := Gauge.Light.hasMean (light_jointRad h0 h1)
  have hG := (Gauge.hasMean_log (P := Place ℚ) (M : ℚ)).neg.add
    (Gauge.hasMean_arch (P := Place ℚ) (Real.log M))
  have key := Gauge.HasMean.le hJ hG (jointRad_le_pt z M hM hz)
  linarith

lemma reduced_parts {d d₀ : ℕ} (h0 : 0 < d₀) (hlt : d₀ < d) :
    ∃ A B : ℕ, 0 < B ∧ B < A ∧ A ∣ d ∧ B ∣ d₀ ∧ (d : ℚ) / d₀ = (A : ℚ) / B ∧
      (A : ℝ) * d₀ = d * B ∧ Real.log A ≤ height ((d : ℚ) / d₀) := by
  have hd0 : (d₀ : ℚ) ≠ 0 := by exact_mod_cast h0.ne'
  have hqpos : (0 : ℚ) < (d : ℚ) / d₀ :=
    div_pos (by exact_mod_cast h0.trans hlt) (by exact_mod_cast h0)
  generalize hq : (d : ℚ) / d₀ = q at hqpos ⊢
  have hnum : 0 < q.num := Rat.num_pos.mpr hqpos
  have hdenN : 0 < q.den := Nat.pos_of_ne_zero q.den_nz
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast hdenN.ne'
  have hA : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
    first
    | rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum.le]
    | (rw [Nat.cast_natAbs, abs_of_nonneg (by exact_mod_cast hnum.le)])
    | (simp only [Nat.cast_natAbs, Int.cast_abs]
       exact abs_of_nonneg (by exact_mod_cast hnum.le))
  have hqe : q = ((q.num.natAbs : ℕ) : ℚ) / (q.den : ℚ) := by
    rw [hA]; exact q.num_div_den.symm
  have hcrQ : ((q.num.natAbs : ℕ) : ℚ) * d₀ = d * q.den := by
    rw [← div_eq_div_iff hden hd0, ← hqe, hq]
  have hcrN : q.num.natAbs * d₀ = d * q.den := by exact_mod_cast hcrQ
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hApos : 0 < q.num.natAbs := Int.natAbs_pos.mpr hnum.ne'
  refine ⟨q.num.natAbs, q.den, hdenN, ?_, ?_, ?_, hqe, ?_, ?_⟩
  · have hR : ((q.num.natAbs : ℕ) : ℝ) * d₀ = d * q.den := by exact_mod_cast hcrN
    by_contra hc
    push_neg at hc
    have hc' : ((q.num.natAbs : ℕ) : ℝ) ≤ q.den := by exact_mod_cast hc
    have e1 := mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (α := ℝ) d₀)
    have e2 : (d₀ : ℝ) * q.den < d * q.den :=
      mul_lt_mul_of_pos_right (by exact_mod_cast hlt) (by exact_mod_cast hdenN)
    linarith
  · exact Nat.Coprime.dvd_of_dvd_mul_right hcop ⟨d₀, hcrN.symm⟩
  · exact Nat.Coprime.dvd_of_dvd_mul_left hcop.symm (Dvd.intro_left d hcrN.symm)
  · exact_mod_cast hcrN
  · have hh : height q = Real.log ((max q.num.natAbs q.den : ℕ) : ℝ) := by
      rw [height_eq, Module.finrank_self, Nat.cast_one, div_one]
      exact Rat.logHeight₁_eq_log_max q
    rw [hh]
    exact Real.log_le_log (by exact_mod_cast hApos) (Nat.cast_le.mpr (le_max_left _ _))

theorem core {k : ℕ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) {ε η C' : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hηε : η ≤ ε / 2) (hkε : 4 ≤ (k : ℝ) * ε)
    (hL : C' < Real.log n) {d₀ : ℕ} (d : Fin k → ℕ) (hd₀n : d₀ ∣ n) (hdn : ∀ i, d i ∣ n)
    (hlt : ∀ i, d₀ < d i) (hd₀ : (n : ℝ) ^ (1 / 2 : ℝ) < d₀)
    (hd : ∀ i, (d i : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) + 1 * (n : ℝ) ^ (1 / 2 - ε))
    (hbound : (1 - η) * ∑ i, height ((d i : ℚ) / d₀) ≤
      Gauge.mean (jointRad fun i => (d i : ℚ) / d₀) + C') : False := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hd₀pos : 0 < d₀ := by
    have : (0 : ℝ) < d₀ := lt_of_le_of_lt (Real.rpow_nonneg hnR.le _) hd₀
    exact_mod_cast this
  have hd0Q : (d₀ : ℚ) ≠ 0 := by exact_mod_cast hd₀pos.ne'
  choose A B hB hBA hAd hBd hz hcr hh using fun i => reduced_parts hd₀pos (hlt i)
  have hL0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hAn : ∀ i, Real.log (A i) ≤ Real.log n := fun i =>
    Real.log_le_log (by exact_mod_cast (hB i).trans (hBA i))
      (by exact_mod_cast Nat.le_of_dvd hn ((hAd i).trans (hdn i)))
  have hkey : ∀ i, ε * Real.log n < Real.log (A i) - Real.log ((A i - B i : ℕ) : ℝ) := by
    intro i
    have hAB : ((A i - B i : ℕ) : ℝ) = (A i : ℝ) - B i := Nat.cast_sub (hBA i).le
    have hc0 : (0 : ℝ) < (A i : ℝ) - B i := by
      have := hBA i; rw [sub_pos]; exact_mod_cast this
    have hdd : (0 : ℝ) < (d i : ℝ) - d₀ := by
      have := hlt i; rw [sub_pos]; exact_mod_cast this
    have hD : (0 : ℝ) < d i := by exact_mod_cast hd₀pos.trans (hlt i)
    have hApos : (0 : ℝ) < A i := by exact_mod_cast (hB i).trans (hBA i)
    have hrel : (A i : ℝ) * ((d i : ℝ) - d₀) = (d i : ℝ) * ((A i : ℝ) - B i) := by
      linear_combination (-1 : ℝ) * hcr i
    have hlog : Real.log (A i) + Real.log ((d i : ℝ) - d₀) =
        Real.log (d i) + Real.log ((A i : ℝ) - B i) := by
      rw [← Real.log_mul hApos.ne' hdd.ne', ← Real.log_mul hD.ne' hc0.ne', hrel]
    have h1 : (1 / 2 : ℝ) * Real.log n < Real.log (d i) := by
      have := Real.log_lt_log (Real.rpow_pos_of_pos hnR _)
        (hd₀.trans (by exact_mod_cast hlt i : (d₀ : ℝ) < d i))
      rwa [Real.log_rpow hnR] at this
    have h2 : Real.log ((d i : ℝ) - d₀) < (1 / 2 - ε) * Real.log n := by
      have h3 : (d i : ℝ) - d₀ < (n : ℝ) ^ (1 / 2 - ε) := by linarith [hd i]
      have := Real.log_lt_log hdd h3
      rwa [Real.log_rpow hnR] at this
    rw [hAB]; linarith
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hsum := Finset.sum_lt_sum_of_nonempty hne (fun i _ => hkey i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_sub_distrib] at hsum
  have hSH : ∑ i, Real.log (A i) ≤ ∑ i, height ((d i : ℚ) / d₀) :=
    Finset.sum_le_sum fun i _ => hh i
  have hSA : ∑ i, Real.log (A i) ≤ (k : ℝ) * Real.log n := by
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ => hAn i
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have hcpos : ∀ i, ((A i - B i : ℕ) : ℝ) ≠ 0 := fun i =>
    Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt (hBA i)).ne'
  have hM0 : n * ∏ i, (A i - B i) ≠ 0 :=
    mul_ne_zero hn.ne' (Finset.prod_ne_zero_iff.mpr fun i _ => (Nat.sub_pos_of_lt (hBA i)).ne')
  have hlogM : Real.log ((n * ∏ i, (A i - B i) : ℕ) : ℝ) =
      Real.log n + ∑ i, Real.log ((A i - B i : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_prod,
      Real.log_mul hnR.ne' (Finset.prod_ne_zero_iff.mpr fun i _ => hcpos i),
      Real.log_prod (s := Finset.univ) (fun i _ => hcpos i)]
  have hjr : Gauge.mean (jointRad fun i => (d i : ℚ) / d₀) ≤
      Real.log ((n * ∏ i, (A i - B i) : ℕ) : ℝ) := by
    refine mean_jointRad_le (fun i => (d i : ℚ) / d₀)
      (fun i => div_ne_zero (by exact_mod_cast (hd₀pos.trans (hlt i)).ne') hd0Q)
      (fun i => by rw [Ne, div_eq_one_iff_eq hd0Q]; exact_mod_cast (hlt i).ne')
      _ hM0 ?_
    intro v hv i
    have hpn : ¬ v.resPrime.val ∣ n := fun h => hv (h.trans (dvd_mul_right n _))
    have hpc : ¬ v.resPrime.val ∣ (A i - B i) := fun h =>
      hv (h.trans ((Finset.dvd_prod_of_mem (fun j => A j - B j) (Finset.mem_univ i)).mul_left n))
    have hpA : ¬ v.resPrime.val ∣ A i := fun h => hpn (h.trans ((hAd i).trans (hdn i)))
    have hpB : ¬ v.resPrime.val ∣ B i := fun h => hpn (h.trans ((hBd i).trans hd₀n))
    have hB0 : (B i : ℚ) ≠ 0 := by exact_mod_cast (hB i).ne'
    have e : (1 : ℚ) - (A i : ℚ) / B i = -(((A i - B i : ℕ) : ℚ) / B i) := by
      first
      | rw [Nat.cast_sub (hBA i).le, ← neg_div, neg_sub, sub_div, div_self hB0]
      | (rw [Nat.cast_sub (hBA i).le]; field_simp; ring)
    show v.abv ((d i : ℚ) / d₀) = 1 ∧ v.abv (1 - (d i : ℚ) / d₀) = 1
    rw [hz i]
    constructor
    · rw [map_div₀, fin_abv_natCast_eq_one v hpA, fin_abv_natCast_eq_one v hpB, div_one]
    · rw [e, AbsoluteValue.map_neg, map_div₀, fin_abv_natCast_eq_one v hpc,
        fin_abv_natCast_eq_one v hpB, div_one]
  have f1 := mul_le_mul_of_nonneg_left hSH (by linarith : (0 : ℝ) ≤ 1 - η)
  have f2 := mul_le_mul_of_nonneg_left hSA hη0
  have hkL : (0 : ℝ) ≤ (k : ℝ) * Real.log n := mul_nonneg (Nat.cast_nonneg k) hL0
  have f3 := mul_le_mul_of_nonneg_right hηε hkL
  have f4 := mul_le_mul_of_nonneg_right hkε hL0
  linarith

lemma aeval_ne_zero {k : ℕ} (P : MvPolynomial (Fin k) ℚ) (x : Fin k → ℚ)
    (h : MvPolynomial.eval x P ≠ 0) (inst : Algebra ℚ ℚ) :
    @MvPolynomial.aeval ℚ ℚ (Fin k) _ _ inst x P ≠ 0 := by
  have key : ∀ f : ℚ →+* ℚ, MvPolynomial.eval₂Hom f x P = MvPolynomial.eval x P := fun f => by
    rw [RingHom.ext_rat f (RingHom.id ℚ)]
    first
    | rfl
    | rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_id]
  rw [MvPolynomial.aeval_eq_eval₂Hom, key]; exact h

/-- For `ε > 0` there is `K` such that, for all large `n`, a set of divisors `d` of `n` with
`√n < d < √n + n ^ (1/2 - ε)` has at most `K` elements. -/
theorem main (hJ : JointRadicalBound) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in Filter.atTop, ∀ S : Finset ℕ,
      (∀ d ∈ S, d ∣ n ∧ (n : ℝ) ^ (1 / 2 : ℝ) < d ∧
        (d : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) + 1 * (n : ℝ) ^ (1 / 2 - ε)) →
      S.card ≤ K := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌈4 / ε⌉₊ + 1 := ⟨_, rfl⟩
  have hk0 : 0 < k := by omega
  have hkε : (4 : ℝ) ≤ (k : ℝ) * ε := by
    have h1 : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hε] at h1
    have h2 : (k : ℝ) = (⌈4 / ε⌉₊ : ℝ) + 1 := by rw [hk, Nat.cast_add, Nat.cast_one]
    rw [h2]; nlinarith
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (ε / 2) (1 / 2) := ⟨_, rfl⟩
  have hηpos : 0 < η := by rw [hη]; exact lt_min (by linarith) (by norm_num)
  have hηε : η ≤ ε / 2 := by rw [hη]; exact min_le_left _ _
  have hη1 : η ≤ 1 / 2 := by rw [hη]; exact min_le_right _ _
  obtain ⟨P, hP0, hP⟩ := hJ (Fin k) η hηpos
  obtain ⟨C, hC⟩ := hP 1 one_pos
  refine ⟨P.totalDegree + 1, ?_⟩
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      C * OAI.NumberTheory.Vojta.Unbounded.cost 1 ℚ < Real.log n ∧ 0 < n := by
    filter_upwards [Filter.eventually_gt_atTop ⌈Real.exp (C * OAI.NumberTheory.Vojta.Unbounded.cost 1 ℚ)⌉₊,
      Filter.eventually_gt_atTop 0] with n hn hn0
    refine ⟨?_, hn0⟩
    have h1 : Real.exp (C * OAI.NumberTheory.Vojta.Unbounded.cost 1 ℚ) < n :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hn)
    have := Real.log_lt_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  filter_upwards [hev] with n hn S hS
  obtain ⟨hL, hn0⟩ := hn
  by_contra hcard
  push_neg at hcard
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨d₀, hd₀S, hmin⟩ : ∃ d₀ ∈ S, ∀ d ∈ S, d₀ ≤ d :=
    ⟨S.min' hSne, S.min'_mem hSne, fun d hd => S.min'_le d hd⟩
  have hd₀ := hS d₀ hd₀S
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hd₀pos : 0 < d₀ := by
    have : (0 : ℝ) < d₀ := lt_of_le_of_lt (Real.rpow_nonneg hnR.le _) hd₀.2.1
    exact_mod_cast this
  have hd0Q : (d₀ : ℚ) ≠ 0 := by exact_mod_cast hd₀pos.ne'
  have hinj : Function.Injective (fun d : ℕ => (d : ℚ) / d₀) := fun a b hab => by
    have := (div_left_inj' hd0Q).mp hab
    exact_mod_cast this
  have hTcard : ((S.erase d₀).image (fun d : ℕ => (d : ℚ) / d₀)).card = S.card - 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem hd₀S]
  have hex : ∃ x : Fin k → ℚ, (∀ i, x i ∈ (S.erase d₀).image (fun d : ℕ => (d : ℚ) / d₀)) ∧
      MvPolynomial.eval x P ≠ 0 := by
    by_contra hno
    push_neg at hno
    apply hP0
    refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P
      (fun _ => (S.erase d₀).image (fun d : ℕ => (d : ℚ) / d₀)) (fun i => ?_) hno
    have := MvPolynomial.degreeOf_le_totalDegree P i
    show P.degreeOf i < ((S.erase d₀).image (fun d : ℕ => (d : ℚ) / d₀)).card
    omega
  obtain ⟨x, hxT, hxev⟩ := hex
  choose d hdT hdx using fun i => Finset.mem_image.mp (hxT i)
  have hxe : x = fun i => (d i : ℚ) / d₀ := funext fun i => (hdx i).symm
  subst hxe
  have hdS : ∀ i, d i ∈ S := fun i => (Finset.mem_erase.mp (hdT i)).2
  have hlt : ∀ i, d₀ < d i := fun i =>
    lt_of_le_of_ne (hmin _ (hdS i)) (Ne.symm (Finset.mem_erase.mp (hdT i)).1)
  have hb := hC ℚ (fun i => (d i : ℚ) / d₀) (aeval_ne_zero P _ hxev _)
    (fun i => div_ne_zero (by exact_mod_cast (hd₀pos.trans (hlt i)).ne') hd0Q)
    (fun i => by rw [Ne, div_eq_one_iff_eq hd0Q]; exact_mod_cast (hlt i).ne')
  exact core hk0 hn0 hηpos.le hη1 hηε hkε hL d hd₀.1 (fun i => (hS _ (hdS i)).1) hlt hd₀.2.1
    (fun i => (hS _ (hdS i)).2.2) hb

end Erdos886Route
