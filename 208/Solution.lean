module

public import Mathlib
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
public import OAI.NumberTheory.Transcendence.Arith.Place.Product
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
public import OAI.NumberTheory.ABC.HeightBounds

/- FC 80b5e12, ErdosProblems/145 and Data/Nat/Squarefree. Apache-2.0.
   Copyright 2025 The Formal Conjectures Authors. Adapted definitions. -/

@[expose] public section

/-!
# Proof of the theorem of `Challenge.lean`

`OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRadicalBound` is the joint radical bound of
openai/math (https://github.com/openai/math, commit `0a7d702`, `lean/OAI/NumberTheory/Vojta/
Unbounded/LinearForms/`). The files under `OAI/` are its import closure; `OAI/PATCHES.md` lists
four Mathlib-rename changes. `Erdos145.granville_short_intervals` derives Granville's Theorem 3
from it: for every δ > 0 and all large y there is a squarefree m with y < m ≤ y + y^δ.
`Erdos208.erdos_208.parts.i` follows. The `Erdos145` namespace also holds a conditional moment
transfer that `erdos_208.parts.i` does not use.
-/

theorem Nat.squarefree_infinite : Set.Infinite { n : ℕ | Squarefree n } :=
  Set.Infinite.mono (fun _ hp ↦ hp.squarefree) Nat.infinite_setOfPred_prime

namespace Erdos145

open Filter
open scoped Topology

noncomputable section

abbrev s (n : ℕ) : ℕ := Nat.nth Squarefree n

abbrev A (x : ℝ) : Finset ℕ :=
  (Finset.Icc 0 ⌊x⌋₊).preimage s (Nat.nth_injective Nat.squarefree_infinite).injOn

def gap (n : ℕ) : ℕ := s (n+1) - s n

def frequency (x : ℝ) (t : ℕ) : ℝ :=
  1 / x * ((A x).filter fun n => gap n = t).card

/-- Granville, pp. 993–994. -/
def FixedGapDensities : Prop := ∀ t : ℕ, 0 < t →
  ∃ b : ℝ, Tendsto (fun x => frequency x t) atTop (𝓝 b)

/-- Granville, Theorem 3, restricted to integer left endpoints. -/
def ShortIntervals : Prop := ∀ δ : ℝ, 0 < δ → ∀ᶠ y : ℕ in atTop,
  ∃ m : ℕ, Squarefree m ∧ y < m ∧ (m : ℝ) ≤ y + (y : ℝ) ^ δ

/-- Only the small scales of Granville §6, equation (2), are needed. -/
def LocalSieve : Prop := ∀ B : ℝ, 2 ≤ B → ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
  ∀ᶠ x : ℝ in atTop, ∀ t : ℕ, 0 < t → (t : ℝ) ≤ x ^ δ →
    frequency x t ≤ C / (t : ℝ) ^ B

theorem gap_pos (n : ℕ) : 0 < gap n :=
  Nat.sub_pos_of_lt (Nat.nth_strictMono Nat.squarefree_infinite (Nat.lt_succ_self n))

theorem frequency_zero_of_absent {x : ℝ} {t : ℕ}
    (h : ∀ n ∈ A x, gap n ≠ t) : frequency x t = 0 := by
  unfold frequency
  rw [Finset.filter_eq_empty_iff.mpr (fun _ hn => h _ hn)]
  simp

theorem frequency_zero (x : ℝ) : frequency x 0 = 0 :=
  frequency_zero_of_absent fun n _ => (gap_pos n).ne'

theorem gap_support (hs : ShortIntervals) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ n ∈ A x, (gap n : ℝ) ≤ x ^ δ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs δ hδ)
  have mono : StrictMono s := Nat.nth_strictMono Nat.squarefree_infinite
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop (s (N+1) : ℝ))]
    with x hx hlarge
  intro n hn
  by_cases h : N ≤ s n
  · obtain ⟨m, hm, hlt, hle⟩ := hN (s n) h
    have hnext : s (n+1) ≤ m :=
      (Nat.isLeast_nth_of_infinite Nat.squarefree_infinite (n+1)).2
        ⟨hm, fun k hk => (mono.monotone (Nat.le_of_lt_succ hk)).trans_lt hlt⟩
    have hnx : (s n : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_preimage.mp hn)).2).trans
        (Nat.floor_le hx)
    rw [gap, Nat.cast_sub (mono.monotone (Nat.le_succ _))]
    exact (sub_le_iff_le_add.mpr <| (Nat.cast_le.mpr hnext).trans <| hle.trans <| by
      rw [add_comm]
      exact add_le_add_left (Real.rpow_le_rpow (by positivity) hnx hδ.le) _)
  · have hnN : n ≤ N := (mono.id_le n).trans (le_of_not_ge h)
    exact (Nat.cast_le.mpr ((Nat.sub_le _ _).trans
      (mono.monotone (Nat.succ_le_succ hnN)))).trans hlarge

theorem uniform_sieve (hs : ShortIntervals) (hl : LocalSieve) {B : ℝ} (hB : 2 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ t : ℕ,
      frequency x t ≤ C / (t : ℝ) ^ B := by
  obtain ⟨δ, C, hδ, hC, h⟩ := hl B hB
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, gap_support hs hδ] with x hlocal hsupport
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · rw [frequency_zero]
    positivity
  by_cases htx : (t : ℝ) ≤ x ^ δ
  · exact hlocal t (Nat.pos_of_ne_zero ht) htx
  rw [frequency_zero_of_absent (x := x) (t := t) (fun n hn he => htx (he ▸ hsupport n hn))]
  positivity

theorem regroup (x α : ℝ) :
    1 / x * ∑ n ∈ A x, (s (n + 1) - s n : ℝ) ^ α =
    ∑' t : ℕ, frequency x t * (t : ℝ) ^ α := by
  let T := (A x).image gap
  have hmap : ∀ n ∈ A x, gap n ∈ T := fun _ hn => Finset.mem_image_of_mem gap hn
  rw [tsum_eq_sum (s := T) (fun t ht => by
    rw [frequency_zero_of_absent (x := x) (t := t) (fun n hn he => ht (he ▸ hmap n hn)), zero_mul])]
  have hcast (n : ℕ) : (gap n : ℝ) = s (n+1) - (s n : ℝ) :=
    Nat.cast_sub (Nat.nth_monotone Nat.squarefree_infinite (Nat.le_succ n))
  simp_rw [← hcast]
  rw [← Finset.sum_fiberwise_of_maps_to' hmap (fun t => (t : ℝ) ^ α), Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, frequency, mul_assoc]

theorem transfer (hf : FixedGapDensities) (hs : ShortIntervals) (hl : LocalSieve) :
    ∀ α ≥ (0 : ℝ), ∃ β : ℝ,
      atTop.Tendsto (fun x : ℝ ↦ 1 / x * ∑ n ∈ A x, (s (n + 1) - s n : ℝ) ^ α) (𝓝 β) := by
  intro α hα
  have hall (t : ℕ) : ∃ b : ℝ, Tendsto (fun x => frequency x t) atTop (𝓝 b) := by
    rcases eq_or_ne t 0 with rfl | ht
    · exact ⟨0, by simp only [frequency_zero]; exact tendsto_const_nhds⟩
    exact hf t (Nat.pos_of_ne_zero ht)
  choose b hb using hall
  obtain ⟨C, hC, hbound⟩ := uniform_sieve hs hl (B := α + 2) (by linarith)
  have hsum : Summable (fun t : ℕ => C * (1 / (t : ℝ) ^ (2 : ℝ))) :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 2)).mul_left C
  refine ⟨∑' t : ℕ, b t * (t : ℝ) ^ α, ?_⟩
  simp_rw [regroup]
  refine tendsto_tsum_of_dominated_convergence
    (f := fun x t => frequency x t * (t : ℝ) ^ α)
    (g := fun t => b t * (t : ℝ) ^ α) hsum (fun t => (hb t).mul_const _) ?_
  filter_upwards [hbound, eventually_gt_atTop (0 : ℝ)] with x h hx
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [frequency_zero, zero_mul, norm_zero]
    positivity
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
  have hp : 0 ≤ frequency x t := by unfold frequency; positivity
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ frequency x t * (t : ℝ) ^ α)]
  refine (mul_le_mul_of_nonneg_right (h t) (Real.rpow_nonneg ht'.le α)).trans_eq ?_
  rw [Real.rpow_add ht' α 2]
  have ha := (Real.rpow_pos_of_pos ht' α).ne'
  field_simp

end
end Erdos145

namespace Erdos145

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

noncomputable section

private lemma height_nat {a : ℕ} (ha : 0 < a) : height (a : ℚ) = Real.log a := by
  have h : 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ha
  rw [← Int.cast_natCast a, height_intCast, Int.norm_natCast, max_eq_right h]

private lemma unit_of_dvd (v : FinPlace ℚ) {m n : ℕ} (h : m ∣ n)
    (hn : v.abv n = 1) : v.abv m = 1 := by
  have hle (a : ℕ) : v.abv a ≤ 1 :=
    v.isNonarchimedean.apply_natCast_le_one (map_zero_le v.abv 1) (map_one v.abv)
  obtain ⟨q, rfl⟩ := h
  rw [Nat.cast_mul, map_mul] at hn
  exact le_antisymm (hle _) (hn.symm.trans_le (mul_le_of_le_one_right (v.abv.nonneg _) (hle q)))

/-- A single positive integer covering all bad primes pays the joint radical. -/
private lemma marker {k r : ℕ} {z : Fin k → ℚ}
    (hr : 0 < r) (h0 : ∀ i, z i ≠ 0) (h1 : ∀ i, z i ≠ 1)
    (h : ∀ v : FinPlace ℚ, v.abv r = 1 → ∀ i,
      v.abv (z i) = 1 ∧ v.abv (1 - z i) = 1) :
    Gauge.mean (jointRad z) ≤ Real.log r := by
  have hm : Gauge.HasMean (fun v : Place ℚ => Real.log (max (v.abv (r : ℚ)⁻¹) 1))
      (Real.log r) := by
    simpa only [map_one, div_one, height_inv, height_nat hr] using
      OAI.NumberTheory.ABC.hasMean_height_div (r : ℚ)⁻¹ 1
  refine (light_jointRad h0 h1).hasMean.le hm fun v => ?_
  have hp := Real.log_nonneg (le_max_right (v.abv (r : ℚ)⁻¹) 1)
  unfold jointRad
  split
  · exact hp
  rename_i hbad
  cases v with
  | inf v => exact hp
  | fin v =>
    have hlt : v.abv r < 1 := lt_of_le_of_ne
      (v.isNonarchimedean.apply_natCast_le_one (map_zero_le v.abv 1) (map_one v.abv))
      (fun he => hbad (h v he))
    have hd : v.step ≤ v.abv (r : ℚ)⁻¹ := by
      rw [← not_lt, v.abv_lt_step_iff, not_le, map_inv₀]
      exact one_lt_inv₀ (v.abv.pos (by exact_mod_cast hr.ne')) |>.mpr hlt
    rw [ArithmeticJacobian.step_eq_log]
    exact Real.log_le_log v.step_pos (hd.trans (le_max_left _ _))

/-- Escape the exceptional polynomial on independent choices of nearby offsets. -/
private lemma grid {k u : ℕ} (hu : 0 < u) {P : MvPolynomial (Fin k) ℚ}
    (hp : P ≠ 0) {T : Finset ℕ} (hT : P.totalDegree < T.card) :
    ∃ t : Fin k → ℕ, (∀ i, t i ∈ T) ∧
      MvPolynomial.aeval (fun i => -(u : ℚ) / t i) P ≠ 0 := by
  let f (t : ℕ) := -(u : ℚ) / t
  have hf : Function.Injective f := by
    intro a b hab
    have hu' : -(u : ℚ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hu.ne')
    simp only [f, div_eq_mul_inv, mul_right_inj' hu', inv_inj, Nat.cast_inj] at hab
    exact hab
  by_contra! he
  apply hp
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P (fun _ => T.image f)
  · intro i
    rw [Finset.card_image_of_injective _ hf]
    exact (P.degreeOf_le_totalDegree i).trans_lt hT
  · intro x hx
    choose t ht htx using fun i => Finset.mem_image.mp (hx i)
    rw [← show f ∘ t = x from funext htx]
    exact he t ht

private lemma cost {k u : ℕ} (hu : 0 < u) {t m : Fin k → ℕ}
    (ht : ∀ i, 0 < t i) (hm : ∀ i, 0 < m i)
    (hd : ∀ i, u + t i ∣ m i ^ 2) :
    Gauge.mean (jointRad (fun i => -(u : ℚ) / t i)) ≤
      Real.log u + ∑ i, (Real.log (t i) + Real.log (m i)) := by
  let f (i : Fin k) := t i * m i
  let r := u * ∏ i, f i
  have hf (i) : 0 < f i := Nat.mul_pos (ht i) (hm i)
  have hr : 0 < r := Nat.mul_pos hu (Finset.prod_pos fun i _ => hf i)
  have hx (i) : 0 < (t i : ℚ) := Nat.cast_pos.mpr (ht i)
  have hz (i) : -(u : ℚ) / t i < 0 := div_neg_of_neg_of_pos (by simp [hu]) (hx i)
  have he : Real.log r = Real.log u + ∑ i, (Real.log (t i) + Real.log (m i)) := by
    have hf' (i) : (f i : ℝ) ≠ 0 := by exact_mod_cast (hf i).ne'
    unfold r
    rw [ Nat.cast_mul, Nat.cast_prod,
      Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr (fun i _ => hf' i)),
      Real.log_prod (fun i _ => hf' i)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (ht i).ne') (by exact_mod_cast (hm i).ne')]
  rw [← he]
  apply marker hr (fun i => (hz i).ne) (fun i => ((hz i).trans zero_lt_one).ne)
  intro v hv i
  have hfi : f i ∣ r := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem f (Finset.mem_univ i)) _
  have htu := unit_of_dvd v (dvd_mul_right u (∏ i, f i)) hv
  have htt := unit_of_dvd v ((dvd_mul_right (t i) (m i)).trans hfi) hv
  have htm := unit_of_dvd v ((dvd_mul_left (m i) (t i)).trans hfi) hv
  have hva : v.abv ((u + t i : ℕ) : ℚ) = 1 :=
    unit_of_dvd v (hd i) (by rw [Nat.cast_pow, map_pow, htm, one_pow])
  constructor
  · rw [map_div₀, map_neg_eq_map, htu, htt, div_one]
  · have hdiv : 1 - -(u : ℚ) / t i = ((u + t i : ℕ) : ℚ) / t i := by
      rw [Nat.cast_add]
      field_simp [(hx i).ne']
      ring
    rw [hdiv, map_div₀, hva, htt, div_one]

private lemma compressed {u t p : ℕ} (hu : 0 < u) (ht : t ≤ u)
    {δ : ℝ} (hp : (u : ℝ)^δ ≤ (p : ℝ)) (hd : p^2 ∣ u+t) :
    ∃ m : ℕ, 0 < m ∧ u+t ∣ m^2 ∧
      Real.log m ≤ Real.log 2 + (1-δ) * Real.log u := by
  have xu : 0 < (u : ℝ) := by positivity
  have xp : 0 < (p : ℝ) := (Real.rpow_pos_of_pos xu _).trans_le hp
  obtain ⟨q, hq⟩ := hd
  let m := p * q
  have he : u+t = p*m := by rw [hq, pow_two, mul_assoc]
  have hm : 0 < m := Nat.pos_of_dvd_of_pos (show m ∣ u+t by rw [he]; exact dvd_mul_left ..)
    (by omega)
  refine ⟨m, hm, ?_, ?_⟩
  · refine ⟨q, ?_⟩
    rw [hq]
    exact mul_pow p q 2 |>.trans (by ring)
  · have hl := Real.log_le_log (Real.rpow_pos_of_pos xu _) hp
    rw [Real.log_rpow xu] at hl
    have hu' : ((p * m : ℕ) : ℝ) ≤ 2 * (u : ℝ) := by
      rw [← he, Nat.cast_add]
      linarith [Nat.cast_le (α := ℝ) |>.mpr ht]
    rw [Nat.cast_mul] at hu'
    have hlog := Real.log_le_log (by positivity) hu'
    rw [Real.log_mul xp.ne' (by positivity), Real.log_mul (by norm_num) xu.ne'] at hlog
    linarith

open Filter
open OAI.NumberTheory.Vojta.Unbounded

/-- For every positive exponent there is a bound independent of the fixed width. -/
theorem sparse_large_squares (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : ℕ, ∀ W : ℕ, ∀ᶠ u : ℕ in atTop, ∀ T : Finset ℕ,
      (∀ t ∈ T, 0 < t ∧ t ≤ W ∧ ∃ p : ℕ, (u : ℝ)^δ ≤ p ∧ p^2 ∣ u+t) →
      T.card ≤ D := by
  let η := min (δ/2) (1/2)
  have hη : 0 < η := by unfold η; positivity
  have he : 0 < δ - η := by have := min_le_left (δ/2) (1/2); unfold η; linarith
  have hη' : 0 ≤ 1-η := by have := min_le_right (δ/2) (1/2); unfold η; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (δ-η))
  have hpos : 0 < (k : ℝ) * (δ-η) - 1 := sub_pos.mpr ((div_lt_iff₀ he).mp hk)
  obtain ⟨P, hp, hb⟩ := jointRadicalBound (Fin k) η hη
  obtain ⟨C, hC⟩ := hb 1 zero_lt_one
  refine ⟨P.totalDegree, fun W => ?_⟩
  let B := (1-η)*k*Real.log W + k*(Real.log W + Real.log 2) + C * OAI.NumberTheory.Vojta.Unbounded.cost 1 ℚ
  have htend : Tendsto (fun u : ℕ => Real.log u) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop W, htend.eventually
    (eventually_gt_atTop (B / ((k : ℝ)*(δ-η)-1)))] with u huW hbig
  have hu : 0 < u := (Nat.zero_le W).trans_lt huW
  intro T hT
  by_contra! hcard
  obtain ⟨t, hmt, htP⟩ := grid hu hp hcard
  have ht (i) := (hT (t i) (hmt i)).1
  have hw (i) := (hT (t i) (hmt i)).2.1
  have hlog (i) := Real.log_le_log (Nat.cast_pos.mpr (ht i)) (Nat.cast_le.mpr (hw i))
  have hsq (i) : ∃ m : ℕ, 0 < m ∧ u+t i ∣ m^2 ∧
      Real.log m ≤ Real.log 2 + (1-δ) * Real.log u := by
    obtain ⟨p, hpd, hdiv⟩ := (hT _ (hmt i)).2.2
    exact compressed hu ((hw i).trans huW.le) hpd hdiv
  choose m hm hd hsmall using hsq
  let z (i : Fin k) := -(u : ℚ) / t i
  have hneg (i) : z i < 0 :=
    div_neg_of_neg_of_pos (by simp [hu]) (Nat.cast_pos.mpr (ht i))
  have hj := hC ℚ z htP (fun i => (hneg i).ne) (fun i => ((hneg i).trans zero_lt_one).ne)
  have hh (i) : Real.log u - Real.log W ≤ height (z i) := by
    have ha := height_mul_le (z i) (t i : ℚ)
    have hi : (t i : ℚ) ≠ 0 := by exact_mod_cast (ht i).ne'
    rw [show z i * t i = -(u : ℚ) from div_mul_cancel₀ _ hi,
      height_neg, height_nat hu, height_nat (ht i)] at ha
    linarith [hlog i]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  have hupp := Finset.sum_le_sum (s := Finset.univ) (fun i _ => add_le_add (hlog i) (hsmall i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum hupp
  have hmj := Erdos145.cost hu ht hm hd
  have hlow := (mul_le_mul_of_nonneg_left hsum hη').trans hj
  have hhigh := hmj.trans (add_le_add_right hupp _)
  have hfinal := (div_lt_iff₀ hpos).mp hbig
  unfold B at hfinal
  change Gauge.mean (jointRad z) ≤ _ at hhigh
  linarith only [hlow, hhigh, hfinal]

end
end Erdos145


namespace Erdos145
open Filter Finset

private def multiples (y H d : ℕ) : Finset ℕ :=
  (Ioc y (y+H)).filter (fun m => d^2 ∣ m)

private lemma count_multiples (y H d : ℕ) (hd : 0 < d) :
    ((multiples y H d).card : ℚ) ≤ H / (d : ℚ)^2 + 1 := by
  have h := Nat.Ioc_filter_modEq_card y (y+H) (show 0 < d^2 by positivity) 0
  simp only [Nat.modEq_zero_iff_dvd, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_pow] at h
  have hc := congrArg (fun a : ℤ => (a : ℚ)) h
  simp only [Int.cast_natCast, Int.cast_max, Int.cast_sub, Int.cast_zero] at hc
  unfold multiples
  rw [hc]
  apply max_le _ (by positivity)
  refine (sub_le_sub (Int.floor_le _) (sub_le_iff_le_add.mpr (Int.lt_floor_add_one _).le)).trans ?_
  rw [add_div]
  exact le_of_eq (by ring)

private lemma small_sieve (y H N : ℕ) (hN : 2 ≤ N) :
    (((Icc 2 N).biUnion (multiples y H)).card : ℚ) ≤ 3 * H / 4 + N - H / (N : ℚ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Icc_self, singleton_biUnion]
    have h := count_multiples y H 2 (by decide)
    norm_num at h ⊢
    linarith
  | succ N hN ih =>
    have he : Icc 2 (N+1) = insert (N+1) (Icc 2 N) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [he, biUnion_insert]
    have hh : (H : ℚ) / (N+1 : ℚ)^2 ≤ H / (N : ℚ) - H / (N+1 : ℚ) := by
      have hn : 0 < (N : ℚ) := by exact_mod_cast (show 0 < N by omega)
      field_simp
      nlinarith
    refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
    rw [Nat.cast_add, Nat.cast_succ]
    have h := count_multiples y H (N+1) (by omega)
    rw [Nat.cast_succ] at h
    linarith only [h, hh, ih]

private lemma interval_sieve (y W N D : ℕ) (hW : W = 8*(D+1)) (hN : 2 ≤ N)
    (hb : ∀ j < N, ∀ T : Finset ℕ,
      (∀ t ∈ T, 0 < t ∧ t ≤ W ∧ ∃ p : ℕ, N < p ∧ p^2 ∣ y+j*W+t) → T.card ≤ D) :
    ∃ m : ℕ, Squarefree m ∧ y < m ∧ m ≤ y+N*W := by
  classical
  by_contra hno
  have hw : 0 < W := by omega
  let T := fun j => (Icc 1 W).filter (fun t => ∃ p : ℕ, N < p ∧ p^2 ∣ y+j*W+t)
  let F := fun j => (T j).image (fun t => y+j*W+t)
  have hf : ((range N).biUnion F).card ≤ N*D := by
    refine (card_biUnion_le_card_mul (range N) F D ?_).trans_eq (by rw [card_range])
    exact (fun j hj => card_image_le.trans <|
      hb j (mem_range.mp hj) (T j) (fun t ht => by
        obtain ⟨ha, hc⟩ := mem_filter.mp ht
        exact ⟨(mem_Icc.mp ha).1, (mem_Icc.mp ha).2, hc⟩))
  have hs : Ioc y (y+N*W) ⊆
      ((Icc 2 N).biUnion (multiples y (N*W))) ∪ (range N).biUnion F := by
    intro m hm
    obtain ⟨hmy, hml⟩ := mem_Ioc.mp hm
    have hns : ¬ Squarefree m := fun h => hno ⟨m, h, hmy, hml⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨p, hp, hd⟩ := hns
    rw [← pow_two] at hd
    by_cases hpn : p ≤ N
    · exact mem_union.mpr <| Or.inl <| mem_biUnion.mpr
        ⟨p, mem_Icc.mpr ⟨hp.two_le, hpn⟩, mem_filter.mpr ⟨hm, hd⟩⟩
    let a := m-y-1
    let j := a/W
    let t := a%W+1
    have hj : j < N := (Nat.div_lt_iff_lt_mul hw).mpr (by unfold a; omega)
    have ht : t ∈ Icc 1 W := mem_Icc.mpr ⟨by unfold t; omega, Nat.mod_lt a hw⟩
    have he : y+j*W+t = m := by
      have eq : a%W + j*W = a := by rw [mul_comm]; exact Nat.mod_add_div _ _
      unfold t
      have ha : a = m-y-1 := rfl
      omega
    exact mem_union.mpr <| Or.inr <| mem_biUnion.mpr
      ⟨j, mem_range.mpr hj, mem_image.mpr
        ⟨t, mem_filter.mpr ⟨ht, p, lt_of_not_ge hpn, he.symm ▸ hd⟩, he⟩⟩
  have hcard := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hf _))
  rw [Nat.card_Ioc, Nat.add_sub_cancel_left] at hcard
  have hr := Nat.cast_le (α := ℚ) |>.mpr hcard
  rw [Nat.cast_add] at hr
  have hh := small_sieve y (N*W) N hN
  have hz : 0 ≤ ((N*W : ℕ) : ℚ) / (N : ℚ) := by positivity
  have hp : 0 < (N : ℚ) := by exact_mod_cast (show 0 < N by omega)
  rw [hW] at hr hh hz
  push_cast at hr hh hz
  linarith only [hr, hh, hz, hp, show 0 ≤ (N : ℚ)*D by positivity]

/-- Granville's Theorem 3 via the rational joint radical bound. -/
theorem granville_short_intervals : ShortIntervals := by
  intro δ hδ
  let ε := min δ 1 / 2
  have he : 0 < ε := by unfold ε; positivity
  have he1 : ε+ε ≤ 1 := by
    unfold ε
    linarith [min_le_right δ 1]
  have hed : ε+ε ≤ δ := by
    unfold ε
    linarith [min_le_left δ 1]
  obtain ⟨D, hs⟩ := sparse_large_squares ε he
  let W := 8 * (D+1)
  obtain ⟨U, hU⟩ := eventually_atTop.1 (hs W)
  have ht : Tendsto (fun y : ℕ => (y : ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop U, eventually_ge_atTop 1,
    ht.eventually (eventually_ge_atTop (3*(W : ℝ)+2))] with y hy hy1 hbig
  have hy' : 1 ≤ (y : ℝ) := by exact_mod_cast hy1
  let N := ⌈(2 * (y : ℝ)) ^ ε⌉₊
  have hbase : (y : ℝ)^ε ≤ (2 * (y : ℝ)) ^ ε :=
    Real.rpow_le_rpow (by positivity) (by linarith) he.le
  have hN : 2 ≤ N := by
    have h : (2 : ℝ) ≤ N := (show (2 : ℝ) ≤ (y : ℝ)^ε by linarith).trans
      (hbase.trans (Nat.le_ceil _))
    exact_mod_cast h
  have hN' : (N : ℝ) ≤ 3*(y : ℝ)^ε := by
    have h2 : (2 : ℝ)^ε ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show ε ≤ 1 by linarith)
    have h := Nat.ceil_lt_add_one (show 0 ≤ (2 * (y : ℝ)) ^ ε by positivity)
    change (N : ℝ) < (2 * (y : ℝ)) ^ ε + 1 at h
    rw [Real.mul_rpow (by norm_num) (by positivity)] at h
    linarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ (y : ℝ)^ε by positivity)]
  have hwidth : ((N*W : ℕ) : ℝ) ≤ (y : ℝ) ^ (ε+ε) := by
    rw [Nat.cast_mul, Real.rpow_add (by linarith : 0 < (y : ℝ))]
    calc
      _ ≤ 3*(y : ℝ)^ε * W := mul_le_mul_of_nonneg_right hN' (by positivity)
      _ = (3*W : ℝ) * (y : ℝ)^ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hwy : N*W ≤ y := by
    have h : ((N*W : ℕ) : ℝ) ≤ (y : ℝ) :=
      hwidth.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hy' he1)
    exact_mod_cast h
  have hb (j : ℕ) (hj : j < N) (T : Finset ℕ)
      (hT : ∀ t ∈ T, 0 < t ∧ t ≤ W ∧ ∃ p : ℕ, N < p ∧ p^2 ∣ y+j*W+t) :
      T.card ≤ D := by
    apply hU (y+j*W) (by omega) T
    intro t hmem
    obtain ⟨ht, hw, p, hp, hd⟩ := hT t hmem
    refine ⟨ht, hw, p, ?_, hd⟩
    have hle : ((y+j*W : ℕ) : ℝ) ≤ 2 * (y : ℝ) := by
      exact_mod_cast (show y+j*W ≤ 2*y by have := Nat.mul_le_mul_right W hj.le; omega)
    exact (Real.rpow_le_rpow (by positivity) hle he.le).trans
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hp.le))
  obtain ⟨m, hm, hy, hm'⟩ := interval_sieve y W N D rfl hN hb
  refine ⟨m, hm, hy, ?_⟩
  refine (Nat.cast_le.mpr hm').trans ?_
  rw [Nat.cast_add]
  exact add_le_add_right (hwidth.trans (Real.rpow_le_rpow_of_exponent_le hy' hed)) _

theorem moments_of_sieve (hf : FixedGapDensities) (hl : LocalSieve) :
    ∀ α ≥ (0 : ℝ), ∃ β : ℝ,
      atTop.Tendsto (fun x : ℝ ↦ 1 / x * ∑ n ∈ A x, (s (n + 1) - s n : ℝ) ^ α) (nhds β) :=
  transfer hf granville_short_intervals hl

end Erdos145

/- FC 80b5e12, ErdosProblems/208. Apache-2.0.
   Copyright 2026 The Formal Conjectures Authors. -/
namespace Erdos208
open Filter Real

noncomputable def erdos208.s : ℕ → ℕ := Nat.nth Squarefree

open erdos208

theorem erdos_208.parts.i :
    ∀ ε > (0 : ℝ), (fun n => (s (n + 1) - s n : ℝ)) =O[atTop] (fun n => (s n : ℝ)^ε) := by
  intro ε hε
  have mono : StrictMono s := Nat.nth_strictMono Nat.squarefree_infinite
  apply Asymptotics.IsBigO.of_bound'
  filter_upwards [mono.tendsto_atTop.eventually
    (Erdos145.granville_short_intervals ε hε)] with n h
  obtain ⟨m, hm, hlt, hle⟩ := h
  have hnext : s (n+1) ≤ m :=
    (Nat.isLeast_nth_of_infinite Nat.squarefree_infinite (n+1)).2
      ⟨hm, fun k hk => (mono.monotone (Nat.le_of_lt_succ hk)).trans_lt hlt⟩
  have hnonneg : 0 ≤ (s (n+1) : ℝ) - s n :=
    sub_nonneg.mpr (Nat.cast_le.mpr (mono.monotone (Nat.le_succ n)))
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact sub_le_iff_le_add'.mpr ((Nat.cast_le.mpr hnext).trans hle)

end Erdos208
