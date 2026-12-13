module

public import Defs507
public import HeilbronnBase6

/- The construction of `HeilbronnBase0` to `HeilbronnBase6` (openai/math 0a7d702,
   Geometry/HeilbronnTriangle), moved from the unit square to the unit disk of `Defs507`. -/

@[expose] public section

open scoped EuclideanGeometry Finset
open scoped Real

namespace EuclideanGeometry

lemma triangle_area_eq_det (a b c : ℝ²) :
    triangle_area a b c =
    Matrix.det !![a 0, b 0, c 0;
                  a 1, b 1, c 1;
                  1,   1,   1] / 2 := by
  rw [triangle_area, Orientation.areaForm_to_volumeForm,
    positiveOrientation.volumeForm_robust (EuclideanSpace.basisFun (Fin 2) ℝ) rfl, Module.Basis.det_apply]
  suffices (a 0 - c 0) * (b 1 - c 1) - (b 0 - c 0) * (a 1 - c 1) =
      a 0 * b 1 - a 0 * c 1 - b 0 * a 1 + b 0 * c 1 + c 0 * a 1 - c 0 * b 1 by
    simp [Matrix.det_fin_two, Matrix.det_fin_three, Module.Basis.toMatrix, this]
  ring
end EuclideanGeometry
open Asymptotics Filter Topology
open scoped EuclideanGeometry

namespace Erdos507
open OAI.Problem355 EuclideanGeometry
noncomputable section

private def center (p : Point) : ℝ² := !₂[p.1-1/2, p.2-1/2]

private lemma center_inj : Function.Injective center := by
  intro p q h
  have h₀ := congrArg (fun a : ℝ² => a 0) h
  have h₁ := congrArg (fun a : ℝ² => a 1) h
  apply Prod.ext
  · simpa [center] using h₀
  · simpa [center] using h₁

private lemma inside {p : Point} (hp : pointInUnitSquare p) :
    center p ∈ Metric.closedBall (0 : ℝ²) 1 := by
  obtain ⟨a,b,c,d⟩ := hp
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
    Real.sqrt_le_iff]
  simp [Fin.sum_univ_two, center]
  nlinarith [mul_nonneg a (sub_nonneg.mpr b), mul_nonneg c (sub_nonneg.mpr d)]

private lemma area (p q r : Point) :
    |triangle_area (center p) (center q) (center r)| = triangleArea p q r := by
  rw [triangle_area_eq_det, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold triangleArea
  congr 2
  simp [Matrix.det_fin_three, center]
  ring

private lemma triple {S : Finset ℝ²} (hs : 3 ≤ S.card) :
    ∃ p : Fin 3 → ℝ², Function.Injective p ∧ ∀ i, p i ∈ S := by
  let e := (Fin.castLEEmb hs).trans S.equivFin.symm.toEmbedding
  exact ⟨fun i => e i, Subtype.val_injective.comp e.injective, fun i => (e i).2⟩

private lemma disk {n : ℕ} (hn : 3 ≤ n) {a : ℝ} (ha : 0 < a)
    {S : Finset ℝ²} (hc : S.card = n)
    (hb : (S : Set ℝ²) ⊆ Metric.closedBall (0 : ℝ²) 1)
    (ht : ∀ p : Fin 3 → ℝ², Function.Injective p → (∀ i, p i ∈ S) →
      a ≤ |triangle_area (p 0) (p 1) (p 2)|) :
    a ≤ α n := by
  obtain ⟨p, hp, hm⟩ := triple (S := S) (by omega)
  have hnc : ¬ Collinear ℝ (S : Set ℝ²) := by
    intro h
    obtain ⟨v,hv⟩ := (collinear_iff_of_mem (k := ℝ) (s := (S : Set ℝ²)) (p₀ := p 2) (hm 2)).mp h
    obtain ⟨r,hr⟩ := hv _ (hm 0)
    obtain ⟨s,hs⟩ := hv _ (hm 1)
    have hpos := ha.trans_le (ht p hp hm)
    simp [triangle_area, hr, hs, map_smul] at hpos
  have ha' : a ≤ minTriangleArea S := by
    apply le_csInf
    · exact ⟨_,p,hp,hm,rfl⟩
    · rintro _ ⟨q,hq,hmem,rfl⟩
      exact ht q hq hmem
  apply ha'.trans
  apply le_csSup _ (show minTriangleArea S ∈ minTriangleArea '' { T : Finset ℝ² |
      T.card = n ∧ ↑T ⊆ Metric.closedBall (0 : ℝ²) 1 ∧ ¬ Collinear ℝ (T : Set ℝ²) }
      from ⟨S,⟨hc,hb,hnc⟩,rfl⟩)
  refine ⟨2, ?_⟩
  rintro _ ⟨T,⟨hcT,hbT,_⟩,rfl⟩
  obtain ⟨q, hq, hmem⟩ := triple (S := T) (by omega)
  have hq' (i : Fin 3) : ‖q i‖ ≤ 1 := by
    simpa using (Metric.mem_closedBall.mp (hbT (hmem i)))
  have hsub (i : Fin 3) : ‖q i -ᵥ q 2‖ ≤ 2 := by
    simpa using (norm_sub_le (q i) (q 2)).trans (by linarith [hq' i,hq' 2] : ‖q i‖ + ‖q 2‖ ≤ 2)
  unfold minTriangleArea
  apply le_trans (b := |triangle_area (q 0) (q 1) (q 2)|)
  · refine csInf_le ?_ ⟨q,hq,hmem,rfl⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨_,_,_,rfl⟩
    exact abs_nonneg _
  rw [triangle_area, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hh := (positiveOrientation.abs_areaForm_le (q 0 -ᵥ q 2) (q 1 -ᵥ q 2)).trans
    (mul_le_mul (hsub 0) (hsub 1) (norm_nonneg _) (by norm_num))
  linarith

theorem square_to_disk {n : ℕ} (hn : 3 ≤ n) {a : ℝ} (ha : 0 < a)
    {P : Finset Point} (hc : n ≤ P.card) (hs : pointsInUnitSquare P)
    (ht : triangleAreasAtLeast P a) : a ≤ α n := by
  classical
  obtain ⟨Q,hq,hcard⟩ := Finset.exists_subset_card_eq hc
  apply disk hn ha (S := Q.image center)
  · rw [Finset.card_image_of_injective _ center_inj,hcard]
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact inside (hs p (hq hp))
  intro p hp hm
  obtain ⟨x,hx,hx'⟩ := Finset.mem_image.mp (hm 0)
  obtain ⟨y,hy,hy'⟩ := Finset.mem_image.mp (hm 1)
  obtain ⟨z,hz,hz'⟩ := Finset.mem_image.mp (hm 2)
  rw [← hx',← hy',← hz',area]
  exact ht x (hq hx) y (hq hy) z (hq hz)
    (fun e => (by decide : (0 : Fin 3) ≠ 1) (hp (hx'.symm.trans ((congrArg center e).trans hy'))))
    (fun e => (by decide : (0 : Fin 3) ≠ 2) (hp (hx'.symm.trans ((congrArg center e).trans hz'))))
    (fun e => (by decide : (1 : Fin 3) ≠ 2) (hp (hy'.symm.trans ((congrArg center e).trans hz'))))

end
end Erdos507

-- Heilbronn
open OAI.Problem355 Asymptotics Filter Topology
namespace Erdos507

/-- Prime-indexed estimate before the sequence is extracted. -/
def PrimeConfigurations (E : ℕ) : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ r : ℕ in atTop, r.Prime → ∃ P : Finset Point,
    r^E ≤ P.card ∧ pointsInUnitSquare P ∧
      triangleAreasAtLeast P (C * (r : ℝ)^2 / ((r : ℝ)^E)^2)

theorem interpolate {E : ℕ} (hE : 0 < E) (hc : PrimeConfigurations E) :
    (fun n : ℕ => (n : ℝ)^(-2 + 2/(E : ℝ))) =O[atTop] α := by
  obtain ⟨C,hC,hp⟩ := hc
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.1 hp
  have he : (0 : ℝ) < E := by exact_mod_cast hE
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (E : ℝ)⁻¹) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < (E : ℝ)⁻¹)).comp tendsto_natCast_atTop_atTop
  refine IsBigO.of_bound (((4 : ℝ)^E)^2 / C) ?_
  filter_upwards [eventually_ge_atTop 3,ht.eventually (eventually_ge_atTop (r₀ : ℝ))] with n hn hr
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let y := (n : ℝ) ^ (E : ℝ)⁻¹
  have hy : 1 ≤ y := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by positivity)
  have hyE : y ^ E = n := Real.rpow_inv_natCast_pow (by positivity) hE.ne'
  let b := ⌈y⌉₊
  have hby : y ≤ b := Nat.le_ceil _
  have hb : 0 < b := Nat.cast_pos.mp (show (0 : ℝ) < b by linarith)
  obtain ⟨r, hprime, hrb, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul b hb.ne'
  have hyr := hby.trans (Nat.cast_le.mpr hrb.le)
  have h4 : (r : ℝ) ≤ 4 * y := by
    have h : (r : ℝ) ≤ 2 * b := by exact_mod_cast hr2
    have h' : (b : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hrs : r₀ ≤ r := Nat.cast_le.mp (le_trans hr hyr)
  obtain ⟨P,hcard,hs,ha⟩ := hr₀ r hrs hprime
  have hnr : n ≤ r^E := by
    have hh := pow_le_pow_left₀ (by linarith : 0 ≤ y) hyr E
    rw [hyE] at hh
    exact_mod_cast hh
  have hrE := pow_le_pow_left₀ (by positivity) h4 E
  rw [mul_pow,hyE] at hrE
  have hrp : (0 : ℝ) < r := Nat.cast_pos.mpr hprime.pos
  have hα := square_to_disk hn (by positivity) (hnr.trans hcard) hs ha
  have hαp : 0 < α n := lt_of_lt_of_le (by positivity) hα
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hαp,
    abs_of_pos (Real.rpow_pos_of_pos hn' _), Real.rpow_add hn',Real.rpow_neg hn'.le,
    Real.rpow_two, show (2 : ℝ) / E = (E : ℝ)⁻¹ * (↑(2 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_mul_natCast hn'.le]
  change ((n : ℝ)^2)⁻¹ * y^2 ≤ _
  have hbase : C * y^2 ≤ α n * ((4 : ℝ)^E * n)^2 := by
    apply le_trans (b := C * (r : ℝ)^2)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hyr 2) hC.le
    exact ((div_le_iff₀ (by positivity)).mp hα).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrE 2) hαp.le)
  field_simp
  linarith

theorem lower_power {E : ℕ} (hE : 0 < E) (hc : PrimeConfigurations E) :
    ∃ η > (0 : ℝ), α ≫ (fun n ↦ (n : ℝ) ^ (-2 + η)) :=
  ⟨2 / E, by positivity, interpolate hE hc⟩

theorem lower {E : ℕ} (hE : 0 < E) (hc : PrimeConfigurations E) :
    ∃ answer : ℕ → ℝ, (lowerBest =o[atTop] answer) ∧ (answer ≪ α) := by
  obtain ⟨η,hη,h⟩ := lower_power hE hc
  refine ⟨_, ?_, h⟩
  apply IsLittleO.of_bound
  intro c hpos
  have hlog := (isLittleO_log_rpow_atTop hη).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlog.bound hpos, eventually_gt_atTop 0] with n hn hn'
  have hp : (0 : ℝ) < n := by exact_mod_cast hn'
  simp only [Function.comp_apply, Real.norm_eq_abs] at hn
  rw [lowerBest,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < (n : ℝ)^2),
    Real.rpow_add hp,Real.rpow_neg hp.le,Real.rpow_two,abs_mul,abs_of_pos (by positivity : 0 < ((n : ℝ)^2)⁻¹)]
  convert div_le_div_of_nonneg_right hn (sq_nonneg (n : ℝ)) using 1
  ring

end Erdos507

-- Apply507
/- Interpolation using the prime-parameter construction of OpenAI, openai/math 0a7d702,
   Geometry/HeilbronnTriangle/{Main,ParameterSampling,ParameterSequence}. -/

open OAI.Problem355 OAI.Problem355.Parameters Filter Asymptotics
namespace Erdos507
noncomputable section
attribute [local irreducible] heilbronnT heilbronnM

def degree (k : ℕ) := 3029 * k + 1
def halfDegree (k : ℕ) := 15 * degree k
def loss (k : ℕ) := 2 ^ 30 * (200 * k ^ 2) ^ degree k * 3

private lemma loss_pos {k : ℕ} (hk : 0 < k) : 0 < loss k := by
  unfold loss
  positivity

private lemma powers {k r : ℕ} (D : PrimeParameterData k r) :
    (r ^ halfDegree k)^2 * D.tau ≤ D.N^3 ∧
      D.N^3 ≤ loss k * ((r ^ halfDegree k)^2 * D.tau) := by
  have hk := D.two_le_k
  have hr : r^30 ≤ D.B :=
    (Nat.le_mul_of_pos_left _ (show 0 < 100 * k^2 by positivity)).trans D.base_lower.le
  have he : (r ^ halfDegree k)^2 = (r^30)^degree k := by
    rw [← pow_mul, ← pow_mul, show halfDegree k * 2 = 30 * degree k by unfold halfDegree; omega]
  have hm : D.B^(101*k) = D.h * (D.B^k)^100 := by
    rw [PrimeParameterData.h, ← pow_mul, ← pow_add, show 101*k = k + k*100 by omega]
  have hm₁ : D.B^(101*k) ≤ D.M := by
    rw [hm]
    exact Nat.mul_le_mul_left D.h D.auxiliary_lower.le
  have hm₂ : D.M ≤ 2 * D.B^(101*k) := by
    rw [hm, mul_left_comm]
    exact Nat.mul_le_mul_left D.h D.auxiliary_upper
  have hb : (D.B^(101*k))^30 = D.B^degree k * D.B^(k-1) := by
    rw [← pow_mul, ← pow_add, show 101*k*30 = degree k + (k-1) by unfold degree; omega]
  have hn : D.N^3 = D.M^30 := by rw [PrimeParameterData.N, ← pow_mul]
  rw [he, hn]
  constructor
  · calc
      _ ≤ D.B^degree k * D.B^(k-1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hr _) (Nat.div_le_self _ 2)
      _ = (D.B^(101*k))^30 := hb.symm
      _ ≤ _ := Nat.pow_le_pow_left hm₁ _
  · calc
      _ ≤ (2 * D.B^(101*k))^30 := Nat.pow_le_pow_left hm₂ _
      _ = 2^30 * (D.B^degree k * D.B^(k-1)) := by rw [mul_pow, hb]
      _ ≤ 2^30 * ((200 * k^2 * r^30)^degree k * (3 * D.tau)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left D.base_upper _)
          (previous_power_le_three_threshold D.base_ge_three D.two_le_k))
      _ = _ := by rw [mul_pow, loss]; ac_rfl

private lemma scale {k r : ℕ} (D : PrimeParameterData k r) :
    r^(halfDegree k + 1) ≤ D.sampleCard ∧
    (1 / (16 * (loss k : ℝ))) * (r : ℝ)^2 / ((r : ℝ)^(halfDegree k + 1))^2 ≤
      D.tau / (16 * (D.N : ℝ)^3) := by
  obtain ⟨hl,hu⟩ := powers D
  have ht : (0 : ℝ) < D.tau := Nat.cast_pos.mpr D.tau_pos
  have hn : (0 : ℝ) < D.N := Nat.cast_pos.mpr D.N_pos
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr D.r_pos
  have ha : (0 : ℝ) < loss k := Nat.cast_pos.mpr (loss_pos (by have := D.two_le_k; omega))
  constructor
  · apply Nat.le_floor
    rw [Nat.cast_pow, pow_succ, mul_comm]
    apply mul_le_mul_of_nonneg_left _ hr.le
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ ht).mpr
    exact_mod_cast hl
  · have h : (D.N : ℝ)^3 ≤ (loss k : ℝ) * (((r : ℝ)^halfDegree k)^2 * D.tau) := by
      exact_mod_cast hu
    rw [pow_succ _ (halfDegree k), mul_pow]
    field_simp
    linarith only [h]

private lemma prime_config_of_samples {k : ℕ} (hk : 2 ≤ k)
    (samples : ∀ᶠ r : ℕ in atTop, r.Prime → ∀ D : PrimeParameterData k r,
      ∃ P : Finset Point, P.card = D.sampleCard ∧ pointsInUnitSquare P ∧
        triangleAreasAtLeast P (D.tau / (16 * (D.N : ℝ) ^ 3))) :
    PrimeConfigurations (halfDegree k + 1) := by
  have ha : (0 : ℝ) < loss k := Nat.cast_pos.mpr (loss_pos (by omega))
  refine ⟨1 / (16 * (loss k : ℝ)), by positivity, ?_⟩
  filter_upwards [samples, eventually_ge_atTop (400 * k^2)] with r hr hlarge
  intro hp
  obtain ⟨D⟩ := exists_primeParameterData hk hlarge
  obtain ⟨P,hcard,hs,ht⟩ := hr hp D
  obtain ⟨hc,harea⟩ := scale D
  exact ⟨P, hc.trans hcard.ge, hs, fun x hx y hy z hz xy xz yz =>
    harea.trans (ht x hx y hy z hz xy xz yz)⟩

theorem primeConfigurations : PrimeConfigurations (halfDegree heilbronnK + 1) := by
  let Ct : ℝ := (128 / 7 : ℝ) * UniformFixedFiberCount.countConstant
  have hCt : 0 ≤ Ct :=
    mul_nonneg (by norm_num) UniformFixedFiberCount.countConstant_nonneg
  apply prime_config_of_samples heilbronnK_ge_two
  obtain ⟨b,hb⟩ := exists_nat_gt (4 * 8 + 24 * Ct * (31620 * (heilbronnK : ℝ) + 1)^2)
  filter_upwards [eventually_ge_atTop b] with r hr
  intro hp D
  let : Fact r.Prime := ⟨hp⟩
  let : Fact D.q.Prime := ⟨D.auxiliary_prime⟩
  exact ParameterSampling.configuration_of_law D
    (ActualPointLaw.pointLaw D) (by norm_num : (0 : ℝ) ≤ 8) hCt
    (hb.trans_le (Nat.cast_le.mpr hr)) (ActualPointLaw.pairProbability_le D)
    (ActualPointLaw.tripleProbability_le_of_count D
      UniformFixedFiberCount.countConstant_nonneg
      (fun A => ActualPointLaw.weightedFiberBound_of_matrix_count
        UniformFixedFiberCount.countConstant
        @UniformFixedFiberCount.matrix_fiber_le D A))

private lemma degree_pos (k : ℕ) : 0 < halfDegree k + 1 := Nat.succ_pos _

/-- The exponent gain `η = 2 / E` of the construction, `E = 15 (3029 k + 1) + 1`,
`k = heilbronnK`. -/
def heilbronnEta : ℝ := 2 / ((halfDegree heilbronnK + 1 : ℕ) : ℝ)

theorem heilbronn_lower_power :
    ∃ η > (0 : ℝ), (fun n : ℕ ↦ (n : ℝ) ^ (-2 + η)) =O[atTop] α :=
  Erdos507.lower_power (E := halfDegree heilbronnK + 1) (degree_pos heilbronnK) primeConfigurations

private lemma lowerBest_lt_power {η : ℝ} (hη : 0 < η) :
    lowerBest =o[atTop] (fun n : ℕ => (n : ℝ)^(-2 + η)) := by
  apply IsLittleO.of_bound
  intro c hpos
  have hlog := (isLittleO_log_rpow_atTop hη).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlog.bound hpos, eventually_gt_atTop 0] with n hn hn'
  have hp : (0 : ℝ) < n := by exact_mod_cast hn'
  simp only [Function.comp_apply, Real.norm_eq_abs] at hn
  rw [lowerBest,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < (n : ℝ)^2),
    Real.rpow_add hp,Real.rpow_neg hp.le,Real.rpow_two,abs_mul,abs_of_pos (by positivity : 0 < ((n : ℝ)^2)⁻¹)]
  convert div_le_div_of_nonneg_right hn (sq_nonneg (n : ℝ)) using 1
  ring

private lemma lower_estimate {E : ℕ} (he : 0 < E) (h : PrimeConfigurations E) :
    (lowerBest =o[atTop] (fun n : ℕ => (n : ℝ)^(-2 + 2 / (E : ℝ)))) ∧
    ((fun n : ℕ => (n : ℝ)^(-2 + 2 / (E : ℝ))) =O[atTop] α) :=
  ⟨lowerBest_lt_power (by positivity), interpolate he h⟩

theorem heilbronn_lower :
    (lowerBest =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-2 + heilbronnEta))) ∧
    ((fun n : ℕ ↦ (n : ℝ) ^ (-2 + heilbronnEta)) =O[atTop] α) :=
  lower_estimate (E := halfDegree heilbronnK + 1) (degree_pos heilbronnK) primeConfigurations

end
end Erdos507
