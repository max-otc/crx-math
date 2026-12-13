module

public import Mathlib

@[expose] public section

/-!
Distance to the line tv in the unit torus is continuous and invariant along the line.
For every nonzero integral frequency n the shift 1 / (2 n·v) reverses its character,
so the distance has only a constant Fourier coefficient. It vanishes at zero.
Compact recurrence then moves an approximation past any prescribed lower bound.
-/

noncomputable section

namespace Erdos291

open Filter MeasureTheory UnitAddTorus
open scoped Topology

variable {ι : Type} [Fintype ι]

private def orbit (v : ι → ℝ) : ℝ →+ UnitAddTorus ι where
  toFun t i := ↑(t * v i)
  map_zero' := by funext i; simp only [zero_mul, AddCircle.coe_zero, Pi.zero_apply]
  map_add' a b := by funext i; simp only [add_mul, AddCircle.coe_add, Pi.add_apply]

private lemma orbit_character (n : ι → ℤ) (x y : UnitAddTorus ι) :
    mFourier n (x + y) = mFourier n x * mFourier n y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply,
    zsmul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private lemma orbit_flip (v : ι → ℝ) (h : LinearIndependent ℚ v)
    (n : ι → ℤ) (hn : n ≠ 0) : ∃ t : ℝ, mFourier n (orbit v t) = -1 := by
  let a : ℝ := ∑ i, (n i : ℝ) * v i
  have ha : a ≠ 0 := by
    intro e
    apply hn
    funext i
    apply Fintype.linearIndependent_iff.mp (h.restrict_scalars' ℤ) n _ i
    simpa only [zsmul_eq_mul] using e
  let t := 1 / (2 * a)
  refine ⟨t, ?_⟩
  change ∏ i, fourier (n i) (↑(t * v i) : UnitAddCircle) = -1
  simp only [fourier_coe_apply, Complex.ofReal_one, div_one, ← Complex.exp_sum]
  rw [← Complex.exp_pi_mul_I]
  congr 1
  calc
    _ = (2 * (Real.pi : ℂ) * Complex.I * t) * (a : ℂ) := by
      unfold a
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Complex.ofReal_mul, Complex.ofReal_intCast]
      ring
    _ = _ := by
      have hat : t * a = 1 / 2 := by unfold t; field_simp
      rw [mul_assoc _ (t : ℂ), ← Complex.ofReal_mul, hat]
      push_cast
      ring

private lemma orbit_distance (v : ι → ℝ) (x : UnitAddTorus ι) (t : ℝ) :
    Metric.infDist (x + orbit v t) (Set.range (orbit v)) =
      Metric.infDist x (Set.range (orbit v)) := by
  have hr : (fun z => z + orbit v t) '' Set.range (orbit v) = Set.range (orbit v) := by
    ext z
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨s + t, map_add _ _ _⟩
    · rintro ⟨s, rfl⟩
      exact ⟨orbit v (s - t), ⟨_, rfl⟩, by simp [map_sub]⟩
  simpa only [hr] using
    (Metric.infDist_image (x := x) (t := Set.range (orbit v)) (isometry_add_right (orbit v t)))

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private lemma orbit_dense (v : ι → ℝ) (h : LinearIndependent ℚ v) (x : UnitAddTorus ι) :
    Metric.infDist x (Set.range (orbit v)) = 0 := by
  let f : C(UnitAddTorus ι, ℂ) :=
    ⟨fun z => ↑(Metric.infDist z (Set.range (orbit v))),
      Complex.continuous_ofReal.comp (Metric.continuous_infDist_pt _)⟩
  have hc : ∀ n : ι → ℤ, n ≠ 0 → mFourierCoeff f n = 0 := by
    intro n hn
    obtain ⟨t, ht⟩ := orbit_flip v h (-n) (neg_ne_zero.mpr hn)
    unfold mFourierCoeff
    apply integral_eq_zero_of_add_right_eq_neg (g := orbit v t)
    intro z
    have hf : f (z + orbit v t) = f z := congrArg Complex.ofReal (orbit_distance v z t)
    rw [orbit_character, ht, hf, mul_neg_one, neg_smul]
  have hs : Summable (mFourierCoeff f) := (hasSum_single 0 hc).summable
  have hconst (z : UnitAddTorus ι) : f z = mFourierCoeff f 0 := by
    have hz := hasSum_mFourier_series_apply_of_summable hs z
    have hu := hz.unique (hasSum_single 0 (fun n hn => by rw [hc n hn, zero_smul]))
    simpa only [mFourier_zero, ContinuousMap.one_apply, smul_eq_mul, mul_one] using hu
  have hf : f x = f (orbit v 0) := (hconst x).trans (hconst _).symm
  exact (Complex.ofReal_injective hf).trans (Metric.infDist_zero_of_mem ⟨0, rfl⟩)

theorem flow (v : ι → ℝ) (h : LinearIndependent ℚ v) (y : ι → ℝ)
    (ε : ℝ) (he : 0 < ε) (B : ℝ) :
    ∃ t : ℝ, B ≤ t ∧ ∀ i, ∃ k : ℤ, |t * v i - y i - k| < ε := by
  let x : UnitAddTorus ι := fun i => ↑(y i)
  have hε : Metric.infDist x (Set.range (orbit v)) < ε := by
    rw [orbit_dense v h x]; exact he
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := (Metric.infDist_lt_iff (Set.range_nonempty _)).mp hε
  have hr : ∃ᶠ n : ℕ in atTop, dist (orbit v s + n • orbit v 1) x < ε := by
    have hp : ∀ᶠ z in 𝓝 (0 : UnitAddTorus ι), dist (orbit v s + z) x < ε := by
      have hcont : Continuous (fun z => dist (orbit v s + z) x) := by fun_prop
      exact hcont.continuousAt.eventually (gt_mem_nhds (by
        simpa only [add_zero, dist_comm] using hs))
    exact (mapClusterPt_zero_atTop_nsmul (orbit v 1)).frequently hp
  obtain ⟨N, hN⟩ := exists_nat_gt (B - s)
  obtain ⟨n, hn, hnn⟩ := (hr.and_eventually (eventually_ge_atTop N)).exists
  have hns : (N : ℝ) ≤ n := by exact_mod_cast hnn
  refine ⟨s + (n : ℝ), by linarith, fun i => ⟨round ((s + (n : ℝ)) * v i - y i), ?_⟩⟩
  have hnt : orbit v (s + (n : ℝ)) = orbit v s + n • orbit v 1 := by
    rw [map_add, ← map_nsmul, nsmul_eq_mul, mul_one]
  rw [← hnt] at hn
  have hi := (dist_le_pi_dist _ _ i).trans_lt hn
  rw [dist_eq_norm] at hi
  exact (UnitAddCircle.norm_eq (x := (s + (n : ℝ)) * v i - y i)).symm.trans_lt hi

end Erdos291

#print axioms Erdos291.flow
