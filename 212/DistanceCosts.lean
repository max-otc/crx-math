module

public import DistanceSquare

@[expose] public section

/-!
# The height inequality `five_costs`

The arithmetic input is `OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRadicalBound`, the
joint radical bound of openai/math (https://github.com/openai/math, commit `0a7d702`), with the
Belyi polynomials of `OAI.NumberTheory.Vojta.Unbounded.BelyiPolynomial`. The files under `OAI/`
are their import closure; `OAI/PATCHES.md` lists four Mathlib-rename changes.
`Distances.lean` normalises a dense rational-distance set and reduces the negation to five marked
points (`not_erdos_212_of_five_marks`); `DistanceArithmetic.lean` reduces it further to a height
inequality (`not_erdos_212_of_costs`). `DistanceLocal.lean`, `DistanceHeight.lean` and
`DistanceSquare.lean` give the local and height estimates; `five_costs` below closes it.
-/

noncomputable section
open scoped ComplexConjugate
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Unbounded.LinearForms Polynomial
namespace Erdos212

private lemma height_cost {K : Type} [Field K] [NumberField K] (r e P Q : K[X])
    {n d : ℕ} (hd : 0 < d) (hr : r.natDegree = d) (he : e.natDegree = d + 1)
    (hp : e.natDegree = 5 + P.natDegree) (hq : e.natDegree = 5 + Q.natDegree)
    (hv : r * (r - 1) ∣ e^n) :
    ∃ D : ℝ, ∀ x : Pair → K, ∀ w : K, w ≠ 0 →
      w^2 = e.eval (x 0) * e.eval (x 1) * (P.eval (x 0) * Q.eval (x 1)) →
      (∀ i, r.eval (x i) ≠ 0) → (∀ i, r.eval (x i) ≠ 1) →
      Gauge.mean (jointRad (fun i => r.eval (x i))) + height (x 0) / 4 ≤
        (1 - 1 / (4 * (d : ℝ))) * (∑ i, height (r.eval (x i))) + D := by
  obtain ⟨B,hB⟩ := joint_le_aux r e P Q hv
  obtain ⟨Cr,hCr⟩ := poly_lower r
  obtain ⟨Ce,hCe⟩ := poly_upper e
  obtain ⟨Cp,hCp⟩ := poly_upper P
  obtain ⟨Cq,hCq⟩ := poly_upper Q
  refine ⟨B+Ce+(Cp+Cq)/2+(1-1/(4*(d:ℝ)))*(2*Cr), ?_⟩
  intro x w hw hw2 h0 h1
  have upper := hB x w hw hw2 h0 h1
  have dp : (P.natDegree : ℝ) = (d:ℝ)-4 :=
    eq_sub_of_add_eq (by exact_mod_cast (show P.natDegree + 4 = d by omega))
  have dq : (Q.natDegree : ℝ) = (d:ℝ)-4 :=
    eq_sub_of_add_eq (by exact_mod_cast (show Q.natDegree + 4 = d by omega))
  rw [dp] at hCp
  rw [dq] at hCq
  rw [he, Nat.cast_add, Nat.cast_one] at hCe
  rw [hr] at hCr
  have cost : 2 * height w ≤ ((2:ℝ)*d - 3)*(height (x 0)+height (x 1)) + 2*Ce + Cp + Cq := by
    have h := height_pow w 2
    rw [hw2, Nat.cast_ofNat] at h
    linarith only [h,hCe (x 0),hCe (x 1), hCp (x 0), hCq (x 1),
      height_mul_le (e.eval (x 0)) (e.eval (x 1)), height_mul_le (P.eval (x 0)) (Q.eval (x 1)),
      height_mul_le (e.eval (x 0) * e.eval (x 1)) (P.eval (x 0) * Q.eval (x 1))]
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have pos : 0 ≤ 1 - 1 / (4 * (d:ℝ)) := sub_nonneg.mpr
    ((div_le_iff₀ (by positivity)).mpr (by linarith only [hd']))
  have lower := mul_le_mul_of_nonneg_left (show (d:ℝ) * (height (x 0)+height (x 1)) ≤
      height (r.eval (x 0)) + height (r.eval (x 1)) + 2*Cr by linarith only [hCr (x 0),hCr (x 1)]) pos
  have eq : (1-1/(4*(d:ℝ))) * ((d:ℝ) * (height (x 0)+height (x 1))) =
      ((d:ℝ)-1/4) * (height (x 0)+height (x 1)) := by field_simp
  rw [eq] at lower
  rw [Fin.sum_univ_two]
  linarith only [upper, cost, lower, height_nonneg (x 1)]

theorem five_costs : FiveCosts := by
  intro K _ A hsize hA R E hd he hr hv ha
  let r := R.map (algebraMap ℚ K)
  let e := E.map (algebraMap ℚ K)
  have dr : r.natDegree = R.natDegree := Polynomial.natDegree_map _
  have de : e.natDegree = R.natDegree + 1 := (Polynomial.natDegree_map _).trans he
  have hen : e ≠ 0 := ne_zero_of_natDegree_gt (show 0 < e.natDegree by omega)
  obtain ⟨P,Q,hp,hq,square⟩ := conj_anchors K A hA E ha hen
  rw [hsize] at hp hq
  have hvK : r * (r - 1) ∣ e ^ (R * (R - 1)).natDegree := by
    have h := Polynomial.map_dvd (algebraMap ℚ K) hv
    rwa [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow] at h
  obtain ⟨D,hD⟩ := height_cost r e P Q hd dr de hp hq hvK
  refine ⟨D, ?_⟩
  intro x hx hn h0 h1
  have hne (i) : e.eval (x i) ≠ 0 := by
    intro hz
    have h := congrArg (aeval (x i)) hr
    rw [map_mul, map_sub, map_one, map_mul, ← eval_map_algebraMap E, hz, mul_zero] at h
    exact mul_ne_zero (h0 i) (sub_ne_zero.mpr (h1 i)) h
  obtain ⟨w,hw,hw2⟩ := square x hx hn hne
  have hmark : marked R x = fun i => r.eval (x i) :=
    funext fun i => (eval_map_algebraMap R (x i)).symm
  rw [hmark] at h0 h1 ⊢
  exact hD x w hw hw2 h0 h1

end Erdos212
