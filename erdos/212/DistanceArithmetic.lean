module

public import Distances
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds
public import OAI.NumberTheory.Vojta.Unbounded.BelyiPolynomial
public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open scoped ComplexConjugate Polynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

namespace Erdos212

abbrev Pair := Fin 2
abbrev Poly := MvPolynomial Pair ℂ

def marked {F : Type} [Field F] [CharZero F] (R : ℚ[X]) (x : Pair → F) : Pair → F :=
  fun i => Polynomial.aeval (x i) R

/-- The remaining arithmetic estimate. Only points off the marked fibers enter. -/
def FiveCosts : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (A : Finset ℂ), A.card = 5 →
    (∀ a ∈ A, a ∈ K ∧ conj a ∈ K) →
    ∀ R E : ℚ[X], 0 < R.natDegree → E.natDegree = R.natDegree + 1 →
    R * (R - 1) = Polynomial.derivative R * E →
    R * (R - 1) ∣ E ^ (R * (R - 1)).natDegree →
    (∀ a ∈ A, Polynomial.aeval a E = 0) →
    ∃ D : ℝ, ∀ x : Pair → K, (x 1 : ℂ) = conj (x 0 : ℂ) →
      (∀ a ∈ A, RationalNorm (x 0) a) →
      (∀ i, marked R x i ≠ 0) → (∀ i, marked R x i ≠ 1) →
      Gauge.mean (jointRad (marked R x)) + height (x 0) / 4 ≤
        (1 - 1 / (4 * (R.natDegree : ℝ))) * (∑ i, height (marked R x i)) + D

open MvPolynomial

private lemma comp_poly (R : ℚ[X]) (hd : 0 < R.natDegree)
    (P : MvPolynomial Pair ℚ) (hp : P ≠ 0) :
    ∃ Q : Poly, Q ≠ 0 ∧ ∀ (K : IntermediateField ℚ ℂ) (x : Pair → K),
      eval (fun i => (x i : ℂ)) Q = (aeval (marked R x) P : K) := by
  let f : Pair → Poly := fun i => Polynomial.aeval (X i) (R.map (algebraMap ℚ ℂ))
  let Q := bind₁ f (MvPolynomial.map (algebraMap ℚ ℂ) P)
  have he (x : Pair → ℂ) : eval x Q = aeval (marked R x) P := by
    have h (i : Pair) : aeval x (f i) = marked R x i := by
      unfold f marked
      rw [← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.coe_aeval_eq_eval,
        Polynomial.eval_map_algebraMap]
    unfold Q
    rw [← aeval_eq_eval, aeval_bind₁, funext h, aeval_eq_eval, eval_map]
    rfl
  refine ⟨Q, ?_, ?_⟩
  · intro hQ
    apply hp
    apply MvPolynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
    apply MvPolynomial.funext
    intro y
    have surj := IsAlgClosed.eval_surjective (p := R.map (algebraMap ℚ ℂ))
      (by rw [Polynomial.natDegree_map]; exact hd.ne')
    choose x hx using fun i => surj (y i)
    have hxy : marked R x = y := funext fun i => by
      exact (Polynomial.eval_map_algebraMap R (x i)).symm.trans (hx i)
    rw [map_zero, map_zero, eval_map]
    change aeval y P = 0
    rw [← hxy, ← he, hQ, map_zero]
  · intro K x
    rw [he]
    refine Eq.trans ?_ (comp_aeval_apply (marked R x) K.val P).symm
    have h : marked R (fun i => (x i : ℂ)) = fun i => K.val (marked R x i) :=
      funext fun i => Polynomial.aeval_algHom_apply K.val (x i) R
    rw [h]

private lemma add_marks (P : MvPolynomial Pair ℚ) (hp : P ≠ 0) :
    ∃ Q : MvPolynomial Pair ℚ, Q ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K]
      (y : Pair → K), aeval y Q ≠ 0 → aeval y P ≠ 0 ∧
      (∀ i, y i ≠ 0) ∧ (∀ i, y i ≠ 1) := by
  refine ⟨P * ∏ i : Pair, X i * (X i - 1), mul_ne_zero hp ?_, ?_⟩
  · refine Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (X_ne_zero _) ?_
    intro h
    have := congrArg (eval (fun _ => (0:ℚ))) h
    simp at this
  · intro K _ _ y h
    simp only [map_mul, map_prod, map_sub, aeval_X, map_one, ne_eq, mul_eq_zero,
      not_or, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, not_exists, sub_eq_zero] at h
    exact ⟨h.1, fun i => (h.2 i).1, fun i => (h.2 i).2⟩

private lemma choose_marks (K : IntermediateField ℚ ℂ) [NumberField K] (A : Finset ℂ)
    (hA : ∀ a ∈ A, a ∈ K ∧ conj a ∈ K) :
    ∃ R E : ℚ[X], 0 < R.natDegree ∧ E.natDegree = R.natDegree + 1 ∧
      R * (R - 1) = Polynomial.derivative R * E ∧
      R * (R - 1) ∣ E ^ (R * (R - 1)).natDegree ∧ (∀ a ∈ A, Polynomial.aeval a E = 0) := by
  classical
  have hm (a : A) : (a : ℂ) ∈ qbar := by
    apply mem_algebraicClosure_iff.mpr
    exact ((Algebra.IsIntegral.isIntegral (R := ℚ) (⟨a, (hA _ a.property).1⟩ : K)).map K.val).isAlgebraic
  let lift (a : A) : qbar := ⟨a, hm a⟩
  obtain ⟨R, E, hd, he, hc, hv, hx⟩ := exists_belyi (A.attach.image lift)
  refine ⟨R, E, hd, he, hc, hv, ?_⟩
  intro a ha
  let t : A := ⟨a, ha⟩
  have hz := hx (lift t) (Finset.mem_image_of_mem lift (Finset.mem_attach A t))
  change Polynomial.aeval (qbar.val (lift t)) E = 0
  rw [Polynomial.aeval_algHom_apply, hz, map_zero]


theorem five_marks_of_costs (hc : FiveCosts) : FiveMarks := by
  classical
  intro K hK A hsize hA
  obtain ⟨R, E, hd, he, hr, hv, hx⟩ := choose_marks K A hA
  obtain ⟨D, hD⟩ := hc K A hsize hA R E hd he hr hv hx
  obtain ⟨P, hp, hP⟩ := jointRadicalBound Pair (1 / (4 * (R.natDegree : ℝ))) (by positivity)
  obtain ⟨C, hC⟩ := hP 1 (by norm_num)
  obtain ⟨Q, hq, hQ⟩ := add_marks P hp
  obtain ⟨U, hu, hU⟩ := comp_poly R hd Q hq
  let B := 4 * (D + C * cost 1 K)
  let N := B * Module.finrank ℚ K
  let T := (NumberField.finite_setOfPred_logHeight₁_le K N).toFinset
  let W : Poly := ∏ z ∈ T, (X 0 - MvPolynomial.C (z : ℂ))
  have hw : W ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun z _ => ?_
    intro heq
    have := congrArg (eval (fun _ => (z : ℂ) + 1)) heq
    simp at this
  refine ⟨U * W, mul_ne_zero hu hw, ?_⟩
  intro z hz hzc hnorm
  rw [map_mul]
  by_cases hzU : eval ![z, conj z] U = 0
  · exact mul_eq_zero_of_left hzU _
  let x : Pair → K := ![⟨z,hz⟩, ⟨conj z,hzc⟩]
  have hx' : (fun i => (x i : ℂ)) = ![z, conj z] := by
    funext i
    fin_cases i <;> rfl
  have hn : aeval (marked R x) Q ≠ 0 := by
    intro h
    apply hzU
    rw [← hx', hU, h]
    rfl
  obtain ⟨hnP, h0, h1⟩ := hQ K (marked R x) hn
  have hh : height (x 0) ≤ B := by
    have lower := hC K (marked R x) hnP h0 h1
    have upper := hD x rfl hnorm h0 h1
    unfold B
    linarith only [lower, upper]
  have ht : x 0 ∈ T := by
    rw [height_eq, div_le_iff₀ (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)))] at hh
    simpa [T, N] using hh
  apply mul_eq_zero_of_right
  unfold W
  rw [map_prod]
  exact Finset.prod_eq_zero ht (by rw [map_sub, eval_X, eval_C]; exact sub_self z)

theorem not_erdos_212_of_costs (hc : FiveCosts) :
    ¬ ∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast :=
  not_erdos_212_of_five_marks (five_marks_of_costs hc)

#print axioms not_erdos_212_of_costs
end Erdos212
