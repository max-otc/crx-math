module

public import DistanceHeight

@[expose] public section

noncomputable section
open scoped ComplexConjugate
open Polynomial
namespace Erdos212

private lemma factor_fin {F I : Type} [Field F] (s : Finset I) (u : I → F)
    (hi : Function.Injective u) (e : F[X]) (he : e ≠ 0) (hu : ∀ i ∈ s, e.eval (u i) = 0) :
    ∃ P : F[X], e = (∏ i ∈ s, (X-C (u i))) * P ∧ e.natDegree = s.card + P.natDegree := by
  classical
  induction s using Finset.induction_on generalizing e with
  | empty => exact ⟨e, by simp⟩
  | @insert i s hn ih =>
    obtain ⟨f, hf⟩ := dvd_iff_isRoot.mpr (show e.IsRoot (u i) from hu i (by simp))
    have hfn : f ≠ 0 := fun h => he (by rw [hf, h, mul_zero])
    have hfu (j) (hj : j ∈ s) : f.eval (u j) = 0 := by
      have h := hu j (Finset.mem_insert_of_mem hj)
      rw [hf, eval_mul, eval_sub, eval_X, eval_C] at h
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (hi.ne (by rintro rfl; contradiction)))
    obtain ⟨p,hp,hdeg⟩ := ih f hfn hfu
    refine ⟨p, ?_, ?_⟩
    · rw [hf, hp, Finset.prod_insert hn, mul_assoc]
    · rw [hf, natDegree_mul (X_sub_C_ne_zero _) hfn, natDegree_X_sub_C, hdeg, Finset.card_insert_of_notMem hn]
      omega

lemma factors {F I : Type} [Field F] [Fintype I] (u : I → F)
    (hi : Function.Injective u) (e : F[X]) (he : e ≠ 0) (hu : ∀ i, e.eval (u i) = 0) :
    ∃ P : F[X], (∀ x, e.eval x = (∏ i, (x-u i)) * P.eval x) ∧
      e.natDegree = Fintype.card I + P.natDegree := by
  obtain ⟨p,hp,hd⟩ := factor_fin Finset.univ u hi e he (fun i _ => hu i)
  refine ⟨p, fun x => ?_, by simpa using hd⟩
  rw [hp, eval_mul, eval_prod]
  simp

lemma square_aux {F I : Type} [Field F] [Fintype I] (u v : I → F) (e P Q : F[X])
    (hp : ∀ x, e.eval x = (∏ i, (x-u i)) * P.eval x)
    (hq : ∀ x, e.eval x = (∏ i, (x-v i)) * Q.eval x)
    (x y : F) (hx : e.eval x ≠ 0) (hy : e.eval y ≠ 0)
    (sq : ∀ i, ∃ q : F, (x-u i)*(y-v i) = q^2) :
    ∃ w : F, w ≠ 0 ∧ w^2 = e.eval x * e.eval y * (P.eval x * Q.eval y) := by
  choose q h using sq
  have he : e.eval x * e.eval y = (∏ i, q i)^2 * (P.eval x * Q.eval y) := by
    rw [hp x, hq y, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    simp_rw [h, Finset.prod_pow]
  refine ⟨(∏ i, q i) * (P.eval x * Q.eval y), ?_, by rw [he]; ring⟩
  have hn := mul_ne_zero hx hy
  rw [he, pow_two, mul_assoc] at hn
  exact (mul_ne_zero_iff.mp hn).2

lemma conj_anchors (K : IntermediateField ℚ ℂ) (A : Finset ℂ)
    (hA : ∀ a ∈ A, a ∈ K ∧ conj a ∈ K) (E : ℚ[X]) (ha : ∀ a ∈ A, aeval a E = 0)
    (he : (E.map (algebraMap ℚ K)) ≠ 0) :
    let e := E.map (algebraMap ℚ K)
    ∃ P Q : K[X], e.natDegree = A.card + P.natDegree ∧ e.natDegree = A.card + Q.natDegree ∧
      ∀ x : Pair → K, (x 1 : ℂ) = conj (x 0 : ℂ) → (∀ a ∈ A, RationalNorm (x 0) a) →
      (∀ i, e.eval (x i) ≠ 0) → ∃ w : K, w ≠ 0 ∧
        w^2 = e.eval (x 0) * e.eval (x 1) * (P.eval (x 0) * Q.eval (x 1)) := by
  let u : A → K := fun a => ⟨a, (hA a a.property).1⟩
  let v : A → K := fun a => ⟨conj (a : ℂ), (hA a a.property).2⟩
  have hiu : Function.Injective u := fun a b h => Subtype.ext (congrArg K.val h)
  have hiv : Function.Injective v := fun a b h =>
    Subtype.ext ((starRingEnd ℂ).injective (congrArg K.val h))
  let e := E.map (algebraMap ℚ K)
  have hu (a : A) : e.eval (u a) = 0 := by
    apply K.val.injective
    rw [map_zero, eval_map_algebraMap]
    change K.val (aeval (u a) E) = 0
    rw [← aeval_algHom_apply K.val]
    exact ha a a.property
  have hv (a : A) : e.eval (v a) = 0 := by
    apply K.val.injective
    rw [map_zero, eval_map_algebraMap]
    change K.val (aeval (v a) E) = 0
    rw [← aeval_algHom_apply K.val]
    exact (aeval_algHom_apply (Complex.conjAe.restrictScalars ℚ) (a : ℂ) E).trans
      (by rw [ha a a.property, map_zero])
  obtain ⟨P,hP,hpd⟩ := factors u hiu e he hu
  obtain ⟨Q,hQ,hqd⟩ := factors v hiv e he hv
  refine ⟨P,Q, by simpa [e] using hpd, by simpa [e] using hqd, ?_⟩
  intro x hw hn hne
  apply square_aux u v e P Q hP hQ _ _ (hne 0) (hne 1)
  intro i
  obtain ⟨q,hq⟩ := hn i i.property
  refine ⟨q, K.val.injective ?_⟩
  rw [map_mul, map_sub, map_sub, map_pow, map_ratCast, show K.val.toRingHom (x 1) = _ from hw]
  exact hq

#print axioms conj_anchors
end Erdos212
