import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Basic.Complex.Basic

open MvPolynomial
open scoped ComplexConjugate

namespace Stabilizer

abbrev Exponent := Fin 2 →₀ ℕ
abbrev Poly := MvPolynomial (Fin 2) ℂ

/-- Eigenvalue on z^i w^j of a z ∂z + conjugate(a) w ∂w. -/
noncomputable def weight (a : ℂ) (m : Exponent) : ℂ :=
  a * (m 0 : ℂ) + conj a * (m 1 : ℂ)

noncomputable def field (a : ℂ) (p : Poly) : Poly :=
  C a * (X 0 * pderiv 0 p) + C (conj a) * (X 1 * pderiv 1 p)

private theorem coeff_add (p q : Poly) (m : Exponent) :
    (p + q).coeff m = p.coeff m + q.coeff m := by simp

theorem coeff_euler (k : Fin 2) (p : Poly) (m : Exponent) :
    (X k * pderiv k p).coeff m = (m k : ℂ) * p.coeff m := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, mul_add, coeff_add, hp, hq, coeff_add, mul_add]
  | monomial n b =>
    rw [X_mul_pderiv_monomial, coeff_smul, nsmul_eq_mul, coeff_monomial]
    by_cases hn : n = m
    · subst n
      rfl
    · simp [hn]

theorem coeff_field (a : ℂ) (p : Poly) (m : Exponent) :
    (field a p).coeff m = weight a m * p.coeff m := by
  simp only [field, coeff_add, coeff_C_mul, coeff_euler, weight, add_mul, mul_assoc]

theorem weight_eq (a c : ℂ) (p : Poly) (hp : field a p = C c * p)
    (m : Exponent) (hm : m ∈ p.support) : weight a m = c := by
  have h := coeff_field a p m
  rw [hp, coeff_C_mul] at h
  exact mul_right_cancel₀ (mem_support_iff.mp hm) h.symm

theorem weight_re (a : ℂ) (m : Exponent) :
    (weight a m).re = a.re * ((m 0 : ℝ) + m 1) := by
  simp [weight, mul_add]

theorem weight_im (a : ℂ) (m : Exponent) :
    (weight a m).im = a.im * ((m 0 : ℝ) - m 1) := by
  simp [weight, mul_add, sub_eq_add_neg]

theorem constant_sum {a c : ℂ} {p : Poly} (hp : field a p = C c * p)
    (ha : a.re ≠ 0) {m n : Exponent} (hm : m ∈ p.support) (hn : n ∈ p.support) :
    m 0 + m 1 = n 0 + n 1 := by
  have h := congrArg Complex.re ((weight_eq a c p hp m hm).trans (weight_eq a c p hp n hn).symm)
  rw [weight_re, weight_re] at h
  have h' := mul_left_cancel₀ ha h
  exact_mod_cast h'

theorem constant_difference {a c : ℂ} {p : Poly} (hp : field a p = C c * p)
    (ha : a.im ≠ 0) {m n : Exponent} (hm : m ∈ p.support) (hn : n ∈ p.support) :
    (m 0 : ℤ) - m 1 = (n 0 : ℤ) - n 1 := by
  have h := congrArg Complex.im ((weight_eq a c p hp m hm).trans (weight_eq a c p hp n hn).symm)
  rw [weight_im, weight_im] at h
  have h' := mul_left_cancel₀ ha h
  exact_mod_cast h'

theorem unique_exponent {a c : ℂ} {p : Poly} (hp : field a p = C c * p)
    (hr : a.re ≠ 0) (hi : a.im ≠ 0) {m n : Exponent}
    (hm : m ∈ p.support) (hn : n ∈ p.support) : m = n := by
  have hs := constant_sum hp hr hm hn
  have hd := constant_difference hp hi hm hn
  apply Finsupp.ext
  intro k
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl <;> omega

theorem single_monomial {a c : ℂ} {p : Poly} (hp : field a p = C c * p)
    (hr : a.re ≠ 0) (hi : a.im ≠ 0) {m : Exponent} (hm : m ∈ p.support) :
    p = monomial m (p.coeff m) :=
  eq_monomial_of_support_subset_singleton fun _ hn => unique_exponent hp hr hi hn hm

#print axioms Stabilizer.constant_sum
#print axioms Stabilizer.constant_difference
#print axioms Stabilizer.single_monomial

end Stabilizer
