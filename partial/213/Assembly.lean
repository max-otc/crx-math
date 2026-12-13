import FixedCover
import WeakLang
import Mathlib.Algebra.MvPolynomial.Eval

namespace Erdos213
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open scoped ComplexConjugate

abbrev Equation := MvPolynomial (Fin 3 ⊕ Fin 3) ℚ
noncomputable def value (P : Equation) (u : Fin 3 → ℂ) : ℂ :=
  MvPolynomial.aeval (Sum.elim u (fun j => conj (u j))) P

/-- Real geometry of the pullback of a single nonzero equation. -/
def CurveStep : Prop :=
  ∀ P : Equation, P ≠ 0 → ∃ (F : Relation) (D : ℕ), Nonempty (CoverData F D) ∧
    NonzeroOn F Set.univ ∧ (∀ t, ¬ Function.Injective t → F t = 0) ∧
    ∀ t, Function.Injective t → value P (shape t) = 0 → F t = 0

/-- Nondensity of the normalized triples is the sole arithmetic input to this step. -/
theorem from_equation (hr : CurveStep) (P : Equation) (hp : P ≠ 0)
    (hz : ∀ u, OnCover u → value P u = 0) :
    ¬ (∀ n : ℕ, n ≥ 4 → Erdos213For n) := by
  obtain ⟨F, D, ⟨data⟩, hF, diag, pull⟩ := hr P hp
  exact transfer_fixed data hF (fun u => ‖value P u‖)
    (fun u hu => norm_eq_zero.mpr (hz u hu)) diag
    (fun t ht h => pull t ht (norm_eq_zero.mp h))

/-- Lift a normalized triple and allow all lifts over a proper closed set. -/
theorem from_model (setup : Setup) (lang : StrongBombieriLang) (hr : CurveStep)
    {X : Scheme.{0}} [IrreducibleSpace X] [Nontrivial X]
    (π : X ⟶ sp ℚ) [GeometricallyIntegral π] (proj : Projective π)
    (pair : Pair π ∅)
    (corresponds : (Fin 3 → ℂ) → X → Prop)
    (lift : ∀ u, OnCover u → ∃ x : Pt π ℚ, corresponds u (supp x.val))
    (image : ∀ Z : Set X, IsClosed Z → Z ≠ Set.univ →
      ∃ P : Equation, P ≠ 0 ∧ ∀ u, ∀ p ∈ Z, corresponds u p → value P u = 0) :
    ¬ (∀ n : ℕ, n ≥ 4 → Erdos213For n) := by
  obtain ⟨Z, hc, hn, contains⟩ := weak_lang setup lang π proj pair
  obtain ⟨P, hp, vanish⟩ := image Z hc hn
  apply from_equation hr P hp
  intro u hu
  obtain ⟨x, hx⟩ := lift u hu
  exact vanish u _ (contains x (Set.mem_range_self _)) hx

#print axioms from_model
end Erdos213
