import Projection
import Direct
import Ambient
import OAI.NumberTheory.Vojta.Main

namespace Erdos213
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta

/-- Only the fixed model and real plane arguments remain. -/
theorem from_geometry
    (geo : ∀ P : Equation, P ≠ 0 → ∃ F D, Nonempty (PlaneData P F D))
    {X : Scheme.{0}} [IrreducibleSpace X] [Nontrivial X]
    (π : X ⟶ sp ℚ) [GeometricallyIntegral π] (proj : Projective π)
    (pair : Pair π ∅)
    (corresponds : (Fin 3 → ℂ) → X → Prop)
    (lift : ∀ u, OnCover u → ∃ x : Pt π ℚ, corresponds u (supp x.val))
    (image : ∀ Z : Set X, IsClosed Z → Z ≠ Set.univ →
      ∃ P : Equation, P ≠ 0 ∧ ∀ u, ∀ p ∈ Z, corresponds u p → value P u = 0) :
    ¬ (∀ n : ℕ, n ≥ 4 → Erdos213For n) := by
  exact from_model geometric_and_arithmetic_setup strong_bombieri_lang
    (curve_step_of_plane_data geo) π proj pair corresponds lift image

#print axioms from_geometry
end Erdos213

namespace Erdos213
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta

/-- Nondensity for a single projective model of general type over the rationals. -/
theorem nondensity
    {X : Scheme.{0}} [IrreducibleSpace X] [Nontrivial X]
    (π : X ⟶ sp ℚ) [GeometricallyIntegral π] (proj : Projective π)
    (pair : Pair π ∅) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∀ x : Pt π ℚ, Set.range x.val ⊆ Z :=
  weak_lang geometric_and_arithmetic_setup strong_bombieri_lang π proj pair

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem from_finite_geometry
    {X : Scheme.{0}} [IrreducibleSpace X] [Nontrivial X]
    (π : X ⟶ sp ℚ) [GeometricallyIntegral π] (proj : Projective π)
    (pair : Pair π ∅)
    (corresponds : (Fin 3 → ℂ) → X → Prop)
    (lift : ∀ u, OnCover u → ∃ x : Pt π ℚ, corresponds u (supp x.val))
    (image : ∀ Z : Set X, IsClosed Z → Z ≠ Set.univ →
      ∃ P : Equation, P ≠ 0 ∧ ∀ u, ∀ p ∈ Z, corresponds u p → value P u = 0)
    (jets : ∀ P : Equation, P ≠ 0 →
      ∃ (d B : ℕ) (ev : Plane → (Fin d → ℝ) →ₗ[ℝ] ℝ),
        ∀ S, Admissible S → ∀ T : Finset Plane, (↑T : Set Plane) ⊆ S →
        Common ev T → B + 1 < T.card →
        (∀ t, (∀ i, t i ∈ T) → Function.Injective t → value P (shape t) = 0) →
        Nonempty (Jet ev T)) :
    ¬ (∀ n : ℕ, n ≥ 4 → Erdos213For n) := by
  obtain ⟨Z,hc,hn,hz⟩ := nondensity π proj pair
  obtain ⟨P,hp,hz'⟩ := image Z hc hn
  obtain ⟨d,B,ev,make⟩ := jets P hp
  refine from_jets ev P ?_ B make
  intro u hu
  obtain ⟨x,hx⟩ := lift u hu
  exact hz' u _ (hz x (Set.mem_range_self _)) hx

#print axioms nondensity
#print axioms from_finite_geometry
end Erdos213

namespace Erdos213
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
variable {X : Scheme.{0}} [IrreducibleSpace X] [Nontrivial X]
    {B : Type} [CommRing B] [IsDomain B] [Algebra Equation B] [Algebra.IsAlgebraic Equation B]

/-- A dense algebraic chart, with rational images of the distance configurations. -/
theorem equation_of_chart
    (π : X ⟶ sp ℚ) [GeometricallyIntegral π] (proj : Projective π)
    (pair : Pair π ∅)
    (φ : PrimeSpectrum B → X) (cont : Continuous φ) (dense : DenseRange φ)
    (lift : ∀ u, OnCover u → ∃ (e : B →+* ℂ) (x : Pt π ℚ),
      φ (kernelPoint e) = supp x.val ∧ ∀ P, e (algebraMap Equation B P) = value P u) :
    ∃ P : Equation, P ≠ 0 ∧ ∀ u, OnCover u → value P u = 0 := by
  obtain ⟨Z,hc,hn,hz⟩ := nondensity π proj pair
  obtain ⟨P,hp,h⟩ := project_chart φ cont dense Z hc hn
  refine ⟨P,hp,?_⟩
  intro u hu
  obtain ⟨e,x,hx,he⟩ := lift u hu
  rw [← he]
  exact h e (hx.symm ▸ hz x (Set.mem_range_self _))

theorem from_chart
    (π : X ⟶ sp ℚ) [GeometricallyIntegral π] (proj : Projective π)
    (pair : Pair π ∅)
    (φ : PrimeSpectrum B → X) (cont : Continuous φ) (dense : DenseRange φ)
    (lift : ∀ u, OnCover u → ∃ (e : B →+* ℂ) (x : Pt π ℚ),
      φ (kernelPoint e) = supp x.val ∧ ∀ P, e (algebraMap Equation B P) = value P u)
    (hr : CurveStep) : ¬ (∀ n : ℕ, n ≥ 4 → Erdos213For n) := by
  obtain ⟨P,hp,h⟩ := equation_of_chart π proj pair φ cont dense lift
  exact from_equation hr P hp h

#print axioms equation_of_chart
#print axioms from_chart
end Erdos213

namespace Erdos213
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {X : Scheme.{0}} [IrreducibleSpace X] [Nontrivial X]
    {B : Type} [CommRing B] [IsDomain B] [Algebra Equation B] [Algebra.IsAlgebraic Equation B]

theorem from_chart_finite
    (π : X ⟶ sp ℚ) [GeometricallyIntegral π] (proj : Projective π)
    (pair : Pair π ∅)
    (φ : PrimeSpectrum B → X) (cont : Continuous φ) (dense : DenseRange φ)
    (lift : ∀ u, OnCover u → ∃ (e : B →+* ℂ) (x : Pt π ℚ),
      φ (kernelPoint e) = supp x.val ∧ ∀ P, e (algebraMap Equation B P) = value P u)
    (jets : ∀ P : Equation, P ≠ 0 →
      ∃ (d B : ℕ) (ev : Plane → (Fin d → ℝ) →ₗ[ℝ] ℝ),
        ∀ S, Admissible S → ∀ T : Finset Plane, (↑T : Set Plane) ⊆ S →
        Common ev T → B + 1 < T.card →
        (∀ t, (∀ i, t i ∈ T) → Function.Injective t → value P (shape t) = 0) →
        Nonempty (Jet ev T)) :
    ¬ (∀ n : ℕ, n ≥ 4 → Erdos213For n) := by
  obtain ⟨P,hp,h⟩ := equation_of_chart π proj pair φ cont dense lift
  obtain ⟨d,b,ev,make⟩ := jets P hp
  exact from_jets ev P h b make

#print axioms from_chart_finite
end Erdos213
