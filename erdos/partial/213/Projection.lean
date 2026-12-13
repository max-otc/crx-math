import Assembly
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Spectrum.Prime.Topology

namespace Erdos213
variable {B : Type} [CommRing B] [IsDomain B] [Algebra Equation B] [Algebra.IsAlgebraic Equation B]

def kernelPoint (e : B →+* ℂ) : PrimeSpectrum B :=
  ⟨RingHom.ker e, RingHom.ker_isPrime e⟩

/-- Contract the vanishing ideal of the exceptional locus along the algebraic chart. -/
theorem project_chart {X : Type} [TopologicalSpace X]
    (φ : PrimeSpectrum B → X) (cont : Continuous φ) (dense : DenseRange φ)
    (Z : Set X) (hc : IsClosed Z) (hn : Z ≠ Set.univ) :
    ∃ P : Equation, P ≠ 0 ∧ ∀ e : B →+* ℂ, φ (kernelPoint e) ∈ Z →
      e (algebraMap Equation B P) = 0 := by
  obtain ⟨I,hi⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp (hc.preimage cont)
  have hI : I ≠ ⊥ := by
    intro h
    apply hn
    have sub : Set.range φ ⊆ Z := by
      rintro _ ⟨p,rfl⟩
      change p ∈ φ ⁻¹' Z
      rw [hi, PrimeSpectrum.mem_zeroLocus]
      exact show I ≤ p.asIdeal from h.le.trans bot_le
    exact Set.univ_subset_iff.mp fun x _ => closure_minimal sub hc (dense x)
  obtain ⟨b,hb,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have h : I.under Equation ≠ ⊥ :=
    Ideal.under_ne_bot_of_algebraic_mem ne hb (Algebra.IsAlgebraic.isAlgebraic b)
  obtain ⟨P,hP,np⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine ⟨P,np,?_⟩
  intro e he
  change kernelPoint e ∈ φ ⁻¹' Z at he
  rw [hi, PrimeSpectrum.mem_zeroLocus] at he
  exact he (show algebraMap Equation B P ∈ I from hP)

#print axioms project_chart
end Erdos213
