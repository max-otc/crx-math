import Assembly
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Order.Filter.Ultrafilter.Defs

namespace Erdos213
open Filter MvPolynomial
open scoped ComplexConjugate

abbrev Sample := {u : Fin 3 → ℂ // OnCover u}
def Generic (l : Filter Sample) : Prop :=
  ∀ p : Equation, p ≠ 0 → ∀ᶠ s in l, value p s.val ≠ 0

/-- Finite avoidance, following the seven-coordinate argument for Erdős 885. -/
theorem generic_of_dense
    (h : ¬ ∃ p : Equation, p ≠ 0 ∧ ∀ u, OnCover u → value p u = 0) :
    ∃ U : Ultrafilter Sample, Generic U := by
  classical
  let I := {p : Equation // p ≠ 0}
  have pick (t : Finset I) : ∃ s : Sample, ∀ p ∈ t, value p.val s.val ≠ 0 := by
    by_contra hf
    apply h
    refine ⟨∏ p ∈ t, p.val, Finset.prod_ne_zero_iff.mpr (fun p _ => p.property), ?_⟩
    intro u hu
    by_contra he
    unfold value at he
    rw [map_prod] at he
    change (∏ p ∈ t, value p.val u) ≠ 0 at he
    exact hf ⟨⟨u,hu⟩,Finset.prod_ne_zero_iff.mp he⟩
  choose f hf using pick
  let l := Filter.map f atTop
  refine ⟨Ultrafilter.of l, fun p hp => ?_⟩
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le l)
  change ∀ᶠ t in (atTop : Filter (Finset I)), value p (f t).val ≠ 0
  exact (eventually_ge_atTop ({⟨p,hp⟩} : Finset I)).mono fun t ht =>
    hf t ⟨p,hp⟩ (ht (Finset.mem_singleton_self _))

noncomputable def radial (s : Sample) : ℚ :=
  Classical.choose (square_norm (s.property.2.2.1 0).1)

theorem Generic.large {l : Filter Sample} (hg : Generic l) :
    Tendsto (fun s => Height.logHeight₁ (radial s)) l atTop := by
  apply tendsto_atTop.2
  intro b
  have hfin : {c : ℚ | Height.logHeight₁ c ≤ b}.Finite := Northcott.finite_le b
  have avoid : ∀ᶠ s in l, ∀ c ∈ {c : ℚ | Height.logHeight₁ c ≤ b}, radial s ≠ c := by
    apply (eventually_all_finite hfin).mpr
    intro c _
    let p : Equation := X (.inl 0) * X (.inr 0) - C (c ^ 2)
    have hp : p ≠ 0 := by
      intro he
      have := congrArg (eval (Sum.elim (fun _ => c^2 + 1) (fun _ => 1))) he
      simp [p] at this
    apply (hg p hp).mono
    intro s hs he
    have eq : s.val 0 * conj (s.val 0) = (radial s : ℂ) ^ 2 :=
      Classical.choose_spec (square_norm (s.property.2.2.1 0).1)
    apply hs
    simp [value,p,eq,he]
  exact avoid.mono fun s hs => (lt_of_not_ge fun h => hs _ h rfl).le

#print axioms generic_of_dense
#print axioms Generic.large
end Erdos213
