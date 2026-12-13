import OAI.NumberTheory.Vojta.Statements
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Topology.Sober

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta

namespace Erdos213

private theorem avoid {X : Type*} [TopologicalSpace X] [IrreducibleSpace X] [QuasiSober X]
    {Z : Set X} (hc : IsClosed Z) (hp : Z ≠ Set.univ) :
    (IrreducibleSpace.isIrreducible_univ X).genericPoint ∉ Z := by
  intro h
  apply hp
  have incl := closure_minimal (Set.singleton_subset_iff.mpr h) hc
  rw [(IrreducibleSpace.isIrreducible_univ X).closure_genericPoint isClosed_univ] at incl
  exact Set.univ_subset_iff.mp incl

/-- Only one application of strong Lang, over the ground field with empty boundary. -/
theorem weak_lang (setup : Setup) (lang : StrongBombieriLang)
    {X : Scheme.{0}} [IrreducibleSpace X] [Nontrivial X]
    (π : X ⟶ sp ℚ) [GeometricallyIntegral π] (proj : Projective π)
    (pair : Pair π ∅) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∀ x : Pt π ℚ, Set.range x.val ⊆ Z := by
  have hfg : (⊤ : IntermediateField ℚ ℚ).FG := IntermediateField.fg_top ℚ ℚ
  have hne : (∅ : Set X) ≠ Set.univ := Set.empty_ne_univ
  have facts := ((setup.projective π proj).geometric ∅ isClosed_empty hne).pair pair
  let G := {x : sp ℚ ⟶ X | x ≫ π = spMap (algebraMap ℚ ℚ) ∧ Set.range x ⊆ (E π ∅)ᶜ}
  have finite : G.Finite := (lang hfg π proj ∅ isClosed_empty hne pair hfg).1 rfl
  have closed (x : sp ℚ ⟶ X) (hx : x ∈ G) : IsClosed (Set.range x) := by
    have h : x ≫ π = 𝟙 _ := by
      rw [hx.1]
      exact Spec.map_id _
    have := isClosedImmersion_of_comp_eq_id π x h
    exact x.isClosedEmbedding.isClosed_range
  refine ⟨E π ∅ ∪ ⋃ x ∈ G, Set.range x, facts.closed.union
    (finite.isClosed_biUnion closed), ?_, ?_⟩
  · intro h
    have hg := Set.eq_univ_iff_forall.mp h (IrreducibleSpace.isIrreducible_univ X).genericPoint
    rcases hg with he | hm
    · exact avoid facts.closed facts.ne_univ he
    obtain ⟨x, hx, hp⟩ := Set.mem_iUnion₂.mp hm
    refine avoid (closed x hx) ?_ hp
    intro hu
    obtain ⟨a, b, hab⟩ := exists_pair_ne X
    obtain ⟨s, rfl⟩ := Set.eq_univ_iff_forall.mp hu a
    obtain ⟨t, rfl⟩ := Set.eq_univ_iff_forall.mp hu b
    exact hab (congrArg x (Subsingleton.elim s t))
  · rintro x _ ⟨s, rfl⟩
    by_cases he : x.val s ∈ E π ∅
    · exact Or.inl he
    have hx : x.val ∈ G := by
      refine ⟨x.property, ?_⟩
      rintro _ ⟨t, rfl⟩
      rw [Subsingleton.elim t s]
      exact he
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨x.val, hx, s, rfl⟩)

#print axioms weak_lang
end Erdos213
