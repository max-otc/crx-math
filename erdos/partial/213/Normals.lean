import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free

namespace Erdos213
open Module Submodule

/-- Six normal evaluations suffice once no nonzero field is everywhere tangent. -/
theorem six_normals {K V C : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (dim : finrank K V = 6)
    (normal : C → Module.Dual K V)
    (tangent : ∀ v : V, (∀ p : C, normal p v = 0) → v = 0) :
    ∃ t : Fin 6 → C, Function.Injective t ∧
      ∀ v : V, (∀ i, normal (t i) v = 0) → v = 0 := by
  classical
  let W := span K (Set.range normal)
  have bot : W.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    change v = 0
    exact (tangent v fun p =>
      (mem_dualCoannihilator v).mp hv _ (subset_span (Set.mem_range_self p)))
  have full : ⊤ ≤ W := by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq W
    rw [bot, finrank_bot, add_zero] at h
    exact (Submodule.eq_top_of_finrank_eq (h.trans Subspace.dual_finrank_eq.symm)).ge
  let b := Module.Basis.ofSpan full
  let e := b.indexEquiv (finBasisOfFinrankEq K (Module.Dual K V)
    (Subspace.dual_finrank_eq.trans dim))
  have pick (i : Fin 6) : ∃ p, normal p = b (e.symm i) :=
    Module.Basis.ofSpan_subset full (Set.mem_range_self _)
  choose t ht using pick
  refine ⟨t, ?_, ?_⟩
  · intro i j hij
    apply e.symm.injective
    apply b.injective
    rw [← ht, ← ht, hij]
  · intro v hv
    apply tangent
    intro p
    have h : span K (Set.range b) ≤ LinearMap.ker (Module.Dual.eval K V v) := by
      apply span_le.mpr
      rintro _ ⟨j, rfl⟩
      change b j v = 0
      simpa only [ht, Equiv.symm_apply_apply] using hv (e j)
    rw [b.span_eq] at h
    exact h (Submodule.mem_top (x := normal p))

#print axioms six_normals
end Erdos213
