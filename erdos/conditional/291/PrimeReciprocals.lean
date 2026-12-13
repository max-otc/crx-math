module

public import OAI.NumberTheory.Transcendence.Fields.Core
public import OAI.NumberTheory.Transcendence.Shared.PrimeLogs
public import Schanuel

@[expose] public section

open OAI.NumberTheory.Transcendence IntermediateField Set

namespace Erdos291

theorem reciprocal_prime_logs_algebraic (hs : ComplexSchanuel) :
    AlgebraicIndependent ℚ (fun p : Nat.Primes => 1 / Real.log (p : ℝ)) := by
  let emb : ℝ →ₐ[ℚ] ℂ := { Complex.ofRealHom with commutes' := by intro r; simp }
  apply AlgebraicIndependent.of_comp emb
  apply algebraicIndependent_of_finite_type
  intro t ht
  let := ht.fintype
  let n := Fintype.card t
  let e : Fin n ≃ t := (Fintype.equivFin t).symm
  apply (algebraicIndependent_equiv e).mp
  let p : Fin n → Nat.Primes := fun i => e i
  have hp : Function.Injective p := Subtype.val_injective.comp e.injective
  let z := primeLog ∘ p
  have hz : LinearIndependent ℚ z :=
    linearIndependent_tatePeriod_primeLog.comp (some ∘ p) ((Option.some_injective _).comp hp)
  have he : adjoin ℚ (range z ∪ range (Complex.exp ∘ z)) =
      adjoin ℚ (range fun i => (z i)⁻¹) := by
    apply le_antisymm
    · apply adjoin_le_iff.mpr
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · simpa only [inv_inv] using! (adjoin ℚ (range fun i => (z i)⁻¹)).inv_mem
          (subset_adjoin ℚ _ (mem_range_self i))
      · change Complex.exp (primeLog (p i)) ∈ _
        rw [exp_primeLog]
        exact IntermediateField.natCast_mem _ _
    · apply adjoin_le_iff.mpr
      rintro _ ⟨i, rfl⟩
      exact inv_mem (subset_adjoin ℚ _ (Or.inl (mem_range_self i)))
  have h := hs n z hz
  have h2 := h.trans_eq (congrArg (fun K : IntermediateField ℚ ℂ => Algebra.trdeg ℚ K) he)
  have hi : AlgebraicIndependent ℚ (fun i => (z i)⁻¹) :=
    ai_of_le_trdeg (by simpa using! h2)
  simpa [Function.comp_def, emb, z, primeLog, p, one_div] using! hi

/-- Wu and Yan, Conjecture 1, in the exact form required by FC #291. -/
theorem wu_yan_input (hs : ComplexSchanuel) :
    LinearIndependent ℚ (fun p : {p : ℕ // p.Prime} ↦ 1 / Real.log (p : ℝ)) :=
  (reciprocal_prime_logs_algebraic hs).linearIndependent

#print axioms reciprocal_prime_logs_algebraic
#print axioms wu_yan_input

end Erdos291
