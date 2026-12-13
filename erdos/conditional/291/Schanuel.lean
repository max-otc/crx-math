module

public import Mathlib

/- `ComplexSchanuel` with the same text and imports as in `Challenge.lean`, so that the
   Solution side elaborates the same term. -/

@[expose] public section

open Nat Finset Set Filter

namespace Erdos291

/-- Schanuel's conjecture over ℂ: if z₁, …, zₙ are linearly independent over ℚ, then
ℚ(z₁, …, zₙ, e^z₁, …, e^zₙ) has transcendence degree at least n over ℚ. -/
def ComplexSchanuel : Prop := ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    n ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

end Erdos291
