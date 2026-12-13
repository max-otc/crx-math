module

public import Mathlib
public import DistanceCosts

/-!
# Proof of the theorem of `Challenge.lean`

`Challenge.lean` imports all of Mathlib, so the statement is elaborated here under the same imports.
`not_erdos_212_of_costs` (`DistanceArithmetic.lean`) and `five_costs` (`DistanceCosts.lean`) give the proof.
-/

@[expose] public section

namespace Erdos212

theorem not_erdos_212 :
    ¬ ∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast :=
  not_erdos_212_of_costs five_costs

end Erdos212
