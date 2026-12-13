module

public import Mathlib

/- The negation of formal-conjectures (commit 599cfdf), FormalConjectures/ErdosProblems/212.lean,
   `Erdos212.erdos_212`. Copyright 2025 The Formal Conjectures Authors. Apache-2.0. -/

@[expose] public section

namespace Erdos212

/--
There is no dense subset of ℝ^2 such that all pairwise distances are rational.
-/
theorem not_erdos_212 :
    ¬ ∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast := by
  sorry

end Erdos212
