module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

@[expose] public section

/-!
# Erdős Problem 802

The statement `Erdos802.erdos_802` is copied verbatim from formal-conjectures
(https://github.com/google-deepmind/formal-conjectures, commit `599cfdf`, Apache-2.0),
file `FormalConjectures/ErdosProblems/802.lean`, with the same name; the formal-conjectures
attributes are omitted. The definition `SimpleGraph.averageDegree` is copied verbatim from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degrees.lean` of the same commit.
Copyright 2026 The Formal Conjectures Authors.
-/

namespace SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The average degree of `G`. -/
noncomputable def averageDegree (G : SimpleGraph α) [DecidableRel G.Adj] : ℚ :=
  (∑ v, (G.degree v : ℚ)) / (Fintype.card α : ℚ)

end SimpleGraph

open Real

namespace Erdos802

open scoped Classical in
/--
Is it true that any $K_r$-free graph on $n$ vertices with average degree $t$ contains an
independent set on
$$\gg_r \frac{\log t}{t}n$$
many vertices?

A conjecture of Ajtai, Erdős, Komlós, and Szemerédi [AEKS81].
-/
theorem erdos_802 : ∀ r : ℕ, ∃ c > (0 : ℝ), ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    G.CliqueFree r →
      c * (log G.averageDegree / G.averageDegree) * n ≤ G.indepNum := by
  sorry

end Erdos802
