module

public import Mathlib
public import OAI.Combinatorics.EuclideanRamsey.Model

/- formal-conjectures (commit 599cfdf), FormalConjectures/ErdosProblems/174.lean: `IsRamsey` and
   `erdos_174` verbatim. The answer placeholder `erdos_174.answer` is filled with the field
   criterion of openai/math (`OAI.EuclideanRamsey.FieldCriterion`, commit 0a7d702).
   Copyright 2026 The Formal Conjectures Authors. Apache-2.0. -/

@[expose] public section

namespace Erdos174

open OAI.EuclideanRamsey (Space FieldCriterion Ramsey)

/-- A finite set `A ⊆ ℝⁿ` is Ramsey if for every number `k ≥ 1` of colours there is a
dimension `d` such that every colouring of `ℝᵈ` with `k` colours has a monochromatic copy of
`A`. A copy of `A` is the image of a map `p : A → ℝᵈ` that preserves all distances. -/
def IsRamsey {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  A.Finite ∧ ∀ k : ℕ, 1 ≤ k → ∃ d : ℕ, ∀ c : EuclideanSpace ℝ (Fin d) → Fin k,
    ∃ p : A → EuclideanSpace ℝ (Fin d),
      Congruent (fun a : A ↦ (a : EuclideanSpace ℝ (Fin n))) p ∧ ∃ i, ∀ a, c (p a) = i

/-- The answer: the empty set, single points, and the finite sets with a congruent copy that
spans its space and satisfies the field criterion. -/
def erdos_174.answer (n : ℕ) : Set (Set (EuclideanSpace ℝ (Fin n))) :=
  {A | A.Finite ∧ (A = ∅ ∨ ∃ s : ℕ, 0 < s ∧ ∃ e : Fin s ≃ A,
    s = 1 ∨ ∃ d : ℕ, 1 ≤ d ∧ ∃ b : Fin s → Space d,
      Function.Injective b ∧ OAI.EuclideanRamsey.Congruent (fun i => (e i).val) b ∧
      affineSpan ℝ (Set.range b) = ⊤ ∧ FieldCriterion b)}

/--
A finite set $A\subset \mathbb{R}^n$ is called Ramsey if, for any $k\geq 1$, there exists some
$d=d(A,k)$ such that in any $k$-colouring of $\mathbb{R}^d$ there exists a monochromatic copy
of $A$. Characterise the Ramsey sets in $\mathbb{R}^n$.

A copy of $A$ is a set congruent to $A$, as in [EGMRSS73, p. 344].
-/
theorem erdos_174 (n : ℕ) :
    {A : Set (EuclideanSpace ℝ (Fin n)) | IsRamsey A} = erdos_174.answer n := by
  sorry

end Erdos174
