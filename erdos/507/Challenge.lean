module

public import Mathlib

/- From formal-conjectures (commit 80b5e12), FormalConjectures/ErdosProblems/507.lean: the
   definitions `Erdos507.minTriangleArea`, `Erdos507.α`, `Erdos507.lowerBest`,
   `Erdos507.erdos_507.lower.answer` and the statements `Erdos507.erdos_507.lower` and
   `Erdos507.erdos_507.variants.lower_power`. The notation `ℝ²`, the two instances and
   `EuclideanGeometry.triangle_area` are from FormalConjecturesForMathlib/Geometry/2d.lean; the
   notation `≫` and `≪` is from FormalConjecturesForMathlib/Analysis/Asymptotics/Basic.lean.
   Copyright 2025-2026 The Formal Conjectures Authors. Apache-2.0. -/

@[expose] public section

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped EuclideanGeometry Finset

/-- Oriented angles make sense in 2d.

Note: this can't blindly be added to mathlib as it creates an "instance diamond"
with an instance for modules satisfying `is_empty`. -/
noncomputable instance Module.orientedEuclideanSpaceFinTwo : Module.Oriented ℝ ℝ² (Fin 2) :=
  ⟨Basis.orientation <| PiLp.basisFun 2 _ _⟩

/-- Two dimensional euclidean space is two-dimensional. -/
instance fact_finrank_euclideanSpace_fin_two : Fact (Module.finrank ℝ ℝ² = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

open scoped EuclideanGeometry

open scoped Real

namespace EuclideanGeometry

variable {V P : Type*} {n : ℕ}

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

variable [Module.Oriented ℝ V (Fin 2)] [Fact (Module.finrank ℝ V = 2)] {p : Fin n → P}

noncomputable def triangle_area (a b c : P) : ℝ :=
  positiveOrientation.areaForm (a -ᵥ c) (b -ᵥ c) / 2

end EuclideanGeometry

notation f " ≫ " g => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)
notation g " ≪ " f => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)

open Asymptotics Filter Topology
open scoped EuclideanGeometry

namespace Erdos507

/--
The minimum (unsigned) area of a triangle determined by three distinct points in a set `S`.
Collinear triples count with area `0`. `EuclideanGeometry.triangle_area` is a signed area, so the
absolute value is taken before the infimum.
-/
noncomputable def minTriangleArea (S : Finset ℝ²) : ℝ :=
  sInf {abs (EuclideanGeometry.triangle_area (p 0) (p 1) (p 2)) |
    (p : Fin 3 → ℝ²) (_ : Function.Injective p) (_ : ∀ i, p i ∈ S)}

/--
$\alpha(n)$ is the supremum of `minTriangleArea S` over all sets `S` of $n$ points in the unit disk.
-/
noncomputable def α (n : ℕ) : ℝ :=
  sSup (minTriangleArea '' { S : Finset ℝ² |
    S.card = n ∧ ↑S ⊆ Metric.closedBall (0 : ℝ²) 1 ∧ ¬ Collinear ℝ (S : Set ℝ²) })

/--
The lower bound of [KPS82].
-/
noncomputable def lowerBest (n : ℕ) : ℝ := Real.log n / (n : ℝ) ^ 2

def erdos_507.lower.answer : ℕ → ℝ := sorry

/--
Estimate a lower bound for$\alpha(n)$.

OpenAI [OAI26, Theorem 1.1] claims the answer $n \mapsto n^{-2+\eta}$ for some $\eta > 0$, in an
unrefereed preprint (`erdos_507.variants.lower_power`).
-/
theorem erdos_507.lower:
    (lowerBest =o[atTop] erdos_507.lower.answer) ∧ (erdos_507.lower.answer ≪ α) := by
  sorry

/--
There is $\eta > 0$ with $\alpha(n) \gg n^{-2+\eta}$. OpenAI states this as [OAI26, Theorem 1.1]
in an unrefereed preprint. The theorem places $n$ points in the unit square, and a translate of
the unit square lies in the unit disk. This would improve `erdos_507.variants.lower_kps82` by a
power of $n$.
-/
theorem erdos_507.variants.lower_power :
    ∃ η > (0 : ℝ), α ≫ (fun n ↦ (n : ℝ) ^ (-2 + η)) := by
  sorry

end Erdos507
