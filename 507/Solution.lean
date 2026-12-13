module

public import Mathlib
public import Defs507
public import Final507

@[expose] public section

/-!
# Proof of the theorems of `Challenge.lean`

The construction is OpenAI's lower bound for the Heilbronn triangle problem, openai/math
(https://github.com/openai/math, commit `0a7d702`), `lean/OAI/Geometry/HeilbronnTriangle`:
for every large prime `r` there are `r^E` points in the unit square with every triangle of area
at least `C r² / r^(2E)` (`ParameterSampling.configuration_of_law`,
`exists_primeParameterData`, `ActualPointLaw`, `UniformFixedFiberCount.matrix_fiber_le`).
`HeilbronnBase0.lean` to `HeilbronnBase6.lean` hold that construction. `Final507.lean` moves the
square into the unit disk (`square_to_disk`), interpolates between primes (`interpolate`) and
gives `α(n) ≫ n^(-2 + η)` with `η = 2 / E`, `E = 15 (3029 k + 1) + 1`, `k = heilbronnK`.
-/

open Asymptotics Filter Topology
open scoped EuclideanGeometry

namespace Erdos507

noncomputable def erdos_507.lower.answer : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-2 + heilbronnEta)

theorem erdos_507.lower:
    (lowerBest =o[atTop] erdos_507.lower.answer) ∧ (erdos_507.lower.answer ≪ α) :=
  heilbronn_lower

theorem erdos_507.variants.lower_power :
    ∃ η > (0 : ℝ), α ≫ (fun n ↦ (n : ℝ) ^ (-2 + η)) :=
  heilbronn_lower_power

end Erdos507
