module

public import Local
public import Sieve
public import GapLimits

@[expose] public section

/-!
# Proof of the theorem of `Challenge.lean`

The arithmetic input is `OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRadicalBound`, the
joint radical bound of openai/math (https://github.com/openai/math, commit `0a7d702`). The files
under `OAI/` are its import closure; `OAI/PATCHES.md` lists four Mathlib-rename changes.
`Moments.lean` derives Granville's short-interval theorem from it (`granville_short_intervals`) and
reduces the moments to two inputs: fixed-gap densities and a local sieve bound
(`moments_of_sieve`). `GapLimits.lean` proves the densities and the reduction
(`moments_of_local_sieve`); `Sieve.lean` and `Local.lean` prove the sieve bound (`sieve_count`,
`local_of_count`).
-/

namespace Erdos145
open Filter
open scoped Topology

theorem erdos_145 :
    ∀ α ≥ (0 : ℝ), ∃ β : ℝ,
      atTop.Tendsto (fun x : ℝ ↦ 1 / x * ∑ n ∈ A x, (s (n + 1) - s n : ℝ) ^ α) (𝓝 β) :=
  moments_of_local_sieve (local_of_count sieve_count)

end Erdos145
