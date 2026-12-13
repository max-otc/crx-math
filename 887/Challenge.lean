module

public import Mathlib

/-!
# Erdős Problem 887, part (ii)

The statement `Erdos887.erdos_887.parts.ii` is copied verbatim from formal-conjectures
(https://github.com/google-deepmind/formal-conjectures, commit `599cfdf`, Apache-2.0), file
`FormalConjectures/ErdosProblems/887.lean`, with the same name.
-/

@[expose] public section

open Filter Finset Real
namespace Erdos887

/--
Is there an absolute constant $K$ such that, for every $C > 0$, if $n$ is sufficiently large then
$n$ has at most $K$ divisors in $(n^{\frac{1}{2}}, n^{\frac{1}{2}} + C n^{\frac{1}{4}})$.
-/
theorem erdos_887.parts.ii : ∃ K, ∀ C > (0 : ℝ), ∀ᶠ n in atTop,
    #{ d ∈ Ioo ⌊√n⌋₊ ⌈√n + C * n^((1 : ℝ) / 4)⌉₊ | d ∣ n } ≤ K := by
  sorry

end Erdos887
