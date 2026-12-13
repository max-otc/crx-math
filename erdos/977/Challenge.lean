module

public import Mathlib

/-!
# Erdős Problem 977, factorial variant

The statement `Erdos977.erdos_977.variants.factorial` is copied verbatim from formal-conjectures
(https://github.com/google-deepmind/formal-conjectures, commit `599cfdf`, Apache-2.0), file
`FormalConjectures/ErdosProblems/977.lean`, with the same name. `Nat.maxPrimeFac` is the Mathlib
definition; `AbcCond.Erdos977.fcMaxPrimeFac_eq` (`Derivations.lean`) shows that it equals the
formal-conjectures definition at every `n`.
-/

@[expose] public section

open Filter

namespace Erdos977

/--
In [Er65b] Erdős also asks about $P(n!+1)$: is it true that $P(n!+1)/n\to\infty$? This appears to
be open still. Murty and Wong [MuWo02] proved that $P(n!+1)>(1+o(1))n\log n$ assuming the abc
conjecture.
-/
theorem erdos_977.variants.factorial :
    Tendsto (fun n : ℕ ↦ (Nat.maxPrimeFac (n.factorial + 1) : ℝ) / n) atTop atTop := by
  sorry

end Erdos977
