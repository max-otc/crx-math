module

public import Mathlib
import Derivations
import OAI.NumberTheory.ABC.Main

/-!
# Proof of the theorem of `Challenge.lean`

`OAI.NumberTheory.ABC.abc.variants.lt_constant_mul` is the abc theorem of openai/math
(https://github.com/openai/math, commit `0a7d702`), in the constant form `AbcCond.MasserOesterle`.
The files under `OAI/` are copied verbatim from `lean/` of that commit: the import closure of
`OAI.NumberTheory.ABC.Main`. `AbcCond.Erdos977.erdos_977_factorial_of_abc` (`Derivations.lean`)
derives the factorial variant of Erdős Problem 977 from it.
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
    Tendsto (fun n : ℕ ↦ (Nat.maxPrimeFac (n.factorial + 1) : ℝ) / n) atTop atTop :=
  AbcCond.Erdos977.erdos_977_factorial_of_abc OAI.NumberTheory.ABC.abc.variants.lt_constant_mul

end Erdos977
