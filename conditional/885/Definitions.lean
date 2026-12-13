module

public import Mathlib

/-!
# The definition of `Challenge.lean`

The definition `Erdos885.factorDifferenceSet` is copied verbatim from formal-conjectures
(https://github.com/google-deepmind/formal-conjectures, commit `80b5e12`, Apache-2.0), file
`FormalConjectures/ErdosProblems/885.lean`. This file has the imports, `open` lines and definition
text of `Challenge.lean`; `Solution.lean` imports it.
-/

@[expose] public section

open Nat Set Finset

namespace Erdos885

/--
For integer $n \geq 1$ we define the factor difference set of $n$ by
$D(n) = \{|a-b| : n=ab\}$.
-/
def factorDifferenceSet (n : ℕ) : Set ℕ :=
  {d | ∃ a b : ℕ, n = a * b ∧ (d : ℤ) = |(a : ℤ) - b|}

end Erdos885
