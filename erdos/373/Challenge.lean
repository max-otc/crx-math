module

public import Mathlib

/-!
# Erdős Problem 373

The set `Erdos373.S` and the statement `Erdos373.erdos_373` are copied verbatim from
formal-conjectures (https://github.com/google-deepmind/formal-conjectures, commit `599cfdf`,
Apache-2.0), file `FormalConjectures/ErdosProblems/373.lean`, with the same names.
-/

@[expose] public section

open scoped Nat

namespace Erdos373

/--
Let `S` be the set of non-trivial solutions to the equation `n! = a₁! ··· aₖ!`
such that `a₁ ≥ ... ≥ aₖ` and `n-1 > a₁`.
-/
abbrev S : Set (ℕ × List ℕ) :=
  {(n, l) | n ! = (l.map Nat.factorial).prod ∧ l.Pairwise (· ≥ ·)
    ∧ l.headI < (n - 1 : ℕ) ∧ ∀ a ∈ l, 1 < a }

/--
Show that the equation `n!=a_1!a_2!···a_k!`, with `n−1 > a_1 ≥ a_2 ≥ ··· ≥ a_k`, has
only finitely many solutions.
-/
theorem erdos_373 : S.Finite := by
  sorry

end Erdos373
