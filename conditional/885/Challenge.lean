module

public import Mathlib

/-!
# Erdős Problem 885, negative answer

The definition `Erdos885.factorDifferenceSet` is copied verbatim from formal-conjectures
(https://github.com/google-deepmind/formal-conjectures, commit `80b5e12`, Apache-2.0), file
`FormalConjectures/ErdosProblems/885.lean`. `Erdos885.not_erdos_885` is the negation of
`Erdos885.erdos_885` there, with the body verbatim.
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

/-- Erdős Problem 885 has a negative answer: it is not true that for every $k \geq 1$ there are
$k$ distinct positive integers whose factor difference sets have at least $k$ common elements. This
is the negation of formal-conjectures `Erdos885.erdos_885`. -/
theorem not_erdos_885 :
    ¬ ∀ k ≥ 1,
    ∃ Ns : Finset ℕ,
      (∀ n ∈ Ns, 1 ≤ n) ∧
      Ns.card = k ∧
      (⋂ n ∈ Ns, factorDifferenceSet n).ncard ≥ k := by
  sorry

end Erdos885
