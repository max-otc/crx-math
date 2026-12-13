module

public import Mathlib

@[expose] public section

/-!
# Erdős Problem 324

The statement `Erdos324.erdos_324` is copied verbatim from formal-conjectures
(https://github.com/google-deepmind/formal-conjectures, commit `599cfdf`, Apache-2.0),
file `FormalConjectures/ErdosProblems/324.lean`, with the same name. The formal-conjectures
attributes are omitted.
-/

open scoped Polynomial

namespace Erdos324

/--
Does there exist a polynomial $f(x)\in\mathbb{Z}[x]$ such that all the sums $f(a)+f(b)$ with
$a < b$ nonnegative integers are distinct?
-/
theorem erdos_324 :
    ∃ f : ℤ[X], {(a, b) : ℕ × ℕ | a < b}.InjOn fun (a, b) => f.eval (a : ℤ) + f.eval (b : ℤ) := by
  sorry

end Erdos324
