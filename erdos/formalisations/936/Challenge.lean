module

public import Mathlib
public import Alpoge.AbcInequalityRationals

/-!
# Erdős Problem 936 (four variants) from L. Alpöge's explicit abc inequality

L. Alpöge released Lean statements of results he announced, without their proofs, on 7 December 2026
(https://alpo.ge/statements_only.tar.gz). Each theorem in this file proves an implication from one of
those statements, `AbcInequalityRationals.Statement`, to statements of formal-conjectures
(https://github.com/google-deepmind/formal-conjectures, commit `599cfdf`). No theorem proves
`AbcInequalityRationals.Statement`: it is a hypothesis of each theorem.

`AbcInequalityRationals.Statement` is an explicit form of the abc conjecture: for every natural
number `n` and all positive coprime natural numbers `a`, `b` with `a + b = c`,
`c ≤ T(n) · rad(abc) ^ (1 + 1 / (n + 1))`, where `rad` is the product of the distinct prime factors,
`T(n) = tower 3 (12 n + 90)`, `tower 0 x = x` and `tower (h + 1) x = 2 ^ tower h x`.

`AbcInequalityRationals.Statement` is imported, with the definitions it uses, from `Alpoge/AbcInequalityRationals.lean`: his file
`AbcInequalityRationals.lean` (SHA-256 `3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af`) with the module header. The file is not part of this
repository; `fetch-alpoge.sh` downloads it and checks the hash. The definitions and statements copied
from formal-conjectures (`FormalConjectures/ErdosProblems/936.lean`, `FormalConjecturesForMathlib/Data/Nat/Full.lean`) are verbatim; each theorem is named after its formal-conjectures
statement, with the suffix `_of_statement`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace Nat

/--
A natural number $n$ is said to be $k$-full (or $k$-powerful) if for every prime factor $p$ of $n$,
the $k$-th power $p^k$ also divides $n$.
-/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

/--
A powerful number is a natural number $n$ such that $p^2$ divides $n$ for every prime factor $p$ of
$n$: the $2$-full numbers.
-/
abbrev Powerful : ℕ → Prop := (2).Full

end Nat

open Filter Nat

namespace Erdos936

/--
The predicate that `a n` is only powerful for finitely many `n`.
-/
def EventuallyNotPowerful (a : ℕ → ℕ) : Prop := atTop.Eventually (fun n => ¬ (a n).Powerful)

/-- $2^n + 1$ is powerful for only finitely many $n$.

The conclusion is formal-conjectures `Erdos936.erdos_936.variants.two_pow_add_one`, verbatim; the hypothesis is
`AbcInequalityRationals.Statement`. -/
theorem erdos_936.variants.two_pow_add_one_of_statement (h : AbcInequalityRationals.Statement) :
    EventuallyNotPowerful (2 ^ · + 1) :=
  sorry

/-- $2^n - 1$ is powerful for only finitely many $n$.

The conclusion is formal-conjectures `Erdos936.erdos_936.variants.two_pow_sub_one`, verbatim; the hypothesis is
`AbcInequalityRationals.Statement`. -/
theorem erdos_936.variants.two_pow_sub_one_of_statement (h : AbcInequalityRationals.Statement) :
    EventuallyNotPowerful (2 ^ · - 1) :=
  sorry

/-- $n! + 1$ is powerful for only finitely many $n$.

The conclusion is formal-conjectures `Erdos936.erdos_936.variants.factorial_add_one`, verbatim; the hypothesis is
`AbcInequalityRationals.Statement`. -/
theorem erdos_936.variants.factorial_add_one_of_statement (h : AbcInequalityRationals.Statement) :
    EventuallyNotPowerful (·! + 1) :=
  sorry

/-- $n! - 1$ is powerful for only finitely many $n$.

The conclusion is formal-conjectures `Erdos936.erdos_936.variants.factorial_sub_one`, verbatim; the hypothesis is
`AbcInequalityRationals.Statement`. -/
theorem erdos_936.variants.factorial_sub_one_of_statement (h : AbcInequalityRationals.Statement) :
    EventuallyNotPowerful (·! - 1) :=
  sorry

end Erdos936
