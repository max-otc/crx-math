module

public import AbcCond

/-!
# Proofs of the theorems of `Challenge.lean`

Each theorem is proved from the development in `AbcCond`; `AbcInequalityRationals.Statement` comes from `Alpoge`, the
released file with the module header.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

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
  AbcCond.Erdos936.erdos_936_two_pow_add_one_of_abc (AbcCond.masserOesterle_of_statement h)

/-- $2^n - 1$ is powerful for only finitely many $n$.

The conclusion is formal-conjectures `Erdos936.erdos_936.variants.two_pow_sub_one`, verbatim; the hypothesis is
`AbcInequalityRationals.Statement`. -/
theorem erdos_936.variants.two_pow_sub_one_of_statement (h : AbcInequalityRationals.Statement) :
    EventuallyNotPowerful (2 ^ · - 1) :=
  AbcCond.Erdos936.erdos_936_two_pow_sub_one_of_abc (AbcCond.masserOesterle_of_statement h)

/-- $n! + 1$ is powerful for only finitely many $n$.

The conclusion is formal-conjectures `Erdos936.erdos_936.variants.factorial_add_one`, verbatim; the hypothesis is
`AbcInequalityRationals.Statement`. -/
theorem erdos_936.variants.factorial_add_one_of_statement (h : AbcInequalityRationals.Statement) :
    EventuallyNotPowerful (·! + 1) :=
  AbcCond.Erdos936.erdos_936_factorial_add_one_of_abc (AbcCond.masserOesterle_of_statement h)

/-- $n! - 1$ is powerful for only finitely many $n$.

The conclusion is formal-conjectures `Erdos936.erdos_936.variants.factorial_sub_one`, verbatim; the hypothesis is
`AbcInequalityRationals.Statement`. -/
theorem erdos_936.variants.factorial_sub_one_of_statement (h : AbcInequalityRationals.Statement) :
    EventuallyNotPowerful (·! - 1) :=
  AbcCond.Erdos936.erdos_936_factorial_sub_one_of_abc (AbcCond.masserOesterle_of_statement h)

end Erdos936
