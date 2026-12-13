module

public import Mathlib
public import Alpoge.AbcInequalityRationals

/-!
# Erdős Problem 367, part (i), from L. Alpöge's explicit abc inequality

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
from formal-conjectures (`FormalConjectures/ErdosProblems/367.lean`) are verbatim; each theorem is named after its formal-conjectures
statement, with the suffix `_of_statement`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

open Asymptotics Filter

namespace Erdos367

/--
`B r n` is the $r$-full part of $n$: the product of prime powers $p^a \| n$ with $a \geq r$.
-/
def B (r n : ℕ) : ℕ :=
  ∏ i ∈ n.factorization.support with r ≤ n.factorization i, i ^ n.factorization i

/-- For every fixed $k \geq 1$, $\prod_{n \leq m < n+k} B_2(m) \ll n^{2+o(1)}$, where $B_2(m)$ is
the $2$-full part of $m$.

The conclusion is formal-conjectures `Erdos367.erdos_367.parts.i`, verbatim; the hypothesis is
`AbcInequalityRationals.Statement`. -/
theorem erdos_367.parts.i_of_statement (h : AbcInequalityRationals.Statement) :
    ∀ k : ℕ, 1 ≤ k →
    ∃ e : ℕ → ℝ,
      e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop,
        ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n) :=
  sorry

end Erdos367
