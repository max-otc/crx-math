module

public import Mathlib
public import Alpoge.AbcInequalityRationals

/-!
# Erdős Problem 935, parts (i) and (iii), from L. Alpöge's explicit abc inequality

L. Alpöge released Lean statements of results he announced, without their proofs, on 7 December 2026
(https://alpo.ge/statements_only.tar.gz). The theorems in this file prove implications from one of
those statements, `AbcInequalityRationals.Statement`, to statements of formal-conjectures
(https://github.com/google-deepmind/formal-conjectures, commit `599cfdf`). They do not prove
`AbcInequalityRationals.Statement`: it is a hypothesis of each theorem.

`AbcInequalityRationals.Statement` is an explicit form of the abc conjecture: for every natural
number `n` and all positive coprime natural numbers `a`, `b` with `a + b = c`,
`c ≤ T(n) · rad(abc) ^ (1 + 1 / (n + 1))`, where `rad` is the product of the distinct prime factors,
`T(n) = tower 3 (12 n + 90)`, `tower 0 x = x` and `tower (h + 1) x = 2 ^ tower h x`.

`AbcInequalityRationals.Statement` is imported, with the definitions it uses, from `Alpoge/AbcInequalityRationals.lean`: his file
`AbcInequalityRationals.lean` (SHA-256 `3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af`) with the module header. The file is not part of this
repository; `fetch-alpoge.sh` downloads it and checks the hash. The definitions copied from
formal-conjectures (`FormalConjectures/ErdosProblems/935.lean`, `FormalConjectures/ErdosProblems/367.lean`) and the conclusion of each theorem are verbatim; each theorem is named after
its formal-conjectures statement with the suffix `_of_statement`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace Erdos367

/--
`B r n` is the $r$-full part of $n$: the product of prime powers $p^a \| n$ with $a \geq r$.
-/
def B (r n : ℕ) : ℕ :=
  ∏ i ∈ n.factorization.support with r ≤ n.factorization i, i ^ n.factorization i

end Erdos367

open Filter

namespace Erdos935

/-- For every $\varepsilon > 0$ and $\ell \geq 1$, the powerful part $Q_2$ of
$n(n+1)\cdots(n+\ell)$ is less than $n^{2+\varepsilon}$ for all sufficiently large $n$.

The conclusion is formal-conjectures `Erdos935.erdos_935.parts.i`, verbatim; the hypothesis is
`AbcInequalityRationals.Statement`. -/
theorem erdos_935.parts.i_of_statement (h : AbcInequalityRationals.Statement) :
    ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
      ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε) :=
  sorry

/-- For every $\ell \geq 2$, $Q_2(n(n+1)\cdots(n+\ell)) / n^{\ell+1} \to 0$.

The conclusion is formal-conjectures `Erdos935.erdos_935.parts.iii`, verbatim; the hypothesis is
`AbcInequalityRationals.Statement`. -/
theorem erdos_935.parts.iii_of_statement (h : AbcInequalityRationals.Statement) :
    ∀ ℓ : ℕ, 2 ≤ ℓ → Tendsto
      (fun n : ℕ ↦ ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1))
      atTop (nhds 0) :=
  sorry

end Erdos935
