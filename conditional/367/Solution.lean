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
  AbcCond.Erdos367.erdos_367_parts_i_of_abc (AbcCond.masserOesterle_of_statement h)

end Erdos367
