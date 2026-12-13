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
  AbcCond.Erdos935.erdos_935_parts_i_of_abc (AbcCond.masserOesterle_of_statement h)

/-- For every $\ell \geq 2$, $Q_2(n(n+1)\cdots(n+\ell)) / n^{\ell+1} \to 0$.

The conclusion is formal-conjectures `Erdos935.erdos_935.parts.iii`, verbatim; the hypothesis is
`AbcInequalityRationals.Statement`. -/
theorem erdos_935.parts.iii_of_statement (h : AbcInequalityRationals.Statement) :
    ∀ ℓ : ℕ, 2 ≤ ℓ → Tendsto
      (fun n : ℕ ↦ ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1))
      atTop (nhds 0) :=
  AbcCond.Erdos935.erdos_935_parts_iii_of_abc (AbcCond.masserOesterle_of_statement h)

end Erdos935
