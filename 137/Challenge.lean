module

public import Mathlib

/- formal-conjectures (commit 80b5e12): FormalConjectures/ErdosProblems/137.lean, the statement
   `Erdos137.erdos_137.variants.multiple_powerful_factors`.
   Copyright 2025 The Formal Conjectures Authors. Apache-2.0. -/

@[expose] public section

namespace Erdos137

/--
Erdős [Er82c] conjectures that, if $k$ is fixed, then for all $n$ sufficiently large and all
positive integers $m$, there must be at least $k$ distinct primes $p$ such that
$p\mid m(m+1)\cdots (m+n)$ and yet $p^2$ does not divide the right hand side.

[Er82c] Erdős, Paul, "Miscellaneous problems in number theory". Congr. Numer. (1982), 25-45.,
-/
theorem erdos_137.variants.multiple_powerful_factors (k : ℕ) : ∀ᶠ n in Filter.atTop,
    ∀ (m : ℕ) (hm : 0 < m),
    letI N := ∏ x ∈ Finset.Ioc m (m + n), x
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧
    p ∣ N ∧ ¬ p ^ 2 ∣ N := by
  sorry

end Erdos137
