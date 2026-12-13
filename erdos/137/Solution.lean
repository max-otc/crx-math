module

public import Mathlib
public import Transfer137

@[expose] public section

/-!
# Proof of the theorem of `Challenge.lean`

Fix `k`. The window `m+1, …, m+n` is split into three ranges of `m`.

* `m ≤ 256 n` (`SmallLinear.lean`): primes `p` in the window with `2p > m + n` divide the product
  exactly once. Chebyshev's estimate `θ(x) ~ x` (`Pnt137.lean`, from PrimeNumberTheoremAnd) gives
  at least `k` of them.
* `256 n < m ≤ n²` (`Transfer137.middle`): a binomial-coefficient count.
* `m > n²` (`Transfer137.large`, `Transfer137.sparse`): at least `n/4` terms have a prime factor
  that divides no other term, and few terms have a large square divisor. The second count is
  `Erdos145.sparse_large_squares` (`Moments.lean`), which rests on the joint radical bound
  `OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRadicalBound` of openai/math
  (https://github.com/openai/math, commit `0a7d702`). The files under `OAI/` are its import
  closure; `OAI/PATCHES.md` lists four Mathlib-rename changes.

`Transfer137.transfer` combines the ranges.
-/

namespace Erdos137

theorem erdos_137.variants.multiple_powerful_factors (k : ℕ) : ∀ᶠ n in Filter.atTop,
    ∀ (m : ℕ) (hm : 0 < m),
    letI N := ∏ x ∈ Finset.Ioc m (m + n), x
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧
    p ∣ N ∧ ¬ p ^ 2 ∣ N := transfer small large k

end Erdos137
