import AbcCond.Erdos462
import RHShortPrimes

/-!
# Erdős Problem 462 under the Riemann hypothesis

`RHShortPrimes.exists_prime_short_interval_nat` gives a prime in `[x, x + C √x (log x)²]` for all
large `x` under the Riemann hypothesis; a prime there contributes `1` to the sum of #462.
-/

namespace AbcCond.Erdos462

/-- Erdős Problem 462 (formal-conjectures statement) under Mathlib's `RiemannHypothesis`. -/
theorem erdos_462_of_riemannHypothesis (hRH : RiemannHypothesis) : FC_erdos_462 :=
  erdos_462_of_primesInShortIntervals (RHShortPrimes.exists_prime_short_interval_nat hRH)

end AbcCond.Erdos462
