import Mathlib

/-!
# Erdős Problem 462 from primes in short intervals

Statement: formal-conjectures `Erdos462.erdos_462` (`FormalConjectures/ErdosProblems/462.lean`,
commit f606af1), copied verbatim as `FC_erdos_462`.

`PrimesInShortIntervals` says that `[x, x + C √x (log x)²]` contains a prime for all large `x`.
It follows from the Riemann hypothesis by von Koch's bound `ψ(x) = x + O(√x (log x)²)`
(Cramér 1920 gives the sharper length `C √x log x`); that implication is proved in `AbcCond/Erdos462RH.lean`, through the library `RHShortPrimes`.
A prime `p` in the interval contributes `p.minFac / p = 1` to the sum.
-/

open Filter

namespace AbcCond.Erdos462

/-- formal-conjectures `Erdos462.erdos_462`, copied verbatim. -/
def FC_erdos_462 : Prop :=
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ x : ℕ in atTop,
      c ≤ ∑ n ∈ Finset.Icc x
        ⌊(x : ℝ) + C * Real.sqrt x * (Real.log x) ^ 2⌋₊, (n.minFac : ℝ) / n

/-- For some `C > 0` and all large `x`, the interval `[x, x + C √x (log x)²]` contains a prime. -/
def PrimesInShortIntervals : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ x ≤ p ∧
    (p : ℝ) ≤ x + C * Real.sqrt x * (Real.log x) ^ 2

/-- Primes in intervals of length `C √x (log x)²` give Erdős 462 with `c = 1`. -/
theorem erdos_462_of_primesInShortIntervals (h : PrimesInShortIntervals) : FC_erdos_462 := by
  obtain ⟨C, hC, hev⟩ := h
  refine ⟨C, 1, hC, one_pos, ?_⟩
  filter_upwards [hev] with x hx
  obtain ⟨p, hp, hxp, hpx⟩ := hx
  have hmem : p ∈ Finset.Icc x ⌊(x : ℝ) + C * Real.sqrt x * (Real.log x) ^ 2⌋₊ :=
    Finset.mem_Icc.2 ⟨hxp, Nat.le_floor hpx⟩
  have hterm : (p.minFac : ℝ) / p = 1 := by
    rw [hp.minFac_eq]
    exact div_self (by exact_mod_cast hp.ne_zero)
  rw [← hterm]
  exact Finset.single_le_sum (f := fun n : ℕ => (n.minFac : ℝ) / n)
    (fun n _ => by positivity) hmem

end AbcCond.Erdos462
