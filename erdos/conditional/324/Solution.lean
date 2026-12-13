module

public import FourArithmetic
public import FourOffLines
public import OAI.NumberTheory.Vojta.Unbounded.Four.MinimalException

@[expose] public section

/-!
# Proof of the theorem of `Challenge.lean`

`OAI.NumberTheory.Vojta.Unbounded.minimal_four_term_exception` is a theorem of openai/math
(https://github.com/openai/math, commit `0a7d702`) on the four-term equation off its exceptional
locus. The files under `OAI/` are its import closure, with the changes listed in `OAI/PATCHES.md`.
`FourOffLines.lean`, `FourArithmetic.lean` and `FourPowers.lean` turn it into a height bound for
`a ^ n + b ^ n = c ^ n + d ^ n` with `n` odd, which rules out every collision of `(X + 1) ^ n` for
one large odd `n`.
-/

open scoped Polynomial
open OAI.NumberTheory.Vojta.Unbounded

namespace Erdos324

/-- Erdős 324. A sufficiently large odd power of X + 1 works. -/
theorem erdos_324 :
    ∃ f : ℤ[X], {(a, b) : ℕ × ℕ | a < b}.InjOn fun (a, b) => f.eval (a : ℤ) + f.eval (b : ℤ) := by
  have h := minimal_four_term_exception.1
  exact of_four_power_bound (Four.four_power_bound h
    (Four.exists_four_off_lines (h 2 (by norm_num))))

end Erdos324
