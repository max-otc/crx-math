module

public import Mathlib

/- The definition of `Challenge.lean` (from formal-conjectures, commit 80b5e12), with the same
   text, `open` line and imports, so that the Solution side elaborates the same term.
   Copyright 2026 The Formal Conjectures Authors. Apache-2.0. -/

@[expose] public section

open Set ENat Filter

namespace Erdos770


/-- Let $h n$ be the minimal number such that $2 ^ n - 1, \dots, h(n) ^ n - 1$
are collectively coprime. -/
noncomputable def h (n : ℕ) : ℕ∞ := sInf {m | 2 < m ∧
  ((Finset.Icc 2 m.toNat).image fun i => (i ^ n - 1)).gcd id = 1}

end Erdos770
