module

public import Mathlib
public import Defs770
public import Transfer770

@[expose] public section

/-!
# Proof of the theorem of `Challenge.lean`

`Erdos770.h_eq_of_large_prime` (`Transfer770.lean`) is `Erdos770.transfer` applied to
`Erdos770.smallWitness_of_character Erdos770.no_long_agreement`. `transfer` reduces the statement
to small non-residues: for every ε > 0 and large n, each prime q with q - 1 ∤ n has some
a ≤ n^ε with q ∤ a^n - 1. `smallWitness_of_character` and `finite_reduction` reduce that to a
bound on how long a non-trivial Dirichlet character can agree with 1. `no_long_agreement`
(`Agreement770.lean`) gives that bound from the zero-free disk of `Disk770.lean`, built on
OpenAI's Dirichlet L-function files (openai/math, commit `0a7d702`) in `Row770_000.lean` to
`Row770_070.lean` and `ActiveReindexing_a.lean` to `ActiveReindexing_f.lean`.
-/

open Set ENat Filter

namespace Erdos770

theorem erdos_770.parts.iii : ∀ ε > 0, ∀ᶠ n in atTop,
    let p := sSup {m : ℕ | m.Prime ∧ m - 1 ∣ n}
    p > (n : ℝ) ^ (ε : ℝ) → h n = p :=
  h_eq_of_large_prime

end Erdos770
