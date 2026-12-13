module

public import Erdos802
public import OAI.Combinatorics.CliqueFree.Main

@[expose] public section

/-!
# Proof of the theorem of `Challenge.lean`

`OAI.CliqueFreeLog.logarithmic_independence_bound` is the independence bound for `K_r`-free
graphs of openai/math (https://github.com/openai/math, commit `0a7d702`, `lean/OAI/Combinatorics/
CliqueFree/`). The files under `OAI/` are its import closure, ported to the Lean module system with bodies unchanged
(`OAI/PATCHES.md`). `Erdos802.transfer`
(`Erdos802.lean`) turns it into the formal-conjectures statement.
-/

namespace Erdos802
open Real
open scoped Classical in
theorem erdos_802 : ∀ r : ℕ, ∃ c > (0 : ℝ), ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    G.CliqueFree r →
      c * (log G.averageDegree / G.averageDegree) * n ≤ G.indepNum :=
  transfer OAI.CliqueFreeLog.logarithmic_independence_bound

end Erdos802
