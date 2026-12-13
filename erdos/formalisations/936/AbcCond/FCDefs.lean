module

public import Mathlib

@[expose] public section

/-!
# Definitions copied from formal-conjectures (599cfdf)

`Nat.Full` and `Nat.Powerful` are copied verbatim from
`FormalConjecturesForMathlib/Data/Nat/Full.lean`, so FC statements that mention them
typecheck here with the same meaning.
-/

namespace Nat

/-- A natural number `n` is `k`-full if `p ^ k ∣ n` for every prime factor `p` of `n`. -/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ k ∣ n

instance Full.decide : ∀ k n, Decidable (Full k n) := by
  intro k n
  dsimp [Full]
  infer_instance

/-- Powerful numbers are the `2`-full numbers. -/
abbrev Powerful : ℕ → Prop := (2).Full

end Nat
