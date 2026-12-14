module

public import Mathlib
public import Defs
public import Transfer
public import OAI.Combinatorics.Sunflower.FixedBase

/-
Erdős Problem 20 from the fixed-base Erdős–Rado sunflower theorem in openai/math.
Credit: OpenAI (`OAI.Combinatorics.Sunflower.erdosRadoSunflower` in github.com/openai/math,
commit 0a7d702ba75db81ba09de7600adeefcd637588c1).
Statement from google-deepmind/formal-conjectures (commit 80b5e122847483703fb0590189ef3d101a9f1f76).
-/

@[expose] public section

namespace Erdos20

theorem erdos_20 : ∃ (c : ℕ → ℕ), ∀ n k, n > 0 → f n k < (c k) ^ n :=
  transfer OAI.Combinatorics.Sunflower.erdosRadoSunflower

end Erdos20
