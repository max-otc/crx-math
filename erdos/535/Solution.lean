module

public import Mathlib
public import Defs
public import Transfer
public import OAI.Combinatorics.Sunflower.FixedBase

/-
Instantiation of Erdős Problem 535 (`sunflower_strong`, `erdos_535`, `first_open_case`)
from the fixed-base Erdős–Rado sunflower theorem in openai/math (0a7d702).

Credit: OpenAI (`OAI.Combinatorics.Sunflower.erdosRadoSunflower` in github.com/openai/math,
commit 0a7d702ba75db81ba09de7600adeefcd637588c1).
Statements matched to google-deepmind/formal-conjectures (commit 80b5e122847483703fb0590189ef3d101a9f1f76).
-/

@[expose] public section

open ArithmeticFunction
open Filter Real
open scoped omega Omega

namespace Erdos535

theorem erdos_535.variants.sunflower_strong {r : ℕ} (hr : 3 ≤ r) :
    ∃ c_r > (0 : ℝ),
      ∀ k : ℕ, ∀ A : Finset ℕ,
        AllBigOmega k A →
        NoConstantPairwiseGcdCoprimeSubsets r A →
        (A.card : ℝ) ≤ c_r ^ k :=
  transfer_sunflower_strong OAI.Combinatorics.Sunflower.erdosRadoSunflower hr

theorem erdos_535 : ∀ r ≥ 3, ∃ c > (0 : ℝ),
    ∀ᶠ (N : ℕ) in atTop,
      (f r N : ℝ) ≤ (N : ℝ) ^ (c / log (log (N : ℝ))) :=
  transfer_erdos_535 OAI.Combinatorics.Sunflower.erdosRadoSunflower

theorem erdos_535.variants.first_open_case : ∃ c > (0 : ℝ),
    ∀ᶠ (N : ℕ) in atTop,
      (f 3 N : ℝ) ≤ (N : ℝ) ^ (c / log (log (N : ℝ))) :=
  transfer_first_open_case OAI.Combinatorics.Sunflower.erdosRadoSunflower

end Erdos535
