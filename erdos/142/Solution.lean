module

public import Mathlib
public import Defs
public import Transfer
public import OAI.Combinatorics.Progressions.Results.Conclusions

/-
Instantiation of Erdős Problem 142 (`erdos_142.variants.lower`) from the quantitative
Szemerédi bound in openai/math (0a7d702).

Credit: OpenAI (`OAI.Erdos3.manuscriptQuantitativeDensityTheorem` in github.com/openai/math,
commit 0a7d702ba75db81ba09de7600adeefcd637588c1).
Statement matched to google-deepmind/formal-conjectures (commit 80b5e122847483703fb0590189ef3d101a9f1f76).
-/

@[expose] public section

open Asymptotics Filter

namespace Erdos142

theorem erdos_142.variants.lower (k : ℕ) (hk : 1 < k) :
    (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) :=
  transfer OAI.Erdos3.manuscriptQuantitativeDensityTheorem k hk

end Erdos142
