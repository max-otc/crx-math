module

public import Targets
public import Logs

@[expose] public section

/-!
# Proofs of the theorems of `Challenge.lean`

`Targets.lean` proves both statements from the linear independence over ℚ of the numbers
1 / log p (`wu_yan_of_indep`, `not_shiu_of_indep`): bad intervals of Wolstenholme type
(`Digit.lean`), stacked end to end by Kronecker's theorem (`Flow.lean`, `Stack.lean`, `Band.lean`,
`Place.lean`, `Gap.lean`), give long runs of n with gcd(a n, L n) > 1 (`Results.lean`).
`PrimeReciprocals.lean` derives that independence from the complex Schanuel statement, and
`Logs.lean` discharges it with the Lean proof of Schanuel's conjecture in openai/math
(https://github.com/openai/math, commit `0a7d702`, `lean/OAI/NumberTheory/Transcendence/`).
The files under `OAI/` are its import closure; `OAI/PATCHES.patch` lists the edits for
Lean v4.35.0-rc2.
-/

namespace Erdos291
open Filter

/-- formal-conjectures `Erdos291.erdos_291.variants.wu_yan` (Wu and Yan), without `h_indep`. -/
theorem erdos_291.variants.wu_yan :
    atTop.limsup (fun N : ℕ ↦
      ((((Finset.Icc 1 N).filter (fun n ↦ Nat.gcd (a n) (L n) > 1)).card : ℝ) /
        (N : ℝ) : EReal)) = 1 :=
  wu_yan_of_indep log_indep

/-- The negation of formal-conjectures `Erdos291.erdos_291.variants.shiu_heuristic_asymptotic`. -/
theorem erdos_291.variants.not_shiu_heuristic_asymptotic :
    ¬ Asymptotics.IsTheta atTop
      (fun x : ℕ ↦ ((((Finset.Icc 1 x).filter (fun n ↦ Nat.gcd (a n) (L n) = 1)).card : ℝ)))
      (fun x : ℕ ↦ (x : ℝ) / Real.log x) :=
  not_shiu_of_indep log_indep

end Erdos291
