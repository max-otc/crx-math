module

public import Targets
public import PrimeReciprocals

@[expose] public section

/-!
# Proofs of the theorems of `Challenge.lean`

`Targets.lean` proves both consequences from the linear independence over ℚ of the numbers
1 / log p (`wu_yan_of_indep`, `not_shiu_of_indep`): bad intervals of Wolstenholme type
(`Digit.lean`), stacked end to end by Kronecker's theorem (`Flow.lean`, `Stack.lean`, `Band.lean`,
`Place.lean`, `Gap.lean`), give long runs of n with gcd(a n, L n) > 1 (`Results.lean`).
`PrimeReciprocals.lean` derives that independence from the complex Schanuel statement, through
the rational independence of prime logarithms in openai/math (https://github.com/openai/math,
commit `0a7d702`, `lean/OAI/NumberTheory/Transcendence/`). The files under `OAI/` are its import
closure, copied unchanged.
-/

namespace Erdos291
open Filter

/-- formal-conjectures `Erdos291.erdos_291.variants.wu_yan` (Wu and Yan). -/
theorem erdos_291.variants.wu_yan
    (h_indep : LinearIndependent ℚ (fun p : {p : ℕ // p.Prime} ↦ 1 / Real.log (p : ℝ))) :
    atTop.limsup (fun N : ℕ ↦
      ((((Finset.Icc 1 N).filter (fun n ↦ Nat.gcd (a n) (L n) > 1)).card : ℝ) /
        (N : ℝ) : EReal)) = 1 :=
  wu_yan_of_indep h_indep

theorem wu_yan_of_schanuel (hs : ComplexSchanuel) :
    atTop.limsup (fun N : ℕ ↦
      ((((Finset.Icc 1 N).filter (fun n ↦ Nat.gcd (a n) (L n) > 1)).card : ℝ) /
        (N : ℝ) : EReal)) = 1 :=
  wu_yan_of_indep (wu_yan_input hs)

theorem not_shiu_of_schanuel (hs : ComplexSchanuel) :
    ¬ Asymptotics.IsTheta atTop
      (fun x : ℕ ↦ ((((Finset.Icc 1 x).filter (fun n ↦ Nat.gcd (a n) (L n) = 1)).card : ℝ)))
      (fun x : ℕ ↦ (x : ℝ) / Real.log x) :=
  not_shiu_of_indep (wu_yan_input hs)

end Erdos291
