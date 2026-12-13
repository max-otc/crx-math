module

public import Mathlib

/- Definitions `L`, `a` and the statements `erdos_291.variants.wu_yan` and
   `erdos_291.variants.shiu_heuristic_asymptotic` are from formal-conjectures (commit 599cfdf),
   FormalConjectures/ErdosProblems/291.lean. Copyright 2025 The Formal Conjectures Authors.
   Apache-2.0. `ComplexSchanuel` is the complex Schanuel statement, as a hypothesis. -/

@[expose] public section

open Nat Finset Set Filter

namespace Erdos291

/--
$L_n$ is the least common multiple of $\{1,\ldots,n\}$.
-/
def L (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).lcm (fun x ↦ x)

/--
$a_n$ is defined by $\sum_{1\leq k\leq n}\frac{1}{k}=\frac{a_n}{L_n}$.
-/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, L n / k

/-- Schanuel's conjecture over ℂ: if z₁, …, zₙ are linearly independent over ℚ, then
ℚ(z₁, …, zₙ, e^z₁, …, e^zₙ) has transcendence degree at least n over ℚ. -/
def ComplexSchanuel : Prop := ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    n ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

/--
Wu and Yan [WuYa22] have proved, conditional on $\frac{1}{\log p}$ being linearly independent
over $\mathbb{Q}$ for any finite collection of primes $p$ (itself a consequence of Schanuel's
conjecture), that the set of $n$ for which $(a_n,L_n)>1$ has upper density $1$.
-/
theorem erdos_291.variants.wu_yan
    (h_indep : LinearIndependent ℚ (fun p : {p : ℕ // p.Prime} ↦ 1 / Real.log (p : ℝ))) :
    atTop.limsup (fun N : ℕ ↦
      ((((Finset.Icc 1 N).filter (fun n ↦ Nat.gcd (a n) (L n) > 1)).card : ℝ) /
        (N : ℝ) : EReal)) = 1 := by
  sorry

/-- The conclusion of `erdos_291.variants.wu_yan`, from Schanuel's conjecture. -/
theorem wu_yan_of_schanuel (hs : ComplexSchanuel) :
    atTop.limsup (fun N : ℕ ↦
      ((((Finset.Icc 1 N).filter (fun n ↦ Nat.gcd (a n) (L n) > 1)).card : ℝ) /
        (N : ℝ) : EReal)) = 1 := by
  sorry

/-- The negation of `erdos_291.variants.shiu_heuristic_asymptotic`, from Schanuel's conjecture:
the number of n ≤ x with (a_n, L_n) = 1 is not of order x / log x. -/
theorem not_shiu_of_schanuel (hs : ComplexSchanuel) :
    ¬ Asymptotics.IsTheta atTop
      (fun x : ℕ ↦ ((((Finset.Icc 1 x).filter (fun n ↦ Nat.gcd (a n) (L n) = 1)).card : ℝ)))
      (fun x : ℕ ↦ (x : ℝ) / Real.log x) := by
  sorry

end Erdos291
