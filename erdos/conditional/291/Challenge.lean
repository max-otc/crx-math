module

public import Mathlib

/- Definitions `L`, `a` and the statements `erdos_291.variants.wu_yan` and
   `erdos_291.variants.shiu_heuristic_asymptotic` are from formal-conjectures (commit f606af1),
   FormalConjectures/ErdosProblems/291.lean. Copyright 2025 The Formal Conjectures Authors.
   Apache-2.0. `wu_yan` drops the hypothesis `h_indep`; `not_shiu_heuristic_asymptotic` is the
   negation of `shiu_heuristic_asymptotic`. -/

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

/--
The set of $n$ for which $(a_n,L_n)>1$ has upper density $1$. Wu and Yan [WuYa22] proved this
conditional on $\frac{1}{\log p}$ being linearly independent over $\mathbb{Q}$; here the hypothesis
is dropped.
-/
theorem erdos_291.variants.wu_yan :
    atTop.limsup (fun N : ℕ ↦
      ((((Finset.Icc 1 N).filter (fun n ↦ Nat.gcd (a n) (L n) > 1)).card : ℝ) /
        (N : ℝ) : EReal)) = 1 := by
  sorry

/-- The negation of `erdos_291.variants.shiu_heuristic_asymptotic`: the number of $n \le x$ with
$(a_n,L_n)=1$ is not of order $x/\log x$. -/
theorem erdos_291.variants.not_shiu_heuristic_asymptotic :
    ¬ Asymptotics.IsTheta atTop
      (fun x : ℕ ↦ ((((Finset.Icc 1 x).filter (fun n ↦ Nat.gcd (a n) (L n) = 1)).card : ℝ)))
      (fun x : ℕ ↦ (x : ℝ) / Real.log x) := by
  sorry

end Erdos291
