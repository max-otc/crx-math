module

public import Mathlib

/- formal-conjectures (commit 80b5e12): FormalConjectures/ErdosProblems/20.lean (Copyright 2025)
   and FormalConjecturesForMathlib/Combinatorics/SetFamily/Sunflower.lean (Copyright 2026).
   The Formal Conjectures Authors. Apache-2.0. -/

@[expose] public section

variable {α : Type*}

/--
A sunflower `F` with kernel `S` is a collection of sets in which all possible distinct pairs of sets
share the same intersection `S`.
-/
def IsSunflowerWithKernel (F : Set (Set α)) (S : Set α) : Prop :=
  F.Pairwise (fun A B => A ∩ B = S)

/--
A sunflower `F` is a collection of sets in which all possible distinct pairs of sets share the
same intersection.
-/
def IsSunflower (F : Set (Set α)) : Prop := ∃ S, IsSunflowerWithKernel F S

namespace Erdos20

/--
Let $f(n,k)$ be minimal such that every $F$ family of $n$-uniform sets with $|F| \ge f(n,k)$
contains a $k$-sunflower.
-/
noncomputable def f (n k : ℕ) : ℕ :=
  sInf {m | ∀ {α : Type}, ∀ (F : Set (Set α)),
    ((∀ f ∈ F, f.ncard = n) ∧ m ≤ F.ncard) → ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S}

/--
Is it true that $f(n,k) < c_k^n$ for some constant $c_k>0$ and for all $n > 0$?
-/
theorem erdos_20 : ∃ (c : ℕ → ℕ), ∀ n k, n > 0 → f n k < (c k) ^ n := by
  sorry

end Erdos20
