module

public import Mathlib
import Derivations
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds

/-!
# Proof of the theorem of `Challenge.lean`

`OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRadicalBound` is the joint radical bound of
openai/math (https://github.com/openai/math, commit `0a7d702`). The files under `OAI/` are copied
verbatim from `lean/` of that commit: the import closure of the modules used here.
`Erdos886Route.main` (`Derivations.lean`) derives Erdős Problem 886 from it.
-/

@[expose] public section

open Nat Filter

namespace Erdos886

/--
The set of divisors of $n$ in the interval $(n^{1/2}, n^{1/2} + n^{1/2-\epsilon})$.
-/
noncomputable def Erdos886Divisors (n : ℕ) (ε : ℝ) (C : ℝ) : Finset ℕ :=
  (divisors n).filter (fun d =>
    (n : ℝ) ^ (1/2 : ℝ) < d ∧ (d : ℝ) < (n : ℝ) ^ (1/2 : ℝ) + C * (n : ℝ) ^ (1/2 - ε))

/--
Let $\epsilon>0$. Is it true that, for all large $n$, the number of divisors of $n$ in
$(n^{1/2},n^{1/2}+n^{1/2-\epsilon})$ is $O_\epsilon(1)$?

Erdős attributes this conjecture to Ruzsa.
-/
theorem erdos_886 :
    ∀ ε > 0, ∃ K : ℕ, ∀ᶠ n in atTop, (Erdos886Divisors n ε 1).card ≤ K := by
  intro ε hε
  obtain ⟨K, hK⟩ := Erdos886Route.main
    OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRadicalBound ε hε
  refine ⟨K, hK.mono fun n hn => hn _ fun d hd => ?_⟩
  simp only [Erdos886Divisors, Finset.mem_filter, Nat.mem_divisors] at hd
  exact ⟨hd.1.1, hd.2.1, hd.2.2⟩

end Erdos886
