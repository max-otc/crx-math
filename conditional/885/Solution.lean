module

public import Definitions
public import GridVojta

/-!
# Proof of the theorem of `Challenge.lean`

`GridChart.obstruction` (`GridVojta.lean`) proves `Erdos885.GridObstruction`: one nonzero rational
polynomial vanishes on every 5 by 5 grid of rationals whose mixed differences are squares. Its
arithmetic input is the chart bound of openai/math (https://github.com/openai/math, commit
`0a7d702`), `Menu.bound_charge` applied to `Jacobian.integerJacobianBound` (`Access.lean`). If
`d ∈ D(n)` then `d² + 4n` is a square, so `k` integers `n` with `k` common elements `d` give a grid
`-4n`, `d²` with square differences. `transfer` applies the Combinatorial Nullstellensatz
(`MvPolynomial.eq_zero_of_eval_zero_at_prod_finset`) with `k` above the degree of the polynomial.
`Proof.md` gives the argument.
-/

@[expose] public section

namespace Erdos885

lemma square {d n : ℕ} (hd : d ∈ factorDifferenceSet n) :
    IsSquare ((d : ℚ)^2 - (-4 * n)) := by
  obtain ⟨a,b,rfl,h⟩ := hd
  have hab : (d : ℤ)^2 = ((a : ℤ)-b)^2 := by rw [h, sq_abs]
  have hab' : (d : ℚ)^2 = ((a : ℚ)-b)^2 := by exact_mod_cast hab
  exact ⟨(a : ℚ)+b, by rw [hab', Nat.cast_mul]; ring⟩

theorem transfer (H : GridObstruction) : ¬ (∀ k ≥ 1,
    ∃ Ns : Finset ℕ, (∀ n ∈ Ns, 1 ≤ n) ∧ Ns.card = k ∧
      (⋂ n ∈ Ns, factorDifferenceSet n).ncard ≥ k) := by
  obtain ⟨P,hp,h⟩ := H
  intro all
  obtain ⟨N,_,hN,hc⟩ := all (P.totalDegree+1) (by omega)
  obtain ⟨D,hD,hcard⟩ := Set.exists_subset_card_eq hc
  have hf : D.Finite := Set.finite_of_ncard_ne_zero (by omega)
  let f := fun n : ℕ => -4 * (n : ℚ)
  let g := fun d : ℕ => (d : ℚ)^2
  have hi : Function.Injective f := fun a b he =>
    Nat.cast_injective (mul_left_cancel₀ (by norm_num : (-4 : ℚ) ≠ 0) he)
  have hj : Function.Injective g := by
    intro a b he
    have eq : (a : ℚ)^2 = (b : ℚ)^2 := he
    exact Nat.cast_injective ((sq_eq_sq₀ (by positivity) (by positivity)).mp eq)
  let B : Label → Finset ℚ := Sum.elim (fun _ => N.image f) (fun _ => hf.toFinset.image g)
  apply hp
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P B
  · intro i
    apply (P.degreeOf_le_totalDegree i).trans_lt
    cases i <;> simp [B, Finset.card_image_of_injective _ hi,
      Finset.card_image_of_injective _ hj, hN, ← Set.ncard_eq_toFinset_card _ hf, hcard]
  · intro x hx
    apply h
    intro i j
    obtain ⟨n,hn,he⟩ := Finset.mem_image.mp (show x (.inl i) ∈ N.image f from hx _)
    obtain ⟨d,hd,he'⟩ := Finset.mem_image.mp (show x (.inr j) ∈ hf.toFinset.image g from hx _)
    rw [← he, ← he']
    exact square (Set.mem_iInter₂.mp (hD (hf.mem_toFinset.mp hd)) n hn)

open Nat Set Finset in
/-- Erdős Problem 885 has a negative answer: it is not true that for every $k \geq 1$ there are
$k$ distinct positive integers whose factor difference sets have at least $k$ common elements. This
is the negation of formal-conjectures `Erdos885.erdos_885`. -/
theorem not_erdos_885 :
    ¬ ∀ k ≥ 1,
    ∃ Ns : Finset ℕ,
      (∀ n ∈ Ns, 1 ≤ n) ∧
      Ns.card = k ∧
      (⋂ n ∈ Ns, factorDifferenceSet n).ncard ≥ k :=
  transfer GridChart.obstruction

end Erdos885
