/-
Copyright 2026 Max Guillabert (CRX).
The theorems in the section `Tests` are copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

The statements `FC_infinitely_often_one`, `FC_berend_osgood` and `FC_bui_pratt_zaharescu` and the
section `Tests` (the `category test` theorems `one_le_f`, `f_three`, `f_seven_le_two`,
`f_le_sub_two`, `f_one`, with their proofs) are copied from formal-conjectures
`FormalConjectures/ErdosProblems/393.lean` (commit f606af1, Apache-2.0).
-/
import Mathlib
import AbcCond.FCDensity
import AbcCond.Erdos393

/-!
# The other theorems of formal-conjectures `ErdosProblems/393.lean`

`f(n) → ∞` (`FC_erdos_393`) makes every fibre `{n | f n = m}` finite. A finite set of natural
numbers has density `0`, and its counting function is bounded. So the abc conjecture also gives:

* `erdos_393.variants.infinitely_often_one` is false: `f(n) = 1` for only finitely many `n`;
* `erdos_393.variants.berend_osgood`: `{n | f n = m}` has density `0` for every `m`;
* `erdos_393.variants.bui_pratt_zaharescu`: `#{n ≤ N | f n = m} = O(N^{33/34})` for every `m`.

The last two are theorems of Berend and Osgood (1992) and of Bui, Pratt and Zaharescu (2023)
without abc; this file proves them from abc only.
-/

open Filter Asymptotics
open scoped Nat Topology

namespace AbcCond.Erdos393

/-! ### Statements, copied from formal-conjectures -/

/-- formal-conjectures `Erdos393.erdos_393.variants.infinitely_often_one`, copied verbatim. -/
def FC_infinitely_often_one : Prop :=
  {n : ℕ | f n = 1}.Infinite

/-- formal-conjectures `Erdos393.erdos_393.variants.berend_osgood`, copied verbatim
(the argument `m` is bound by `∀`). -/
def FC_berend_osgood : Prop :=
  ∀ m : ℕ, {n : ℕ | f n = m}.HasDensity 0

/-- formal-conjectures `Erdos393.erdos_393.variants.bui_pratt_zaharescu`, copied verbatim
(the argument `m` is bound by `∀`). -/
def FC_bui_pratt_zaharescu : Prop :=
  ∀ m : ℕ, (fun N : ℕ ↦ (({n : ℕ | f n = m} ∩ Set.Iic N).ncard : ℝ)) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ (33 / 34 : ℝ))

/-! ### Finite sets -/

/-- A finite set of natural numbers has natural density `0`. -/
lemma hasDensity_zero_of_finite {S : Set ℕ} (hS : S.Finite) : S.HasDensity 0 := by
  unfold Set.HasDensity
  have hle : ∀ b : ℕ, S.partialDensity Set.univ b ≤ (S.ncard : ℝ) / (b : ℝ) := by
    intro b
    have hden : (Set.univ ∩ Set.Iio b).ncard = b := by
      rw [Set.univ_inter, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
    have hnum : ((S ∩ Set.univ) ∩ Set.Iio b).ncard ≤ S.ncard :=
      Set.ncard_le_ncard (Set.inter_subset_left.trans Set.inter_subset_left) hS
    simp only [Set.partialDensity, hden]
    gcongr
  have hnn : ∀ b : ℕ, 0 ≤ S.partialDensity Set.univ b := fun b ↦ by
    simp only [Set.partialDensity]
    positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (S.ncard : ℝ)) hnn hle

/-- The counting function of a finite set is `O(N^{33/34})`. -/
lemma isBigO_of_finite {S : Set ℕ} (hS : S.Finite) :
    (fun N : ℕ ↦ ((S ∩ Set.Iic N).ncard : ℝ)) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ (33 / 34 : ℝ)) := by
  refine IsBigO.of_bound (S.ncard : ℝ) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (33 / 34 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have h2 : ((S ∩ Set.Iic N).ncard : ℝ) ≤ S.ncard := by
    exact_mod_cast Set.ncard_le_ncard Set.inter_subset_left hS
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc ((S ∩ Set.Iic N).ncard : ℝ) ≤ S.ncard := h2
    _ = S.ncard * 1 := (mul_one _).symm
    _ ≤ S.ncard * (N : ℝ) ^ (33 / 34 : ℝ) := by gcongr

/-- If `f(n) → ∞`, every fibre of `f` is finite. -/
lemma finite_fiber (h : FC_erdos_393) (m : ℕ) : {n : ℕ | f n = m}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_gt_atTop m)
  refine (Set.finite_Iio N).subset fun n hn ↦ ?_
  have hfn : f n = m := hn
  by_contra hlt
  have := hN n (not_lt.1 hlt)
  omega

/-! ### From `f(n) → ∞` -/

theorem not_infinitely_often_one_of_erdos_393 (h : FC_erdos_393) : ¬ FC_infinitely_often_one :=
  fun hinf ↦ hinf (finite_fiber h 1)

theorem berend_osgood_of_erdos_393 (h : FC_erdos_393) : FC_berend_osgood :=
  fun m ↦ hasDensity_zero_of_finite (finite_fiber h m)

theorem bui_pratt_zaharescu_of_erdos_393 (h : FC_erdos_393) : FC_bui_pratt_zaharescu :=
  fun m ↦ isBigO_of_finite (finite_fiber h m)

/-! ### From the abc conjecture -/

/-- abc (Masser–Oesterlé form) ⇒ `f(n) = 1` for only finitely many `n`. -/
theorem erdos_393_not_infinitely_often_one_of_abc (h : MasserOesterle) :
    ¬ FC_infinitely_often_one :=
  not_infinitely_often_one_of_erdos_393 (erdos_393_of_abc h)

/-- abc (Masser–Oesterlé form) ⇒ formal-conjectures `erdos_393.variants.berend_osgood`. -/
theorem erdos_393_berend_osgood_of_abc (h : MasserOesterle) : FC_berend_osgood :=
  berend_osgood_of_erdos_393 (erdos_393_of_abc h)

/-- abc (Masser–Oesterlé form) ⇒ formal-conjectures `erdos_393.variants.bui_pratt_zaharescu`. -/
theorem erdos_393_bui_pratt_zaharescu_of_abc (h : MasserOesterle) : FC_bui_pratt_zaharescu :=
  bui_pratt_zaharescu_of_erdos_393 (erdos_393_of_abc h)

/-! ### From the released explicit abc statement (these carry its `sorry`) -/

theorem erdos_393_not_infinitely_often_one : ¬ FC_infinitely_often_one :=
  not_infinitely_often_one_of_erdos_393 erdos_393

theorem erdos_393_berend_osgood : FC_berend_osgood :=
  berend_osgood_of_erdos_393 erdos_393

theorem erdos_393_bui_pratt_zaharescu : FC_bui_pratt_zaharescu :=
  bui_pratt_zaharescu_of_erdos_393 erdos_393

/-! ### Tests

The `category test` theorems of formal-conjectures `ErdosProblems/393.lean`, with their
proofs, by The Formal Conjectures Authors. -/

section Tests

/-- For $n \geq 2$ the factorisation $n! = 1 \cdot 2 \cdots n$ exists, so `f n` is a true
minimum and $f(n) \geq 1$. -/
theorem one_le_f (n : ℕ) (hn : 2 ≤ n) : 1 ≤ f n := by
  have hprod : ∏ i ∈ Finset.Ico 1 (n + 1), i = n ! := Finset.prod_Ico_id_eq_factorial n
  refine le_csInf ⟨n - 1, by omega, 1, Finset.Ico 1 (n + 1), ?_, ?_, ?_, hprod⟩ fun _ hm ↦ hm.1
  · intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
    exact Finset.mem_Icc.2 ⟨h1, by omega⟩
  · exact Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
  · exact Finset.mem_Ico.2 ⟨by omega, by omega⟩

/-- $3! = 2 \cdot 3$, so $f(3) = 1$. -/
theorem f_three : f 3 = 1 :=
  le_antisymm (Nat.sInf_le ⟨le_rfl, 2, {2, 3}, by decide, by decide, by decide, by decide⟩)
    (one_le_f 3 (by norm_num))

/-- The factors need not be consecutive integers: $7! = 70 \cdot 72$, so $f(7) \leq 2$. -/
theorem f_seven_le_two : f 7 ≤ 2 :=
  Nat.sInf_le ⟨by norm_num, 70, {70, 72}, by decide, by decide, by decide, by decide⟩

/-- The factorisation $n! = 2 \cdot 3 \cdots n$ shows that $f(n) \leq n - 2$ for $n \geq 3$. -/
theorem f_le_sub_two (n : ℕ) (hn : 3 ≤ n) : f n ≤ n - 2 := by
  have hprod : ∏ i ∈ Finset.Ico 2 (n + 1), i = n ! := by
    have h := Finset.prod_eq_prod_Ico_succ_bot (show 1 < n + 1 by omega) (fun i ↦ i)
    rw [Finset.prod_Ico_id_eq_factorial, one_mul] at h
    exact h.symm
  refine Nat.sInf_le ⟨by omega, 2, Finset.Ico 2 (n + 1), ?_, ?_, ?_, hprod⟩
  · intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
    exact Finset.mem_Icc.2 ⟨h1, by omega⟩
  · exact Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
  · exact Finset.mem_Ico.2 ⟨by omega, by omega⟩

/-- $1! = 1$ is not a product of two or more distinct positive integers, so `f 1` is the junk
value `0`. -/
theorem f_one : f 1 = 0 := by
  refine Nat.sInf_eq_zero.2 (Or.inr (Set.eq_empty_of_forall_notMem ?_))
  rintro m ⟨hm, a, s, -, ha, hb, hs⟩
  have h1 : a ∣ ∏ i ∈ s, i := Finset.dvd_prod_of_mem (fun i ↦ i) ha
  have h2 : a + m ∣ ∏ i ∈ s, i := Finset.dvd_prod_of_mem (fun i ↦ i) hb
  rw [hs, Nat.factorial_one] at h1 h2
  have ha1 := Nat.eq_one_of_dvd_one h1
  have hb1 := Nat.eq_one_of_dvd_one h2
  omega

end Tests

end AbcCond.Erdos393
