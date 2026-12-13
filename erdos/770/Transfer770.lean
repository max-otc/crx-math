module

public import Mathlib
public import Agreement770
public import Defs770

/- Derived from Formal Conjectures 80b5e12. Apache 2.0. -/

@[expose] public section
set_option backward.privateInPublic true

open Filter Finset
namespace Erdos770

private lemma root_count {n q X r : ℕ} (hn : 0 < n) (hq : q.Prime)
    (hbig : X^r < q)
    (h : ∀ p : ℕ, 2 ≤ p → p ≤ X → q ∣ p^n - 1) :
    X.primeCounting.choose r ≤ n := by
  let : Fact q.Prime := ⟨hq⟩
  let A := (Nat.primesLE X).powersetCard r
  let f : Finset ℕ → ZMod q := fun s => ((∏ p ∈ s, p : ℕ) : ZMod q)
  have hp : ∀ s ∈ A, ∀ p ∈ s, p ≤ X ∧ p.Prime :=
    fun s hs p hp => Nat.mem_primesLE.mp ((mem_powersetCard.mp hs).1 hp)
  have he : ∀ s ∈ A, (∏ p ∈ s, p) < q := by
    intro s hs
    have H : ∏ p ∈ s, p ≤ ∏ _ ∈ s, X := Finset.prod_le_prod fun p hps => (hp s hs p hps).1
    rw [prod_const,(mem_powersetCard.mp hs).2] at H
    exact H.trans_lt hbig
  have hi : Set.InjOn f A := by
    intro s hs t ht hst
    have H := congrArg ZMod.val hst
    unfold f at H
    rw [ZMod.val_natCast_of_lt (he s hs), ZMod.val_natCast_of_lt (he t ht)] at H
    exact (Nat.primeFactors_prod (s := s) (fun p hps => (hp s hs p hps).2)).symm.trans
      ((congrArg Nat.primeFactors H).trans
        (Nat.primeFactors_prod (s := t) fun p hpt => (hp t ht p hpt).2))
  have hsub : A.image f ⊆ (Polynomial.nthRoots n (1 : ZMod q)).toFinset := by
    intro y hy
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
    apply Multiset.mem_toFinset.mpr
    rw [Polynomial.mem_nthRoots hn]
    unfold f
    rw [Nat.cast_prod, ← prod_pow]
    apply prod_eq_one
    intro p hps
    obtain ⟨hle,hp'⟩ := hp s hs p hps
    have hd := (ZMod.natCast_eq_zero_iff _ q).mpr (h p hp'.two_le hle)
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hp'.pos), Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hd
    exact hd
  have H := (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
    (Polynomial.card_nthRoots n (1 : ZMod q)))
  rw [card_image_of_injOn hi, show A.card = X.primeCounting.choose r by
    rw [show A = (Nat.primesLE X).powersetCard r from rfl,card_powersetCard,
      Nat.primesLE_card_eq_primeCounting]] at H
  exact H

private lemma plenty :
    ∀ᶠ y : ℝ in atTop, y ≤ (Nat.primeCounting ⌊y^2⌋₊ : ℝ) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (4:ℝ),
    Real.isLittleO_log_id_atTop.bound (show 0 < Real.log 2 / 8 by positivity)] with y hy h
  have hy1 : 1 < y := by linarith
  have hyy : 1 < y^2 := by nlinarith
  change ‖Real.log y‖ ≤ Real.log 2 / 8 * ‖y‖ at h
  rw [Real.norm_of_nonneg (Real.log_pos hy1).le, Real.norm_of_nonneg (by linarith)] at h
  apply le_trans _ (Chebyshev.pi_ge' hyy)
  rw [le_div_iff₀ (Real.log_pos hyy), Real.log_pow]
  have hl : Real.log (y^2+2) ≤ Real.log (y^4) :=
    Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (y^2-2)])
  rw [Real.log_pow] at hl
  push_cast at hl ⊢
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ y by linarith)
  have h'' := mul_le_mul_of_nonneg_right (show y+2 ≤ y^2 by nlinarith) h2.le
  linarith [mul_nonneg (sq_nonneg y) h2.le]

private lemma choose_lower {a b : ℕ} (h : b ≤ a) :
    a^b ≤ a.choose b * b^b := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm b m]
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos b)
  calc
    b.factorial * (m+b)^b = ∏ i ∈ range b, ((i+1)*(m+b)) := by
      rw [prod_mul_distrib, prod_range_add_one_eq_factorial, prod_const, card_range]
    _ ≤ ∏ i ∈ range b, ((m+1+i)*b) := by
      apply Finset.prod_le_prod
      intro i hi
      nlinarith [Nat.mul_le_mul_left m (show i+1 ≤ b from mem_range.mp hi)]
    _ = b.factorial * ((m+b).choose b * b^b) := by
      rw [prod_mul_distrib, ← Nat.ascFactorial_eq_prod_range, prod_const, card_range,
        Nat.ascFactorial_eq_factorial_mul_choose, mul_assoc]

theorem finite_reduction (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q.Prime →
      (∀ a : ℕ, 2 ≤ a → (a : ℝ) ≤ (n : ℝ)^ε → q ∣ a^n - 1) →
      (q : ℝ) ≤ ((n : ℝ)^ε)^r := by
  let δ := ε/2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨r,hr⟩ := exists_nat_gt (1/δ)
  have hr0 : 0 < r := by exact_mod_cast (lt_trans (by positivity : 0 < 1/δ) hr)
  have hpos : 0 < δ*r - 1 := by
    have := (div_lt_iff₀ hδ).mp hr
    linarith
  refine ⟨r,hr0,?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht' := (tendsto_rpow_atTop hδ).comp ht
  filter_upwards [ht'.eventually plenty, ht'.eventually (eventually_ge_atTop (r:ℝ)),
    ((tendsto_rpow_atTop hpos).comp ht).eventually (eventually_gt_atTop ((r:ℝ)^r)),
    eventually_ge_atTop 1] with n hπ hnr hpow hn
  intro q hq H
  let X := ⌊(n:ℝ)^ε⌋₊
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hX : ((n:ℝ)^δ)^2 = (n:ℝ)^ε := by
    rw [← Real.rpow_mul_natCast hn0.le]
    congr 1
    unfold δ
    push_cast
    ring
  change (n:ℝ)^δ ≤ (Nat.primeCounting ⌊((n:ℝ)^δ)^2⌋₊ : ℝ) at hπ
  rw [hX] at hπ
  change (r:ℝ) ≤ (n:ℝ)^δ at hnr
  have hcount : r ≤ X.primeCounting := by exact_mod_cast hnr.trans hπ
  have hx : (X:ℝ) ≤ (n:ℝ)^ε := Nat.floor_le (by positivity)
  by_contra! hq'
  have hbig : X^r < q := by
    exact_mod_cast (lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) hx r) hq')
  have hc := root_count hn hq hbig (fun p hp hpX => H p hp ((Nat.cast_le.mpr hpX).trans hx))
  have hle : X.primeCounting^r ≤ n * r^r :=
    (choose_lower hcount).trans (Nat.mul_le_mul_right _ hc)
  have hle' : (n:ℝ)^(δ*r) ≤ (n:ℝ)*(r:ℝ)^r := by
    rw [Real.rpow_mul_natCast hn0.le]
    exact le_trans (pow_le_pow_left₀ (by positivity) hπ r) (by exact_mod_cast hle)
  change (r:ℝ)^r < (n:ℝ)^(δ*r - 1) at hpow
  rw [Real.rpow_sub hn0, Real.rpow_one, lt_div_iff₀ hn0, mul_comm] at hpow
  exact hle'.not_gt hpow

#print axioms finite_reduction
end Erdos770

/- Adapted from Formal Conjectures 80b5e12, ErdosProblems/770 (the definition `h` is in Defs770).
   Copyright 2026 The Formal Conjectures Authors. Apache-2.0. -/

open Set ENat Filter
namespace Erdos770

/-- The subpower consequence needed from the small-generator bound. -/
def SmallWitness : Prop := ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ q : ℕ, q.Prime → ¬ q - 1 ∣ n →
      ∃ a : ℕ, 2 ≤ a ∧ (a : ℝ) ≤ (n : ℝ)^ε ∧ ¬ q ∣ a^n - 1

theorem transfer (H : SmallWitness) : ∀ ε > 0, ∀ᶠ n in atTop,
    let p := sSup {m : ℕ | m.Prime ∧ m - 1 ∣ n}
    p > (n : ℝ) ^ (ε : ℝ) → h n = p := by
  intro ε he
  filter_upwards [H ε he, eventually_ge_atTop 1,
    (tendsto_rpow_atTop he |>.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2 : ℝ))] with n hn hn1 hn2
  let S := {m : ℕ | m.Prime ∧ m - 1 ∣ n}
  have sf : S.Finite := (Set.finite_Iic (n+1)).subset (fun m hm => by
    have := Nat.le_of_dvd hn1 hm.2
    exact Nat.le_succ_of_pred_le this)
  let p := sSup S
  have ps : p ∈ S := Set.Nonempty.csSup_mem ⟨2,Nat.prime_two,by simp⟩ sf
  change (n : ℝ)^ε < (p : ℝ) → h n = p
  intro hnp
  have hp : 2 < p := by exact_mod_cast (lt_of_le_of_lt hn2 hnp)
  apply le_antisymm
  · apply sInf_le
    refine ⟨by exact_mod_cast hp, ?_⟩
    rw [ENat.toNat_natCast]
    by_contra hne
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hne
    have hall : ∀ a ∈ Finset.Icc 2 p, q ∣ a^n - 1 := fun a ha =>
      (Finset.dvd_gcd_iff.mp hd _ (Finset.mem_image_of_mem _ ha))
    by_cases hq' : q - 1 ∣ n
    · have hle : q ≤ p := le_csSup sf.bddAbove (show q ∈ S from ⟨hq,hq'⟩)
      have hh := hall q (Finset.mem_Icc.mpr ⟨hq.two_le,hle⟩)
      have div := Nat.dvd_sub (dvd_pow_self q (by omega : n ≠ 0)) hh
      exact hq.not_dvd_one (by simpa [Nat.sub_sub_self (Nat.one_le_pow _ _ hq.pos)] using div)
    · obtain ⟨a,ha,hal,hab⟩ := hn q hq hq'
      exact hab (hall a (Finset.mem_Icc.mpr ⟨ha, by exact_mod_cast (hal.trans hnp.le)⟩))
  · refine le_sInf fun m hm => ?_
    by_contra! hlt
    have hlt' : m.toNat < p := by exact_mod_cast (ENat.natCast_toNat (ne_top_of_lt hlt)).trans_lt hlt
    apply ps.1.not_dvd_one
    rw [← hm.2]
    apply Finset.dvd_gcd
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨ha1,ha2⟩ := Finset.mem_Icc.mp ha
    have hc : a.Coprime p := (ps.1.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    obtain ⟨k,hk⟩ := ps.2
    change p ∣ a^n - 1
    rw [hk, pow_mul]
    exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (by
      simpa [Nat.ModEq] using (Nat.ModEq.pow_card_sub_one_eq_one ps.1 hc).pow k))

#print axioms transfer
end Erdos770




open Filter
namespace Erdos770

lemma smallWitness_of_character (no_long_agreement : ∀ r : ℕ, ∀ᶠ X : ℝ in atTop,
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → (q : ℝ) ≤ X^r →
      (∀ m : ℕ, 0 < m → (m : ℝ) ≤ X → χ m = 1) → False) : SmallWitness := by
  intro ε hε
  obtain ⟨r,_,hr⟩ := finite_reduction ε hε
  filter_upwards [hr,(tendsto_rpow_atTop hε |>.comp tendsto_natCast_atTop_atTop).eventually
    (no_long_agreement r), eventually_ge_atTop 1] with n hn hbound hn1
  intro q hq hq'
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  by_contra! h
  obtain ⟨u,hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp
    (inferInstance : IsCyclic (ZMod q)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hq] at hu
  have hne : (u : ZMod q)^n ≠ 1 := by
    intro he
    have hunit : u^n = 1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val,Units.val_one] using he)
    exact hq' (hu ▸ orderOf_dvd_of_pow_eq_one hunit)
  obtain ⟨ψ,hψ⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ hne
  have hχ : ψ^n ≠ 1 := by
    intro he
    apply hψ
    rw [map_pow, ← MulChar.pow_apply_coe, he, MulChar.one_apply_coe]
  refine hbound q (ψ^n) hχ (hn q hq h) ?_
  intro m hm hm'
  by_cases h1 : m = 1
  · subst m
    simp
  have hd := (ZMod.natCast_eq_zero_iff _ q).mpr (h m (by omega) hm')
  rw [Nat.cast_sub (Nat.one_le_pow _ _ hm), Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hd
  rw [MulChar.pow_apply' ψ (by omega : n ≠ 0), ← map_pow, hd, map_one]

#print axioms smallWitness_of_character
end Erdos770

namespace Erdos770
theorem h_eq_of_large_prime : ∀ ε > 0, ∀ᶠ n in atTop,
    let p := sSup {m : ℕ | m.Prime ∧ m - 1 ∣ n}
    p > (n : ℝ) ^ (ε : ℝ) → h n = p :=
  transfer (smallWitness_of_character no_long_agreement)

#print axioms h_eq_of_large_prime
end Erdos770
