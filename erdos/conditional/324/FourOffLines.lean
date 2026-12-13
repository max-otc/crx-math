module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import OAI.NumberTheory.Vojta.Unbounded.Four.ExceptionalLocus
public import OAI.NumberTheory.Vojta.Unbounded.Four.Plane.CurveField
public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Zeros
public import OAI.NumberTheory.Vojta.Unbounded.Four.MarkCount

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
open MvPolynomial

attribute [local instance] FunctionField.divisorTheory

variable {F : Type} [Field F] [Algebra K F] [IsCurve F]

private lemma zero_at_other {P Q : Place F} {x : F}
    (hs : ∀ R : Place F, R.ord x ≠ 0 → R = P ∨ R = Q)
    (hx : Q.ord x < 0) : 0 < P.ord x := by
  obtain ⟨R, hr⟩ := (Q.nonconstant_of_ord_ne hx.ne).exists_zero
  rcases hs R hr.ne' with rfl | rfl
  · exact hr
  · exact (not_lt_of_ge hr.le hx).elim

/-- At a marked place where x vanishes, y cannot also vanish. Otherwise
z = -1 - x - y has order zero there, so z is constant and 1 + z = 0. -/
private lemma pair_order {P Q : Place F} {x y z : F}
    (hsupp : ∀ R : Place F, R.ord y ≠ 0 → R = P ∨ R = Q)
    (hz : ∀ R : Place F, R.ord z ≠ 0 → R = P ∨ R = Q)
    (h : 1 + z = -(x + y)) (hne : 1 + z ≠ 0)
    (hx : 0 < P.ord x) : 0 ≤ Q.ord y := by
  by_contra! hy
  have sy : 0 < P.ord y := zero_at_other hsupp hy
  have nz : x + y ≠ 0 := by rw [h, neg_ne_zero] at hne; exact hne
  have hs : 0 < P.ord (1 + z) := by
    rw [h, P.ord_neg]
    exact (lt_min hx sy).trans_le (P.min_ord_le nz)
  have hzero : P.ord z = 0 := by
    have h1 : 1 + z - 1 ≠ 0 := by
      intro he
      have := sub_eq_zero.mp he
      rw [this, P.ord_one] at hs
      omega
    have ht := P.min_ord_sub_le h1
    rw [add_sub_cancel_left, P.ord_one] at ht
    have hu := P.min_ord_le hne
    rw [P.ord_one] at hu
    by_contra hne'
    have hh := P.ord_add_of_lt (one_ne_zero : (1 : F) ≠ 0)
      (show P.ord 1 < P.ord z by rw [P.ord_one]; omega)
    rw [hh, P.ord_one] at hs
    omega
  obtain ⟨R, hr⟩ := (P.nonconstant_of_ord_ne hs.ne').exists_pole
  have hb := R.min_ord_le hne
  rw [R.ord_one] at hb
  have hn : R.ord z < 0 := by omega
  rcases hz R hn.ne with hR | hR
  · rw [hR, hzero] at hn
    omega
  · rw [hR] at hn
    have := zero_at_other hz hn
    omega

private lemma three_units {x y z : F}
    (hm : ∀ P Q : Place F, 0 < P.ord x → Q.ord x < 0 →
      ∀ R : Place F, R.ord y ≠ 0 ∨ R.ord z ≠ 0 → R = P ∨ R = Q)
    (h : 1 + x + y + z = 0) (hy : 1 + y ≠ 0) (hz : 1 + z ≠ 0) :
    ¬Nonconstant x := by
  intro hx
  obtain ⟨P, hp⟩ := hx.exists_zero
  obtain ⟨Q, hq⟩ := hx.exists_pole
  have sy := fun R hR => hm P Q hp hq R (Or.inl hR)
  have sz := fun R hR => hm P Q hp hq R (Or.inr hR)
  have qy := pair_order sy sz (show 1 + z = -(x + y) by linear_combination h) hz hp
  have qz := pair_order sz sy (show 1 + y = -(x + z) by linear_combination h) hy hp
  have nz : 1 + y + z ≠ 0 := by
    rw [show 1 + y + z = -x by linear_combination h]
    exact neg_ne_zero.mpr hx.ne_zero
  have h1 := Q.min_ord_le hy
  rw [Q.ord_one] at h1
  have h2 := Q.min_ord_le nz
  rw [show 1 + y + z = -x by linear_combination h, Q.ord_neg] at h2
  omega

private lemma curve_cancel (s : Curve) (h : s.r ≤ 2) :
    ∃ i : Fin 4, i ≠ 0 ∧ 1 + s.f i = 0 := by
  by_contra! hoff
  have h0 : s.f 0 = 1 := rfl
  have hm (i : Fin 4) (P : Place s.Fn) (hp : P.ord (s.f i) ≠ 0) : P ∈ marks s.f :=
    ⟨i, 0, by rwa [h0, P.ord_one]⟩
  have aux (i j k : Fin 4) (P Q : Place s.Fn) (hp : 0 < P.ord (s.f i))
      (hq : Q.ord (s.f i) < 0) (R : Place s.Fn)
      (hr : R.ord (s.f j) ≠ 0 ∨ R.ord (s.f k) ≠ 0) : R = P ∨ R = Q := by
    have hn : P ≠ Q := by rintro rfl; omega
    have sub : ({P, Q} : Set (Place s.Fn)) ⊆ marks s.f :=
      Set.insert_subset (hm i P hp.ne') (Set.singleton_subset_iff.mpr (hm i Q hq.ne))
    have he := Set.eq_of_subset_of_ncard_le sub
      (by rw [Set.ncard_pair hn]; exact h) (marks_finite s.f)
    have hr' : R ∈ marks s.f := hr.elim (hm j R) (hm k R)
    rw [← he] at hr'
    exact hr'
  have hs : 1 + s.f 1 + s.f 2 + s.f 3 = 0 := by simp [Curve.f, coords] <;> ring
  have h1 := three_units (aux 1 2 3) hs (hoff 2 (by decide)) (hoff 3 (by decide))
  have h2 := three_units (aux 2 1 3) (by linear_combination hs)
    (hoff 1 (by decide)) (hoff 3 (by decide))
  have ht : (⊥ : IntermediateField K s.Fn) = ⊤ := by
    apply s.eq_top
    intro i
    fin_cases i
    · exact not_nonconstant_iff.mp h1
    · exact not_nonconstant_iff.mp h2
  obtain ⟨t, ht'⟩ := exists_nonconstant s.Fn
  exact ht' (show t ∈ (⊥ : IntermediateField K s.Fn) by rw [ht]; trivial)

private lemma point_cancel (s : Curve) (h : s.r ≤ 2) {x : Fin 2 → K}
    (hx : x ∈ locus s.poly) : ∃ i : Fin 4, i ≠ 0 ∧ 1 + coords x i = 0 := by
  obtain ⟨i, hi, he⟩ := curve_cancel s h
  have hd : s.poly ∣ (1 + coords X i : Poly) := by
    rw [← s.aeval_ker, map_add, map_one, map_coords,
      show aeval s.χ ∘ X = s.χ from funext (aeval_X _)]
    exact he
  have hz := (locus_subset_of_dvd hd hx).2
  rw [map_add, map_one, map_coords, show eval x ∘ X = x from funext fun _ => eval_X ..] at hz
  exact ⟨i, hi, hz⟩

/-- A large fixed coefficient removes all exceptional curves with three or more marks. -/
theorem exists_four_off_lines (h2 : Smallest 2) :
    ∃ c : ℝ, 1 < c ∧ ∀ x : Fin 2 → K, (∀ i : Fin 4, i ≠ 0 → 1 + coords x i ≠ 0) →
      x ∉ exceptional c := by
  obtain ⟨B, hb⟩ := (h2.finite.image
    (fun p : Poly => (p.totalDegree : ℝ))).bddAbove
  let c := max 2 B + 1
  have hc : 2 < c := by unfold c; linarith [le_max_left (2 : ℝ) B]
  refine ⟨c, by linarith, ?_⟩
  intro x hx he
  obtain ⟨p, hp, he⟩ := Set.mem_iUnion₂.mp he
  obtain ⟨s, hs, rfl⟩ := hp
  have hr : s.r ≤ 2 := by
    by_contra! h
    have hr' : (3 : ℝ) ≤ s.r := by exact_mod_cast (show 3 ≤ s.r by omega)
    have hu : Box 2 s ∧ c ≤ (s.m : ℝ) := by
      rcases hs with ⟨hg, hm⟩ | ⟨hg, hm⟩
      · exact ⟨Or.inl ⟨hg, by nlinarith⟩, by nlinarith⟩
      · exact ⟨Or.inr ⟨hg, by nlinarith⟩, by nlinarith⟩
    have hb' : (s.m : ℝ) ≤ B := hb ⟨s.poly, ⟨s, hu.1, rfl⟩, rfl⟩
    unfold c at hu
    linarith [hu.2, le_max_right (2 : ℝ) B]
  obtain ⟨i, hi, hi'⟩ := point_cancel s hr he
  exact hx i hi hi'

#print axioms exists_four_off_lines
end OAI.NumberTheory.Vojta.Unbounded.Four
