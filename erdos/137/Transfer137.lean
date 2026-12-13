module

public import Mathlib
public import Moments
public import SmallLinear

/- Derived from Formal Conjectures 80b5e12. Apache 2.0. -/

@[expose] public section

namespace Erdos137
open Finset

def Rough (I : Finset ℕ) (x : ℕ) : Prop :=
  ∃ r b : ℕ, x = r*b ∧ 1 < r ∧ x ≤ r^4 ∧
    ∀ p : ℕ, p.Prime → p ∣ r → ¬ p ∣ b ∧ ∀ y ∈ I, p ∣ y → y=x

lemma unique_simple {I : Finset ℕ} {x p : ℕ} (hx : x ∈ I) (hp : p.Prime)
    (hs : ¬ p^2 ∣ x) (hu : ∀ y ∈ I, p ∣ y → y=x) :
    ¬ p^2 ∣ ∏ a ∈ I, a := by
  have hrest : ¬ p ∣ ∏ a ∈ I.erase x, a := by
    apply hp.prime.not_dvd_finsetProd
    intro y hy hd
    exact (mem_erase.mp hy).1 (hu y (mem_erase.mp hy).2 hd)
  rw [← mul_prod_erase I (fun a => a) hx]
  exact fun h => hs (((hp.coprime_iff_not_dvd.mpr hrest).pow_left 2).dvd_of_dvd_mul_right h)

lemma pick {I : Finset ℕ} {x : ℕ} (hx : x ∈ I) (h : Rough I x)
    (hsmall : ∀ d : ℕ, d^2 ∣ x → d^12 < x) :
    ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ ¬ p^2 ∣ ∏ a ∈ I, a ∧ ∀ y ∈ I, p ∣ y → y=x := by
  obtain ⟨r,b,hxrb,hr,hsize,hpriv⟩ := h
  obtain ⟨e,d,he,hd⟩ := exists_sq_mul_squarefree r
  have he0 : e ≠ 0 := by
    rintro rfl
    simp at he
    omega
  have he2 : e^2 ∣ r := ⟨d, he.symm⟩
  have hrx : r ∣ x := ⟨b, hxrb⟩
  have hlarge := hsmall e (he2.trans hrx)
  have hnot : ¬ d ∣ e := by
    intro hde
    apply hlarge.not_ge
    calc
      x ≤ r^4 := hsize
      _ = (e^2*d)^4 := by rw [he]
      _ ≤ (e^2*e)^4 := Nat.pow_le_pow_left
        (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pos_of_ne_zero he0) hde)) _
      _ = e^12 := by ring
  have hdiff : ¬ d.primeFactors ⊆ e.primeFactors := by
    intro hsub
    exact hnot (by simpa only [Nat.prod_primeFactors_of_squarefree hd]
      using (Nat.prod_primeFactors_dvd_iff he0).mpr hsub)
  obtain ⟨p, hpd, hpe⟩ := Finset.not_subset.mp hdiff
  obtain ⟨hp,hdv,_⟩ := Nat.mem_primeFactors.mp hpd
  have hne : ¬ p ∣ e := fun h => hpe (Nat.mem_primeFactors.mpr ⟨hp,h,he0⟩)
  have hpr : p ∣ r := hdv.trans (by rw [← he]; exact dvd_mul_left _ _)
  obtain ⟨hpb,hu⟩ := hpriv p hp hpr
  refine ⟨p,hp,hpr.trans hrx,unique_simple hx hp ?_ hu,hu⟩
  rw [hxrb, ← he]
  intro hsq
  have h1 := ((hp.coprime_iff_not_dvd.mpr hpb).pow_left 2).dvd_of_dvd_mul_right hsq
  have h2 := (((hp.coprime_iff_not_dvd.mpr hne).pow_right 2).pow_left 2).dvd_of_dvd_mul_left h1
  exact Nat.squarefree_iff_prime_squarefree.mp hd p hp (by simpa only [sq] using h2)

#print axioms unique_simple
#print axioms pick
end Erdos137


open Filter Finset
open scoped Classical
namespace Erdos137
def SmallRange : Prop := ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ n^2 →
    ∃ S : Finset ℕ, S ⊆ Ioc m (m+n) ∧ k ≤ S.card ∧ ∀ x ∈ S, ∃ p : ℕ, p.Prime ∧ p ∣ x ∧
      x < p^2 ∧ (n < p ∨ m+n < 2*p)

def LargeRange : Prop := ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n^2 < m →
    n ≤ 4 * (((Ioc m (m+n)).filter (Rough (Ioc m (m+n)))).card)

lemma separate {m n p x : ℕ} (hx : x ∈ Ioc m (m+n)) (hd : p ∣ x)
    (hp : n < p ∨ m+n < 2*p) : ∀ y ∈ Ioc m (m+n), p ∣ y → y=x := by
  intro y hy hdy
  obtain ⟨x1,x2⟩ := mem_Ioc.mp hx
  obtain ⟨y1,y2⟩ := mem_Ioc.mp hy
  rcases hp with h|h
  · have eq : (y-m) ≡ (x-m) [MOD p] := by
      apply Nat.ModEq.add_right_cancel' m
      rw [Nat.sub_add_cancel y1.le,Nat.sub_add_cancel x1.le]
      exact (Nat.modEq_zero_iff_dvd.mpr hdy).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm
    have := eq.eq_of_lt_of_lt (by omega) (by omega)
    omega
  · have f : ∀ a : ℕ, 0 < a → a ≤ m+n → p ∣ a → a=p := by
      rintro _ ha hb ⟨b,rfl⟩
      have : b < 2 := by
        by_contra! hg
        have := Nat.mul_le_mul_left p hg
        omega
      interval_cases b <;> simp_all
    exact (f y (by omega) y2 hdy).trans (f x (by omega) x2 hd).symm

private lemma prod_asc (m n : ℕ) :
    ∏ x ∈ Ioc m (m+n), x = (m+1).ascFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc m n 1, Finset.prod_Ioc_succ_top (by omega : m ≤ m+n), ih,
      Nat.ascFactorial_succ, show m + 1 + n = m+n+1 by omega]
    exact Nat.mul_comm _ _

private lemma lower (m n : ℕ) : (m+n)^n ≤ (m+n).choose n * n^n := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos n)
  calc
    n.factorial * (m+n)^n = ∏ i ∈ range n, ((i+1)*(m+n)) := by
      rw [prod_mul_distrib, prod_range_add_one_eq_factorial, prod_const, card_range]
    _ ≤ ∏ i ∈ range n, ((m+1+i)*n) := by
      apply Finset.prod_le_prod
      intro i hi
      nlinarith [Nat.mul_le_mul_left m (show i+1 ≤ n from mem_range.mp hi)]
    _ = n.factorial * ((m+n).choose n * n^n) := by
      rw [prod_mul_distrib, ← Nat.ascFactorial_eq_prod_range, prod_const, card_range,
        Nat.ascFactorial_eq_factorial_mul_choose, mul_assoc]

private def largePrimes (m n : ℕ) :=
  ((m+n).choose n).primeFactors.filter fun p => n < p

private def part (s : Finset ℕ) (x : ℕ) := ∏ p ∈ s, p ^ x.factorization p

private lemma part_dvd (s : Finset ℕ) {x : ℕ} (hx : 0 < x) : part s x ∣ x := by
  have h : part (s ∪ x.primeFactors) x = x := by
    unfold part
    refine Eq.trans (prod_subset (f := fun p => p ^ x.factorization p)
      (subset_union_right : x.primeFactors ⊆ s ∪ x.primeFactors) ?_).symm
      (Nat.prod_primeFactors_pow_factorization hx.ne').symm
    intro p _ hp
    have hz : x.factorization p = 0 := by
      by_contra h
      exact hp (Finsupp.mem_support_iff.mpr h)
    rw [hz, pow_zero]
  exact (prod_dvd_prod_of_subset s (s ∪ x.primeFactors) (fun p => p ^ x.factorization p) subset_union_left).trans (dvd_of_eq h)

private lemma part_prime {s : Finset ℕ} {x p : ℕ} (hs : ∀ q ∈ s, q.Prime)
    (hp : p.Prime) (hd : p ∣ part s x) : p ∈ s := by
  obtain ⟨q,hq,h⟩ := (hp.prime.dvd_finsetProd_iff (S := s) (fun q => q ^ x.factorization q)).mp hd
  rwa [(Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp (hp.dvd_of_dvd_pow h)]

private lemma part_le {s : Finset ℕ} {x : ℕ} (hx : 0 < x) :
    part s x ≤ x := Nat.le_of_dvd hx (part_dvd s hx)

private lemma large_prime {m n p : ℕ} (h : p ∈ largePrimes m n) :
    p.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp h).1

private lemma upper {m n : ℕ} (hm : 0 < m) :
    (m+n).choose n ≤ (m+n)^n.primeCounting * ∏ x ∈ Ioc m (m+n), part (largePrimes m n) x := by
  let c := (m+n).choose n
  have hc : c ≠ 0 := (Nat.choose_pos (by omega : n ≤ m+n)).ne'
  let S := c.primeFactors.filter (fun p => ¬ n < p)
  let P := largePrimes m n
  let I := Ioc m (m+n)
  have hI : ∀ x ∈ I, id x ≠ 0 := fun x hx => (hm.trans (mem_Ioc.mp hx).1).ne'
  have hs : S ⊆ Nat.primesLE n := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨le_of_not_gt hb, Nat.prime_of_mem_primeFactors ha⟩
  have hs' : S.card ≤ n.primeCounting :=
    (card_le_card hs).trans_eq (Nat.primesLE_card_eq_primeCounting _)
  have hd : c ∣ I.prod id := by
    change c ∣ ∏ x ∈ Ioc m (m+n), x
    rw [prod_asc, Nat.ascFactorial_eq_factorial_mul_choose]
    exact dvd_mul_left _ _
  calc
    c = part S c * part P c := by
      rw [Nat.mul_comm]
      exact (prod_filter_mul_prod_filter_not c.primeFactors (fun p => n < p)
        (fun p => p ^ c.factorization p)).trans (Nat.prod_primeFactors_pow_factorization hc).symm |>.symm
    _ ≤ (m+n)^n.primeCounting * ∏ x ∈ I, part P x := by
      apply Nat.mul_le_mul
      · calc
          part S c ≤ ∏ _ ∈ S, (m+n) := Finset.prod_le_prod fun p _ =>
            Nat.pow_factorization_choose_le (k := n) (p := p) (by omega : 0 < m+n)
          _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right (by omega) hs'
      · unfold part
        rw [Finset.prod_comm]
        apply Finset.prod_le_prod
        intro p hp
        have hp' := large_prime hp
        have h := (Nat.factorization_le_iff_dvd hc (Finset.prod_ne_zero_iff.mpr hI)).mpr hd p
        rw [Nat.factorization_prod_apply hI] at h
        rw [Finset.prod_pow_eq_pow_sum]
        exact Nat.pow_le_pow_right hp'.pos h

private lemma prime_bounds (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, 16*n.primeCounting ≤ n ∧ (n^3)^(n.primeCounting+k) ≤ 256^n := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^(2:ℕ) by norm_num, Real.log_pow]; norm_num
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hπ := ht.eventually (Chebyshev.eventually_primeCounting_le
    (show 0 < Real.log 2 / 4 by positivity))
  have hk := ht.eventually (Real.isLittleO_log_id_atTop.bound
    (show 0 < Real.log 2 / (4 * (k+1:ℝ)) by positivity))
  filter_upwards [hπ, hk, (Real.tendsto_log_atTop.comp ht).eventually
    (eventually_ge_atTop (36 * Real.log 2)), eventually_ge_atTop 2] with n hp hk hlog hn
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hl := Real.log_pos hn'
  have hn0 : (0:ℝ) < n := lt_trans zero_lt_one hn'
  change 36 * Real.log 2 ≤ Real.log n at hlog
  rw [Nat.floor_natCast, le_div_iff₀ hl, h4] at hp
  change ‖Real.log n‖ ≤ Real.log 2 / (4 * (k+1:ℝ)) * ‖(n:ℝ)‖ at hk
  rw [Real.norm_of_nonneg hl.le, Real.norm_of_nonneg hn0.le, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)] at hk
  constructor
  · have h : 16 * (n.primeCounting:ℝ) ≤ (n:ℝ) := by
      refine le_of_mul_le_mul_right ?_ h2
      linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) n.primeCounting)]
    exact_mod_cast h
  · have h : ((n:ℝ)^3)^(n.primeCounting+k) ≤ (256:ℝ)^n := by
      apply (Real.log_le_log_iff (by positivity : 0 < ((n:ℝ)^3)^(n.primeCounting+k))
        (by positivity : 0 < (256:ℝ)^n)).mp
      rw [Real.log_pow, Real.log_pow, Real.log_pow,
        show Real.log 256 = 8 * Real.log 2 by
          rw [show (256:ℝ) = 2^(8:ℕ) by norm_num, Real.log_pow]; norm_num]
      push_cast
      linarith [mul_pos h2 hn0]
    exact_mod_cast h

private lemma total_small {m n : ℕ} (hm : 0 < m) :
    let S := (Ioc m (m+n)).filter fun x => 1 < part (largePrimes m n) x
    (m+n).choose n ≤ (m+n)^(n.primeCounting+S.card) := by
  let P := largePrimes m n
  let I := Ioc m (m+n)
  let S := I.filter fun x => 1 < part P x
  have h : ∏ x ∈ I, part P x ≤ (m+n)^S.card := by
    rw [← prod_filter_mul_prod_filter_not I (fun x => 1 < part P x) (part P)]
    calc
      _ ≤ (∏ _ ∈ S, (m+n)) * ∏ _ ∈ I.filter (fun x => ¬ 1 < part P x), 1 := by
        apply Nat.mul_le_mul
        · apply Finset.prod_le_prod
          intro x hx
          obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp hx).1
          exact (part_le (hm.trans h1)).trans h2
        · exact Finset.prod_le_prod fun x hx => le_of_not_gt (mem_filter.mp hx).2
      _ = _ := by simp
  exact (upper (n := n) hm).trans ((Nat.mul_le_mul_left _ h).trans_eq (pow_add _ _ _).symm)

theorem middle (k : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 256*n < m → m ≤ n^2 →
    ∃ S : Finset ℕ, S ⊆ Ioc m (m+n) ∧ k ≤ S.card ∧ ∀ x ∈ S, ∃ p : ℕ, p.Prime ∧ p ∣ x ∧
      x < p^2 ∧ (n < p ∨ m+n < 2*p) := by
  filter_upwards [prime_bounds k, eventually_ge_atTop 2] with n hn hn'
  intro m hm hm'
  have hm0 : 0 < m := by omega
  let P := largePrimes m n
  let S := (Ioc m (m+n)).filter fun x => 1 < part P x
  refine ⟨S, filter_subset _ _, ?_, ?_⟩
  · by_contra! hs
    have hT : m+n ≤ n^3 := by nlinarith [Nat.mul_le_mul_left (n^2) hn']
    have h : (m+n)^n ≤ (256*n)^n := calc
      (m+n)^n ≤ (m+n).choose n * n^n := lower _ _
      _ ≤ ((n^3)^(n.primeCounting+k))*n^n := by
        apply Nat.mul_le_mul_right
        exact (total_small (n := n) hm0).trans
          ((Nat.pow_le_pow_left hT _).trans (Nat.pow_le_pow_right (by positivity)
            (Nat.add_le_add (Nat.le_refl n.primeCounting) hs.le)))
      _ ≤ 256^n * n^n := Nat.mul_le_mul_right _ hn.2
      _ = _ := (mul_pow _ _ _).symm
    exact h.not_gt (Nat.pow_lt_pow_left (by omega) (by omega))
  · intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hx
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hx')
    have hp' : p ∈ P := part_prime (fun _ h => large_prime h) hp hd
    have hnp : n < p := (mem_filter.mp hp').2
    refine ⟨p,hp,hd.trans (part_dvd _ (hm0.trans h1)),?_,Or.inl hnp⟩
    nlinarith [Nat.pow_le_pow_left (show n+1 ≤ p by omega) 2]

private lemma rough_of_part {m n x : ℕ} (hm : 1 ≤ m) (hx : x ∈ Ioc m (m+n))
    (hsize : x ≤ (part (largePrimes m n) x)^4) : Rough (Ioc m (m+n)) x := by
  let P := largePrimes m n
  have hx1 := (mem_Ioc.mp hx).1
  have hx0 : 0 < x := by omega
  obtain ⟨b,hb⟩ := part_dvd P hx0
  have hr : 1 < part P x := by
    by_contra! h
    have : x ≤ 1^4 := hsize.trans (Nat.pow_le_pow_left h _)
    omega
  refine ⟨part P x,b,hb,hr,hsize,?_⟩
  intro p hp hd
  have hp' : p ∈ P := part_prime (fun _ h => large_prime h) hp hd
  have hdx : p ∣ x := hd.trans ⟨b,hb⟩
  refine ⟨?_,separate hx hdx (Or.inl (mem_filter.mp hp').2)⟩
  intro hpb
  have hv : p^(x.factorization p + 1) ∣ x := by
    rw [pow_succ]
    exact (mul_dvd_mul (dvd_prod_of_mem (fun q => q ^ x.factorization q) hp') hpb).trans
      (dvd_of_eq hb.symm)
  have := (hp.pow_dvd_iff_le_factorization hx0.ne').mp hv
  omega

private lemma large_count {m n : ℕ} (hn : 0 < n) (hm : n^2 < m)
    (hπ : 16*n.primeCounting ≤ n) :
    n ≤ 4 * (((Ioc m (m+n)).filter (Rough (Ioc m (m+n)))).card) := by
  let P := largePrimes m n
  let I := Ioc m (m+n)
  let T := m+n
  let A := I.filter (Rough I)
  let B := I.filter (fun x => ¬ Rough I x)
  have hm0 : 0 < m := by omega
  have ht : 0 < T := by unfold T; omega
  have ht' : 1 < T := by unfold T; omega
  have hI : A.card+B.card = n := by
    unfold A B
    rw [card_filter_add_card_filter_not]
    simp [I]
  have hprod : (∏ x ∈ I, part P x)^4 ≤ T^(4*A.card+B.card) := by
    rw [← prod_pow, ← prod_filter_mul_prod_filter_not I (Rough I) (fun x => part P x ^ 4)]
    calc
      _ ≤ (∏ _ ∈ A, T^4) * (∏ _ ∈ B, T) := by
        apply Nat.mul_le_mul
        · apply Finset.prod_le_prod
          intro x hx
          obtain ⟨ha,hb⟩ := mem_Ioc.mp (mem_filter.mp hx).1
          exact Nat.pow_le_pow_left ((part_le (hm0.trans ha)).trans hb) _
        · apply Finset.prod_le_prod
          intro x hx
          obtain ⟨hi,he⟩ := mem_filter.mp hx
          exact (lt_of_not_ge (fun h => he (rough_of_part hm0 hi h))).le.trans
            (mem_Ioc.mp hi).2
      _ = _ := by rw [prod_const, prod_const, pow_add, pow_mul]
  have hhigh : (T.choose n)^4 ≤ T^(4*n.primeCounting+4*A.card+B.card) := by
    refine (Nat.pow_le_pow_left (upper (n := n) hm0) 4).trans ?_
    rw [mul_pow, ← pow_mul, Nat.mul_comm n.primeCounting 4,
      Nat.add_assoc (4*n.primeCounting), pow_add]
    exact Nat.mul_le_mul_left _ hprod
  have hlow : T^n ≤ (T.choose n)^2 := by
    refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < T^n)
    calc
      T^n * T^n = (T^n)^2 := (sq _).symm
      _ ≤ (T.choose n * n^n)^2 := Nat.pow_le_pow_left (lower m n) 2
      _ ≤ (T.choose n)^2 * T^n := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold T; omega) _)
  have hpow : T^(2*n) ≤ T^(4*n.primeCounting+4*A.card+B.card) := by
    rw [Nat.mul_comm 2 n, pow_mul]
    refine (Nat.pow_le_pow_left hlow 2).trans ?_
    rw [← pow_mul]
    exact hhigh
  have := (Nat.pow_le_pow_iff_right ht').mp hpow
  change n ≤ 4*A.card
  omega

theorem large : LargeRange := by
  filter_upwards [prime_bounds 0, eventually_ge_atTop 1] with n h hn
  exact fun _ hm => large_count hn hm h.1

#print axioms middle
#print axioms large
end Erdos137


open Finset Filter
open scoped Classical
namespace Erdos137

def Clean (x : ℕ) : Prop := ∀ d : ℕ, d^2 ∣ x → d^12 < x

theorem sparse (k : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ m ≥ n,
    4 * (((Ioc m (m+n)).filter (fun x => ¬Clean x)).card + k) ≤ n := by
  obtain ⟨D,h⟩ := Erdos145.sparse_large_squares (12:ℝ)⁻¹ (by positivity)
  let W := 16 * (D+k+1)
  have hw : 0 < W := by unfold W; omega
  obtain ⟨U,hU⟩ := eventually_atTop.mp (h W)
  filter_upwards [eventually_ge_atTop U, eventually_ge_atTop W] with n hn hnW
  intro m hm
  let T := fun j => (Icc 1 W).filter fun t => ¬Clean (m+j*W+t)
  let F := fun j => (T j).image fun t => m+j*W+t
  have hc : ((range (n/W+1)).biUnion F).card ≤ (n/W+1)*D := by
    apply (card_biUnion_le_card_mul _ _ D ?_).trans_eq (by rw [card_range])
    intro j _
    apply card_image_le.trans
    apply hU (m+j*W) (by omega)
    intro t ht
    obtain ⟨ha,hb⟩ := mem_filter.mp ht
    unfold Clean at hb
    push Not at hb
    obtain ⟨d,hd,hle⟩ := hb
    refine ⟨(mem_Icc.mp ha).1, (mem_Icc.mp ha).2, d, ?_, hd⟩
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 12 ≠ 0)).mp
    rw [show (12 : ℝ) = ↑(12:ℕ) by norm_num, Real.rpow_inv_natCast_pow (by positivity) (by decide)]
    exact_mod_cast (show m+j*W ≤ d^12 by omega)
  have sub : ((Ioc m (m+n)).filter fun x => ¬ Clean x) ⊆ (range (n/W+1)).biUnion F := by
    intro x hx
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hx
    let a := x-m-1
    let j := a/W
    let t := a%W+1
    have hj : j ∈ range (n/W+1) := mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (by unfold a; omega)))
    have ht : t ∈ Icc 1 W := mem_Icc.mpr ⟨by unfold t; omega, Nat.mod_lt a hw⟩
    have he : m+j*W+t=x := by
      have e : a%W + j*W = a := by rw [mul_comm]; exact Nat.mod_add_div _ _
      have ha : a = x-m-1 := rfl
      unfold t
      omega
    exact mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,he.symm ▸ hb⟩,he⟩⟩
  have c := (card_le_card sub).trans hc
  have q : 1 ≤ n/W := (Nat.le_div_iff_mul_le hw).mpr (by simpa)
  have u := Nat.div_mul_le_self n W
  have eq : W = 16*(D+k+1) := rfl
  nlinarith [Nat.mul_le_mul_right D q, Nat.mul_le_mul_right k q, congrArg (fun v => n/W*v) eq]

#print axioms sparse
end Erdos137

/- Target from Formal Conjectures 80b5e12, ErdosProblems/137. Apache-2.0.
   Copyright 2026 The Formal Conjectures Authors. -/




open Filter Finset
open scoped Classical
namespace Erdos137

private lemma extractPrimes {I S : Finset ℕ} {k : ℕ} (hsub : S ⊆ I) (hk : k ≤ S.card)
    (h : ∀ x ∈ S, ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ ¬p^2 ∣ ∏ a ∈ I, a ∧
      ∀ y ∈ I, p ∣ y → y=x) :
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧ p ∣ ∏ a ∈ I, a ∧ ¬ p^2 ∣ ∏ a ∈ I, a := by
  choose! p hp hd he hu using h
  have hi : Set.InjOn p S := fun x hx y hy hxy =>
    (hu x hx y (hsub hy) (hxy.symm ▸ hd y hy)).symm
  obtain ⟨P,hP,hc⟩ := exists_subset_card_eq
    (show k ≤ (S.image p).card by rw [card_image_of_injOn hi]; exact hk)
  refine ⟨P,hc,?_⟩
  intro q hq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (hP hq)
  exact ⟨hp x hx,(hd x hx).trans (dvd_prod_of_mem (fun a => a) (hsub hx)),he x hx⟩

theorem transfer (hs : SmallRange) (hl : LargeRange) (k : ℕ) : ∀ᶠ n in Filter.atTop,
    ∀ (m : ℕ) (hm : 0 < m),
    letI N := ∏ x ∈ Finset.Ioc m (m + n), x
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧ p ∣ N ∧ ¬ p ^ 2 ∣ N := by
  filter_upwards [hs k,hl,sparse k] with n hs hl hb
  intro m hm
  by_cases h : m ≤ n^2
  · obtain ⟨S,hS,hk,hp⟩ := hs m hm h
    apply extractPrimes hS hk
    intro x hx
    obtain ⟨p,hp,hd,he,hg⟩ := hp x hx
    have hu := separate (hS hx) hd hg
    have hx0 : 0 < x := hm.trans (mem_Ioc.mp (hS hx)).1
    exact ⟨p,hp,hd,unique_simple (hS hx) hp (fun h => he.not_ge (Nat.le_of_dvd hx0 h)) hu,hu⟩
  let I := Ioc m (m+n)
  let T := I.filter (Rough I)
  let S := T.filter Clean
  have hS : S ⊆ I := (filter_subset _ _).trans (filter_subset _ _)
  have hc : T.card ≤ S.card + (I.filter fun x => ¬ Clean x).card := by
    have sub : T ⊆ S ∪ I.filter fun x => ¬ Clean x := by
      intro x hx
      by_cases h : Clean x
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hx,h⟩))
      exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨(mem_filter.mp hx).1,h⟩))
    exact (card_le_card sub).trans (card_union_le _ _)
  have ha : n ≤ 4 * T.card := hl m (by omega)
  have hbad : 4 * ((I.filter fun x => ¬Clean x).card + k) ≤ n := hb m (by nlinarith)
  apply extractPrimes hS (by omega : k ≤ S.card)
  intro x hx
  obtain ⟨ht,hcl⟩ := mem_filter.mp hx
  exact pick (hS hx) (mem_filter.mp ht).2 hcl

theorem small : SmallRange := by
  intro k
  filter_upwards [smallLinear k, middle k] with n hlin hmid
  intro m hm hm'
  by_cases h : m ≤ 256*n
  · obtain ⟨S,hsub,hcard,hS⟩ := hlin m hm h
    refine ⟨S,hsub,hcard,?_⟩
    intro x hx
    obtain ⟨hp,ht⟩ := hS x hx
    exact ⟨x,hp,dvd_refl _,by nlinarith [hp.two_le],Or.inr ht⟩
  exact hmid m (not_le.mp h) hm'

end Erdos137
