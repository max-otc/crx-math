module

public import GapFilter
public import Densities

@[expose] public section

namespace Erdos145
open Finset
open scoped Classical

private lemma tail (N U : ℕ) (hn : 0 < N) :
    ∑ p ∈ Ioc N U, (1:ℝ) / (p:ℝ)^2 ≤ 1 / N := by
  by_cases h : U < N
  · simp [Ioc_eq_empty_of_le h.le]
  have aux (u : ℕ) (hu : N ≤ u) :
      ∑ p ∈ Ioc N u, (1:ℝ) / (p:ℝ)^2 ≤ 1 / N - 1 / u := by
    induction u, hu using Nat.le_induction with
    | base => simp
    | succ u hu ih =>
      rw [show Ioc N (u+1) = insert (u+1) (Ioc N u) by ext; simp; omega,
        sum_insert (by simp), Nat.cast_succ]
      have hp : 0 < (u:ℝ) := by exact_mod_cast (hn.trans_le hu)
      have : 1 / ((u:ℝ)+1)^2 ≤ 1 / u - 1 / ((u:ℝ)+1) := by
        field_simp
        linarith
      linarith
  exact (aux U (by omega)).trans (sub_le_self _ (by positivity))

private lemma residue (S : Finset ℕ) (X M : ℕ) (hm : 0 < M) (hx : M ≤ X)
    (hb : ∀ a ∈ S, a ≤ X) (hc : ∀ a ∈ S, ∀ b ∈ S, a ≡ b [MOD M]) :
    (S.card:ℝ) ≤ 2 * X / (M:ℝ) := by
  have h : S.card ≤ X/M+1 := by
    rw [← card_range (X/M+1)]
    apply card_le_card_of_injOn (fun a => a/M)
    · exact fun a ha => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hb a ha)))
    · intro a ha b hb he
      change a / M = b / M at he
      have he' : a % M = b % M := hc a ha b hb
      exact (Nat.mod_add_div a M).symm.trans (by rw [he, he', Nat.mod_add_div])
  apply (le_div_iff₀ (by positivity)).mpr
  have hh := Nat.mul_le_mul_right M h
  rw [add_mul, one_mul] at hh
  exact_mod_cast hh.trans (by have := Nat.div_mul_le_self X M; omega : X/M*M+M ≤ 2*X)

private noncomputable def marks (N U M t a : ℕ) :=
  (Ico 1 t).filter (fun j => ∃ p ∈ Ioc N U, Nat.Prime p ∧ Nat.Coprime M p ∧ p^2 ∣ a+j)

private lemma retain {N U M t a p j : ℕ} (hp : p ∈ Ioc N U) (hpp : p.Prime) (hpt : t ≤ N^2)
    (hj : j ∈ Ico 1 t) (hd : p^2 ∣ a+j) :
    (marks N U M t a).card ≤ (marks N U (M*p^2) t a).card + 1 := by
  apply le_trans _ (card_insert_le j _)
  apply card_le_card
  intro i hi
  obtain ⟨hi, q,hq,hprime,hcop,hdiv⟩ := mem_filter.mp hi
  by_cases he : q = p
  · subst q
    have hh : i ≡ j [MOD p^2] := Nat.ModEq.add_left_cancel' a
      ((Nat.modEq_zero_iff_dvd.mpr hdiv).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm)
    have hl := hpt.trans (Nat.pow_le_pow_left (mem_Ioc.mp hp).1.le 2)
    exact mem_insert.mpr (Or.inl (hh.eq_of_lt_of_lt ((mem_Ico.mp hi).2.trans_le hl)
      ((mem_Ico.mp hj).2.trans_le hl)))
  · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hi,q,hq,hprime,
        hcop.mul_left ((Nat.coprime_primes hpp hprime).mpr (Ne.symm he) |>.pow_left 2),hdiv⟩))


private lemma recurse (N t U X : ℕ) (hn : 40 ≤ N) (ht : t ≤ 32*N) (hu : N ≤ U)
    (r M : ℕ) (hm : 0 < M) (hx : M * (U^2)^r ≤ X) (S : Finset ℕ)
    (hb : ∀ a ∈ S, a ≤ X) (hc : ∀ a ∈ S, ∀ b ∈ S, a ≡ b [MOD M])
    (ha : ∀ a ∈ S, N+r ≤ (marks N U M t a).card) :
    (S.card:ℝ) ≤ 2 * X / (M:ℝ) * (32 / (N:ℝ))^r := by
  induction r generalizing M S with
  | zero =>
    simp at hx ⊢
    exact residue S X M hm hx hb hc
  | succ r ih =>
    let T := fun p j => S.filter fun a => Nat.Prime p ∧ Nat.Coprime M p ∧ p^2 ∣ a+j
    let C := 2 * (X:ℝ) / M * (32 / (N:ℝ))^r
    have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have bound : ∀ p ∈ Ioc N U, ∀ j ∈ Ico 1 t, ((T p j).card:ℝ) ≤ C * (1 / (p:ℝ)^2) := by
      intro p hp j hj
      have pos : 0 < p := by have := mem_Ioc.mp hp; omega
      rcases (T p j).eq_empty_or_nonempty with he|⟨b,hh⟩
      · rw [he, card_empty, Nat.cast_zero]; unfold C; positivity
      obtain ⟨_,hpp,hcp,_⟩ := mem_filter.mp hh
      have le : M*p^2*(U^2)^r ≤ X := by
        rw [pow_succ', ← mul_assoc] at hx
        exact le_trans (by gcongr; exact (mem_Ioc.mp hp).2) hx
      have bd := ih (M*p^2) (by positivity) le (T p j)
        (fun a ha => hb a (mem_filter.mp ha).1) (by
          intro a ha b hb
          apply (Nat.modEq_and_modEq_iff_modEq_mul (hcp.pow_right 2)).mp
          exact ⟨hc a (mem_filter.mp ha).1 b (mem_filter.mp hb).1,
            Nat.ModEq.add_right_cancel' j
            ((Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp ha).2.2.2).trans
            (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hb).2.2.2).symm)⟩) (by
          intro a h
          have h1 := ha a (mem_filter.mp h).1
          have h2 := retain (M:=M) hp hpp (by nlinarith : t ≤ N^2) hj (mem_filter.mp h).2.2.2
          omega)
      apply bd.trans_eq
      unfold C
      push_cast
      ring
    have count : S.card*N ≤ ∑ p ∈ Ioc N U, ∑ j ∈ Ico 1 t, (T p j).card := by
      unfold T
      simp only [card_filter]
      simp_rw [← Finset.sum_comm (s := S)]
      rw [← sum_const_nat (s := S) (f := fun _ => N) (fun _ _ => rfl)]
      apply sum_le_sum
      intro a h
      have h1 := ha a h
      apply (show N ≤ (marks N U M t a).card by omega).trans
      unfold marks
      rw [card_filter, sum_comm (s := Ioc N U)]
      apply sum_le_sum
      intro j hj
      split
      · rename_i ex
        obtain ⟨p,hp,h⟩ := ex
        exact le_trans (by rw [if_pos h]) (single_le_sum (f:=fun p => if p.Prime ∧ M.Coprime p ∧ p^2 ∣ a+j then 1 else 0)
          (fun _ _ => Nat.zero_le _) hp)
      · exact Nat.zero_le _
    have cc : 0 ≤ C := by unfold C; positivity
    apply le_of_mul_le_mul_right _ hn'
    calc
      _ ≤ ∑ p ∈ Ioc N U, ∑ j ∈ Ico 1 t, ((T p j).card:ℝ) := by exact_mod_cast count
      _ ≤ ∑ p ∈ Ioc N U, ∑ _j ∈ Ico 1 t, C * (1 / (p:ℝ)^2) :=
        sum_le_sum fun p hp => sum_le_sum (bound p hp)
      _ = ((t-1:ℕ):ℝ) * C * ∑ p ∈ Ioc N U, 1 / (p:ℝ)^2 := by
        simp only [sum_const, nsmul_eq_mul, Nat.card_Ico, mul_assoc, mul_sum]
      _ ≤ (32 * (N:ℝ)) * C * (1 / (N:ℝ)) := by
        gcongr
        · exact_mod_cast ((Nat.sub_le t 1).trans ht)
        · exact tail N U (by omega)
      _ = _ := by unfold C; rw [pow_succ]; field_simp


theorem sieve_count (r X t : ℕ) (hr : 1 ≤ r) (ht : 16*(40+r) ≤ t)
    (hx : ((t^(r+1))^2)^r ≤ X) :
    (((A (X:ℝ)).filter fun n => gap n = t).card : ℝ) ≤ (2 * 1024^r + 2) * X / (t:ℝ)^r := by
  let N := t/16
  let U := t^(r+1)
  have hn : 40 ≤ N := by unfold N; omega
  have hnr : r ≤ N := by unfold N; omega
  have htn : t ≤ 32*N := by unfold N; omega
  have hnt : 16*N ≤ t := by unfold N; omega
  have htU : t ≤ U := Nat.le_self_pow (by omega) _
  have hu : 0 < U := by omega
  have htX : t ≤ X := htU.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) U).trans
    ((Nat.le_self_pow (by omega : r ≠ 0) _).trans hx))
  let G := ((A (X:ℝ)).filter fun n => gap n = t)
  let S := G.image s
  have card : S.card = G.card := card_image_of_injective G (Nat.nth_injective Nat.squarefree_infinite)
  let B := (Ioc 0 (X+t)).filter (fun a => ∃ d : ℕ, U < d ∧ d^2 ∣ a)
  let F := S.filter (fun a => ∀ j : ℕ, 0 < j → j < t → a+j ∉ B)
  have bs : ∀ a ∈ S, a ≤ X ∧ ∀ j : ℕ, 0 < j → j < t → ¬ Squarefree (a+j) := by
    intro a ha
    obtain ⟨n,hg,rfl⟩ := mem_image.mp ha
    obtain ⟨hn,hg⟩ := mem_filter.mp hg
    have h1 := (mem_Icc.mp (mem_preimage.mp hn)).2
    rw [Nat.floor_natCast] at h1
    exact ⟨h1, fun j hj hjt => by
      have h := (start_iff (n:=n) (by omega : 0 < t)).mpr hg
      have hp := Nat.pos_of_ne_zero (point n).ne_zero
      simpa [Nat.sub_add_cancel hp] using h.2.2 j hj hjt⟩
  have small : (F.card:ℝ) ≤ 2 * X * (32 / (N:ℝ))^r := by
    simpa only [Nat.cast_one,div_one] using recurse N t U X hn htn (by omega) r 1
      (by decide) (by simpa [U]) F (fun a ha => (bs a (mem_filter.mp ha).1).1)
      (fun a _ b _ => Nat.modEq_one) (by
        intro a ha
        obtain ⟨hmem,hgood⟩ := mem_filter.mp ha
        obtain ⟨hb,hgap⟩ := bs a hmem
        apply many_marks N t U r a hn hnr hnt htn hgap
        intro j hj hjt d hd
        by_contra! h
        exact hgood j hj hjt (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,d,h,hd⟩))
  let E := fun j => B.image (fun b => b-j)
  have sub : S ⊆ F ∪ (range t).biUnion E := by
    intro a ha
    by_cases hg : ∀ j : ℕ, 0 < j → j < t → a+j ∉ B
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨ha,hg⟩))
    push Not at hg
    obtain ⟨j,hj,hjt,hh⟩ := hg
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨j,mem_range.mpr hjt,
      mem_image.mpr ⟨a+j,hh,Nat.add_sub_cancel _ _⟩⟩))
  have total : G.card ≤ F.card + t * B.card := by
    rw [← card]
    have h := card_biUnion_le_card_mul (range t) E B.card (fun _ _ => card_image_le)
    rw [card_range] at h
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left h _))
  have hp : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsmall : 32 / (N:ℝ) ≤ 1024 / (t:ℝ) := by
    rw [div_le_div_iff₀ hn' hp]
    linarith [show (t:ℝ) ≤ 32*N by exact_mod_cast htn]
  have hbig : (B.card:ℝ) ≤ 2 * X / ((t:ℝ)^(r+1)) := by
    have hh : (B.card:ℝ) ≤ ((X+t:ℕ):ℝ) / U := tail_bound _ _ hu
    unfold U at hh
    push_cast at hh
    apply hh.trans
    gcongr
    linarith [show (t:ℝ) ≤ X by exact_mod_cast htX]
  calc
    _ ≤ (F.card:ℝ) + t * (B.card:ℝ) := by exact_mod_cast total
    _ ≤ 2 * X * (1024 / (t:ℝ))^r + t * (2 * X / ((t:ℝ)^(r+1))) :=
      add_le_add (small.trans (by gcongr)) (mul_le_mul_of_nonneg_left hbig hp.le)
    _ = _ := by rw [pow_succ,div_pow]; field_simp

#print axioms sieve_count
end Erdos145
