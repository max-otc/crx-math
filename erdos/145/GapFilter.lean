module

public import Moments

@[expose] public section

namespace Erdos145
open Finset
open scoped Classical
private def multiples (y H d : ℕ) : Finset ℕ :=
  (Ioc y (y+H)).filter (fun m => d^2 ∣ m)

private lemma count_multiples (y H d : ℕ) (hd : 0 < d) :
    ((multiples y H d).card : ℚ) ≤ H / (d : ℚ)^2 + 1 := by
  have h := Nat.Ioc_filter_modEq_card y (y+H) (show 0 < d^2 by positivity) 0
  simp only [Nat.modEq_zero_iff_dvd, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_pow] at h
  have hc := congrArg (fun a : ℤ => (a : ℚ)) h
  simp only [Int.cast_natCast, Int.cast_max, Int.cast_sub, Int.cast_zero] at hc
  unfold multiples
  rw [hc]
  apply max_le _ (by positivity)
  refine (sub_le_sub (Int.floor_le _) (sub_le_iff_le_add.mpr (Int.lt_floor_add_one _).le)).trans ?_
  rw [add_div]
  exact le_of_eq (by ring)

private lemma small_sieve (y H N : ℕ) (hN : 2 ≤ N) :
    (((Icc 2 N).biUnion (multiples y H)).card : ℚ) ≤ 3 * H / 4 + N - H / (N : ℚ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Icc_self, singleton_biUnion]
    have h := count_multiples y H 2 (by decide)
    norm_num at h ⊢
    linarith
  | succ N hN ih =>
    have he : Icc 2 (N+1) = insert (N+1) (Icc 2 N) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [he, biUnion_insert]
    have hh : (H : ℚ) / (N+1 : ℚ)^2 ≤ H / (N : ℚ) - H / (N+1 : ℚ) := by
      have hn : 0 < (N : ℚ) := by exact_mod_cast (show 0 < N by omega)
      field_simp
      nlinarith
    refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
    rw [Nat.cast_add, Nat.cast_succ]
    have h := count_multiples y H (N+1) (by omega)
    rw [Nat.cast_succ] at h
    linarith only [h, hh, ih]

theorem many_marks (N t U r a : ℕ) (hn : 40 ≤ N) (hr : r ≤ N)
    (ht : 16*N ≤ t) (hs : t ≤ 32*N)
    (hgap : ∀ j : ℕ, 0 < j → j < t → ¬ Squarefree (a+j))
    (hbig : ∀ j : ℕ, 0 < j → j < t → ∀ d : ℕ, d^2 ∣ a+j → d ≤ U) :
    N+r ≤ ((Finset.Ico 1 t).filter (fun j => ∃ p ∈ Finset.Ioc N U,
      Nat.Prime p ∧ Nat.Coprime 1 p ∧ p^2 ∣ a+j)).card := by
  let T := (Ico 1 t).filter (fun j => ∃ p ∈ Ioc N U,
    Nat.Prime p ∧ Nat.Coprime 1 p ∧ p^2 ∣ a+j)
  have sub : Ioc a (a+(t-1)) ⊆
      ((Icc 2 N).biUnion (multiples a (t-1))) ∪ T.image (fun j => a+j) := by
    intro m hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
    let j := m-a
    have hj : 0 < j := by unfold j; omega
    have hjt : j < t := by unfold j; omega
    have he : a+j = m := by unfold j; omega
    have h := hgap j hj hjt
    rw [Nat.squarefree_iff_prime_squarefree] at h
    push Not at h
    obtain ⟨p,hp,hd⟩ := h
    rw [← pow_two] at hd
    by_cases hpn : p ≤ N
    · exact mem_union.mpr <| Or.inl <| mem_biUnion.mpr
        ⟨p, mem_Icc.mpr ⟨hp.two_le,hpn⟩,mem_filter.mpr ⟨hm,he ▸ hd⟩⟩
    exact mem_union.mpr <| Or.inr <| mem_image.mpr ⟨j,
      mem_filter.mpr ⟨mem_Ico.mpr ⟨hj,hjt⟩,p,mem_Ioc.mpr ⟨by omega,hbig j hj hjt p hd⟩,
        hp,by simp,hd⟩,he⟩
  have hcard := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  rw [Nat.card_Ioc, Nat.add_sub_cancel_left] at hcard
  have hrat := Nat.cast_le (α := ℚ) |>.mpr hcard
  rw [Nat.cast_add] at hrat
  have hh := small_sieve a (t-1) N (by omega)
  have hz : 0 ≤ ((t-1 : ℕ) : ℚ) / (N : ℚ) := by positivity
  have hlen : 8*N+4*r ≤ t-1 := by omega
  have hlen' : 8*(N : ℚ)+4*r ≤ ((t-1 : ℕ) : ℚ) := by exact_mod_cast hlen
  change N+r ≤ T.card
  apply (Nat.cast_le (α := ℚ)).mp
  rw [Nat.cast_add]
  linarith only [hrat,hh,hz,hlen']

#print axioms many_marks
end Erdos145
