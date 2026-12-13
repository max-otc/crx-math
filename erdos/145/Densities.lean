module

public import Moments

@[expose] public section

namespace Erdos145
open Finset Filter
open scoped Topology Classical

noncomputable section

def starts (P : ℕ → Prop) (t a : ℕ) : Prop :=
  P (a+1) ∧ P (a+1+t) ∧ ∀ j : ℕ, 0 < j → j < t → ¬ P (a+1+j)

def rough (D a : ℕ) : Prop := ∀ d : ℕ, 2 ≤ d → d ≤ D → ¬d^2 ∣ a

lemma point (n : ℕ) : Squarefree (s n) :=
  Nat.nth_mem_of_infinite Nat.squarefree_infinite n

lemma start_iff {n t : ℕ} (ht : 0 < t) :
    starts Squarefree t (s n - 1) ↔ gap n = t := by
  have hs : StrictMono s := Nat.nth_strictMono Nat.squarefree_infinite
  have hn := Nat.pos_of_ne_zero (point n).ne_zero
  have hn' : s n < s (n+1) := hs (Nat.lt_succ_self n)
  unfold starts gap
  rw [Nat.sub_add_cancel hn]
  constructor
  · rintro ⟨_, hp, h⟩
    have hle : s (n+1) ≤ s n + t :=
      (Nat.isLeast_nth_of_infinite Nat.squarefree_infinite (n+1)).2
        ⟨hp, fun k hk => (hs.monotone (Nat.le_of_lt_succ hk)).trans_lt (by omega)⟩
    by_contra hne
    exact h (s (n+1)-s n) (by omega) (by omega)
      (by rw [Nat.add_sub_of_le hn'.le]; exact point _)
  · intro h
    refine ⟨point _, ?_, ?_⟩
    · rw [show s n + t = s (n+1) by omega]
      exact point _
    · intro j hj hjt hp
      obtain ⟨k, hk⟩ := Nat.subset_range_nth (p := Squarefree) (a := s n + j) hp
      change s k = s n + j at hk
      have hnk := hs.lt_iff_lt.mp (show s n < s k by omega)
      have := hs.monotone (show n+1 ≤ k by omega)
      omega

theorem frequency_count (x : ℝ) {t : ℕ} (ht : 0 < t) :
    frequency x t = (Nat.count (starts Squarefree t) ⌊x⌋₊ : ℝ) / x := by
  unfold frequency
  rw [one_div, mul_comm, ← div_eq_mul_inv, Nat.count_eq_card_filter_range]
  congr 2
  apply card_bij (fun n _ => s n - 1)
  · intro n hn
    obtain ⟨ha, he⟩ := mem_filter.mp hn
    have hx := (mem_Icc.mp (mem_preimage.mp ha)).2
    have hp := Nat.pos_of_ne_zero (point n).ne_zero
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), (start_iff ht).mpr he⟩
  · intro n _ m _ he
    have h1 := Nat.pos_of_ne_zero (point n).ne_zero
    have h2 := Nat.pos_of_ne_zero (point m).ne_zero
    exact (Nat.nth_injective Nat.squarefree_infinite) (show s n = s m by omega)
  · intro a ha
    obtain ⟨hb, hs⟩ := mem_filter.mp ha
    obtain ⟨n, hn⟩ := Nat.subset_range_nth (p := Squarefree) (a := a+1) hs.1
    change s n = a+1 at hn
    have he : s n - 1 = a := by omega
    refine ⟨n, mem_filter.mpr ⟨mem_preimage.mpr (mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩),
      (start_iff ht).mp (by rwa [he])⟩, he⟩
    exact hn.trans_le (mem_range.mp hb)

lemma periodic (D t : ℕ) :
    Function.Periodic (starts (rough D) t) ((Nat.factorial D)^2) := by
  let M := (Nat.factorial D)^2
  have hr (a : ℕ) : rough D (a+M) ↔ rough D a := by
    unfold rough
    refine forall_congr' (fun d => forall_congr' (fun hd => forall_congr' (fun hd' => ?_)))
    exact not_congr (Nat.dvd_add_left (pow_dvd_pow_of_dvd
      (Nat.dvd_factorial (by omega : 0 < d) hd') 2))
  intro a
  apply propext
  change starts _ _ (a+M) ↔ _
  simp only [starts, add_right_comm a M 1, add_right_comm (a+1) M, hr]

lemma periodic_error (P : ℕ → Prop) [DecidablePred P] {M : ℕ}
    (hM : 0 < M) (hp : Function.Periodic P M) (n : ℕ) :
    |(Nat.count P n : ℝ) - (Nat.count P M : ℝ) / M * n| ≤ M := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hm : 0 < (M : ℝ) := by positivity
    have ha : (Nat.count P M : ℝ) ≤ M := Nat.cast_le.mpr (Nat.count_le _)
    by_cases hn : n < M
    · have hn' : (n : ℝ) < M := Nat.cast_lt.mpr hn
      have h1 : (Nat.count P n : ℝ) ≤ n := Nat.cast_le.mpr (Nat.count_le _)
      have h2 := mul_le_mul_of_nonneg_right (div_le_one_of_le₀ ha hm.le) (Nat.cast_nonneg n)
      exact abs_sub_le_iff.mpr ⟨by linarith [show 0 ≤ (Nat.count P M : ℝ) / M * n by positivity],
        by linarith [Nat.cast_nonneg (α := ℝ) (Nat.count P n)]⟩
    · have he : Nat.count P n = Nat.count P (n-M) + Nat.count P M := by
        calc
          _ = Nat.count P (n-M+M) := by rw [Nat.sub_add_cancel (by omega)]
          _ = _ := by
            rw [Nat.count_add', Nat.count_eq_card_filter_range (fun k => P (k+M)),
              Nat.count_eq_card_filter_range P (n-M)]
            simp only [hp _]
      rw [he, Nat.cast_add]
      have eq : (Nat.count P (n-M) : ℝ) + Nat.count P M - (Nat.count P M : ℝ) / M * n =
          (Nat.count P (n-M) : ℝ) - (Nat.count P M : ℝ) / M * (↑(n-M) : ℝ) := by
        rw [Nat.cast_sub (by omega : M ≤ n)]
        field_simp
        ring
      rw [eq]
      exact ih _ (by omega)
def bad (D L : ℕ) : Finset ℕ :=
  (Ioc D L).biUnion fun d => (range L).filter (fun a => d^2 ∣ a+1)

lemma tail_squares {D L : ℕ} (hD : 0 < D) (hL : D ≤ L) :
    ((bad D L).card : ℝ) ≤ L / (D : ℝ) := by
  let f (d : ℕ) := (range L).filter (fun a => d^2 ∣ a+1)
  have aux (m : ℕ) (hm : D ≤ m) :
      (∑ d ∈ Ioc D m, ((f d).card : ℝ)) ≤ L / (D : ℝ) - L / (m : ℝ) := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have he : Ioc D (m+1) = insert (m+1) (Ioc D m) := by
        ext i
        simp only [mem_Ioc, mem_insert]
        omega
      have hmp : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have h : ((f (m+1)).card : ℝ) ≤ L / (m : ℝ) - L / ((m+1 : ℕ) : ℝ) := by
        unfold f
        rw [Nat.card_multiples]
        refine Nat.cast_div_le.trans ?_
        push_cast
        field_simp
        nlinarith
      rw [he, sum_insert (by simp)]
      linarith
  have hc : (bad D L).card ≤ ∑ d ∈ Ioc D L, (f d).card := card_biUnion_le
  have hr := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_sum] at hr
  exact (hr.trans (aux L hL)).trans (sub_le_self _ (by positivity))

lemma rough_iff {D L a : ℕ} (ha : a < L) (h : a ∉ bad D L) :
    rough D (a+1) ↔ Squarefree (a+1) := by
  constructor
  · intro hr
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hd
    rw [← pow_two] at hd
    have hdp : D < p := lt_of_not_ge (fun hle => hr p hp.two_le hle hd)
    have hpl : p ≤ L :=
      (Nat.le_of_dvd (Nat.succ_pos a) ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hd)).trans ha
    exact h (mem_biUnion.mpr ⟨p, mem_Ioc.mpr ⟨hdp, hpl⟩,
      mem_filter.mpr ⟨mem_range.mpr ha, hd⟩⟩)
  · intro hs d hd _ hdiv
    rw [pow_two] at hdiv
    have := Nat.isUnit_iff.mp (hs d hdiv)
    omega

lemma count_difference (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (n : ℕ) (S : Finset ℕ) (h : ∀ a < n, a ∉ S → (P a ↔ Q a)) :
    |(Nat.count P n : ℝ) - Nat.count Q n| ≤ S.card := by
  have aux (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
      (h : ∀ a < n, a ∉ S → (P a → Q a)) :
      (Nat.count P n : ℝ) ≤ Nat.count Q n + (S.card : ℝ) := by
    have hs : (range n).filter P ⊆ (range n).filter Q ∪ S := by
      intro a ha
      obtain ⟨han, hpa⟩ := mem_filter.mp ha
      by_cases hm : a ∈ S
      · exact mem_union_right _ hm
      exact mem_union_left _ (mem_filter.mpr ⟨han, h _ (mem_range.mp han) hm hpa⟩)
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  exact abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add'.mpr (aux P Q (fun a ha hs => (h a ha hs).mp)),
      sub_le_iff_le_add'.mpr (aux Q P (fun a ha hs => (h a ha hs).mpr))⟩

theorem tail_bound (U X : ℕ) (hU : 0 < U) :
    (((Ioc 0 X).filter (fun a => ∃ d : ℕ, U < d ∧ d^2 ∣ a)).card : ℝ) ≤ (X : ℝ) / U := by
  have hf : (((Ioc 0 X).filter (fun a => ∃ d : ℕ, U < d ∧ d^2 ∣ a)).card : ℝ)
      ≤ (bad U X).card := by
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun a => a-1)
    · intro a ha
      obtain ⟨hb, d, hu, hd⟩ := mem_filter.mp ha
      obtain ⟨ha', hx⟩ := mem_Ioc.mp hb
      have hdX : d ≤ X :=
        (Nat.le_of_dvd ha' ((dvd_pow_self d (by decide : 2 ≠ 0)).trans hd)).trans hx
      exact mem_biUnion.mpr ⟨d, mem_Ioc.mpr ⟨hu, hdX⟩,
        mem_filter.mpr ⟨mem_range.mpr (show a-1 < X by omega), by dsimp; rwa [Nat.sub_add_cancel ha']⟩⟩
    · intro a ha b hb he
      have ha' := (mem_Ioc.mp (mem_filter.mp ha).1).1
      have hb' := (mem_Ioc.mp (mem_filter.mp hb).1).1
      dsimp at he
      omega
  refine hf.trans ?_
  by_cases h : U ≤ X
  · exact tail_squares hU h
  rw [bad, Ioc_eq_empty_of_le (le_of_not_ge h), biUnion_empty, card_empty, Nat.cast_zero]
  positivity

#print axioms tail_bound
end
end Erdos145
