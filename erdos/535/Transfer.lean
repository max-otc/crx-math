module

public import Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-
Erdős Problem 535 (strong sunflower variant, main conjecture, and r = 3 case)
derived from the fixed-base Erdős–Rado sunflower theorem in openai/math (0a7d702).

Adapted definitions from google-deepmind/formal-conjectures (80b5e12),
FormalConjectures/ErdosProblems/535.lean (Apache-2.0,
Copyright 2026 The Formal Conjectures Authors).
-/

@[expose] public section

open ArithmeticFunction
open Filter Real
open scoped omega Omega

namespace Erdos535

open scoped Classical in
/-- Exact signature of `OAI.Combinatorics.Sunflower.erdosRadoSunflower` (universe `0`). -/
def FixedBase : Prop :=
  ∀ (r : ℕ), 3 ≤ r →
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ) (α : Type) (F : Finset (Finset α)),
      (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset α,
        ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K

/-! ### Part 1: Sunflower encoding for `sunflower_strong` -/

private inductive Label : Type
  | pres (p : ℕ)
  | exp (p : ℕ) (i : ℕ) (stop : Bool)
  | pad (a : ℕ) (j : ℕ)
  deriving DecidableEq

private def presSet (a : ℕ) : Finset Label :=
  a.primeFactors.image Label.pres

private def expSet (a : ℕ) : Finset Label :=
  a.primeFactors.biUnion fun p =>
    (Finset.range (a.factorization p)).image fun i =>
      Label.exp p i (decide (i + 1 = a.factorization p))

private def padSet (k a : ℕ) : Finset Label :=
  (Finset.range (k - a.primeFactors.card)).image (Label.pad a)

private def code (k a : ℕ) : Finset Label :=
  presSet a ∪ expSet a ∪ padSet k a

private lemma mem_presSet {a p : ℕ} :
    Label.pres p ∈ presSet a ↔ p ∈ a.primeFactors := by
  simp [presSet]

private lemma mem_expSet {a p i : ℕ} {b : Bool} :
    Label.exp p i b ∈ expSet a ↔
      p ∈ a.primeFactors ∧ i < a.factorization p ∧ b = decide (i + 1 = a.factorization p) := by
  simp only [expSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨p', hp', i', hi', h⟩
    cases h
    exact ⟨hp', hi', rfl⟩
  · rintro ⟨hp, hi, rfl⟩
    exact ⟨p, hp, i, hi, rfl⟩

private lemma mem_code_pres {k a p : ℕ} :
    Label.pres p ∈ code k a ↔ p ∈ a.primeFactors := by
  simp [code, presSet, expSet, padSet]

private lemma mem_code_exp {k a p i : ℕ} {b : Bool} :
    Label.exp p i b ∈ code k a ↔
      p ∈ a.primeFactors ∧ i < a.factorization p ∧ b = decide (i + 1 = a.factorization p) := by
  have h1 : Label.exp p i b ∉ presSet a := by simp [presSet]
  have h2 : Label.exp p i b ∉ padSet k a := by simp [padSet]
  simp only [code, Finset.mem_union, h1, h2, false_or, or_false]
  exact mem_expSet

private lemma bigOmega_eq_sum_primeFactors (a : ℕ) :
    Ω a = ∑ p ∈ a.primeFactors, a.factorization p := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

private lemma primeFactors_card_le_bigOmega (a : ℕ) :
    a.primeFactors.card ≤ Ω a := by
  have h1 : a.primeFactors.card = ∑ _p ∈ a.primeFactors, 1 := by simp
  rw [bigOmega_eq_sum_primeFactors, h1]
  refine Finset.sum_le_sum fun p hp => ?_
  have hne : a.factorization p ≠ 0 := by
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp
  omega

private lemma card_code {k a : ℕ} (hk : Ω a = k) : (code k a).card = 2 * k := by
  have hdisj1 : Disjoint (presSet a) (expSet a) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [presSet, Finset.mem_image] at hx
    rcases hx with ⟨p, _, rfl⟩
    simp [expSet] at hy
  have hdisj2 : Disjoint (presSet a ∪ expSet a) (padSet k a) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [padSet, Finset.mem_image] at hy
    rcases hy with ⟨j, _, rfl⟩
    simp [presSet, expSet] at hx
  have hpres : (presSet a).card = a.primeFactors.card :=
    Finset.card_image_of_injective _ (fun _ _ h => Label.pres.inj h)
  have hexp : (expSet a).card = k := by
    rw [expSet, Finset.card_biUnion]
    · have hinner : ∀ p ∈ a.primeFactors,
          ((Finset.range (a.factorization p)).image fun i =>
            Label.exp p i (decide (i + 1 = a.factorization p))).card = a.factorization p := by
        intro p _
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Label.exp.inj h).2.1),
          Finset.card_range]
      rw [Finset.sum_congr rfl hinner, ← bigOmega_eq_sum_primeFactors, hk]
    · intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Finset.mem_image] at hx hy
      rcases hx with ⟨i₁, _, rfl⟩
      rcases hy with ⟨i₂, _, h⟩
      exact hne (Label.exp.inj h).1.symm
  have hpad : (padSet k a).card = k - a.primeFactors.card := by
    rw [padSet, Finset.card_image_of_injective _ (fun _ _ h => (Label.pad.inj h).2),
      Finset.card_range]
  have hle : a.primeFactors.card ≤ k := hk ▸ primeFactors_card_le_bigOmega a
  rw [code, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    hpres, hexp, hpad]
  omega

private lemma code_injOn {k a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : code k a = code k b) :
    a = b := by
  apply Nat.factorization_inj (by omega : a ≠ 0) (by omega : b ≠ 0)
  ext p
  by_cases hpa : p ∈ a.primeFactors
  · have he : 0 < a.factorization p := by
      have hne : a.factorization p ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]
        exact hpa
      omega
    have hmem : Label.exp p (a.factorization p - 1) true ∈ code k a := by
      rw [mem_code_exp]
      exact ⟨hpa, by omega, by simp [Nat.sub_add_cancel he]⟩
    rw [h, mem_code_exp] at hmem
    have heq : a.factorization p - 1 + 1 = b.factorization p := by
      simpa using hmem.2.2.symm
    omega
  · have hpb : p ∉ b.primeFactors := by
      intro hpb
      have hmem : Label.pres p ∈ code k b := mem_code_pres.mpr hpb
      rw [← h, mem_code_pres] at hmem
      exact hpa hmem
    have ha0 : a.factorization p = 0 := by
      by_contra hne
      exact hpa (Nat.support_factorization a ▸ Finsupp.mem_support_iff.mpr hne)
    have hb0 : b.factorization p = 0 := by
      by_contra hne
      exact hpb (Nat.support_factorization b ▸ Finsupp.mem_support_iff.mpr hne)
    rw [ha0, hb0]

private lemma sunflower_gives_constant_gcd {r k : ℕ} (hr : 3 ≤ r) {S : Finset ℕ}
    (hcard : S.card = r) (hpos : ∀ a ∈ S, 1 ≤ a) {K : Finset Label}
    (hsf : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → code k a ∩ code k b = K) :
    ∃ d, 0 < d ∧ (S : Set ℕ).Pairwise (fun a b => Nat.gcd a b = d) ∧
      ∀ a ∈ S, ∃ b, a = d * b ∧ Nat.gcd b d = 1 := by
  have hK_sub : ∀ c ∈ S, K ⊆ code k c := by
    intro c hc
    obtain ⟨c', hc', hne⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) c
    rw [← hsf c hc c' hc' hne.symm]
    exact Finset.inter_subset_left
  have hprime_all : ∀ {a b p}, a ∈ S → b ∈ S → a ≠ b →
      p ∈ a.primeFactors → p ∈ b.primeFactors → ∀ c ∈ S, p ∈ c.primeFactors := by
    intro a b p ha hb hab hpa hpb c hc
    have hK : Label.pres p ∈ K := by
      rw [← hsf a ha b hb hab, Finset.mem_inter]
      exact ⟨mem_code_pres.mpr hpa, mem_code_pres.mpr hpb⟩
    exact mem_code_pres.mp (hK_sub c hc hK)
  have hexp_eq : ∀ {a b p}, a ∈ S → b ∈ S → a ≠ b →
      p ∈ a.primeFactors → p ∈ b.primeFactors → ∀ c ∈ S, c.factorization p = a.factorization p := by
    intro a b p ha hb hab hpa hpb
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨c₀, hc₀, hmin⟩ := Finset.exists_min_image S (fun c => c.factorization p) hS_ne
    set m := c₀.factorization p
    have hm_pos : 0 < m := by
      have hc₀p : p ∈ c₀.primeFactors := hprime_all ha hb hab hpa hpb c₀ hc₀
      have hne : c₀.factorization p ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]
        exact hc₀p
      omega
    have hall_m : ∀ c ∈ S, c.factorization p = m := by
      intro c₁ hc₁
      by_contra hne_m
      have hm_lt : m < c₁.factorization p := lt_of_le_of_ne (hmin c₁ hc₁) (Ne.symm hne_m)
      have hc₁_ne : c₁ ≠ c₀ := fun h => hne_m (h ▸ rfl)
      have hpair_lt : ({c₀, c₁} : Finset ℕ).card < S.card := by
        have hle : ({c₀, c₁} : Finset ℕ).card ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨c₂, hc₂, hc₂_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hpair_lt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc₂_not
      have hc₂p : p ∈ c₂.primeFactors := hprime_all ha hb hab hpa hpb c₂ hc₂
      have hc₁p : p ∈ c₁.primeFactors := hprime_all ha hb hab hpa hpb c₁ hc₁
      have hc₀p : p ∈ c₀.primeFactors := hprime_all ha hb hab hpa hpb c₀ hc₀
      have hc₂_ge : m ≤ c₂.factorization p := hmin c₂ hc₂
      by_cases hc₂_eq : c₂.factorization p = m
      · have hmem0 : Label.exp p (m - 1) true ∈ code k c₀ := by
          rw [mem_code_exp]
          exact ⟨hc₀p, by omega, by simp [Nat.sub_add_cancel hm_pos, m]⟩
        have hmem2 : Label.exp p (m - 1) true ∈ code k c₂ := by
          rw [mem_code_exp]
          exact ⟨hc₂p, by omega, by simp [hc₂_eq, Nat.sub_add_cancel hm_pos]⟩
        have hmem1 : Label.exp p (m - 1) true ∈ code k c₁ := by
          apply hK_sub c₁ hc₁
          rw [← hsf c₀ hc₀ c₂ hc₂ (Ne.symm hc₂_not.1), Finset.mem_inter]
          exact ⟨hmem0, hmem2⟩
        rw [mem_code_exp] at hmem1
        have heq : m - 1 + 1 = c₁.factorization p := by simpa using hmem1.2.2.symm
        omega
      · have hc₂_gt : m < c₂.factorization p := lt_of_le_of_ne hc₂_ge (Ne.symm hc₂_eq)
        have hmem1 : Label.exp p (m - 1) false ∈ code k c₁ := by
          rw [mem_code_exp]
          refine ⟨hc₁p, by omega, ?_⟩
          simp [show m - 1 + 1 ≠ c₁.factorization p by omega]
        have hmem2 : Label.exp p (m - 1) false ∈ code k c₂ := by
          rw [mem_code_exp]
          refine ⟨hc₂p, by omega, ?_⟩
          simp [show m - 1 + 1 ≠ c₂.factorization p by omega]
        have hmem0 : Label.exp p (m - 1) false ∈ code k c₀ := by
          apply hK_sub c₀ hc₀
          rw [← hsf c₁ hc₁ c₂ hc₂ (Ne.symm hc₂_not.2), Finset.mem_inter]
          exact ⟨hmem1, hmem2⟩
        rw [mem_code_exp] at hmem0
        have hneq : m - 1 + 1 ≠ c₀.factorization p := by simpa using hmem0.2.2.symm
        omega
    intro c hc
    rw [hall_m c hc, hall_m a ha]
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨b₀, hb₀, hne₀⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) a₀
  have ha₀_ne : a₀ ≠ 0 := by have := hpos a₀ ha₀; omega
  have hb₀_ne : b₀ ≠ 0 := by have := hpos b₀ hb₀; omega
  set d := Nat.gcd a₀ b₀
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b₀ (hpos a₀ ha₀)
  have hd_ne : d ≠ 0 := by omega
  have hpair : (S : Set ℕ).Pairwise (fun x y => Nat.gcd x y = d) := by
    intro x hx y hy hxy
    have hx' : x ∈ S := hx
    have hy' : y ∈ S := hy
    have hx_ne : x ≠ 0 := by have := hpos x hx'; omega
    have hy_ne : y ≠ 0 := by have := hpos y hy'; omega
    have hg_ne : Nat.gcd x y ≠ 0 := Nat.gcd_ne_zero_left hx_ne
    apply Nat.factorization_inj hg_ne hd_ne
    ext p
    rw [Nat.factorization_gcd hx_ne hy_ne, Nat.factorization_gcd ha₀_ne hb₀_ne]
    simp only [Finsupp.inf_apply]
    by_cases hpa : p ∈ a₀.primeFactors ∧ p ∈ b₀.primeFactors
    · have h1 := hexp_eq ha₀ hb₀ hne₀.symm hpa.1 hpa.2 x hx'
      have h2 := hexp_eq ha₀ hb₀ hne₀.symm hpa.1 hpa.2 y hy'
      have h3 := hexp_eq ha₀ hb₀ hne₀.symm hpa.1 hpa.2 b₀ hb₀
      rw [h1, h2, h3]
    · have hmin0 : a₀.factorization p ⊓ b₀.factorization p = 0 := by
        rcases not_and_or.mp hpa with hna | hnb
        · have : a₀.factorization p = 0 := by
            by_contra hne
            exact hna (Nat.support_factorization a₀ ▸ Finsupp.mem_support_iff.mpr hne)
          simp [this]
        · have : b₀.factorization p = 0 := by
            by_contra hne
            exact hnb (Nat.support_factorization b₀ ▸ Finsupp.mem_support_iff.mpr hne)
          simp [this]
      rw [hmin0]
      by_cases hpx : p ∈ x.primeFactors ∧ p ∈ y.primeFactors
      · exfalso
        exact hpa ⟨hprime_all hx' hy' hxy hpx.1 hpx.2 a₀ ha₀,
          hprime_all hx' hy' hxy hpx.1 hpx.2 b₀ hb₀⟩
      · rcases not_and_or.mp hpx with hnx | hny
        · have : x.factorization p = 0 := by
            by_contra hne
            exact hnx (Nat.support_factorization x ▸ Finsupp.mem_support_iff.mpr hne)
          simp [this]
        · have : y.factorization p = 0 := by
            by_contra hne
            exact hny (Nat.support_factorization y ▸ Finsupp.mem_support_iff.mpr hne)
          simp [this]
  refine ⟨d, hd_pos, hpair, ?_⟩
  intro a ha
  obtain ⟨a', ha', ha_ne⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) a
  have hda : d ∣ a := by
    rw [← hpair ha ha' ha_ne.symm]
    exact Nat.gcd_dvd_left a a'
  refine ⟨a / d, (Nat.mul_div_cancel' hda).symm, ?_⟩
  by_contra hcop
  set p := (Nat.gcd (a / d) d).minFac
  have hp : p.Prime := Nat.minFac_prime hcop
  have hp_dvd : p ∣ Nat.gcd (a / d) d := Nat.minFac_dvd _
  have hp_b : p ∣ a / d := dvd_trans hp_dvd (Nat.gcd_dvd_left _ _)
  have hp_d : p ∣ d := dvd_trans hp_dvd (Nat.gcd_dvd_right _ _)
  have hpa₀ : p ∈ a₀.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hp_d (Nat.gcd_dvd_left _ _), ha₀_ne⟩
  have hpb₀ : p ∈ b₀.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hp_d (Nat.gcd_dvd_right _ _), hb₀_ne⟩
  have ha_eq : a.factorization p = a₀.factorization p :=
    hexp_eq ha₀ hb₀ hne₀.symm hpa₀ hpb₀ a ha
  have hb₀_eq : b₀.factorization p = a₀.factorization p :=
    hexp_eq ha₀ hb₀ hne₀.symm hpa₀ hpb₀ b₀ hb₀
  have hd_eq : d.factorization p = a₀.factorization p := by
    rw [Nat.factorization_gcd ha₀_ne hb₀_ne]
    simp [hb₀_eq]
  have hq_ne : a / d ≠ 0 := by
    intro h0
    have := (Nat.mul_div_cancel' hda).symm
    rw [h0, mul_zero] at this
    have := hpos a ha
    omega
  have hmul : a.factorization p = d.factorization p + (a / d).factorization p := by
    conv_lhs => rw [← Nat.mul_div_cancel' hda]
    rw [Nat.factorization_mul hd_ne hq_ne, Finsupp.add_apply]
  have hq_pos : 0 < (a / d).factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp hq_ne hp_b
  omega

/-- Transfer of `erdos_535.variants.sunflower_strong` from `FixedBase`. -/
theorem transfer_sunflower_strong (h : FixedBase) {r : ℕ} (hr : 3 ≤ r) :
    ∃ c_r > (0 : ℝ),
      ∀ k : ℕ, ∀ A : Finset ℕ,
        AllBigOmega k A →
        NoConstantPairwiseGcdCoprimeSubsets r A →
        (A.card : ℝ) ≤ c_r ^ k := by
  obtain ⟨C, hC_pos, hC⟩ := h r hr
  refine ⟨((C : ℝ) ^ 2), by positivity, fun k A hOmega hNo => ?_⟩
  have hcard : A.card ≤ C ^ (2 * k) := by
    by_contra hlt
    push Not at hlt
    let F : Finset (Finset Label) := A.image (code k)
    have hinj : Set.InjOn (code k) (A : Set ℕ) := fun a ha b hb hab =>
      code_injOn (hOmega a ha).1 (hOmega b hb).1 hab
    have hF_card : F.card = A.card := Finset.card_image_of_injOn hinj
    have hF_unif : ∀ X ∈ F, X.card = 2 * k := by
      intro X hX
      rcases Finset.mem_image.mp hX with ⟨a, ha, rfl⟩
      exact card_code (hOmega a ha).2
    obtain ⟨G, hGF, hG_card, K, hGK⟩ := hC (2 * k) Label F hF_unif (hF_card ▸ hlt)
    let S : Finset ℕ := A.filter fun a => code k a ∈ G
    have hSA : S ⊆ A := Finset.filter_subset _ _
    have hS_img : S.image (code k) = G := by
      ext X
      simp only [Finset.mem_image, S, Finset.mem_filter]
      constructor
      · rintro ⟨a, ⟨_, haG⟩, rfl⟩
        exact haG
      · intro hXG
        rcases Finset.mem_image.mp (hGF hXG) with ⟨a, ha, rfl⟩
        exact ⟨a, ⟨ha, hXG⟩, rfl⟩
    have hS_card : S.card = r := by
      have hinjS : Set.InjOn (code k) (S : Set ℕ) := hinj.mono (by exact_mod_cast hSA)
      rw [← Finset.card_image_of_injOn hinjS, hS_img, hG_card]
    have hsf : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → code k a ∩ code k b = K := by
      intro a ha b hb hab
      have haG : code k a ∈ G := (Finset.mem_filter.mp ha).2
      have hbG : code k b ∈ G := (Finset.mem_filter.mp hb).2
      have hne : code k a ≠ code k b := fun heq => hab (hinj (hSA ha) (hSA hb) heq)
      convert hGK _ haG _ hbG hne
    exact hNo S hSA hS_card
      (sunflower_gives_constant_gcd hr hS_card (fun a ha => (hOmega a (hSA ha)).1) hsf)
  calc
    (A.card : ℝ) ≤ ((C ^ (2 * k) : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = ((C : ℝ) ^ 2) ^ k := by rw [Nat.cast_pow, pow_mul]

/-! ### Part 2: Smooth/rough split for `erdos_535` and `first_open_case` -/

private def smoothPart (y a : ℕ) : ℕ :=
  ∏ p ∈ a.primeFactors.filter (· ≤ y), p ^ (a.factorization p)

private def roughPart (y a : ℕ) : ℕ :=
  ∏ p ∈ a.primeFactors.filter (fun p => ¬ p ≤ y), p ^ (a.factorization p)

private lemma smoothPart_pos (y a : ℕ) : 0 < smoothPart y a := by
  refine Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

private lemma roughPart_pos (y a : ℕ) : 0 < roughPart y a := by
  refine Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

private lemma smoothPart_mul_roughPart {y a : ℕ} (ha : a ≠ 0) :
    smoothPart y a * roughPart y a = a := by
  rw [smoothPart, roughPart, Finset.prod_filter_mul_prod_filter_not]
  have h := Nat.prod_factorization_pow_eq_self ha
  simpa [Finsupp.prod, Nat.support_factorization] using h

private lemma roughPart_le {y a : ℕ} (ha : a ≠ 0) : roughPart y a ≤ a := by
  calc
    roughPart y a = 1 * roughPart y a := (one_mul _).symm
    _ ≤ smoothPart y a * roughPart y a :=
      Nat.mul_le_mul_right _ (smoothPart_pos y a)
    _ = a := smoothPart_mul_roughPart ha

private lemma bigOmega_prod_prime_pow {s : Finset ℕ} {e : ℕ → ℕ}
    (hs : ∀ p ∈ s, p.Prime) :
    Ω (∏ p ∈ s, p ^ (e p)) = ∑ p ∈ s, e p := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons p s hps ih =>
    have hp : p.Prime := hs p (Finset.mem_cons_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_cons_of_mem hq)
    have hprod_ne : (∏ q ∈ s, q ^ (e q)) ≠ 0 :=
      (Finset.prod_pos fun q hq => pow_pos (hs' q hq).pos _).ne'
    rw [Finset.prod_cons, Finset.sum_cons,
      ArithmeticFunction.cardFactors_mul (pow_ne_zero _ hp.ne_zero) hprod_ne,
      ArithmeticFunction.cardFactors_apply_prime_pow hp, ih hs']

private lemma pow_bigOmega_roughPart_le {y a : ℕ} (ha : a ≠ 0) :
    (y + 1) ^ Ω (roughPart y a) ≤ a := by
  have hOm : Ω (roughPart y a) =
      ∑ p ∈ a.primeFactors.filter (fun p => ¬ p ≤ y), a.factorization p :=
    bigOmega_prod_prime_pow fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  rw [hOm, ← Finset.prod_pow_eq_pow_sum]
  calc
    ∏ p ∈ a.primeFactors.filter (fun p => ¬ p ≤ y), (y + 1) ^ a.factorization p
        ≤ ∏ p ∈ a.primeFactors.filter (fun p => ¬ p ≤ y), p ^ a.factorization p := by
      refine Finset.prod_le_prod fun p hp => ?_
      have hgt : ¬ p ≤ y := (Finset.mem_filter.mp hp).2
      exact Nat.pow_le_pow_left (by omega) _
    _ = roughPart y a := rfl
    _ ≤ a := roughPart_le ha

private lemma card_smoothPart_image_le {N y : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) :
    (A.image (smoothPart y)).card ≤ (Nat.log 2 N + 1) ^ y := by
  let enc : ℕ → (Fin y → Fin (Nat.log 2 N + 1)) := fun a i =>
    if hlt : a.factorization (i.1 + 1) < Nat.log 2 N + 1 then
      ⟨a.factorization (i.1 + 1), hlt⟩
    else
      ⟨0, Nat.succ_pos _⟩
  have henc_val : ∀ a ∈ A, ∀ i : Fin y, (enc a i).1 = a.factorization (i.1 + 1) := by
    intro a ha i
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hA ha)).1
    have haN : a ≤ N := (Finset.mem_Icc.mp (hA ha)).2
    have hlt : a.factorization (i.1 + 1) < Nat.log 2 N + 1 := by
      suffices hle : a.factorization (i.1 + 1) ≤ Nat.log 2 N by omega
      by_cases hp : (i.1 + 1).Prime
      · refine Nat.le_log_of_pow_le (by norm_num) ?_
        calc
          2 ^ a.factorization (i.1 + 1) ≤ (i.1 + 1) ^ a.factorization (i.1 + 1) :=
            Nat.pow_le_pow_left hp.two_le _
          _ ≤ a := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd a (i.1 + 1))
          _ ≤ N := haN
      · rw [Nat.factorization_eq_zero_of_not_prime a hp]
        exact Nat.zero_le _
    dsimp [enc]
    rw [dite_eq_left hlt]
  have hdet : ∀ a ∈ A, ∀ b ∈ A, enc a = enc b → smoothPart y a = smoothPart y b := by
    intro a ha b hb hEq
    have ha_ne : a ≠ 0 := by have := (Finset.mem_Icc.mp (hA ha)).1; omega
    have hb_ne : b ≠ 0 := by have := (Finset.mem_Icc.mp (hA hb)).1; omega
    have hfac : ∀ p, p ≤ y → a.factorization p = b.factorization p := by
      intro p hp
      cases p with
      | zero => simp
      | succ m =>
        have hm : m < y := by omega
        have := congrArg (fun g => (g ⟨m, hm⟩).1) hEq
        rwa [henc_val a ha ⟨m, hm⟩, henc_val b hb ⟨m, hm⟩] at this
    have hfilt : a.primeFactors.filter (· ≤ y) = b.primeFactors.filter (· ≤ y) := by
      ext p
      simp only [Finset.mem_filter, ← Nat.support_factorization, Finsupp.mem_support_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by rwa [← hfac p h2], h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rwa [hfac p h2], h2⟩
    rw [smoothPart, smoothPart, hfilt]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [hfac p (Finset.mem_filter.mp hp).2]
  have hcard : (A.image (smoothPart y)).card ≤ (A.image enc).card := by
    refine Finset.card_le_card_of_surjOn (fun g =>
      if h : ∃ a ∈ A, enc a = g then smoothPart y h.choose else 0) ?_
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
    refine ⟨enc a, Finset.mem_image_of_mem enc ha, ?_⟩
    have hex : ∃ x ∈ A, enc x = enc a := ⟨a, ha, rfl⟩
    simp only [dite_eq_left hex]
    exact hdet hex.choose hex.choose_spec.1 a ha hex.choose_spec.2
  calc
    (A.image (smoothPart y)).card ≤ (A.image enc).card := hcard
    _ ≤ Fintype.card (Fin y → Fin (Nat.log 2 N + 1)) := Finset.card_le_univ _
    _ = (Nat.log 2 N + 1) ^ y := by simp

private lemma log_two_ge_half : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at h
  linarith

private lemma sqrt_log_mul_log_le {L : ℝ} (hL : (50331648 : ℝ) ≤ L) :
    Real.sqrt L * Real.log (3 * L) ≤ L / Real.log L := by
  have hL_pos : 0 < L := by linarith
  have h3L_pos : 0 < 3 * L := by linarith
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  set s := Real.sqrt (Real.sqrt (Real.sqrt (3 * L)))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h3L_pos))
  have hs2 : s ^ 2 = Real.sqrt (Real.sqrt (3 * L)) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs4 : s ^ 4 = Real.sqrt (3 * L) := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
    _ = Real.sqrt (3 * L) := by rw [hs2, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hs8 : s ^ 8 = 3 * L := by
    calc s ^ 8 = (s ^ 4) ^ 2 := by ring
    _ = 3 * L := by rw [hs4, Real.sq_sqrt h3L_pos.le]
  have hlog3L : Real.log (3 * L) ≤ 8 * s := by
    rw [← hs8, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hs_pos
    push_cast
    linarith
  have hlogL : Real.log L ≤ 8 * s :=
    (Real.log_le_log hL_pos (by linarith)).trans hlog3L
  have hprod : Real.log (3 * L) * Real.log L ≤ 64 * s ^ 2 := by
    have hlog3L_nn : 0 ≤ Real.log (3 * L) := Real.log_nonneg (by linarith)
    nlinarith
  have hstep1 : 4096 * Real.sqrt (3 * L) ≤ L := by
    have hsq : (4096 * Real.sqrt (3 * L)) ^ 2 ≤ L ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h3L_pos.le]
      nlinarith
    have hnn : 0 ≤ 4096 * Real.sqrt (3 * L) := by positivity
    nlinarith
  have hstep2 : 64 * s ^ 2 ≤ Real.sqrt L := by
    have hsq : (64 * s ^ 2) ^ 2 ≤ (Real.sqrt L) ^ 2 := by
      rw [Real.sq_sqrt hL_pos.le]
      calc (64 * s ^ 2) ^ 2 = 4096 * s ^ 4 := by ring
      _ = 4096 * Real.sqrt (3 * L) := by rw [hs4]
      _ ≤ L := hstep1
    have hnn1 : 0 ≤ 64 * s ^ 2 := by positivity
    have hnn2 : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
    nlinarith
  have hkey : Real.log (3 * L) * Real.log L ≤ Real.sqrt L := hprod.trans hstep2
  rw [le_div_iff₀ hlogL_pos]
  calc
    Real.sqrt L * Real.log (3 * L) * Real.log L
        = Real.sqrt L * (Real.log (3 * L) * Real.log L) := by ring
    _ ≤ Real.sqrt L * Real.sqrt L :=
        mul_le_mul_of_nonneg_left hkey (Real.sqrt_nonneg L)
    _ = L := Real.mul_self_sqrt hL_pos.le

/-- Transfer of `erdos_535` from `FixedBase`. -/
theorem transfer_erdos_535 (h : FixedBase) :
    ∀ r ≥ 3, ∃ c > (0 : ℝ),
      ∀ᶠ (N : ℕ) in atTop,
        (f r N : ℝ) ≤ (N : ℝ) ^ (c / log (log (N : ℝ))) := by
  intro r hr
  obtain ⟨c_r, hc_r_pos, hstrong⟩ := transfer_sunflower_strong h hr
  set C_r : ℝ := max c_r 2
  have hCr_ge2 : (2 : ℝ) ≤ C_r := le_max_right _ _
  have hCr_ge_cr : c_r ≤ C_r := le_max_left _ _
  have hCr_pos : 0 < C_r := by linarith
  have hlogCr_pos : 0 < Real.log C_r := Real.log_pos (by linarith)
  refine ⟨1 + 3 * Real.log C_r, by positivity, ?_⟩
  have hev : ∀ᶠ (N : ℕ) in atTop, (50331648 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 50331648
  filter_upwards [hev] with N hL
  set L : ℝ := Real.log (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    by_contra hle
    have hN0 : N = 0 := by
      have : (N : ℝ) ≤ 0 := not_lt.mp hle
      exact_mod_cast le_antisymm this (Nat.cast_nonneg N)
    have hL0 : L = 0 := by simp [L, hN0]
    linarith
  have hL_pos : 0 < L := by linarith
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  -- `f r N` is attained by some valid `A ⊆ Finset.Icc 1 N`.
  let Sset : Set ℕ := {k : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
    (∀ S ⊆ A, S.card = r →
      ¬ (∃ d, (S : Set ℕ).Pairwise fun a b => Nat.gcd a b = d)) ∧
    A.card = k}
  have hS_ne : Sset.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, Finset.card_empty⟩
    intro S hS hcard
    have : S = ∅ := Finset.subset_empty.mp hS
    rw [this, Finset.card_empty] at hcard
    omega
  have hS_bdd : BddAbove Sset := by
    refine ⟨N, ?_⟩
    rintro k ⟨A, hA, _, rfl⟩
    calc A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hA
    _ = N := by simp
  have hf_mem : f r N ∈ Sset := Nat.sSup_mem hS_ne hS_bdd
  rcases hf_mem with ⟨A, hA_sub, hA_no, hA_card⟩
  rw [← hA_card]
  -- Smooth/rough split at `y = ⌊√L⌋₊`.
  set y : ℕ := ⌊Real.sqrt L⌋₊
  set K : ℕ := ⌊2 * L / Real.log L⌋₊
  -- Every `a ∈ A` has `Ω (roughPart y a) ≤ K`.
  have hK_bound : ∀ a ∈ A, Ω (roughPart y a) ≤ K := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hA_sub ha)).1
    have haN : a ≤ N := (Finset.mem_Icc.mp (hA_sub ha)).2
    have hpow : (y + 1) ^ Ω (roughPart y a) ≤ N :=
      (pow_bigOmega_roughPart_le (by omega)).trans haN
    have hpowR : ((y + 1 : ℕ) : ℝ) ^ Ω (roughPart y a) ≤ (N : ℝ) := by exact_mod_cast hpow
    have hsqrt_lt : Real.sqrt L < (y : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt L)
    have hy1_pos : (0 : ℝ) < (y : ℝ) + 1 := by linarith [Real.sqrt_nonneg L]
    have hlog_y : Real.log L / 2 ≤ Real.log ((y : ℝ) + 1) := by
      have h1 : Real.log (Real.sqrt L) ≤ Real.log ((y : ℝ) + 1) :=
        Real.log_le_log (Real.sqrt_pos.mpr hL_pos) hsqrt_lt.le
      rwa [Real.log_sqrt hL_pos.le] at h1
    have hlog_pow : (Ω (roughPart y a) : ℝ) * Real.log ((y : ℝ) + 1) ≤ L := by
      have h1 := Real.log_le_log (pow_pos hy1_pos _) (by simpa [Nat.cast_add, Nat.cast_one] using hpowR)
      rwa [Real.log_pow] at h1
    have hle_real : (Ω (roughPart y a) : ℝ) ≤ 2 * L / Real.log L := by
      rw [le_div_iff₀ hlogL_pos]
      have h1 : (Ω (roughPart y a) : ℝ) * (Real.log L / 2) ≤ L :=
        (mul_le_mul_of_nonneg_left hlog_y (Nat.cast_nonneg _)).trans hlog_pow
      linarith
    exact Nat.le_floor hle_real
  -- Fiber bound via `hstrong`.
  have hfiber : ∀ u : ℕ, ∀ k : ℕ,
      ((A.filter fun a => smoothPart y a = u ∧ Ω (roughPart y a) = k).card : ℝ) ≤ C_r ^ k := by
    intro u k
    let F := A.filter fun a => smoothPart y a = u ∧ Ω (roughPart y a) = k
    let B := F.image (roughPart y)
    have hinj : Set.InjOn (roughPart y) (F : Set ℕ) := by
      intro a ha b hb hab
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      have ha_ne : a ≠ 0 := by have := (Finset.mem_Icc.mp (hA_sub ha'.1)).1; omega
      have hb_ne : b ≠ 0 := by have := (Finset.mem_Icc.mp (hA_sub hb'.1)).1; omega
      rw [← smoothPart_mul_roughPart (y := y) ha_ne, ← smoothPart_mul_roughPart (y := y) hb_ne,
        ha'.2.1, hb'.2.1, hab]
    have hFB : F.card = B.card := (Finset.card_image_of_injOn hinj).symm
    have hBOmega : AllBigOmega k B := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
      exact ⟨roughPart_pos y a, (Finset.mem_filter.mp ha).2.2⟩
    have hBNo : NoConstantPairwiseGcdCoprimeSubsets r B := by
      intro T hTB hTcard hEx
      rcases hEx with ⟨d, _, hTpair, _⟩
      have hu_pos : 0 < u := by
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
        rcases Finset.mem_image.mp (hTB hb) with ⟨a, ha, _⟩
        rw [← (Finset.mem_filter.mp ha).2.1]
        exact smoothPart_pos y a
      let S := T.image (fun x => u * x)
      have hSA : S ⊆ A := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, hxT, rfl⟩
        rcases Finset.mem_image.mp (hTB hxT) with ⟨a, haF, rfl⟩
        have haF' := Finset.mem_filter.mp haF
        have ha_ne : a ≠ 0 := by have := (Finset.mem_Icc.mp (hA_sub haF'.1)).1; omega
        rw [← haF'.2.1, smoothPart_mul_roughPart ha_ne]
        exact haF'.1
      have hScard : S.card = r := by
        rw [Finset.card_image_of_injective _ (mul_right_injective₀ hu_pos.ne'), hTcard]
      refine hA_no S hSA hScard ⟨u * d, ?_⟩
      intro z₁ hz₁ z₂ hz₂ hzw
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hz₁) with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hz₂) with ⟨w, hw, rfl⟩
      have hne : x ≠ w := fun h => hzw (congrArg (u * ·) h)
      rw [Nat.gcd_mul_left, hTpair hx hw hne]
    calc
      (F.card : ℝ) = (B.card : ℝ) := by exact_mod_cast hFB
      _ ≤ c_r ^ k := hstrong k B hBOmega hBNo
      _ ≤ C_r ^ k := pow_le_pow_left₀ hc_r_pos.le hCr_ge_cr k
  -- Partition `A` by `(smoothPart y a, Ω (roughPart y a))`.
  have hpart : A.card = ∑ u ∈ A.image (smoothPart y), ∑ k ∈ Finset.range (K + 1),
      (A.filter fun a => smoothPart y a = u ∧ Ω (roughPart y a) = k).card := by
    have h1 : A.card = ∑ u ∈ A.image (smoothPart y), (A.filter fun a => smoothPart y a = u).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext a
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun ha => ⟨smoothPart y a, ⟨a, ha, rfl⟩, ha, rfl⟩, fun ⟨_, _, ha, _⟩ => ha⟩
      · intro u₁ _ u₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro a ha₁ ha₂
        exact hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
    rw [h1]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨ha, hu⟩
        exact ⟨Ω (roughPart y a), Nat.lt_succ_of_le (hK_bound a ha), ha, hu, rfl⟩
      · rintro ⟨_, _, ha, hu, _⟩
        exact ⟨ha, hu⟩
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      exact hne ((Finset.mem_filter.mp ha₁).2.2.symm.trans (Finset.mem_filter.mp ha₂).2.2)
  have hgeom_all : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), C_r ^ k ≤ C_r ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      simp
      linarith
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ C_r (m + 1)]
      have h1 : ∑ x ∈ Finset.range (m + 1), C_r ^ x + C_r ^ (m + 1) ≤
          C_r ^ (m + 1) + C_r ^ (m + 1) := by linarith
      have h2 : C_r ^ (m + 1) + C_r ^ (m + 1) = C_r ^ (m + 1) * 2 := by ring
      have h3 : C_r ^ (m + 1) * 2 ≤ C_r ^ (m + 1) * C_r :=
        mul_le_mul_of_nonneg_left hCr_ge2 (pow_nonneg hCr_pos.le _)
      linarith
  have hgeom : ∑ k ∈ Finset.range (K + 1), C_r ^ k ≤ C_r ^ (K + 1) := hgeom_all K
  have hcard_le : (A.card : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ y * C_r ^ (K + 1) := by
    rw [hpart, Nat.cast_sum]
    calc
      ∑ u ∈ A.image (smoothPart y),
          ((∑ k ∈ Finset.range (K + 1),
            (A.filter fun a => smoothPart y a = u ∧ Ω (roughPart y a) = k).card : ℕ) : ℝ)
          = ∑ u ∈ A.image (smoothPart y), ∑ k ∈ Finset.range (K + 1),
              ((A.filter fun a => smoothPart y a = u ∧ Ω (roughPart y a) = k).card : ℝ) := by
        refine Finset.sum_congr rfl fun u _ => by rw [Nat.cast_sum]
      _ ≤ ∑ _u ∈ A.image (smoothPart y), ∑ k ∈ Finset.range (K + 1), C_r ^ k :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun k _ => hfiber u k
      _ ≤ ∑ _u ∈ A.image (smoothPart y), C_r ^ (K + 1) :=
        Finset.sum_le_sum fun _ _ => hgeom
      _ = ((A.image (smoothPart y)).card : ℝ) * C_r ^ (K + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ y * C_r ^ (K + 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hCr_pos.le _)
        exact_mod_cast card_smoothPart_image_le (y := y) hA_sub
  -- Bound the RHS by `N ^ ((1 + 3 * log C_r) / log (log N))`.
  have hlog2N : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 3 * L := by
    have hpow : (2 : ℕ) ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by
      intro h0; rw [h0, Nat.cast_zero] at hN_pos; linarith)
    have hpowR : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by exact_mod_cast hpow
    have hlog := Real.log_le_log (pow_pos (by norm_num) _) hpowR
    rw [Real.log_pow] at hlog
    have h1 : (Nat.log 2 N : ℝ) ≤ 2 * L := by nlinarith [log_two_ge_half]
    push_cast
    linarith
  have hy_le : (y : ℝ) ≤ Real.sqrt L := Nat.floor_le (Real.sqrt_nonneg L)
  have hK_le : (K : ℝ) + 1 ≤ 3 * L / Real.log L := by
    have h1 : (K : ℝ) ≤ 2 * L / Real.log L := Nat.floor_le (by positivity)
    have h2 : (1 : ℝ) ≤ L / Real.log L := by
      rw [one_le_div hlogL_pos]
      linarith [Real.log_le_sub_one_of_pos hL_pos]
    have h3 : 2 * L / Real.log L + L / Real.log L = 3 * L / Real.log L := by ring
    linarith
  have hy_term : (y : ℝ) * Real.log ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ L / Real.log L := by
    have hpos1 : (0 : ℝ) < ((Nat.log 2 N + 1 : ℕ) : ℝ) := by positivity
    have hnn1 : 0 ≤ Real.log ((Nat.log 2 N + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.succ_pos _)
    calc
      (y : ℝ) * Real.log ((Nat.log 2 N + 1 : ℕ) : ℝ)
          ≤ Real.sqrt L * Real.log (3 * L) :=
        mul_le_mul hy_le (Real.log_le_log hpos1 hlog2N) hnn1 (Real.sqrt_nonneg L)
      _ ≤ L / Real.log L := sqrt_log_mul_log_le hL
  have hrhs_pos : 0 < ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ y * C_r ^ (K + 1) := by positivity
  have hlog_rhs :
      Real.log (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ y * C_r ^ (K + 1)) ≤
        L * ((1 + 3 * Real.log C_r) / Real.log L) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    have hK_term : ((K : ℝ) + 1) * Real.log C_r ≤ (3 * L / Real.log L) * Real.log C_r :=
      mul_le_mul_of_nonneg_right hK_le hlogCr_pos.le
    calc
      (y : ℝ) * Real.log ((Nat.log 2 N : ℝ) + 1) + ((K : ℝ) + 1) * Real.log C_r
          ≤ L / Real.log L + (3 * L / Real.log L) * Real.log C_r := by
        have hy' : (y : ℝ) * Real.log ((Nat.log 2 N : ℝ) + 1) ≤ L / Real.log L := by
          simpa [Nat.cast_add, Nat.cast_one] using hy_term
        linarith
      _ = L * ((1 + 3 * Real.log C_r) / Real.log L) := by ring
  calc
    (A.card : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ y * C_r ^ (K + 1) := hcard_le
    _ = Real.exp (Real.log (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ y * C_r ^ (K + 1))) :=
      (Real.exp_log hrhs_pos).symm
    _ ≤ Real.exp (L * ((1 + 3 * Real.log C_r) / Real.log L)) := Real.exp_le_exp.mpr hlog_rhs
    _ = (N : ℝ) ^ ((1 + 3 * Real.log C_r) / Real.log (Real.log (N : ℝ))) :=
      (Real.rpow_def_of_pos hN_pos _).symm

/-- Transfer of `erdos_535.variants.first_open_case` from `FixedBase`. -/
theorem transfer_first_open_case (h : FixedBase) :
    ∃ c > (0 : ℝ),
      ∀ᶠ (N : ℕ) in atTop,
        (f 3 N : ℝ) ≤ (N : ℝ) ^ (c / log (log (N : ℝ))) :=
  transfer_erdos_535 h 3 (le_refl 3)

end Erdos535
