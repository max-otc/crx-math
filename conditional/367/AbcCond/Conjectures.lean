module

public import Mathlib
public import Alpoge.AbcInequalityRationals

@[expose] public section

/-!
# Standard abc conjecture and the bridge from the released explicit statement

`MasserOesterle` is the formal-conjectures statement `ABC.abc.variants.lt_constant_mul`
(formal-conjectures 599cfdf, `FormalConjectures/Wikipedia/ABC.lean`), quantified over `ε`.
Every conditional result in this library assumes `MasserOesterle`, so any proof of the
abc conjecture settles it. `masserOesterle_of_statement` derives it from
`AbcInequalityRationals.Statement` (statements_only release, 7 Dec 2026).
-/

namespace AbcCond

/-- The radical of `n`: the product of its distinct prime factors (formal-conjectures `ABC.radical`). -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/-- The abc conjecture (Masser–Oesterlé), in the form of formal-conjectures
`ABC.abc.variants.lt_constant_mul`. -/
def MasserOesterle : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ,
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (radical <| a * b * c : ℝ) ^ (1 + ε)

lemma one_le_radical {n : ℕ} : 1 ≤ radical n := by
  unfold radical
  exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).ne_zero)

lemma tower_pos (h x : ℕ) (hh : 0 < h) : 0 < AbcInequalityRationals.AbcStatement.tower h x := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  simp only [AbcInequalityRationals.AbcStatement.tower]
  positivity

/-- The released explicit abc inequality implies the abc conjecture. -/
theorem masserOesterle_of_statement (h : AbcInequalityRationals.Statement) : MasserOesterle := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨T, hT⟩ : ∃ T : ℕ, AbcInequalityRationals.AbcStatement.tower 3 (12 * n + 90) = T :=
    ⟨_, rfl⟩
  have hTpos' : 0 < T := by
    rw [← hT]
    exact tower_pos 3 _ (by norm_num)
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hTpos'
  refine ⟨2 * T, ?_⟩
  intro a b c ha hb _hc hcop habc
  have hab : a.Coprime b := by
    by_cases hne : a = b
    · subst hne
      have hac : a.Coprime c := hcop (by simp) (by simp) (by omega)
      rw [← habc, Nat.Coprime, Nat.gcd_add_self_right, Nat.gcd_self] at hac
      rw [hac]
      exact Nat.coprime_one_left 1
    · exact hcop (by simp) (by simp) hne
  have key : (c : ℝ) ≤ (AbcInequalityRationals.AbcStatement.tower 3 (12 * n + 90) : ℕ) *
      (AbcInequalityRationals.AbcStatement.naturalRadical (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) :=
    h n a b c ha hb hab habc
  rw [hT] at key
  clear hT
  have hr : (1 : ℝ) ≤ (radical (a * b * c) : ℝ) := by exact_mod_cast one_le_radical
  have hrad : (AbcInequalityRationals.AbcStatement.naturalRadical (a * b * c) : ℝ) =
      (radical (a * b * c) : ℝ) := rfl
  rw [hrad] at key
  have hexp : (1 : ℝ) + 1 / ((n : ℝ) + 1) ≤ 1 + ε := by linarith
  have hmono : (radical (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) ≤
      (radical (a * b * c) : ℝ) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hr hexp
  have hpos : (0 : ℝ) < (radical (a * b * c) : ℝ) ^ (1 + ε) :=
    Real.rpow_pos_of_pos (by linarith) _
  calc (c : ℝ) ≤ T * (radical (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) := key
    _ ≤ T * (radical (a * b * c) : ℝ) ^ (1 + ε) := by gcongr
    _ < 2 * T * (radical (a * b * c) : ℝ) ^ (1 + ε) := by nlinarith

/-- The abc conjecture in the finiteness form of formal-conjectures `ABC.abc`. -/
def ABCFinite : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ (radical <| a * b * c : ℝ) ^ (1 + ε) < c}.Finite

/-- The constant form implies the finiteness form. -/
theorem abcFinite_of_masserOesterle (h : MasserOesterle) : ABCFinite := by
  intro ε hε
  obtain ⟨K, hK⟩ := h (ε / 2) (by linarith)
  -- every exceptional triple has `c ≤ B`
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (radical (a * b * c) : ℝ) ^ (1 + ε) < c → c ≤ B := by
    -- `rad^(1+ε) < c < K rad^(1+ε/2)` gives `rad^(ε/2) < K`, so `rad < K^(2/ε)` and
    -- `c < K * (K^(2/ε))^(1+ε/2)`.
    refine ⟨⌈K * (max K 1 ^ (2 / ε)) ^ (1 + ε / 2)⌉₊, ?_⟩
    intro a b c ha hb hc hcop habc hbig
    have hlt := hK a b c ha hb hc hcop habc
    set r : ℝ := (radical (a * b * c) : ℝ) with hr
    have hr1 : (1 : ℝ) ≤ r := by rw [hr]; exact_mod_cast one_le_radical
    have hr0 : (0 : ℝ) < r := by linarith
    have hKpos : 0 < K := by
      by_contra hK0
      push Not at hK0
      have : K * r ^ (1 + ε / 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hK0 (Real.rpow_nonneg hr0.le _)
      have : (0 : ℝ) < c := by exact_mod_cast hc
      linarith
    -- r^(1+ε) < K r^(1+ε/2)  ⇒  r^(ε/2) < K
    have hsplit : r ^ (1 + ε) = r ^ (1 + ε / 2) * r ^ (ε / 2) := by
      rw [← Real.rpow_add hr0]; ring_nf
    have hpos2 : 0 < r ^ (1 + ε / 2) := Real.rpow_pos_of_pos hr0 _
    have hrK : r ^ (ε / 2) < K := by
      have h1 : r ^ (1 + ε / 2) * r ^ (ε / 2) < K * r ^ (1 + ε / 2) := by
        rw [← hsplit]; linarith
      nlinarith
    have hrle : r ≤ max K 1 ^ (2 / ε) := by
      have hKm : K ≤ max K 1 := le_max_left _ _
      have h2 : r = (r ^ (ε / 2)) ^ (2 / ε) := by
        rw [← Real.rpow_mul hr0.le]; field_simp; simp
      rw [h2]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hr0.le _) (hrK.le.trans hKm) (by positivity)
    have hc' : (c : ℝ) < K * (max K 1 ^ (2 / ε)) ^ (1 + ε / 2) := by
      calc (c : ℝ) < K * r ^ (1 + ε / 2) := hlt
        _ ≤ K * (max K 1 ^ (2 / ε)) ^ (1 + ε / 2) := by
          gcongr
    have := Nat.le_ceil (K * (max K 1 ^ (2 / ε)) ^ (1 + ε / 2))
    exact_mod_cast (le_of_lt (lt_of_lt_of_le hc' this))
  apply Set.Finite.subset ((Set.finite_Iic B).prod ((Set.finite_Iic B).prod (Set.finite_Iic B)))
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hcop, habc, hbig⟩
  have hcB := hB a b c ha hb hc hcop habc hbig
  simp only [Set.mem_prod, Set.mem_Iic]
  omega

end AbcCond
