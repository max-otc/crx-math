module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

open scoped Polynomial
open Height

namespace Erdos324

def FourPowerBound : Prop :=
  ∃ B C : ℝ, ∀ (n : ℕ), n ≠ 0 → ∀ y : Fin 4 → ℚ, (∀ i, y i ≠ 0) →
    ∑ i, (y i) ^ n = 0 → (∀ i : Fin 4, i ≠ 0 → y 0 ^ n + y i ^ n ≠ 0) →
      n * logHeight y ≤ B * logHeight y + C

/-- An integer point with pairwise distinct entries has logarithmic height at least `log 2`. -/
lemma log_two_le_logHeight (y : Fin 4 → ℤ) (hy : Function.Injective y) :
    Real.log 2 ≤ logHeight (((↑) : ℤ → ℚ) ∘ y) := by
  obtain ⟨y', hy', hg'⟩ := Finset.extract_gcd y Finset.univ_nonempty
  have hy'' : ∀ i, y i = Finset.univ.gcd y * y' i := fun i => hy' i (Finset.mem_univ i)
  have hg0 : Finset.univ.gcd y ≠ 0 := by
    intro h
    have h01 : y 0 = y 1 := by rw [hy'' 0, hy'' 1, h, zero_mul, zero_mul]
    exact absurd (hy h01) (by decide)
  have hsmul : ((↑) : ℤ → ℚ) ∘ y = ((Finset.univ.gcd y : ℤ) : ℚ) • (((↑) : ℤ → ℚ) ∘ y') := by
    funext i
    simp [hy'' i]
  have hinj : Function.Injective y' := by
    intro i j hij
    apply hy
    rw [hy'' i, hy'' j, hij]
  rw [hsmul, logHeight_eq_log_mulHeight, mulHeight_smul_eq_mulHeight _ (by exact_mod_cast hg0),
    Rat.mulHeight_eq_max_abs_of_gcd_eq_one hg']
  have h2 : (2 : ℤ) ≤ ⨆ i, |y' i| := by
    by_contra hlt
    push Not at hlt
    have hb : ∀ i, |y' i| ≤ 1 := fun i =>
      Int.lt_add_one_iff.mp (lt_of_le_of_lt (le_ciSup (f := fun i => |y' i|) (Set.finite_range _).bddAbove i) hlt)
    have n01 : y' 0 ≠ y' 1 := fun h => absurd (hinj h) (by decide)
    have n02 : y' 0 ≠ y' 2 := fun h => absurd (hinj h) (by decide)
    have n03 : y' 0 ≠ y' 3 := fun h => absurd (hinj h) (by decide)
    have n12 : y' 1 ≠ y' 2 := fun h => absurd (hinj h) (by decide)
    have n13 : y' 1 ≠ y' 3 := fun h => absurd (hinj h) (by decide)
    have n23 : y' 2 ≠ y' 3 := fun h => absurd (hinj h) (by decide)
    have b0 := abs_le.mp (hb 0)
    have b1 := abs_le.mp (hb 1)
    have b2 := abs_le.mp (hb 2)
    have b3 := abs_le.mp (hb 3)
    omega
  exact Real.log_le_log (by norm_num) (by exact_mod_cast h2)

theorem of_four_power_bound (h : FourPowerBound) :
    ∃ f : ℤ[X], {(a, b) : ℕ × ℕ | a < b}.InjOn fun (a, b) => f.eval (a : ℤ) + f.eval (b : ℤ) := by
  obtain ⟨B, C, hB⟩ := h
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (max B (B + C / Real.log 2))
  let n := 2 * k + 1
  have hn : n ≠ 0 := by unfold n; omega
  have ho : Odd n := ⟨k, rfl⟩
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by unfold n; omega)
  have hbn := (max_lt_iff.mp hk).1.trans_le hkn
  have hcn : C < ((n : ℝ) - B) * Real.log 2 := by
    rw [← div_lt_iff₀ hl]
    linarith [(max_lt_iff.mp hk).2]
  refine ⟨(Polynomial.X + 1) ^ n, ?_⟩
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
  change a < b at hab
  change c < d at hcd
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at heq
  by_contra hne
  have hnat : (a + 1) ^ n + (b + 1) ^ n = (c + 1) ^ n + (d + 1) ^ n := by exact_mod_cast heq
  have hpow : Function.Injective (fun m : ℕ => m ^ n) := Nat.pow_left_injective hn
  have hac : (a + 1) ^ n ≠ (c + 1) ^ n := by
    intro he
    have := hpow he
    have := hpow (show (b+1)^n = (d+1)^n by omega)
    exact hne (Prod.ext (show a = c by omega) (show b = d by omega))
  have had : (a + 1) ^ n ≠ (d + 1) ^ n := by
    intro he
    have := hpow he
    have := hpow (show (b+1)^n = (c+1)^n by omega)
    omega
  let y : Fin 4 → ℚ := ![a + 1, b + 1, -(c + 1), -(d + 1)]
  have hy : ∀ i, y i ≠ 0 := by
    intro i
    fin_cases i
    · exact ne_of_gt (show (0 : ℚ) < a + 1 by positivity)
    · exact ne_of_gt (show (0 : ℚ) < b + 1 by positivity)
    · exact neg_ne_zero.mpr (ne_of_gt (show (0 : ℚ) < c + 1 by positivity))
    · exact neg_ne_zero.mpr (ne_of_gt (show (0 : ℚ) < d + 1 by positivity))
  have hsum : ∑ i, y i ^ n = 0 := by
    rw [Fin.sum_univ_four]
    simp only [y, Matrix.cons_val, ho.neg_pow]
    have hh : ((a:ℚ)+1)^n + ((b:ℚ)+1)^n = ((c:ℚ)+1)^n + ((d:ℚ)+1)^n := by exact_mod_cast hnat
    linarith
  have hoff : ∀ i : Fin 4, i ≠ 0 → y 0 ^ n + y i ^ n ≠ 0 := by
    intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · change ((a:ℚ)+1)^n + ((b:ℚ)+1)^n ≠ 0
      positivity
    · change ((a:ℚ)+1)^n + (-((c:ℚ)+1))^n ≠ 0
      rw [ho.neg_pow, ← sub_eq_add_neg, sub_ne_zero]
      exact_mod_cast hac
    · change ((a:ℚ)+1)^n + (-((d:ℚ)+1))^n ≠ 0
      rw [ho.neg_pow, ← sub_eq_add_neg, sub_ne_zero]
      exact_mod_cast had
  let z : Fin 4 → ℤ := ![a + 1, b + 1, -(c + 1), -(d + 1)]
  have hiz : Function.Injective z := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [z] at hij ⊢ <;> omega
  have hlow := log_two_le_logHeight _ hiz
  have he : ((↑) : ℤ → ℚ) ∘ z = y := by funext i; fin_cases i <;> simp [z, y]
  rw [he] at hlow
  have hh := hB n hn y hy hsum hoff
  nlinarith [mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr hbn.le)]

#print axioms of_four_power_bound
end Erdos324
