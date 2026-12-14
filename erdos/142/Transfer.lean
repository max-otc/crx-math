module

public import Mathlib
public import Defs

/-
The transfer from a quantitative density bound for k-term-progression-free sets to the
formal-conjectures statement `Erdos142.erdos_142.variants.lower`.
-/

@[expose] public section

namespace Erdos142
open Asymptotics Filter Real

/- Same definitions as OAI/Combinatorics/Progressions/Model.lean. -/
def HasAP (A : Set ℕ) (k : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

def APFree (A : Set ℕ) (k : ℕ) : Prop := ¬ HasAP A k

noncomputable def extremalNumber (k N : ℕ) : ℕ := by
  classical
  exact (((Finset.Icc 1 N).powerset).filter fun S : Finset ℕ ↦ APFree (S : Set ℕ) k).sup
    Finset.card

def QuantitativeDensityBound (k : ℕ) : Prop :=
  ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧
    ∀ N : ℕ, 3 ≤ N →
      (extremalNumber k N : ℝ) ≤
        C * N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η))

def QuantitativeDensityTheorem : Prop :=
  ∀ k : ℕ, 3 ≤ k → QuantitativeDensityBound k

private lemma compare (k N : ℕ) (hk : 1 < k) : r k N ≤ extremalNumber (max k 3) N := by
  classical
  refine csSup_le' ?_
  rintro _ ⟨S, hS, hf, rfl⟩
  unfold extremalNumber
  apply Finset.le_sup (f := Finset.card)
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, ?_⟩
  rintro ⟨a,d,hd,ha⟩
  let f : ℕ → ℕ := fun i ↦ a + i * d
  have hi : Function.Injective f := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  let T := (Finset.range k).image f
  have hT : (T : Set ℕ) ⊆ S := by
    intro x hx
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hx
    exact ha i (lt_of_lt_of_le (Finset.mem_range.mp hi') (le_max_left ..))
  have hp : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a,d,?_,?_⟩
    · simp [T, Finset.card_image_of_injective _ hi]
    · ext x
      simp [T, f, smul_eq_mul]
  have hk' : (k : ℕ∞) ≤ 1 := hf T hT hp
  exact (not_le_of_gt hk) (by exact_mod_cast hk')

theorem transfer (bound : QuantitativeDensityTheorem) (k : ℕ) (hk : 1 < k) :
    (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
  obtain ⟨C,c,η,hC,hc,hη,h⟩ := bound (max k 3) (le_max_right ..)
  have h1 : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => log (log (n : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp h1
  have h3 : Tendsto (fun n : ℕ => log (log (n : ℝ)) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp h2
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop 3, h1.eventually_ge_atTop (C / ε),
    h2.eventually_gt_atTop 0, h3.eventually_ge_atTop (2/c)] with n hn hL hu ht
  let L := log (n : ℝ)
  let u := log L
  have hLp : 0 < L := lt_of_lt_of_le (by positivity : 0 < C / ε) hL
  have hεL : C ≤ ε * L := by simpa [mul_comm] using (div_le_iff₀ hε).mp hL
  have hu' : 0 < u := hu
  have hct : 2 ≤ u ^ η * c := (div_le_iff₀ hc).mp ht
  have hx : -c * u ^ (1 + η) ≤ -(u+u) := by
    rw [Real.rpow_add hu', Real.rpow_one]
    linarith [mul_le_mul_of_nonneg_left hct hu'.le]
  have he := Real.exp_le_exp.mpr hx
  rw [Real.exp_neg, Real.exp_add, Real.exp_log hLp] at he
  change ‖(r k n : ℝ)‖ ≤ ε * ‖(n : ℝ) / L‖
  rw [Real.norm_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg (α := ℝ) n) hLp.le)]
  calc
    _ ≤ (extremalNumber (max k 3) n : ℝ) := Nat.cast_le.mpr (compare k n hk)
    _ ≤ C * n * exp (-c * u ^ (1 + η)) := h n hn
    _ ≤ C * n * (L * L)⁻¹ := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ ε * (n / L) := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hεL (Nat.cast_nonneg (α := ℝ) n)]

end Erdos142
