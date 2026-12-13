import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Erdos213

def ratNorm (x : ℂ) : Prop := ∃ q : ℚ, ‖x‖ = (q : ℝ)

theorem ratNorm.mul {x y : ℂ} (hx : ratNorm x) (hy : ratNorm y) : ratNorm (x * y) := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  exact ⟨p * q, by rw [norm_mul, hp, hq, Rat.cast_mul]⟩

theorem ratNorm.div {x y : ℂ} (hx : ratNorm x) (hy : ratNorm y) : ratNorm (x / y) := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  exact ⟨p / q, by rw [norm_div, hp, hq, Rat.cast_div]⟩

noncomputable def normalize (a b c x : ℂ) : ℂ :=
  (x - a) * (b - c) / ((x - c) * (b - a))

variable {a b c x y : ℂ}

theorem normalize_sub (hba : b ≠ a) (hx : x ≠ c) (hy : y ≠ c) :
    normalize a b c x - normalize a b c y =
      ((x - y) * (a - c) * (b - c)) / ((x - c) * (y - c) * (b - a)) := by
  unfold normalize
  have h₁ := sub_ne_zero.mpr hba
  have h₂ := sub_ne_zero.mpr hx
  have h₃ := sub_ne_zero.mpr hy
  field_simp
  ring

theorem normalize_injOn (hba : b ≠ a) (hac : a ≠ c) (hbc : b ≠ c) :
    Set.InjOn (normalize a b c) {p | p ≠ c} := by
  intro x hx y hy hxy
  by_contra h
  have hz := sub_eq_zero.mpr hxy
  rw [normalize_sub hba hx hy] at hz
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h) (sub_ne_zero.mpr hac)) (sub_ne_zero.mpr hbc))
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy)) (sub_ne_zero.mpr hba)) hz

theorem normalize_one (hba : b ≠ a) (hbc : b ≠ c) : normalize a b c b = 1 := by
  unfold normalize
  rw [mul_comm (b - a), div_self (mul_ne_zero (sub_ne_zero.mpr hbc) (sub_ne_zero.mpr hba))]

theorem normalize_zero : normalize a b c a = 0 := by simp [normalize]

variable {S : Set ℂ} (hS : ∀ u ∈ S, ∀ v ∈ S, ratNorm (u - v))
  (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)

include hS ha hb hc in
theorem normalize_pair (hba : b ≠ a) (hxs : x ∈ S) (hys : y ∈ S)
    (hx : x ≠ c) (hy : y ≠ c) : ratNorm (normalize a b c x - normalize a b c y) := by
  rw [normalize_sub hba hx hy]
  exact (((hS x hxs y hys).mul (hS a ha c hc)).mul (hS b hb c hc)).div
    (((hS x hxs c hc).mul (hS y hys c hc)).mul (hS b hb a ha))

include hS ha hb hc in
theorem normalize_ratNorm (hxs : x ∈ S) : ratNorm (normalize a b c x) :=
  ((hS x hxs a ha).mul (hS b hb c hc)).div ((hS x hxs c hc).mul (hS b hb a ha))

include hS ha hb hc in
theorem one_sub_normalize_ratNorm (hba : b ≠ a) (hbc : b ≠ c) (hxs : x ∈ S)
    (hx : x ≠ c) : ratNorm (1 - normalize a b c x) := by
  rw [← normalize_one hba hbc]
  exact normalize_pair hS ha hb hc hba hb hxs hbc hx

end Erdos213

#print axioms Erdos213.normalize_pair
#print axioms Erdos213.normalize_injOn
#print axioms Erdos213.normalize_ratNorm
#print axioms Erdos213.one_sub_normalize_ratNorm
