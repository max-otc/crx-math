module

public import Mathlib
import Derivations
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds

/-!
# Proof of the theorem of `Challenge.lean`

`OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRadicalBound` is the joint radical bound of
openai/math (https://github.com/openai/math, commit `0a7d702`). The files under `OAI/` are copied
verbatim from `lean/` of that commit: the import closure of the modules used here.
`Erdos886Route.main` (`Derivations.lean`) bounds the divisors of `n` in
`(√n, √n + n ^ (1/2 - ε))`; with `ε = 1/5` and `C ≤ n ^ (1/20)` it gives part (ii) of Erdős
Problem 887.
-/

@[expose] public section

open Filter Finset Real
namespace Erdos887

/--
Is there an absolute constant $K$ such that, for every $C > 0$, if $n$ is sufficiently large then
$n$ has at most $K$ divisors in $(n^{\frac{1}{2}}, n^{\frac{1}{2}} + C n^{\frac{1}{4}})$.
-/
theorem erdos_887.parts.ii : ∃ K, ∀ C > (0 : ℝ), ∀ᶠ n in atTop,
    #{ d ∈ Ioo ⌊√n⌋₊ ⌈√n + C * n^((1 : ℝ) / 4)⌉₊ | d ∣ n } ≤ K := by
  obtain ⟨K, hK⟩ := Erdos886Route.main
    OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRadicalBound (1 / 5) (by norm_num)
  refine ⟨K, fun C hC => ?_⟩
  have hev : ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
    filter_upwards [eventually_ge_atTop ⌈C ^ (20 : ℕ)⌉₊] with n hn
    have h1 : C ^ (20 : ℕ) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    calc C = (C ^ (20 : ℕ)) ^ ((1 : ℝ) / 20) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hC.le]; norm_num
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 20) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  filter_upwards [hK, hev, eventually_gt_atTop 0] with n hn hCn hn0
  apply hn
  intro d hd
  simp only [Finset.mem_filter, Finset.mem_Ioo] at hd
  obtain ⟨⟨h1, h2⟩, h3⟩ := hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [Nat.floor_lt (Real.sqrt_nonneg _), Real.sqrt_eq_rpow] at h1
  rw [Nat.lt_ceil, Real.sqrt_eq_rpow] at h2
  refine ⟨h3, h1, ?_⟩
  have h5 : (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / 5) =
      (n : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_add hnR]; norm_num
  have h6 : C * (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ ((1 : ℝ) / 4) :=
    mul_le_mul_of_nonneg_right hCn (Real.rpow_nonneg hnR.le _)
  linarith

end Erdos887
