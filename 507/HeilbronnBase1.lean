module

public import HeilbronnBase0

/- OpenAI Math 0a7d702, Apache 2.0. -/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
-- OAI.Geometry.HeilbronnTriangle.ParameterSequence
namespace OAI


noncomputable section

namespace Problem355.Parameters

structure PrimeParameterData (k r : ℕ) where
  two_le_k : 2 ≤ k
  large_r : 200 * k ^ 2 ≤ r
  large_for_moment : 400 * k ^ 2 ≤ r
  B : ℕ
  q : ℕ
  base_prime : B.Prime
  auxiliary_prime : q.Prime
  base_lower : 100 * k ^ 2 * r ^ 30 < B
  base_upper : B ≤ 200 * k ^ 2 * r ^ 30
  base_polynomial : B ≤ r ^ 31
  auxiliary_lower : (B ^ k) ^ 100 < q
  auxiliary_upper : q ≤ 2 * (B ^ k) ^ 100
  auxiliary_polynomial : q ≤ (B ^ k) ^ 101
  coprime : (B ^ k).Coprime q
  auxiliary_large : 2000 * ((B ^ k) ^ 2) ^ 2 ≤ q

lemma exists_primeParameterData {k r : ℕ} (hk : 2 ≤ k)
    (hr : 400 * k ^ 2 ≤ r) : Nonempty (PrimeParameterData k r) := by
  have hr' : 200 * k ^ 2 ≤ r := by nlinarith only [hr]
  obtain ⟨B, q, hB, hq, hlo, hhi, hpoly, hqlo, hqhi, hqpoly, hcop, hlarge⟩ :=
    PrimeParameters.exists_prime_parameters k r (by omega) hr'
  exact ⟨⟨hk, hr', hr, B, q, hB, hq, hlo, hhi, hpoly, hqlo, hqhi, hqpoly, hcop, hlarge⟩⟩

namespace PrimeParameterData

variable {k r : ℕ} (P : PrimeParameterData k r)

def h : ℕ := P.B ^ k
def M : ℕ := P.h * P.q
def N : ℕ := P.M ^ 10
def tau : ℕ := threshold P.B k

include P in
lemma r_pos : 0 < r := by
  have hk := P.two_le_k
  have hp : 0 < 200 * k ^ 2 := by positivity
  exact lt_of_lt_of_le hp P.large_r

lemma base_ge_three : 3 ≤ P.B := by
  have hk : 0 < k := by have := P.two_le_k; omega
  have hr := P.r_pos
  have hp : 1 ≤ k ^ 2 * r ^ 30 := Nat.succ_le_of_lt (by positivity)
  have hc : 100 ≤ 100 * k ^ 2 * r ^ 30 := by
    calc
      100 = 100 * 1 := by norm_num
      _ ≤ 100 * (k ^ 2 * r ^ 30) := Nat.mul_le_mul_left 100 hp
      _ = 100 * k ^ 2 * r ^ 30 := by ring
  have := P.base_lower
  omega

lemma base_le_h : P.B ≤ P.h := by
  unfold h
  simpa using (Nat.pow_le_pow_right P.base_prime.pos (show 1 ≤ k by have := P.two_le_k; omega))

lemma h_ge_three : 3 ≤ P.h := P.base_ge_three.trans P.base_le_h

lemma h_le_M : P.h ≤ P.M := by
  unfold M
  exact Nat.le_mul_of_pos_right _ P.auxiliary_prime.pos

lemma r_le_M : r ≤ P.M := by
  have hr := P.r_pos
  have hk : 0 < k := by have := P.two_le_k; omega
  have hc : 1 ≤ 100 * k ^ 2 := Nat.succ_le_of_lt (by positivity)
  have hpow : r ≤ r ^ 30 := by
    simpa using Nat.pow_le_pow_right hr (by norm_num : 1 ≤ 30)
  calc
    r ≤ r ^ 30 := hpow
    _ ≤ 100 * k ^ 2 * r ^ 30 := Nat.le_mul_of_pos_left _ hc
    _ ≤ P.B := P.base_lower.le
    _ ≤ P.h := P.base_le_h
    _ ≤ P.M := P.h_le_M

lemma M_pos : 0 < P.M := lt_of_lt_of_le P.r_pos P.r_le_M

lemma M_le_N : P.M ≤ P.N := by
  unfold N
  simpa using Nat.pow_le_pow_right P.M_pos (by norm_num : 1 ≤ 10)

lemma N_pos : 0 < P.N := lt_of_lt_of_le P.M_pos P.M_le_N

lemma tau_pos : 0 < P.tau := threshold_pos P.base_ge_three P.two_le_k

lemma twice_tau_lt_h : 2 * P.tau < P.h :=
  twice_threshold_lt_power P.base_ge_three P.two_le_k

lemma tau_lt_h : P.tau < P.h := by
  have h := P.twice_tau_lt_h
  omega

lemma tau_le_cube : P.tau ≤ P.N ^ 3 := by
  calc
    P.tau ≤ P.h := P.tau_lt_h.le
    _ ≤ P.M := P.h_le_M
    _ ≤ P.N := P.M_le_N
    _ ≤ P.N ^ 3 := by
      simpa using Nat.pow_le_pow_right P.N_pos (by norm_num : 1 ≤ 3)

lemma box_polynomial : P.N ≤ r ^ (31620 * k) :=
  box_polynomial_bound P.base_polynomial P.auxiliary_polynomial

lemma ratio_polynomial : (P.h : ℝ) / (P.tau : ℝ) ≤ 3 * (r : ℝ) ^ 31 := by
  have hb : (P.B : ℝ) ≤ (r : ℝ) ^ 31 := by exact_mod_cast P.base_polynomial
  calc
    (P.h : ℝ) / (P.tau : ℝ) ≤ 3 * (P.B : ℝ) := ratio_bound P.base_ge_three P.two_le_k
    _ ≤ 3 * (r : ℝ) ^ 31 := mul_le_mul_of_nonneg_left hb (by norm_num)

lemma ratio_degree_thirty :
    (P.h : ℝ) / (P.tau : ℝ) ≤ 600 * (k : ℝ) ^ 2 * (r : ℝ) ^ 30 := by
  have hb : (P.B : ℝ) ≤ 200 * (k : ℝ) ^ 2 * (r : ℝ) ^ 30 := by
    exact_mod_cast P.base_upper
  calc
    (P.h : ℝ) / (P.tau : ℝ) ≤ 3 * (P.B : ℝ) := ratio_bound P.base_ge_three P.two_le_k
    _ ≤ 3 * (200 * (k : ℝ) ^ 2 * (r : ℝ) ^ 30) :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = 600 * (k : ℝ) ^ 2 * (r : ℝ) ^ 30 := by ring

lemma modulus_degree_thirty :
    (P.h : ℝ) ≤ (600 * (k : ℝ) ^ 2) * (P.tau : ℝ) * (r : ℝ) ^ 30 := by
  have ht : (0 : ℝ) < (P.tau : ℝ) := by exact_mod_cast P.tau_pos
  have hh := (div_le_iff₀ ht).mp P.ratio_degree_thirty
  calc
    (P.h : ℝ) ≤ (600 * (k : ℝ) ^ 2 * (r : ℝ) ^ 30) * (P.tau : ℝ) := hh
    _ = (600 * (k : ℝ) ^ 2) * (P.tau : ℝ) * (r : ℝ) ^ 30 := by ring

lemma base_lower_original : 100 * k ^ 2 * (r ^ 10) ^ 3 < P.B := by
  convert P.base_lower using 1; ring

lemma tau_lt_q : P.tau < P.q := by
  calc
    P.tau < P.h := P.tau_lt_h
    _ ≤ P.h ^ 100 := by
      simpa using Nat.pow_le_pow_right (by have := P.h_ge_three; omega : 0 < P.h)
        (by norm_num : 1 ≤ 100)
    _ < P.q := P.auxiliary_lower

lemma alphabet_lt_base : r ^ 10 < P.B := by
  have hk : 0 < k := by have := P.two_le_k; omega
  have hc : 1 ≤ 100 * k ^ 2 := Nat.succ_le_of_lt (by positivity)
  calc
    r ^ 10 ≤ r ^ 30 := Nat.pow_le_pow_right P.r_pos (by norm_num)
    _ ≤ 100 * k ^ 2 * r ^ 30 := Nat.le_mul_of_pos_left _ hc
    _ < P.B := P.base_lower

lemma digit_moment_bound :
    (P.B : ℝ) * ((r : ℝ) / (r : ℝ) ^ 10) ^ 4 ≤ 1 / 2 :=
  PrimeParameters.digit_moment_parameter_le_half k r P.B
    (by have := P.two_le_k; omega) P.large_for_moment P.base_upper

lemma real_bounds :
    (1 : ℝ) ≤ (P.N : ℝ) ∧ (1 : ℝ) ≤ (P.tau : ℝ) ∧
      (P.tau : ℝ) ≤ (P.N : ℝ) ^ 3 ∧ (r : ℝ) ≤ (P.M : ℝ) ∧
      (P.N : ℝ) ≤ (r : ℝ) ^ (31620 * k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast P.N_pos
  · exact_mod_cast P.tau_pos
  · exact_mod_cast P.tau_le_cube
  · exact_mod_cast P.r_le_M
  · exact_mod_cast P.box_polynomial

end PrimeParameterData

lemma exists_parameter_sequence {k : ℕ} (hk : 2 ≤ k) :
    ∃ r : ℕ → ℕ, ∃ _P : (j : ℕ) → PrimeParameterData k (r j),
      Filter.Tendsto r Filter.atTop Filter.atTop ∧
      ∀ j, (r j).Prime ∧ Odd (r j) ∧ j ≤ r j := by
  classical
  obtain ⟨r0, hr0, hprime⟩ := PrimeParameters.exists_odd_prime_sequence
  let r : ℕ → ℕ := fun j => r0 (j + 400 * k ^ 2)
  have hj (j : ℕ) : j ≤ r j := by
    exact (Nat.le_add_right j (400 * k ^ 2)).trans (hprime (j + 400 * k ^ 2)).2.2
  have hlarge (j : ℕ) : 400 * k ^ 2 ≤ r j := by
    exact (Nat.le_add_left (400 * k ^ 2) j).trans (hprime (j + 400 * k ^ 2)).2.2
  let P : (j : ℕ) → PrimeParameterData k (r j) :=
    fun j => Classical.choice (exists_primeParameterData hk (hlarge j))
  refine ⟨r, P, Filter.tendsto_atTop_mono hj Filter.tendsto_id, ?_⟩
  intro j
  exact ⟨(hprime (j + 400 * k ^ 2)).1, (hprime (j + 400 * k ^ 2)).2.1, hj j⟩

lemma exists_heilbronn_parameter_sequence :
    ∃ r : ℕ → ℕ, ∃ _P : (j : ℕ) → PrimeParameterData heilbronnK (r j),
      Filter.Tendsto r Filter.atTop Filter.atTop ∧
      ∀ j, (r j).Prime ∧ Odd (r j) ∧ j ≤ r j :=
  exists_parameter_sequence (k := heilbronnK) heilbronnK_ge_two

end Problem355.Parameters

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.SampleUpper
namespace OAI


namespace Problem355.Parameters

lemma sqrt_cube_div_le_square {N tau : ℝ} (hN : 1 ≤ N) (htau : 1 ≤ tau) :
    Real.sqrt (N ^ 3 / tau) ≤ N ^ 2 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨sq_nonneg N, ?_⟩
  calc
    N ^ 3 / tau ≤ N ^ 3 := div_le_self (by positivity) htau
    _ ≤ N ^ 4 := pow_le_pow_right₀ hN (by norm_num)
    _ = (N ^ 2) ^ 2 := by ring

lemma sample_size_le_nat_power {n r N tau : ℝ} {k : ℕ}
    (hr : 1 ≤ r) (hN : 1 ≤ N) (htau : 1 ≤ tau) (hk : 1 ≤ k)
    (hbox : N ≤ r ^ (31620 * k))
    (hsample : n ≤ r * Real.sqrt (N ^ 3 / tau)) :
    n ≤ r ^ (100000 * k) := by
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr
  calc
    n ≤ r * Real.sqrt (N ^ 3 / tau) := hsample
    _ ≤ r * N ^ 2 := mul_le_mul_of_nonneg_left (sqrt_cube_div_le_square hN htau) hr0
    _ ≤ r * (r ^ (31620 * k)) ^ 2 := by gcongr
    _ = r ^ (63240 * k + 1) := by
      rw [← pow_mul]
      have he : 31620 * k * 2 = 63240 * k := by omega
      rw [he, pow_succ]
      ring
    _ ≤ r ^ (100000 * k) := pow_le_pow_right₀ hr (by omega)

lemma sample_size_le_real_power {n r N tau : ℝ} {k : ℕ}
    (hr : 1 ≤ r) (hN : 1 ≤ N) (htau : 1 ≤ tau) (hk : 1 ≤ k)
    (hbox : N ≤ r ^ (31620 * k))
    (hsample : n ≤ r * Real.sqrt (N ^ 3 / tau)) :
    n ≤ Real.rpow r (100000 * (k : ℝ)) := by
  have he : (100000 : ℝ) * (k : ℝ) = ((100000 * k : ℕ) : ℝ) := by norm_cast
  simp only [Real.rpow_eq_pow]
  rw [he, Real.rpow_natCast]
  exact sample_size_le_nat_power hr hN htau hk hbox hsample

end Problem355.Parameters

end OAI

-- OAI.Geometry.HeilbronnTriangle.FinalScaling
namespace OAI


noncomputable section

namespace Problem355

theorem scaled_area_implies_power_bound
    {n r a A : ℝ} (hn : 0 < n) (hr : 64 ≤ r) (hA : 0 < A)
    (hnA : n ≤ Real.rpow r A) (harea : r ^ 2 / 64 ≤ n ^ 2 * a) :
    Real.rpow n (-2 + 1 / A) ≤ a := by
  simp only [Real.rpow_eq_pow] at hnA ⊢
  have hr0 : 0 ≤ r := by linarith
  have hroot : n ^ (1 / A) ≤ r := by
    have h := Real.rpow_le_rpow (le_of_lt hn) hnA (le_of_lt (one_div_pos.mpr hA))
    rw [← Real.rpow_mul hr0, mul_one_div_cancel (ne_of_gt hA), Real.rpow_one] at h
    exact h
  have hrsq : r ≤ r ^ 2 / 64 := by nlinarith
  rw [show -2 + 1 / A = 1 / A - 2 by ring,
    Real.rpow_sub hn, Real.rpow_two]
  apply (div_le_iff₀ (sq_pos_of_pos hn)).2
  calc
    n ^ (1 / A) ≤ r := hroot
    _ ≤ r ^ 2 / 64 := hrsq
    _ ≤ n ^ 2 * a := harea
    _ = a * n ^ 2 := mul_comm _ _

theorem scaled_area_implies_heilbronn_power
    {n r a K : ℝ} (hn : 0 < n) (hr : 64 ≤ r) (hK : 0 < K)
    (hnK : n ≤ Real.rpow r (100000 * K))
    (harea : r ^ 2 / 64 ≤ n ^ 2 * a) :
    Real.rpow n (-2 + 1 / (100000 * K)) ≤ a := by
  apply scaled_area_implies_power_bound hn hr (mul_pos (by norm_num) hK) hnK harea

theorem sample_size_scaled_area
    {n r N τ a : ℝ} (hr : 0 ≤ r) (hN : 0 < N) (hτ : 0 < τ)
    (hsample : r * Real.sqrt (N ^ 3 / τ) / 2 ≤ n)
    (harea : τ / (16 * N ^ 3) ≤ a) :
    r ^ 2 / 64 ≤ n ^ 2 * a := by
  have hsize : 0 ≤ r * Real.sqrt (N ^ 3 / τ) / 2 := by positivity
  have hsq : (r * Real.sqrt (N ^ 3 / τ) / 2) ^ 2 ≤ n ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsample) (add_nonneg hsize (hsize.trans hsample))]
  have hscale : 0 ≤ τ / (16 * N ^ 3) := by positivity
  calc
    r ^ 2 / 64 = (r * Real.sqrt (N ^ 3 / τ) / 2) ^ 2 *
        (τ / (16 * N ^ 3)) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ N ^ 3 / τ)]
      field_simp
      ring
    _ ≤ n ^ 2 * (τ / (16 * N ^ 3)) := mul_le_mul_of_nonneg_right hsq hscale
    _ ≤ n ^ 2 * a := mul_le_mul_of_nonneg_left harea (sq_nonneg n)

end Problem355

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.AlterationAsymptotics
namespace OAI


noncomputable section

open Filter
open scoped Topology

namespace Problem355

theorem tendsto_log_sq_div_pow_nine :
    Tendsto (fun r : ℝ => (Real.log r) ^ 2 / r ^ 9) atTop (𝓝 0) := by
  simpa only [Real.rpow_ofNat] using
    (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
      (show 0 < (9 : ℝ) by norm_num)).tendsto_div_nhds_zero

theorem log_two_mul_le_of_polynomial_bound
    {r N A : ℝ} (hr : 2 ≤ r) (hN : 1 ≤ N)
    (hbound : N ≤ Real.rpow r A) :
    Real.log (2 * N) ≤ (A + 1) * Real.log r := by
  have hr0 : 0 < r := by linarith
  have hN0 : 0 < N := by linarith
  calc
    Real.log (2 * N) ≤ Real.log (r * Real.rpow r A) := by
      apply Real.log_le_log (by positivity)
      exact mul_le_mul hr hbound hN0.le hr0.le
    _ = (A + 1) * Real.log r := by
      simp only [Real.rpow_eq_pow]
      rw [Real.log_mul hr0.ne' (Real.rpow_pos_of_pos hr0 A).ne']
      simp only [Real.log_rpow hr0]
      ring

theorem tendsto_box_log_sq_div_pow_nine
    {α : Type*} {l : Filter α} {r N : α → ℝ} {A : ℝ}
    (hr : Tendsto r l atTop)
    (hbound : ∀ᶠ i in l, 1 ≤ N i ∧ N i ≤ Real.rpow (r i) A) :
    Tendsto (fun i => (Real.log (2 * N i)) ^ 2 / (r i) ^ 9) l (𝓝 0) := by
  have hmajor : Tendsto (fun i => (A + 1) ^ 2 *
      ((Real.log (r i)) ^ 2 / (r i) ^ 9)) l (𝓝 0) := by
    simpa using (tendsto_log_sq_div_pow_nine.comp hr).const_mul ((A + 1) ^ 2)
  apply squeeze_zero' ?_ ?_ hmajor
  · filter_upwards [hr.eventually_ge_atTop 2] with i hi
    positivity
  · filter_upwards [hr.eventually_ge_atTop 2, hbound] with i hi hNi
    have hlog0 : 0 ≤ Real.log (2 * N i) := Real.log_nonneg (by linarith [hNi.1])
    have hlog := log_two_mul_le_of_polynomial_bound hi hNi.1 hNi.2
    have hsq : (Real.log (2 * N i)) ^ 2 ≤
        ((A + 1) * Real.log (r i)) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hlog)
        (add_nonneg hlog0 (hlog0.trans hlog))]
    calc
      (Real.log (2 * N i)) ^ 2 / (r i) ^ 9 ≤
          ((A + 1) * Real.log (r i)) ^ 2 / (r i) ^ 9 :=
        div_le_div_of_nonneg_right hsq (by positivity)
      _ = (A + 1) ^ 2 * ((Real.log (r i)) ^ 2 / (r i) ^ 9) := by ring

theorem sample_half_le_nat_floor {a : ℝ} (ha : 2 ≤ a) :
    a / 2 ≤ (⌊a⌋₊ : ℝ) := by
  have h := Nat.lt_floor_add_one a
  linarith

theorem floor_sample_properties {α : Type*} {l : Filter α} {a : α → ℝ}
    (ha : Tendsto a l atTop) :
    Tendsto (fun i => ⌊a i⌋₊) l atTop ∧
      (∀ᶠ i in l, 3 ≤ ⌊a i⌋₊ ∧ a i / 2 ≤ (⌊a i⌋₊ : ℝ)) := by
  have hf : Tendsto (fun i => ⌊a i⌋₊) l atTop := tendsto_nat_floor_atTop.comp ha
  refine ⟨hf, ?_⟩
  filter_upwards [hf.eventually_ge_atTop 3, ha.eventually_ge_atTop 2] with i hi hi'
  exact ⟨hi, sample_half_le_nat_floor hi'⟩

theorem tendsto_real_sample_atTop
    {α : Type*} {l : Filter α} {r N τ : α → ℝ}
    (hr : Tendsto r l atTop)
    (hscale : ∀ᶠ i in l, 0 < τ i ∧ τ i ≤ (N i) ^ 3) :
    Tendsto (fun i => r i * Real.sqrt ((N i) ^ 3 / τ i)) l atTop := by
  apply tendsto_atTop_mono' l ?_ hr
  filter_upwards [hr.eventually_ge_atTop 0, hscale] with i hri hi
  have hratio : (1 : ℝ) ≤ (N i) ^ 3 / τ i :=
    (le_div_iff₀ hi.1).2 (by simpa using hi.2)
  have hsqrt : (1 : ℝ) ≤ Real.sqrt ((N i) ^ 3 / τ i) := by
    simpa using Real.sqrt_le_sqrt hratio
  simpa using mul_le_mul_of_nonneg_left hsqrt hri

theorem sample_floor_le_polynomial
    {r H τ : ℝ} (hr : 0 ≤ r) (hH : 0 ≤ H) (hτ : 1 ≤ τ) :
    (⌊r * Real.sqrt ((H ^ 10) ^ 3 / τ)⌋₊ : ℝ) ≤ r * H ^ 15 := by
  have hdiv : (H ^ 10) ^ 3 / τ ≤ (H ^ 10) ^ 3 :=
    div_le_self (by positivity) hτ
  calc
    (⌊r * Real.sqrt ((H ^ 10) ^ 3 / τ)⌋₊ : ℝ) ≤
        r * Real.sqrt ((H ^ 10) ^ 3 / τ) := Nat.floor_le (by positivity)
    _ ≤ r * Real.sqrt ((H ^ 10) ^ 3) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv) hr
    _ = r * H ^ 15 := by
      rw [show (H ^ 10) ^ 3 = (H ^ 15) ^ 2 by ring, Real.sqrt_sq (by positivity)]

theorem pair_error_le_inverse_pow
    {n r H : ℝ} (hr : 0 < r) (hH : r ≤ H)
    (hn : n ≤ r * H ^ 15) :
    n * H ^ 6 / (H ^ 10) ^ 3 ≤ 1 / r ^ 8 := by
  have hH0 : 0 < H := hr.trans_le hH
  calc
    n * H ^ 6 / (H ^ 10) ^ 3 ≤
        (r * H ^ 15) * H ^ 6 / (H ^ 10) ^ 3 := by gcongr
    _ = r / H ^ 9 := by field_simp
    _ ≤ r / r ^ 9 := by gcongr
    _ = 1 / r ^ 8 := by field_simp

theorem sample_floor_square_bound
    {r N τ : ℝ} (hr : 0 ≤ r) (hN : 0 ≤ N) (hτ : 0 < τ) :
    (⌊r * Real.sqrt (N ^ 3 / τ)⌋₊ : ℝ) ^ 2 * τ ≤ r ^ 2 * N ^ 3 := by
  have ha : 0 ≤ r * Real.sqrt (N ^ 3 / τ) := by positivity
  have hf := Nat.floor_le ha
  have hf0 : 0 ≤ (⌊r * Real.sqrt (N ^ 3 / τ)⌋₊ : ℝ) := Nat.cast_nonneg _
  have hsq : (⌊r * Real.sqrt (N ^ 3 / τ)⌋₊ : ℝ) ^ 2 ≤
      (r * Real.sqrt (N ^ 3 / τ)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hf) (add_nonneg ha hf0)]
  calc
    (⌊r * Real.sqrt (N ^ 3 / τ)⌋₊ : ℝ) ^ 2 * τ ≤
        (r * Real.sqrt (N ^ 3 / τ)) ^ 2 * τ :=
      mul_le_mul_of_nonneg_right hsq hτ.le
    _ = r ^ 2 * N ^ 3 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ N ^ 3 / τ)]
      field_simp

theorem triple_error_le_log_majorant
    {n r N τ h C L : ℝ} (hr : 0 < r) (hN : 0 < N) (hτ : 0 < τ)
    (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hsample : n ^ 2 * τ ≤ r ^ 2 * N ^ 3)
    (hmodulus : h ≤ C * τ * r ^ 30) :
    n ^ 2 * L * h / (N ^ 3 * r ^ 41) ≤ C * L / r ^ 9 := by
  have hnratio : n ^ 2 * τ / N ^ 3 ≤ r ^ 2 :=
    (div_le_iff₀ (pow_pos hN 3)).2 hsample
  have hhratio : h / τ ≤ C * r ^ 30 :=
    (div_le_iff₀ hτ).2 (by nlinarith [hmodulus])
  calc
    n ^ 2 * L * h / (N ^ 3 * r ^ 41) =
        (n ^ 2 * τ / N ^ 3) * (h / τ) * L / r ^ 41 := by
      field_simp
    _ ≤ r ^ 2 * (C * r ^ 30) * L / r ^ 41 := by gcongr
    _ = C * L / r ^ 9 := by field_simp

theorem tendsto_alteration_error_majorant
    {α : Type*} {l : Filter α} {r N : α → ℝ} {A : ℝ}
    (hr : Tendsto r l atTop)
    (hbound : ∀ᶠ i in l, 1 ≤ N i ∧ N i ≤ Real.rpow (r i) A)
    (Cpair Ctriple : ℝ) :
    Tendsto (fun i => Cpair / (r i) ^ 8 +
      Ctriple * ((Real.log (2 * N i)) ^ 2 / (r i) ^ 9)) l (𝓝 0) := by
  have hpair : Tendsto (fun i => Cpair / (r i) ^ 8) l (𝓝 0) := by
    simpa [div_eq_mul_inv, inv_pow] using
      ((tendsto_inv_atTop_zero.comp hr).pow 8).const_mul Cpair
  simpa using hpair.add
    ((tendsto_box_log_sq_div_pow_nine hr hbound).const_mul Ctriple)

theorem alteration_error_eventually_lt_one
    {α : Type*} {l : Filter α} {r N Z : α → ℝ} {A Cpair Ctriple : ℝ}
    (hr : Tendsto r l atTop)
    (hbound : ∀ᶠ i in l, 1 ≤ N i ∧ N i ≤ Real.rpow (r i) A)
    (hZ : ∀ᶠ i in l, Z i ≤ Cpair / (r i) ^ 8 +
      Ctriple * ((Real.log (2 * N i)) ^ 2 / (r i) ^ 9)) :
    ∀ᶠ i in l, Z i < 1 := by
  have hsmall := (tendsto_alteration_error_majorant hr hbound Cpair Ctriple).eventually_lt_const (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hZ, hsmall] with i hi hi'
  exact hi.trans_lt hi'

end Problem355

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.FinalScalingBridge
namespace OAI


noncomputable section

namespace Problem355

theorem triangleAreasAtLeast_of_scaled
    {P : Finset Point} {n : ℕ} {r : ℝ} (hn : 3 ≤ n) (hr : 64 ≤ r)
    (hsize : (n : ℝ) ≤ Real.rpow r (100000 * (heilbronnK : ℝ)))
    (harea : ∀ p ∈ P, ∀ q ∈ P, ∀ s ∈ P,
      p ≠ q → p ≠ s → q ≠ s →
        r ^ 2 / 64 ≤ (n : ℝ) ^ 2 * triangleArea p q s) :
    triangleAreasAtLeast P (Real.rpow (n : ℝ) (-2 + heilbronnExponent)) := by
  have hK : 0 < (heilbronnK : ℝ) := by
    by_contra h
    have he : 100000 * (heilbronnK : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt h)
    have hp : Real.rpow r (100000 * (heilbronnK : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) he
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  intro p hp q hq s hs hpq hps hqs
  exact scaled_area_implies_heilbronn_power hn0 hr hK hsize
    (harea p hp q hq s hs hpq hps hqs)

theorem heilbronn_power_lower_bound_of_scaled_configurations
    (hconfig : ∀ m : ℕ, ∃ n : ℕ, ∃ P : Finset Point, ∃ r : ℝ,
      m ≤ n ∧ 3 ≤ n ∧ P.card = n ∧ pointsInUnitSquare P ∧
      64 ≤ r ∧ (n : ℝ) ≤ Real.rpow r (100000 * (heilbronnK : ℝ)) ∧
      (∀ p ∈ P, ∀ q ∈ P, ∀ s ∈ P,
        p ≠ q → p ≠ s → q ≠ s →
          r ^ 2 / 64 ≤ (n : ℝ) ^ 2 * triangleArea p q s)) :
    0 < heilbronnExponent ∧
      ∃ n : ℕ → ℕ, ∃ P : ℕ → Finset Point,
        Filter.Tendsto n Filter.atTop Filter.atTop ∧
        ∀ j : ℕ, 3 ≤ n j ∧ (P j).card = n j ∧ pointsInUnitSquare (P j) ∧
          triangleAreasAtLeast (P j)
            (Real.rpow (n j : ℝ) (-2 + heilbronnExponent)) := by
  obtain ⟨n₀, P₀, r₀, _, hn₀, _, _, hr₀, hsize₀, _⟩ := hconfig 0
  have hK : 0 < (heilbronnK : ℝ) := by
    by_contra h
    have he : 100000 * (heilbronnK : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt h)
    have hp : Real.rpow r₀ (100000 * (heilbronnK : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) he
    have hn' : (3 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
    linarith
  refine ⟨one_div_pos.mpr (mul_pos (by norm_num) hK), ?_⟩
  choose n P r hlarge hthree hcard hsquare hr hsize harea using hconfig
  refine ⟨n, P, Filter.tendsto_atTop_mono hlarge Filter.tendsto_id, ?_⟩
  intro j
  refine ⟨hthree j, hcard j, hsquare j, ?_⟩
  exact triangleAreasAtLeast_of_scaled (hthree j) (hr j) (hsize j) (harea j)

theorem heilbronn_power_lower_bound_of_floor_configurations
    (r N τ : ℕ → ℝ)
    (hr : Filter.Tendsto r Filter.atTop Filter.atTop)
    (hscale : ∀ᶠ j in Filter.atTop, 0 < N j ∧ 0 < τ j ∧ τ j ≤ (N j) ^ 3)
    (hsize : ∀ᶠ j in Filter.atTop,
      (⌊r j * Real.sqrt ((N j) ^ 3 / τ j)⌋₊ : ℝ) ≤
        Real.rpow (r j) (100000 * (heilbronnK : ℝ)))
    (hconfig : ∀ᶠ j in Filter.atTop, ∃ P : Finset Point,
      P.card = ⌊r j * Real.sqrt ((N j) ^ 3 / τ j)⌋₊ ∧
      pointsInUnitSquare P ∧ triangleAreasAtLeast P (τ j / (16 * (N j) ^ 3))) :
    0 < heilbronnExponent ∧
      ∃ n : ℕ → ℕ, ∃ P : ℕ → Finset Point,
        Filter.Tendsto n Filter.atTop Filter.atTop ∧
        ∀ j : ℕ, 3 ≤ n j ∧ (P j).card = n j ∧ pointsInUnitSquare (P j) ∧
          triangleAreasAtLeast (P j)
            (Real.rpow (n j : ℝ) (-2 + heilbronnExponent)) := by
  have ha : Filter.Tendsto (fun j => r j * Real.sqrt ((N j) ^ 3 / τ j))
      Filter.atTop Filter.atTop := tendsto_real_sample_atTop hr (hscale.mono fun _ hj => hj.2)
  obtain ⟨hn, hfloor⟩ := floor_sample_properties ha
  apply heilbronn_power_lower_bound_of_scaled_configurations
  intro m
  have hevent := (hn.eventually_ge_atTop m).and
    (hfloor.and ((hr.eventually_ge_atTop 64).and (hscale.and (hsize.and hconfig))))
  obtain ⟨j, hm, ⟨hthree, hhalf⟩, hr64, ⟨hN, hτ, hτN⟩, hbound, P, hcard,
      hsquare, harea⟩ := hevent.exists
  refine ⟨⌊r j * Real.sqrt ((N j) ^ 3 / τ j)⌋₊, P, r j,
    hm, hthree, hcard, hsquare, hr64, hbound, ?_⟩
  intro p hp q hq s hs hpq hps hqs
  exact sample_size_scaled_area (by linarith) hN hτ hhalf
    (harea p hp q hq s hs hpq hps hqs)

end Problem355

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.ParameterConclusion
namespace OAI


noncomputable section

namespace Problem355.Parameters

namespace PrimeParameterData

variable {k r : ℕ}

def sampleCard (P : PrimeParameterData k r) : ℕ :=
  ⌊(r : ℝ) * Real.sqrt ((P.N : ℝ) ^ 3 / (P.tau : ℝ))⌋₊

lemma sampleCard_le_power (P : PrimeParameterData k r) :
    (P.sampleCard : ℝ) ≤ Real.rpow (r : ℝ) (100000 * (k : ℝ)) := by
  have hr : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast P.r_pos
  obtain ⟨hN, ht, _, _, hbox⟩ := P.real_bounds
  apply sample_size_le_real_power hr hN ht (by have := P.two_le_k; omega) hbox
  exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg r) (Real.sqrt_nonneg _))

end PrimeParameterData

theorem heilbronn_power_lower_bound_of_parameter_configurations
    {r : ℕ → ℕ} (D : (j : ℕ) → PrimeParameterData heilbronnK (r j))
    (hr : Filter.Tendsto r Filter.atTop Filter.atTop)
    (hconfig : ∀ᶠ j in Filter.atTop, ∃ P : Finset Point,
      P.card = (D j).sampleCard ∧ pointsInUnitSquare P ∧
      triangleAreasAtLeast P ((D j).tau / (16 * ((D j).N : ℝ) ^ 3))) :
    0 < heilbronnExponent ∧
      ∃ n : ℕ → ℕ, ∃ P : ℕ → Finset Point,
        Filter.Tendsto n Filter.atTop Filter.atTop ∧
        ∀ j : ℕ, 3 ≤ n j ∧ (P j).card = n j ∧ pointsInUnitSquare (P j) ∧
          triangleAreasAtLeast (P j)
            (Real.rpow (n j : ℝ) (-2 + heilbronnExponent)) := by
  have hrR : Filter.Tendsto (fun j => (r j : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hr
  apply heilbronn_power_lower_bound_of_floor_configurations
    (fun j => (r j : ℝ)) (fun j => ((D j).N : ℝ))
    (fun j => ((D j).tau : ℝ)) hrR
  · exact Filter.Eventually.of_forall fun j =>
      ⟨Nat.cast_pos.mpr (D j).N_pos, Nat.cast_pos.mpr (D j).tau_pos,
        (D j).real_bounds.2.2.1⟩
  · exact Filter.Eventually.of_forall fun j => (D j).sampleCard_le_power
  · exact hconfig

theorem heilbronn_power_lower_bound_of_large_prime_configurations
    (hconstruction : ∃ r0 : ℕ, ∀ r : ℕ, r0 ≤ r → r.Prime → Odd r →
      ∀ D : PrimeParameterData heilbronnK r, ∃ P : Finset Point,
        P.card = D.sampleCard ∧ pointsInUnitSquare P ∧
        triangleAreasAtLeast P (D.tau / (16 * (D.N : ℝ) ^ 3))) :
    0 < heilbronnExponent ∧
      ∃ n : ℕ → ℕ, ∃ P : ℕ → Finset Point,
        Filter.Tendsto n Filter.atTop Filter.atTop ∧
        ∀ j : ℕ, 3 ≤ n j ∧ (P j).card = n j ∧ pointsInUnitSquare (P j) ∧
          triangleAreasAtLeast (P j)
            (Real.rpow (n j : ℝ) (-2 + heilbronnExponent)) := by
  obtain ⟨r0, hconstruction⟩ := hconstruction
  obtain ⟨r, D, hr, hprime⟩ := exists_heilbronn_parameter_sequence
  apply heilbronn_power_lower_bound_of_parameter_configurations D hr
  filter_upwards [hr.eventually_ge_atTop r0] with j hj
  exact hconstruction (r j) hj (hprime j).1 (hprime j).2.1 (D j)

end Problem355.Parameters

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.ConditionalSamples
namespace OAI


namespace Problem355.ConditionalSamples

noncomputable section

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

def productWeight (μ : α → ℝ) (x : ι → α) : ℝ := ∏ i, μ (x i)

lemma sum_productWeight (μ : α → ℝ) (hμ : ∑ a, μ a = 1) :
    ∑ x : ι → α, productWeight μ x = 1 := by
  classical
  have h := (Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset α))
    (fun _ a => μ a)).symm
  simpa [productWeight, hμ] using h

omit [Fintype α] [DecidableEq ι] in
lemma productWeight_nonneg (μ : α → ℝ) (hμ : ∀ a, 0 ≤ μ a) (x : ι → α) :
    0 ≤ productWeight μ x :=
  Finset.prod_nonneg fun i _ => hμ (x i)

omit [Fintype α] [DecidableEq ι] in
lemma productWeight_split (μ : α → ℝ) (p : ι → Prop) [DecidablePred p]
    (x : ι → α) : productWeight μ x =
      productWeight μ (fun i : {i // p i} => x i) *
        productWeight μ (fun i : {i // ¬p i} => x i) := by
  exact (Fintype.prod_subtype_mul_prod_subtype p (fun i => μ (x i))).symm

lemma sum_productWeight_restrict (μ : α → ℝ) (hμ : ∑ a, μ a = 1)
    (p : ι → Prop) [DecidablePred p] (F : ({i // p i} → α) → ℝ) :
    (∑ x : ι → α, productWeight μ x * F (fun i => x i)) =
      ∑ y : {i // p i} → α, productWeight μ y * F y := by
  classical
  let e := Equiv.piEquivPiSubtypeProd p (fun _ : ι => α)
  calc
    (∑ x : ι → α, productWeight μ x * F (fun i => x i)) =
        ∑ yz : ({i // p i} → α) × ({i // ¬p i} → α),
          (productWeight μ yz.1 * productWeight μ yz.2) * F yz.1 := by
      apply Fintype.sum_equiv e
      intro x
      rw [productWeight_split μ p x]
      rfl
    _ = ∑ y : {i // p i} → α, productWeight μ y * F y := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro y _
      calc
        (∑ z : {i // ¬p i} → α,
            (productWeight μ y * productWeight μ z) * F y) =
            ∑ z : {i // ¬p i} → α,
              (productWeight μ y * F y) * productWeight μ z := by
          apply Finset.sum_congr rfl
          intro z _
          ring
        _ = productWeight μ y * F y := by
          rw [← Finset.mul_sum, sum_productWeight μ hμ, mul_one]

lemma sum_productWeight_comp {κ : Type*} [Fintype κ] [DecidableEq κ]
    (μ : α → ℝ) (hμ : ∑ a, μ a = 1) (e : κ → ι)
    (he : Function.Injective e) (F : (κ → α) → ℝ) :
    (∑ x : ι → α, productWeight μ x * F (x ∘ e)) =
      ∑ y : κ → α, productWeight μ y * F y := by
  classical
  let : Fintype (Set.range e) := Subtype.fintype _
  let er : κ ≃ Set.range e := Equiv.ofInjective e he
  let ar := Equiv.piCongrLeft (fun _ : Set.range e => α) er
  have hrestrict := sum_productWeight_restrict μ hμ
    (fun i => i ∈ Set.range e) (fun y => F (fun j => y (er j)))
  change (∑ x : ι → α, productWeight μ x * F (x ∘ e)) = _ at hrestrict
  rw [hrestrict]
  apply Fintype.sum_equiv ar.symm
  intro y
  have hprod : productWeight μ y = productWeight μ (ar.symm y) := by
    exact (er.prod_comp (fun i => μ (y i))).symm
  rw [hprod]
  rfl

variable {Θ : Type*}

def sharedWeight (ρ : Θ → ℝ) (μ : Θ → α → ℝ) (z : Θ × (ι → α)) : ℝ :=
  ρ z.1 * productWeight (μ z.1) z.2

omit [Fintype α] [DecidableEq ι] in
lemma sharedWeight_nonneg (ρ : Θ → ℝ) (μ : Θ → α → ℝ)
    (hρ : ∀ θ, 0 ≤ ρ θ) (hμ : ∀ θ a, 0 ≤ μ θ a) (z : Θ × (ι → α)) :
    0 ≤ sharedWeight ρ μ z :=
  mul_nonneg (hρ z.1) (productWeight_nonneg (μ z.1) (hμ z.1) z.2)

lemma sum_sharedWeight [Fintype Θ] (ρ : Θ → ℝ) (μ : Θ → α → ℝ)
    (hρ : ∑ θ, ρ θ = 1) (hμ : ∀ θ, ∑ a, μ θ a = 1) :
    ∑ z : Θ × (ι → α), sharedWeight ρ μ z = 1 := by
  classical
  simp only [sharedWeight, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, sum_productWeight _ (hμ _), mul_one]
  exact hρ

lemma shared_marginal [Fintype Θ] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : Θ → ℝ) (μ : Θ → α → ℝ) (hμ : ∀ θ, ∑ a, μ θ a = 1)
    (e : κ → ι) (he : Function.Injective e) (F : Θ → (κ → α) → ℝ) :
    (∑ z : Θ × (ι → α), sharedWeight ρ μ z * F z.1 (z.2 ∘ e)) =
      ∑ z : Θ × (κ → α), sharedWeight ρ μ z * F z.1 z.2 := by
  classical
  simp only [sharedWeight, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro θ _
  rw [sum_productWeight_comp (μ θ) (hμ θ) e he (F θ)]

lemma shared_pair_marginal [Fintype Θ]
    (ρ : Θ → ℝ) (μ : Θ → α → ℝ) (hμ : ∀ θ, ∑ a, μ θ a = 1)
    {i j : ι} (hij : i ≠ j) (F : Θ → α → α → ℝ) :
    (∑ z : Θ × (ι → α), sharedWeight ρ μ z * F z.1 (z.2 i) (z.2 j)) =
      ∑ z : Θ × (Fin 2 → α), sharedWeight ρ μ z * F z.1 (z.2 0) (z.2 1) := by
  have he : Function.Injective (![i, j] : Fin 2 → ι) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  simpa using shared_marginal ρ μ hμ (![i, j] : Fin 2 → ι) he
    (fun θ x => F θ (x 0) (x 1))

lemma shared_triple_marginal [Fintype Θ]
    (ρ : Θ → ℝ) (μ : Θ → α → ℝ) (hμ : ∀ θ, ∑ a, μ θ a = 1)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (F : Θ → α → α → α → ℝ) :
    (∑ z : Θ × (ι → α), sharedWeight ρ μ z * F z.1 (z.2 i) (z.2 j) (z.2 k)) =
      ∑ z : Θ × (Fin 3 → α),
        sharedWeight ρ μ z * F z.1 (z.2 0) (z.2 1) (z.2 2) := by
  have he : Function.Injective (![i, j, k] : Fin 3 → ι) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  simpa using shared_marginal ρ μ hμ (![i, j, k] : Fin 3 → ι) he
    (fun θ x => F θ (x 0) (x 1) (x 2))

end
end Problem355.ConditionalSamples

end OAI

-- OAI.Geometry.HeilbronnTriangle.SharedGeometricAlteration
namespace OAI


open Finset

noncomputable section

namespace Problem355.SharedGeometricAlteration

lemma triangleArea_swap_left (p q r : Point) : triangleArea p q r = triangleArea q p r := by
  unfold triangleArea
  have h : (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) =
      -((p.1 - q.1) * (r.2 - q.2) - (p.2 - q.2) * (r.1 - q.1)) := by ring
  rw [h, abs_neg]

lemma triangleArea_swap_right (p q r : Point) : triangleArea p q r = triangleArea p r q := by
  unfold triangleArea
  have h : (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) =
      -((r.1 - p.1) * (q.2 - p.2) - (r.2 - p.2) * (q.1 - p.1)) := by ring
  rw [h, abs_neg]

lemma pair_collision_iff {I : Type*} [DecidableEq I] (S : Finset I) (f : I → Point)
    {i j : I} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    {i, j} ∈ Alteration.collisionEdges S f ↔ f i = f j := by
  classical
  constructor
  · intro h
    simp only [Alteration.collisionEdges, mem_filter] at h
    obtain ⟨u, hu, v, hv, huv, he⟩ := h.2
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> aesop
  · exact Alteration.pair_mem_collisionEdges S f hi hj hij

lemma triple_bad_iff {I : Type*} [DecidableEq I] (S : Finset I) (f : I → Point)
    (a : ℝ) {i j k : I} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    {i, j, k} ∈ Alteration.badTripleEdges S f (Alteration.smallTriangle a) ↔
      Alteration.smallTriangle a (f i) (f j) (f k) := by
  classical
  constructor
  · intro h
    obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw, he⟩ := (mem_filter.mp h).2
    simp only [mem_insert, mem_singleton] at hu hv hw
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      rcases hw with rfl | rfl | rfl <;>
      simp_all [Alteration.smallTriangle, ne_comm, triangleArea_swap_left, triangleArea_swap_right]
  · exact Alteration.triple_mem_badTripleEdges S f (Alteration.smallTriangle a)
      hi hj hk hij hik hjk

variable {Θ X : Type*} [Fintype Θ] [Fintype X]

def pairMass (ρ : Θ → ℝ) (μ : Θ → X → ℝ) (point : Θ → X → Point) : ℝ := by
  classical
  exact ∑ z : Θ × (Fin 2 → X),
    if point z.1 (z.2 0) = point z.1 (z.2 1)
      then ConditionalSamples.sharedWeight ρ μ z else 0

def tripleMass (ρ : Θ → ℝ) (μ : Θ → X → ℝ) (point : Θ → X → Point) (a : ℝ) : ℝ := by
  classical
  exact ∑ z : Θ × (Fin 3 → X),
    if Alteration.smallTriangle a (point z.1 (z.2 0)) (point z.1 (z.2 1))
        (point z.1 (z.2 2))
      then ConditionalSamples.sharedWeight ρ μ z else 0

theorem exists_configuration (m n : ℕ) (hn : n ≤ m) (a p q : ℝ)
    (ρ : Θ → ℝ) (μ : Θ → X → ℝ) (point : Θ → X → Point)
    (hρ0 : ∀ θ, 0 ≤ ρ θ) (hρ1 : ∑ θ, ρ θ = 1)
    (hμ0 : ∀ θ x, 0 ≤ μ θ x) (hμ1 : ∀ θ, ∑ x, μ θ x = 1)
    (hsquare : ∀ θ x, pointInUnitSquare (point θ x))
    (hpair : pairMass ρ μ point ≤ p) (htriple : tripleMass ρ μ point a ≤ q)
    (hbudget : (Nat.choose m 2 : ℝ) * p + (Nat.choose m 3 : ℝ) * q <
      ((m - n + 1 : ℕ) : ℝ)) :
    ∃ P : Finset Point, P.card = n ∧ pointsInUnitSquare P ∧ triangleAreasAtLeast P a := by
  classical
  let W : Θ × (Fin m → X) → ℝ := ConditionalSamples.sharedWeight ρ μ
  let f : (Θ × (Fin m → X)) → Fin m → Point := fun z i => point z.1 (z.2 i)
  apply Alteration.exists_point_configuration_of_marginal_bounds
    (univ : Finset (Θ × (Fin m → X))) W (univ : Finset (Fin m)) f n a
    (fun z _ => ConditionalSamples.sharedWeight_nonneg ρ μ hρ0 hμ0 z)
    (ConditionalSamples.sum_sharedWeight ρ μ hρ1 hμ1)
    (fun z _ i _ => hsquare z.1 (z.2 i)) (by simpa using hn) p q
  · intro e he
    obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp he).2
    have hiff (z : Θ × (Fin m → X)) :
        {i, j} ∈ Alteration.collisionEdges univ (f z) ↔
          point z.1 (z.2 i) = point z.1 (z.2 j) :=
      pair_collision_iff univ (f z) (mem_univ i) (mem_univ j) hij
    have hm := ConditionalSamples.shared_pair_marginal ρ μ hμ1 hij
      (fun θ x y => if point θ x = point θ y then (1 : ℝ) else 0)
    have heq : (∑ z : Θ × (Fin m → X),
        if {i, j} ∈ Alteration.collisionEdges univ (f z) then W z else 0) =
          pairMass ρ μ point := by
      simp_rw [hiff]
      simpa only [W, pairMass, mul_ite, mul_one, mul_zero] using hm
    exact heq.trans_le hpair
  · intro e he
    obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := card_eq_three.mp (mem_powersetCard.mp he).2
    have hiff (z : Θ × (Fin m → X)) :
        {i, j, k} ∈ Alteration.badTripleEdges univ (f z) (Alteration.smallTriangle a) ↔
          Alteration.smallTriangle a (point z.1 (z.2 i)) (point z.1 (z.2 j))
            (point z.1 (z.2 k)) :=
      triple_bad_iff univ (f z) a (mem_univ i) (mem_univ j) (mem_univ k) hij hik hjk
    have hm := ConditionalSamples.shared_triple_marginal ρ μ hμ1 hij hik hjk
      (fun θ x y z => if Alteration.smallTriangle a (point θ x) (point θ y) (point θ z)
        then (1 : ℝ) else 0)
    have heq : (∑ z : Θ × (Fin m → X),
        if {i, j, k} ∈ Alteration.badTripleEdges univ (f z) (Alteration.smallTriangle a)
          then W z else 0) = tripleMass ρ μ point a := by
      simp_rw [hiff]
      simpa only [W, tripleMass, mul_ite, mul_one, mul_zero] using hm
    exact heq.trans_le htriple
  · simpa using hbudget

end Problem355.SharedGeometricAlteration

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.SamplingErrors
namespace OAI


namespace Problem355.SamplingErrors

lemma log_bound_of_polynomial_bound {r N : ℝ} {m : ℕ}
    (hr : 1 ≤ r) (hN1 : 1 ≤ N) (hN : N ≤ r ^ m) :
    0 ≤ Real.log (2 * N) ∧ Real.log (2 * N) ≤ (m + 1 : ℝ) * r := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hN0 : 0 < N := lt_of_lt_of_le (by norm_num) hN1
  have hlogr : Real.log r ≤ r := Real.log_le_self hr0.le
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogN : Real.log N ≤ (m : ℝ) * Real.log r := by
    simpa only [Real.log_pow] using Real.log_le_log hN0 hN
  constructor
  · apply Real.log_nonneg
    linarith
  · rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hN0.ne']
    have hm : (m : ℝ) * Real.log r ≤ (m : ℝ) * r :=
      mul_le_mul_of_nonneg_left hlogr (Nat.cast_nonneg m)
    nlinarith

lemma pair_error_le {r H n : ℝ} (hr : 1 ≤ r) (hH : r ≤ H)
    (hn : n ≤ r * H ^ 15) :
    n * H ^ 6 / (H ^ 10) ^ 3 ≤ 1 / r ^ 8 := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hH0 : 0 < H := hr0.trans_le hH
  calc
    n * H ^ 6 / (H ^ 10) ^ 3 ≤
        (r * H ^ 15) * H ^ 6 / (H ^ 10) ^ 3 := by
      gcongr
    _ = r / H ^ 9 := by field_simp
    _ ≤ r / r ^ 9 := by gcongr
    _ = 1 / r ^ 8 := by field_simp

lemma triple_error_le {r N n τ h B L A : ℝ}
    (hr : 1 ≤ r) (hN : 0 < N) (ht : 0 < τ)
    (hh0 : 0 ≤ h)
    (hn : n ^ 2 * τ ≤ r ^ 2 * N ^ 3)
    (hh : h ≤ 3 * B * τ) (hB : B ≤ r ^ 31)
    (hL : L ^ 2 ≤ A ^ 2 * r ^ 2) :
    n ^ 2 * L ^ 2 * h / (N ^ 3 * r ^ 41) ≤ 3 * A ^ 2 / r ^ 6 := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hn' : n ^ 2 ≤ r ^ 2 * N ^ 3 / τ := (le_div_iff₀ ht).mpr hn
  calc
    n ^ 2 * L ^ 2 * h / (N ^ 3 * r ^ 41) ≤
        (r ^ 2 * N ^ 3 / τ) * (A ^ 2 * r ^ 2) * (3 * B * τ) /
          (N ^ 3 * r ^ 41) := by
      gcongr
    _ ≤ (r ^ 2 * N ^ 3 / τ) * (A ^ 2 * r ^ 2) * (3 * r ^ 31 * τ) /
          (N ^ 3 * r ^ 41) := by
      gcongr
    _ = 3 * A ^ 2 / r ^ 6 := by field_simp

lemma sample_le_power {r H n τ : ℝ} (hr : 1 ≤ r) (hH : r ≤ H)
    (ht : 1 ≤ τ) (hn : n ^ 2 * τ ≤ r ^ 2 * (H ^ 10) ^ 3) :
    n ≤ r * H ^ 15 := by
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr
  have hH0 : 0 ≤ H := hr0.trans hH
  have hnn : n ^ 2 ≤ n ^ 2 * τ := le_mul_of_one_le_right (sq_nonneg n) ht
  have heq : (r * H ^ 15) ^ 2 = r ^ 2 * (H ^ 10) ^ 3 := by ring
  have hpos : 0 ≤ r * H ^ 15 := by positivity
  nlinarith

lemma triple_error_log_le {r H n τ h B : ℝ} {m : ℕ}
    (hr : 1 ≤ r) (hH : r ≤ H) (ht : 1 ≤ τ) (hh0 : 0 ≤ h)
    (hn : n ^ 2 * τ ≤ r ^ 2 * (H ^ 10) ^ 3)
    (hh : h ≤ 3 * B * τ) (hB : B ≤ r ^ 31)
    (hpoly : H ^ 10 ≤ r ^ m) :
    n ^ 2 * (Real.log (2 * H ^ 10)) ^ 2 * h /
      ((H ^ 10) ^ 3 * r ^ 41) ≤ 3 * (m + 1 : ℝ) ^ 2 / r ^ 6 := by
  have hH1 : 1 ≤ H := hr.trans hH
  have hN1 : 1 ≤ H ^ 10 := one_le_pow₀ hH1
  have hlog := log_bound_of_polynomial_bound hr hN1 hpoly
  apply triple_error_le hr (lt_of_lt_of_le (by norm_num) hN1)
    (lt_of_lt_of_le (by norm_num) ht) hh0 hn hh hB
  simpa only [mul_pow] using (sq_le_sq₀ hlog.1 (by positivity)).mpr hlog.2

lemma errors_small {r A Cpair Ctriple epair etriple : ℝ}
    (hr : 1 ≤ r) (hCp : 0 ≤ Cpair) (hCt : 0 ≤ Ctriple)
    (hp : epair ≤ 1 / r ^ 8) (ht : etriple ≤ 3 * A ^ 2 / r ^ 6)
    (hlarge : 4 * Cpair + 24 * Ctriple * A ^ 2 < r) :
    4 * Cpair * epair + 8 * Ctriple * etriple < 1 := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hr8 : r ≤ r ^ 8 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hr (by norm_num : 1 ≤ 8))
  have hr6 : r ≤ r ^ 6 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hr (by norm_num : 1 ≤ 6))
  calc
    4 * Cpair * epair + 8 * Ctriple * etriple ≤
        4 * Cpair * (1 / r ^ 8) + 8 * Ctriple * (3 * A ^ 2 / r ^ 6) :=
      add_le_add (mul_le_mul_of_nonneg_left hp (by positivity))
        (mul_le_mul_of_nonneg_left ht (by positivity))
    _ = (4 * Cpair) / r ^ 8 + (24 * Ctriple * A ^ 2) / r ^ 6 := by ring
    _ ≤ (4 * Cpair) / r + (24 * Ctriple * A ^ 2) / r :=
      add_le_add (div_le_div_of_nonneg_left (by positivity) hr0 hr8)
        (div_le_div_of_nonneg_left (by positivity) hr0 hr6)
    _ = (4 * Cpair + 24 * Ctriple * A ^ 2) / r := by ring
    _ < 1 := (div_lt_one hr0).mpr hlarge

theorem relative_error_lt_one {r H n τ h B Cpair Ctriple : ℝ} {m : ℕ}
    (hr : 1 ≤ r) (hH : r ≤ H) (ht : 1 ≤ τ) (hh0 : 0 ≤ h)
    (hn : n ^ 2 * τ ≤ r ^ 2 * (H ^ 10) ^ 3)
    (hh : h ≤ 3 * B * τ) (hB : B ≤ r ^ 31)
    (hpoly : H ^ 10 ≤ r ^ m)
    (hCp : 0 ≤ Cpair) (hCt : 0 ≤ Ctriple)
    (hlarge : 4 * Cpair + 24 * Ctriple * (m + 1 : ℝ) ^ 2 < r) :
    4 * Cpair * (n * H ^ 6 / (H ^ 10) ^ 3) +
      8 * Ctriple * (n ^ 2 * (Real.log (2 * H ^ 10)) ^ 2 * h /
        ((H ^ 10) ^ 3 * r ^ 41)) < 1 := by
  exact errors_small hr hCp hCt
    (pair_error_le hr hH (sample_le_power hr hH ht hn))
    (triple_error_log_le hr hH ht hh0 hn hh hB hpoly) hlarge

end Problem355.SamplingErrors

end OAI

-- OAI.Geometry.HeilbronnTriangle.FinalSampling
namespace OAI


noncomputable section

namespace Problem355.FinalSampling

open Finset

lemma deletion_margin {n : ℕ} {p q : ℝ} (hn : 0 < n)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hrelative : 4 * (n : ℝ) * p + 8 * (n : ℝ) ^ 2 * q < 1) :
    (Nat.choose (2 * n) 2 : ℝ) * p + (Nat.choose (2 * n) 3 : ℝ) * q <
      ((2 * n - n + 1 : ℕ) : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc2 : (Nat.choose (2 * n) 2 : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
    have hc : (Nat.choose (2 * n) 2 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast Nat.choose_le_pow (2 * n) 2
    norm_num [mul_pow] at hc
    exact hc
  have hc3 : (Nat.choose (2 * n) 3 : ℝ) ≤ 8 * (n : ℝ) ^ 3 := by
    have hc : (Nat.choose (2 * n) 3 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ 3 := by
      exact_mod_cast Nat.choose_le_pow (2 * n) 3
    norm_num [mul_pow] at hc
    exact hc
  calc
    (Nat.choose (2 * n) 2 : ℝ) * p + (Nat.choose (2 * n) 3 : ℝ) * q ≤
        4 * (n : ℝ) ^ 2 * p + 8 * (n : ℝ) ^ 3 * q :=
      add_le_add (mul_le_mul_of_nonneg_right hc2 hp)
        (mul_le_mul_of_nonneg_right hc3 hq)
    _ = (4 * (n : ℝ) * p + 8 * (n : ℝ) ^ 2 * q) * n := by ring
    _ < (n : ℝ) := by simpa using mul_lt_mul_of_pos_right hrelative hn0
    _ < ((2 * n - n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show n < 2 * n - n + 1 by omega)

theorem power_configuration_of_marginal_bounds
    {Ω ι : Type*} [DecidableEq ι]
    (outcomes : Finset Ω) (weight : Ω → ℝ) (S : Finset ι)
    (f : Ω → ι → Point) (n : ℕ)
    (r H τ h B Cpair Ctriple : ℝ) (m : ℕ)
    (hn : 3 ≤ n) (hcard : S.card = 2 * n)
    (hr : 64 ≤ r) (hH : r ≤ H) (ht : 1 ≤ τ) (hh0 : 0 ≤ h)
    (hsample : (n : ℝ) ^ 2 * τ ≤ r ^ 2 * (H ^ 10) ^ 3)
    (hh : h ≤ 3 * B * τ) (hB : B ≤ r ^ 31)
    (hpoly : H ^ 10 ≤ r ^ m)
    (hCp : 0 ≤ Cpair) (hCt : 0 ≤ Ctriple)
    (hlarge : 4 * Cpair + 24 * Ctriple * (m + 1 : ℝ) ^ 2 < r)
    (hsize : (n : ℝ) ≤ Real.rpow r (100000 * (heilbronnK : ℝ)))
    (harea : r ^ 2 / 64 ≤ (n : ℝ) ^ 2 * (τ / (16 * (H ^ 10) ^ 3)))
    (hweight : ∀ ω ∈ outcomes, 0 ≤ weight ω)
    (hnorm : ∑ ω ∈ outcomes, weight ω = 1)
    (hsquare : ∀ ω ∈ outcomes, ∀ i ∈ S, pointInUnitSquare (f ω i))
    (hpair : ∀ e ∈ S.powersetCard 2,
      (∑ ω ∈ outcomes,
        if e ∈ Alteration.collisionEdges S (f ω) then weight ω else 0) ≤
          Cpair * H ^ 6 / (H ^ 10) ^ 3)
    (htriple : ∀ e ∈ S.powersetCard 3,
      (∑ ω ∈ outcomes,
        if e ∈ Alteration.badTripleEdges S (f ω)
          (Alteration.smallTriangle (τ / (16 * (H ^ 10) ^ 3))) then weight ω else 0) ≤
          Ctriple * (Real.log (2 * H ^ 10)) ^ 2 * h /
            ((H ^ 10) ^ 3 * r ^ 41)) :
    ∃ P : Finset Point, P.card = n ∧ pointsInUnitSquare P ∧
      triangleAreasAtLeast P (Real.rpow (n : ℝ) (-2 + heilbronnExponent)) := by
  classical
  have hr1 : 1 ≤ r := by linarith
  have hH0 : 0 < H := lt_of_lt_of_le (by linarith : 0 < r) hH
  have hn0 : 0 < n := by omega
  have hrelative := SamplingErrors.relative_error_lt_one hr1 hH ht hh0
    hsample hh hB hpoly hCp hCt hlarge
  have hrelative' :
      4 * (n : ℝ) * (Cpair * H ^ 6 / (H ^ 10) ^ 3) +
      8 * (n : ℝ) ^ 2 * (Ctriple * (Real.log (2 * H ^ 10)) ^ 2 * h /
        ((H ^ 10) ^ 3 * r ^ 41)) < 1 := by
    convert hrelative using 1; ring
  have hbudget := deletion_margin hn0
    (show 0 ≤ Cpair * H ^ 6 / (H ^ 10) ^ 3 by positivity)
    (show 0 ≤ Ctriple * (Real.log (2 * H ^ 10)) ^ 2 * h /
      ((H ^ 10) ^ 3 * r ^ 41) by positivity) hrelative'
  obtain ⟨P, hPn, hPsquare, hParea⟩ :=
    Alteration.exists_point_configuration_of_marginal_bounds outcomes weight S f n
      (τ / (16 * (H ^ 10) ^ 3)) hweight hnorm hsquare
      (by rw [hcard]; omega) _ _ hpair htriple (by simpa [hcard] using hbudget)
  refine ⟨P, hPn, hPsquare, ?_⟩
  have hK : 0 < (heilbronnK : ℝ) := by
    by_contra hK
    have he : 100000 * (heilbronnK : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt hK)
    have hpow : Real.rpow r (100000 * (heilbronnK : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hr1 he
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpower := scaled_area_implies_heilbronn_power
    (show (0 : ℝ) < n by exact_mod_cast hn0) hr hK hsize harea
  have hpower' : Real.rpow (n : ℝ) (-2 + heilbronnExponent) ≤
      τ / (16 * (H ^ 10) ^ 3) := by
    simpa only [heilbronnExponent] using hpower
  intro p hp q hq s hs hpq hps hqs
  exact hpower'.trans (hParea p hp q hq s hs hpq hps hqs)

end Problem355.FinalSampling

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.ParameterSampling
namespace OAI


noncomputable section

namespace Problem355.ParameterSampling

open Parameters Parameters.PrimeParameterData

structure PointLaw where
  Environment : Type
  Column : Type
  environmentFintype : Fintype Environment
  columnFintype : Fintype Column
  rho : Environment → ℝ
  mu : Environment → Column → ℝ
  point : Environment → Column → Point
  rho_nonneg : ∀ θ, 0 ≤ rho θ
  rho_sum : @Finset.sum Environment ℝ _ Finset.univ rho = 1
  mu_nonneg : ∀ θ x, 0 ≤ mu θ x
  mu_sum : ∀ θ, @Finset.sum Column ℝ _ Finset.univ (mu θ) = 1
  in_square : ∀ θ x, pointInUnitSquare (point θ x)

attribute [instance] PointLaw.environmentFintype PointLaw.columnFintype

def PointLaw.pairProbability (L : PointLaw) : ℝ :=
  SharedGeometricAlteration.pairMass L.rho L.mu L.point

def PointLaw.tripleProbability (L : PointLaw) (a : ℝ) : ℝ :=
  SharedGeometricAlteration.tripleMass L.rho L.mu L.point a

lemma r_le_sampleCard {k r : ℕ} (D : PrimeParameterData k r) : r ≤ D.sampleCard := by
  have ht : (0 : ℝ) < D.tau := by exact_mod_cast D.tau_pos
  have hratio : (1 : ℝ) ≤ (D.N : ℝ) ^ 3 / D.tau :=
    (le_div_iff₀ ht).2 (by simpa using D.real_bounds.2.2.1)
  have hsqrt : (1 : ℝ) ≤ Real.sqrt ((D.N : ℝ) ^ 3 / D.tau) := by
    simpa using Real.sqrt_le_sqrt hratio
  apply Nat.le_floor
  simpa using mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg r)

lemma relative_error_lt_one {k r : ℕ} (D : PrimeParameterData k r)
    {Cp Ct : ℝ} (hCp : 0 ≤ Cp) (hCt : 0 ≤ Ct)
    (hlarge : 4 * Cp + 24 * Ct * (31620 * k + 1 : ℝ) ^ 2 < r) :
    4 * (D.sampleCard : ℝ) * (Cp * (D.M : ℝ) ^ 6 / (D.N : ℝ) ^ 3) +
      8 * (D.sampleCard : ℝ) ^ 2 *
        (Ct * (Real.log (2 * (D.N : ℝ))) ^ 2 * D.h /
          ((D.N : ℝ) ^ 3 * (r : ℝ) ^ 41)) < 1 := by
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast D.r_pos
  have hM : (r : ℝ) ≤ D.M := by exact_mod_cast D.r_le_M
  have ht : (1 : ℝ) ≤ D.tau := D.real_bounds.2.1
  have hN : (D.N : ℝ) = (D.M : ℝ) ^ 10 := by simp only [N, Nat.cast_pow]
  have hs : (D.sampleCard : ℝ) ^ 2 * D.tau ≤ (r : ℝ) ^ 2 * ((D.M : ℝ) ^ 10) ^ 3 := by
    rw [← hN]
    exact sample_floor_square_bound (Nat.cast_nonneg r) (Nat.cast_nonneg D.N)
      (by exact_mod_cast D.tau_pos)
  have hh : (D.h : ℝ) ≤ 3 * (D.B : ℝ) * D.tau := by
    exact_mod_cast power_le_three_base_threshold D.base_ge_three D.two_le_k
  have hb : (D.B : ℝ) ≤ (r : ℝ) ^ 31 := by exact_mod_cast D.base_polynomial
  have hp : (D.M : ℝ) ^ 10 ≤ (r : ℝ) ^ (31620 * k) := by
    rw [← hN]
    exact D.real_bounds.2.2.2.2
  have hl : 4 * Cp + 24 * Ct * ((31620 * k : ℕ) + 1 : ℝ) ^ 2 < r := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hlarge
  have he := SamplingErrors.relative_error_lt_one hr hM ht (Nat.cast_nonneg D.h)
    hs hh hb hp hCp hCt hl
  rw [← hN] at he
  convert he using 1; ring

theorem configuration_of_law {k r : ℕ} (D : PrimeParameterData k r)
    (L : PointLaw) {Cp Ct : ℝ} (hCp : 0 ≤ Cp) (hCt : 0 ≤ Ct)
    (hlarge : 4 * Cp + 24 * Ct * (31620 * k + 1 : ℝ) ^ 2 < r)
    (hpair : L.pairProbability ≤ Cp * (D.M : ℝ) ^ 6 / (D.N : ℝ) ^ 3)
    (htriple : L.tripleProbability (D.tau / (16 * (D.N : ℝ) ^ 3)) ≤
      Ct * (Real.log (2 * (D.N : ℝ))) ^ 2 * D.h / ((D.N : ℝ) ^ 3 * (r : ℝ) ^ 41)) :
    ∃ P : Finset Point, P.card = D.sampleCard ∧ pointsInUnitSquare P ∧
      triangleAreasAtLeast P (D.tau / (16 * (D.N : ℝ) ^ 3)) := by
  have hn : 0 < D.sampleCard := D.r_pos.trans_le (r_le_sampleCard D)
  have hbudget := FinalSampling.deletion_margin hn
    (show 0 ≤ Cp * (D.M : ℝ) ^ 6 / (D.N : ℝ) ^ 3 by positivity)
    (show 0 ≤ Ct * (Real.log (2 * (D.N : ℝ))) ^ 2 * D.h /
      ((D.N : ℝ) ^ 3 * (r : ℝ) ^ 41) by positivity)
    (relative_error_lt_one D hCp hCt hlarge)
  exact SharedGeometricAlteration.exists_configuration (2 * D.sampleCard) D.sampleCard
    (by omega) _ _ _ L.rho L.mu L.point L.rho_nonneg L.rho_sum L.mu_nonneg L.mu_sum
    L.in_square hpair htriple hbudget

theorem heilbronn_power_lower_bound_of_point_laws
    (Cp Ct : ℝ) (hCp : 0 ≤ Cp) (hCt : 0 ≤ Ct)
    (hconstruction : ∃ r0 : ℕ, ∀ r : ℕ, r0 ≤ r → r.Prime → Odd r →
      ∀ D : PrimeParameterData heilbronnK r, ∃ L : PointLaw,
        L.pairProbability ≤ Cp * (D.M : ℝ) ^ 6 / (D.N : ℝ) ^ 3 ∧
        L.tripleProbability (D.tau / (16 * (D.N : ℝ) ^ 3)) ≤
          Ct * (Real.log (2 * (D.N : ℝ))) ^ 2 * D.h /
            ((D.N : ℝ) ^ 3 * (r : ℝ) ^ 41)) :
    0 < heilbronnExponent ∧
      ∃ n : ℕ → ℕ, ∃ P : ℕ → Finset Point,
        Filter.Tendsto n Filter.atTop Filter.atTop ∧
        ∀ j : ℕ, 3 ≤ n j ∧ (P j).card = n j ∧ pointsInUnitSquare (P j) ∧
          triangleAreasAtLeast (P j)
            (Real.rpow (n j : ℝ) (-2 + heilbronnExponent)) := by
  obtain ⟨r0, hc⟩ := hconstruction
  obtain ⟨r1, hr1⟩ := exists_nat_gt
    (4 * Cp + 24 * Ct * (31620 * (heilbronnK : ℝ) + 1) ^ 2)
  apply heilbronn_power_lower_bound_of_large_prime_configurations
  refine ⟨max r0 r1, ?_⟩
  intro r hr hp ho D
  obtain ⟨L, hpair, htriple⟩ := hc r ((le_max_left _ _).trans hr) hp ho D
  have hlarge : 4 * Cp + 24 * Ct * (31620 * (heilbronnK : ℝ) + 1) ^ 2 < r :=
    hr1.trans_le (by exact_mod_cast (le_max_right r0 r1).trans hr)
  exact configuration_of_law D L hCp hCt hlarge hpair htriple

end Problem355.ParameterSampling

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.FiniteMixtures
namespace OAI


namespace Problem355.ConditionalSamples

noncomputable section

variable {α β ι : Type*}

def mixtureWeight [Fintype β] (p : β → ℝ) (ν : β → α → ℝ) (a : α) : ℝ :=
  ∑ b, p b * ν b a

lemma mixtureWeight_nonneg [Fintype β] (p : β → ℝ) (ν : β → α → ℝ)
    (hp : ∀ b, 0 ≤ p b) (hν : ∀ b a, 0 ≤ ν b a) (a : α) :
    0 ≤ mixtureWeight p ν a :=
  Finset.sum_nonneg fun b _ => mul_nonneg (hp b) (hν b a)

lemma sum_mixtureWeight [Fintype α] [Fintype β]
    (p : β → ℝ) (ν : β → α → ℝ)
    (hp : ∑ b, p b = 1) (hν : ∀ b, ∑ a, ν b a = 1) :
    ∑ a, mixtureWeight p ν a = 1 := by
  unfold mixtureWeight
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hν, mul_one]
  exact hp

lemma productWeight_mixture [Fintype ι] [DecidableEq ι] [Fintype β]
    (p : β → ℝ) (ν : β → α → ℝ) (x : ι → α) :
    productWeight (mixtureWeight p ν) x =
      ∑ labels : ι → β, productWeight p labels * ∏ i, ν (labels i) (x i) := by
  classical
  unfold productWeight mixtureWeight
  have h := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset β))
    (fun i b => p b * ν b (x i))
  simpa [Finset.prod_mul_distrib] using h

lemma expectation_productWeight_mixture
    [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
    (p : β → ℝ) (ν : β → α → ℝ) (F : (ι → α) → ℝ) :
    (∑ x : ι → α, productWeight (mixtureWeight p ν) x * F x) =
      ∑ labels : ι → β, productWeight p labels *
        ∑ x : ι → α, (∏ i, ν (labels i) (x i)) * F x := by
  simp_rw [productWeight_mixture, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro labels _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

end
end Problem355.ConditionalSamples

end OAI

-- OAI.Geometry.HeilbronnTriangle.IntegerPointLaw
namespace OAI


noncomputable section

namespace Problem355.IntegerPointLaw

open IntegerSampling ConditionalSamples ParameterSampling

def ofMixture {Θ D : Type} [Fintype Θ] [Fintype D]
    (h q L s : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hL : 0 < L) (hs : 0 < s)
    (rho : Θ → ℝ) (p : D → ℝ)
    (a : Θ → D → Fin 3 → ZMod h)
    (V : Θ → Finset (Fin 3 → ZMod q))
    (hrho : ∀ θ, 0 ≤ rho θ) (hsum : ∑ θ, rho θ = 1)
    (hp : ∀ d, 0 ≤ p d) (hpsum : ∑ d, p d = 1)
    (hV : ∀ θ, (V θ).card = s) : PointLaw where
  Environment := Θ
  Column := Box (L * (h * q)) 3 (samplingShift (L * (h * q)))
  environmentFintype := inferInstance
  columnFintype := inferInstance
  rho := rho
  mu := fun θ => mixtureWeight p (fun d => columnLaw h q L
    (samplingShift (L * (h * q))) (a θ d) (V θ) s)
  point := fun _ x => project x
  rho_nonneg := hrho
  rho_sum := hsum
  mu_nonneg := fun θ x => mixtureWeight_nonneg p _ hp
    (fun d x => columnLaw_nonneg h q L _ (a θ d) (V θ) s x) x
  mu_sum := fun θ => sum_mixtureWeight p _ hpsum
    (fun d => sum_columnLaw h q L hc hL _ (a θ d) (V θ) s hs (hV θ))
  in_square := fun _ x => project_in_unitSquare
    (mul_pos hL (mul_pos (NeZero.pos h) (NeZero.pos q))) x

def ofIndependentEnvironments {Θ Ω D : Type}
    [Fintype Θ] [Fintype Ω] [Fintype D]
    (h q L s : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hL : 0 < L) (hs : 0 < s)
    (rho : Θ → ℝ) (w : Ω → ℝ) (p : D → ℝ)
    (a : Θ → D → Fin 3 → ZMod h)
    (V : Ω → Finset (Fin 3 → ZMod q))
    (hrho : ∀ θ, 0 ≤ rho θ) (hsum : ∑ θ, rho θ = 1)
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ d, 0 ≤ p d) (hpsum : ∑ d, p d = 1)
    (hV : ∀ ω, (V ω).card = s) : PointLaw :=
  ofMixture h q L s hc hL hs (fun z : Θ × Ω => rho z.1 * w z.2) p
    (fun z d => a z.1 d) (fun z => V z.2)
    (fun z => mul_nonneg (hrho z.1) (hw z.2))
    (by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hwsum, mul_one]
      exact hsum)
    hp hpsum (fun z => hV z.2)

def ofSpecialLinear {Ω D : Type} [Fintype Ω] [Fintype D]
    (h q L s : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hL : 0 < L) (hs : 0 < s)
    (w : Ω → ℝ) (p : D → ℝ) (c : D → Fin 3 → ZMod h)
    (V : Ω → Finset (Fin 3 → ZMod q))
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ d, 0 ≤ p d) (hpsum : ∑ d, p d = 1)
    (hV : ∀ ω, (V ω).card = s) : PointLaw := by
  classical
  let G := Matrix.SpecialLinearGroup (Fin 3) (ZMod h)
  apply ofIndependentEnvironments h q L s hc hL hs
    (fun _ : G => 1 / (Nat.card G : ℝ)) w p (fun g d => g • c d) V
  · intro g
    positivity
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card]
    exact mul_one_div_cancel (by positivity)
  · exact hw
  · exact hwsum
  · exact hp
  · exact hpsum
  · exact hV

end Problem355.IntegerPointLaw

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.IntegerPointLawTriples
namespace OAI


noncomputable section

namespace Problem355.IntegerPointLaw

open IntegerSampling ConditionalSamples ParameterSampling
open Finset
attribute [local instance] Classical.propDecidable

theorem shared_mixture_expectation {Θ D X : Type*}
    [Fintype Θ] [Fintype D] [Fintype X]
    (rho : Θ → ℝ) (p : D → ℝ) (nu : Θ → D → X → ℝ)
    (F : (Fin 3 → X) → ℝ) :
    (∑ θ, rho θ * ∑ x : Fin 3 → X,
      productWeight (mixtureWeight p (nu θ)) x * F x) =
    ∑ d : Fin 3 → D, productWeight p d *
      ∑ x : Fin 3 → X, (∑ θ, rho θ * ∏ i, nu θ (d i) (x i)) * F x := by
  simp_rw [expectation_productWeight_mixture, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro θ _
  ring

theorem ofSpecialLinear_expectation {Ω D : Type} [Fintype Ω] [Fintype D]
    (h q L s : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hL : 0 < L) (hs : 0 < s)
    (w : Ω → ℝ) (p : D → ℝ) (c : D → Fin 3 → ZMod h)
    (V : Ω → Finset (Fin 3 → ZMod q))
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ d, 0 ≤ p d) (hpsum : ∑ d, p d = 1)
    (hV : ∀ ω, (V ω).card = s)
    (F : (Fin 3 → Box (L * (h * q)) 3 (samplingShift (L * (h * q)))) → ℝ) :
    let law := ofSpecialLinear h q L s hc hL hs w p c V hw hwsum hp hpsum hV
    (∑ z : law.Environment × (Fin 3 → law.Column),
      sharedWeight law.rho law.mu z * F z.2) =
    ∑ d : Fin 3 → D, productWeight p d *
      ∑ x, LiftingProbability.liftedMass
        (fun x i => residue h (x i)) (fun x i => residue q (x i))
        (OrbitSampling.orbitFinset (OrbitSampling.MainGroup h) (fun i => c (d i)))
        w V s (L ^ 9) x * F x := by
  classical
  dsimp only
  change (∑ z : (OrbitSampling.MainGroup h × Ω) ×
      (Fin 3 → Box (L * (h * q)) 3 (samplingShift (L * (h * q)))),
    ((1 / (Nat.card (OrbitSampling.MainGroup h) : ℝ)) * w z.1.2) *
      productWeight (mixtureWeight p (fun d => columnLaw h q L
        (samplingShift (L * (h * q))) (z.1.1 • c d) (V z.1.2) s)) z.2 * F z.2) = _
  rw [Fintype.sum_prod_type]
  simp_rw [mul_assoc]
  conv_lhs =>
    arg 2
    ext θ
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]
  rw [shared_mixture_expectation]
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  rw [Fintype.sum_prod_type]
  simpa only [Finset.mul_sum, mul_assoc, Pi.smul_apply] using
    (OrbitSampling.sl_averaged_columns_eq_liftedMass h q L
      (samplingShift (L * (h * q))) (fun i => c (d i)) w V s x)

def triangleEvent {N : ℕ} (a : ℝ)
    (x : Fin 3 → Box N 3 (samplingShift N)) : Prop :=
  Alteration.smallTriangle a (project (x 0)) (project (x 1)) (project (x 2))

def badDeterminantEvent {N : ℕ} (τ : ℤ)
    (x : Fin 3 → Box N 3 (samplingShift N)) : Prop :=
  project (x 0) ≠ project (x 1) ∧ project (x 0) ≠ project (x 2) ∧
    project (x 1) ≠ project (x 2) ∧ |(OrbitSampling.integralMatrix x).det| ≤ τ

theorem column_inBox {N : ℕ} (x : Box N 3 (samplingShift N)) :
    Homogeneous.InBox (N : ℝ) (fun i => ((x i).val : ℝ)) := by
  have hx : 0 ≤ (x 0).val ∧ (x 0).val < (N : ℤ) := by
    simpa [samplingShift] using (x 0).property
  have hy : 0 ≤ (x 1).val ∧ (x 1).val < (N : ℤ) := by
    simpa [samplingShift] using (x 1).property
  have hz : (N : ℤ) ≤ (x 2).val ∧ (x 2).val < (N : ℤ) + N :=
    (x 2).property
  unfold Homogeneous.InBox
  dsimp only
  refine ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2,
    by exact_mod_cast hy.1, by exact_mod_cast hy.2,
    by exact_mod_cast hz.1, ?_⟩
  have hh : ((x 2).val : ℝ) < (N : ℝ) + N := by exact_mod_cast hz.2
  linarith

theorem triangleEvent_implies_badDeterminantEvent {N : ℕ} (hN : 0 < N)
    {τ : ℤ} (hτ : 0 ≤ τ) (x : Fin 3 → Box N 3 (samplingShift N))
    (hx : triangleEvent ((τ : ℝ) / (16 * (N : ℝ) ^ 3)) x) :
    badDeterminantEvent τ x := by
  have hcol (j : Fin 3) : Homogeneous.InBox (N : ℝ)
      (Homogeneous.integerColumn (OrbitSampling.integralMatrix x) j) :=
    column_inBox (x j)
  have he := Homogeneous.smallTriangle_integer_determinant
    (by exact_mod_cast hN) hτ (hcol 0) (hcol 1) (hcol 2)
    (OrbitSampling.integralMatrix x).det
    (Homogeneous.integer_columns_det (OrbitSampling.integralMatrix x)) hx
  exact ⟨he.1.1, he.1.2.1, he.1.2.2, he.2⟩

theorem ofSpecialLinear_tripleProbability_eq {Ω D : Type} [Fintype Ω] [Fintype D]
    (h q L s : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hL : 0 < L) (hs : 0 < s)
    (w : Ω → ℝ) (p : D → ℝ) (c : D → Fin 3 → ZMod h)
    (V : Ω → Finset (Fin 3 → ZMod q))
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ d, 0 ≤ p d) (hpsum : ∑ d, p d = 1)
    (hV : ∀ ω, (V ω).card = s) (a : ℝ) :
    (ofSpecialLinear h q L s hc hL hs w p c V hw hwsum hp hpsum hV).tripleProbability a =
    ∑ d : Fin 3 → D, productWeight p d *
      ∑ x ∈ (Finset.univ : Finset (Fin 3 → Box (L * (h * q)) 3
        (samplingShift (L * (h * q))))).filter (triangleEvent a), LiftingProbability.liftedMass
        (fun x i => residue h (x i)) (fun x i => residue q (x i))
        (OrbitSampling.orbitFinset (OrbitSampling.MainGroup h) (fun i => c (d i)))
        w V s (L ^ 9) x := by
  classical
  have he := ofSpecialLinear_expectation h q L s hc hL hs w p c V
    hw hwsum hp hpsum hV (fun x => if triangleEvent a x then 1 else 0)
  unfold PointLaw.tripleProbability SharedGeometricAlteration.tripleMass
  change (∑ z : (OrbitSampling.MainGroup h × Ω) ×
      (Fin 3 → Box (L * (h * q)) 3 (samplingShift (L * (h * q)))),
    if triangleEvent a z.2 then
      sharedWeight (ofSpecialLinear h q L s hc hL hs w p c V hw hwsum hp hpsum hV).rho
        (ofSpecialLinear h q L s hc hL hs w p c V hw hwsum hp hpsum hV).mu z
    else 0) = _
  simp only [ofSpecialLinear, ofIndependentEnvironments, ofMixture,
    Finset.sum_filter, mul_ite, mul_one, mul_zero] at he ⊢
  convert he using 1
  all_goals congr 1

theorem ofSpecialLinear_tripleProbability_le_badDeterminant {Ω D : Type}
    [Fintype Ω] [Fintype D]
    (h q L s : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hL : 0 < L) (hs : 0 < s)
    (w : Ω → ℝ) (p : D → ℝ) (c : D → Fin 3 → ZMod h)
    (V : Ω → Finset (Fin 3 → ZMod q))
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ d, 0 ≤ p d) (hpsum : ∑ d, p d = 1)
    (hV : ∀ ω, (V ω).card = s) {τ : ℤ} (hτ : 0 ≤ τ) :
    (ofSpecialLinear h q L s hc hL hs w p c V hw hwsum hp hpsum hV).tripleProbability
      ((τ : ℝ) / (16 * ((L * (h * q) : ℕ) : ℝ) ^ 3)) ≤
    ∑ d : Fin 3 → D, productWeight p d *
      ∑ x ∈ (Finset.univ : Finset (Fin 3 → Box (L * (h * q)) 3
        (samplingShift (L * (h * q))))).filter (badDeterminantEvent τ),
        LiftingProbability.liftedMass
          (fun x i => residue h (x i)) (fun x i => residue q (x i))
          (OrbitSampling.orbitFinset (OrbitSampling.MainGroup h) (fun i => c (d i)))
          w V s (L ^ 9) x := by
  classical
  rw [ofSpecialLinear_tripleProbability_eq]
  apply Finset.sum_le_sum
  intro d _
  apply mul_le_mul_of_nonneg_left _ (productWeight_nonneg p hp d)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
    exact triangleEvent_implies_badDeterminantEvent
      (mul_pos hL (mul_pos (NeZero.pos h) (NeZero.pos q))) hτ x
      (Finset.mem_filter.mp hx).2
  · intro x _ _
    exact LiftingProbability.liftedMass_nonneg _ _ _ w V s (L ^ 9) hw x

end Problem355.IntegerPointLaw

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.PrimitiveNormal
namespace OAI


namespace Problem355.PrimitiveNormal

open Matrix
open scoped Matrix

abbrev Vector := Fin 3 → ℤ

def coordGcd (v : Vector) : ℕ :=
  Int.gcd (Int.gcd (v 0) (v 1) : ℤ) (v 2)

def IsPrimitive (v : Vector) : Prop := coordGcd v = 1

lemma coordGcd_eq_zero_iff (v : Vector) : coordGcd v = 0 ↔ v = 0 := by
  rw [coordGcd, Int.gcd_eq_zero_iff]
  constructor
  · rintro ⟨h01, h2⟩
    have h01' : Int.gcd (v 0) (v 1) = 0 := by exact_mod_cast h01
    obtain ⟨h0, h1⟩ := Int.gcd_eq_zero_iff.mp h01'
    ext i
    fin_cases i <;> simp_all
  · intro h
    subst v
    simp

lemma coordGcd_dvd (v : Vector) (i : Fin 3) : (coordGcd v : ℤ) ∣ v i := by
  have h01 := Int.gcd_dvd_left (Int.gcd (v 0) (v 1) : ℤ) (v 2)
  have h2 := Int.gcd_dvd_right (Int.gcd (v 0) (v 1) : ℤ) (v 2)
  fin_cases i
  · exact dvd_trans h01 (Int.gcd_dvd_left _ _)
  · exact dvd_trans h01 (Int.gcd_dvd_right _ _)
  · exact h2

lemma exists_dot_eq_coordGcd (v : Vector) :
    ∃ z : Vector, v ⬝ᵥ z = (coordGcd v : ℤ) := by
  let d : ℤ := Int.gcd (v 0) (v 1)
  refine ⟨![Int.gcdA (v 0) (v 1) * Int.gcdA d (v 2),
    Int.gcdB (v 0) (v 1) * Int.gcdA d (v 2), Int.gcdB d (v 2)], ?_⟩
  have h01 := Int.gcd_eq_gcd_ab (v 0) (v 1)
  have h2 := Int.gcd_eq_gcd_ab d (v 2)
  simp only [vec3_dotProduct]
  dsimp only [Matrix.cons_val]
  change _ = (Int.gcd d (v 2) : ℤ)
  rw [h2]
  change _ = (Int.gcd (v 0) (v 1) : ℤ) * _ + _
  rw [h01]
  ring

lemma isPrimitive_iff_exists_dot_eq_one (v : Vector) :
    IsPrimitive v ↔ ∃ z : Vector, v ⬝ᵥ z = 1 := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := exists_dot_eq_coordGcd v
    change coordGcd v = 1 at h
    exact ⟨z, by simpa [h] using hz⟩
  · rintro ⟨z, hz⟩
    have hd : (coordGcd v : ℤ) ∣ v ⬝ᵥ z := by
      rw [vec3_dotProduct]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left (coordGcd_dvd v 0) _)
        (dvd_mul_of_dvd_left (coordGcd_dvd v 1) _))
        (dvd_mul_of_dvd_left (coordGcd_dvd v 2) _)
    rw [hz] at hd
    have hd' : coordGcd v ∣ 1 := by exact_mod_cast hd
    exact Nat.dvd_one.mp hd'

lemma IsPrimitive.ne_zero {v : Vector} (h : IsPrimitive v) : v ≠ 0 := by
  intro hv
  have hg := (coordGcd_eq_zero_iff v).mpr hv
  unfold IsPrimitive at h
  omega

theorem exists_primitive_factor (v : Vector) (hv : v ≠ 0) :
    ∃ g : ℤ, 0 < g ∧ ∃ w : Vector, IsPrimitive w ∧ v = g • w := by
  let g : ℤ := coordGcd v
  have hg : 0 < g := by
    have : coordGcd v ≠ 0 := by simpa [coordGcd_eq_zero_iff] using hv
    change (0 : ℤ) < (coordGcd v : ℤ)
    exact_mod_cast Nat.pos_of_ne_zero this
  let w : Vector := fun i => v i / g
  have hscale : v = g • w := by
    ext i
    exact (Int.mul_ediv_cancel' (coordGcd_dvd v i)).symm
  obtain ⟨z, hz⟩ := exists_dot_eq_coordGcd v
  have hw : w ⬝ᵥ z = 1 := by
    apply mul_left_cancel₀ (ne_of_gt hg)
    calc
      g * (w ⬝ᵥ z) = (g • w) ⬝ᵥ z := by rw [smul_dotProduct, smul_eq_mul]
      _ = v ⬝ᵥ z := by rw [← hscale]
      _ = g := hz
      _ = g * 1 := by ring
  exact ⟨g, hg, w, (isPrimitive_iff_exists_dot_eq_one w).mpr ⟨z, hw⟩, hscale⟩

lemma coordinate_abs_le_of_factor {v w : Vector} {g : ℤ}
    (hg : 0 < g) (hscale : v = g • w) (i : Fin 3) : |w i| ≤ |v i| := by
  have hg1 : 1 ≤ g := hg
  rw [hscale, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hg]
  nlinarith [abs_nonneg (w i)]

theorem exists_primitive_normal (u v : Vector) (huv : u ⨯₃ v ≠ 0) :
    ∃ w : Vector, IsPrimitive w ∧ w ≠ 0 ∧ u ⬝ᵥ w = 0 ∧ v ⬝ᵥ w = 0 ∧
      (∀ z : Vector, Matrix.det ![u, v, z] = 0 ↔ z ⬝ᵥ w = 0) ∧
      (∀ i : Fin 3, |w i| ≤ |(u ⨯₃ v) i|) := by
  obtain ⟨g, hg, w, hw, hscale⟩ := exists_primitive_factor (u ⨯₃ v) huv
  have hdot (z : Vector) : z ⬝ᵥ u ⨯₃ v = 0 ↔ z ⬝ᵥ w = 0 := by
    rw [hscale, dotProduct_smul, smul_eq_mul, mul_eq_zero]
    simp [ne_of_gt hg]
  refine ⟨w, hw, hw.ne_zero, (hdot u).mp (dot_self_cross u v),
    (hdot v).mp (dot_cross_self u v), ?_, ?_⟩
  · intro z
    rw [← triple_product_eq_det, ← triple_product_permutation z u v]
    exact hdot z
  · exact coordinate_abs_le_of_factor hg hscale

def rowNormals (A : Matrix (Fin 3) (Fin 3) ℤ) : Fin 3 → Vector :=
  ![A 1 ⨯₃ A 2, A 2 ⨯₃ A 0, A 0 ⨯₃ A 1]

lemma mulVec_rowNormals (A : Matrix (Fin 3) (Fin 3) ℤ) (i j : Fin 3) :
    (A *ᵥ rowNormals A i) j = if j = i then A.det else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [rowNormals, mulVec, vecHead, vecTail, cross_apply, det_fin_three] <;> ring

lemma exists_rowNormal_ne_zero (A : Matrix (Fin 3) (Fin 3) ℤ)
    (h : (fun j => A j 0) ⨯₃ (fun j => A j 1) ≠ 0) :
    ∃ i : Fin 3, rowNormals A i ≠ 0 := by
  by_contra hn
  push Not at hn
  apply h
  ext i
  fin_cases i
  · simpa [rowNormals, cross_apply, mul_comm] using congrFun (hn 0) 2
  · simpa [rowNormals, cross_apply, mul_comm] using congrFun (hn 1) 2
  · simpa [rowNormals, cross_apply, mul_comm] using congrFun (hn 2) 2

lemma coefficients_zero_of_cross_ne_zero (u v : Vector) (h : u ⨯₃ v ≠ 0)
    (a b : ℤ) (hab : a • u + b • v = 0) : a = 0 ∧ b = 0 := by
  have ha : a • (u ⨯₃ v) = 0 := by
    calc
      a • (u ⨯₃ v) = (a • u + b • v) ⨯₃ v := by
        ext i
        fin_cases i <;> simp [cross_apply, Pi.smul_apply] <;> ring
      _ = 0 := by rw [hab]; simp
  have hb : b • (u ⨯₃ v) = 0 := by
    calc
      b • (u ⨯₃ v) = u ⨯₃ (a • u + b • v) := by
        ext i
        fin_cases i <;> simp [cross_apply, Pi.smul_apply] <;> ring
      _ = 0 := by rw [hab]; simp
  exact ⟨(smul_eq_zero.mp ha).resolve_right h, (smul_eq_zero.mp hb).resolve_right h⟩

lemma kernel_coordinates_ne_zero (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hpair : ∀ i j : Fin 3, i ≠ j → Aᵀ i ⨯₃ Aᵀ j ≠ 0)
    (w : Vector) (hw : w ≠ 0) (hk : A *ᵥ w = 0) :
    ∀ i : Fin 3, w i ≠ 0 := by
  have hrow (j : Fin 3) : A j 0 * w 0 + A j 1 * w 1 + A j 2 * w 2 = 0 := by
    simpa only [mulVec, vec3_dotProduct, Pi.zero_apply] using congrFun hk j
  intro i hi
  fin_cases i
  · change w 0 = 0 at hi
    have hrel : w 1 • Aᵀ 1 + w 2 • Aᵀ 2 = 0 := by
      ext j
      simpa [hi, mul_comm] using hrow j
    obtain ⟨h1, h2⟩ := coefficients_zero_of_cross_ne_zero _ _ (hpair 1 2 (by decide)) _ _ hrel
    apply hw
    ext j
    fin_cases j <;> simp [hi, h1, h2]
  · change w 1 = 0 at hi
    have hrel : w 0 • Aᵀ 0 + w 2 • Aᵀ 2 = 0 := by
      ext j
      simpa [hi, mul_comm] using hrow j
    obtain ⟨h0, h2⟩ := coefficients_zero_of_cross_ne_zero _ _ (hpair 0 2 (by decide)) _ _ hrel
    apply hw
    ext j
    fin_cases j <;> simp [hi, h0, h2]
  · change w 2 = 0 at hi
    have hrel : w 0 • Aᵀ 0 + w 1 • Aᵀ 1 = 0 := by
      ext j
      simpa [hi, mul_comm] using hrow j
    obtain ⟨h0, h1⟩ := coefficients_zero_of_cross_ne_zero _ _ (hpair 0 1 (by decide)) _ _ hrel
    apply hw
    ext j
    fin_cases j <;> simp [hi, h0, h1]

lemma abs_minor_le (a b c d X : ℤ) (hX : 0 ≤ X)
    (ha : |a| ≤ X) (hb : |b| ≤ X) (hc : |c| ≤ X) (hd : |d| ≤ X) :
    |a * b - c * d| ≤ 2 * X ^ 2 := by
  calc
    |a * b - c * d| ≤ |a * b| + |c * d| := by simpa using abs_sub_le (a * b) 0 (c * d)
    _ = |a| * |b| + |c| * |d| := by rw [abs_mul, abs_mul]
    _ ≤ X * X + X * X := add_le_add
      (mul_le_mul ha hb (abs_nonneg _) hX)
      (mul_le_mul hc hd (abs_nonneg _) hX)
    _ = 2 * X ^ 2 := by ring

lemma cross_coordinate_bound (u v : Vector) (X : ℤ) (hX : 0 ≤ X)
    (hu : ∀ i, |u i| ≤ X) (hv : ∀ i, |v i| ≤ X) (i : Fin 3) :
    |(u ⨯₃ v) i| ≤ 2 * X ^ 2 := by
  fin_cases i <;> simp only [cross_apply] <;>
    apply abs_minor_le _ _ _ _ X hX <;> first | apply hu | apply hv

theorem exists_primitive_right_null (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hdet : A.det = 0)
    (hpair : ∀ i j : Fin 3, i ≠ j → Aᵀ i ⨯₃ Aᵀ j ≠ 0)
    (X : ℤ) (hX : 0 ≤ X) (hbound : ∀ i j, |A i j| ≤ X) :
    ∃ w : Vector, IsPrimitive w ∧ A *ᵥ w = 0 ∧
      (∀ i, w i ≠ 0) ∧ (∀ i, |w i| ≤ 2 * X ^ 2) := by
  obtain ⟨i, hi⟩ := exists_rowNormal_ne_zero A (hpair 0 1 (by decide))
  obtain ⟨g, hg, w, hw, hscale⟩ := exists_primitive_factor (rowNormals A i) hi
  have hk : A *ᵥ w = 0 := by
    ext j
    have hj : A j ⬝ᵥ rowNormals A i = 0 := by
      simpa [hdet, mulVec] using mulVec_rowNormals A i j
    rw [hscale, dotProduct_smul, smul_eq_mul] at hj
    exact (mul_eq_zero.mp hj).resolve_left (ne_of_gt hg)
  refine ⟨w, hw, hk, kernel_coordinates_ne_zero A hpair w hw.ne_zero hk, ?_⟩
  intro j
  apply le_trans (coordinate_abs_le_of_factor hg hscale j)
  fin_cases i <;> simp only [rowNormals] <;>
    apply cross_coordinate_bound _ _ X hX <;> apply hbound

theorem primitive_eq_or_eq_neg_of_cross_eq_zero (u v : Vector)
    (hu : IsPrimitive u) (hv : IsPrimitive v) (hcross : u ⨯₃ v = 0) :
    v = u ∨ v = -u := by
  obtain ⟨z, hz⟩ := (isPrimitive_iff_exists_dot_eq_one u).mp hu
  have hz' : z ⬝ᵥ u = 1 := by rwa [dotProduct_comm]
  have hrel : v = (z ⬝ᵥ v) • u := by
    have h := cross_cross_eq_smul_sub_smul' z u v
    rw [hcross] at h
    have h' : (z ⬝ᵥ v) • u = v := by
      simpa [hz, hz', sub_eq_zero] using h.symm
    exact h'.symm
  obtain ⟨t, ht⟩ := (isPrimitive_iff_exists_dot_eq_one v).mp hv
  have hunit : IsUnit (z ⬝ᵥ v) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨u ⬝ᵥ t, ?_⟩
    rw [hrel, smul_dotProduct, smul_eq_mul] at ht
    exact ht
  rcases Int.isUnit_iff.mp hunit with h | h
  · left
    simpa [h] using hrel
  · right
    simpa [h] using hrel

lemma cross_ne_zero_of_projective_ne (u v : Vector)
    (hu : u 2 ≠ 0) (hv : v 2 ≠ 0)
    (hproj : ((u 0 : ℝ) / u 2, (u 1 : ℝ) / u 2) ≠
      ((v 0 : ℝ) / v 2, (v 1 : ℝ) / v 2)) : u ⨯₃ v ≠ 0 := by
  intro hc
  have h0 : u 1 * v 2 - u 2 * v 1 = 0 := by
    simpa [cross_apply] using congrFun hc 0
  have h1 : u 2 * v 0 - u 0 * v 2 = 0 := by
    simpa [cross_apply] using congrFun hc 1
  have huR : (u 2 : ℝ) ≠ 0 := by exact_mod_cast hu
  have hvR : (v 2 : ℝ) ≠ 0 := by exact_mod_cast hv
  apply hproj
  apply Prod.ext
  · apply (div_eq_div_iff huR hvR).mpr
    have h1R : (u 2 : ℝ) * v 0 - (u 0 : ℝ) * v 2 = 0 := by exact_mod_cast h1
    nlinarith
  · apply (div_eq_div_iff huR hvR).mpr
    have h0R : (u 1 : ℝ) * v 2 - (u 2 : ℝ) * v 1 = 0 := by exact_mod_cast h0
    nlinarith

theorem exists_primitive_right_null_of_projections (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hdet : A.det = 0) (hheight : ∀ i, A 2 i ≠ 0)
    (hproj : ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (X : ℤ) (hX : 0 ≤ X) (hbound : ∀ i j, |A i j| ≤ X) :
    ∃ w : Vector, IsPrimitive w ∧ A *ᵥ w = 0 ∧
      (∀ i, w i ≠ 0) ∧ (∀ i, |w i| ≤ 2 * X ^ 2) := by
  apply exists_primitive_right_null A hdet _ X hX hbound
  intro i j hij
  exact cross_ne_zero_of_projective_ne _ _ (hheight i) (hheight j) (hproj i j hij)

def toEuclidean (v : Vector) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i => (v i : ℝ))

lemma norm_le_three_mul_of_coordinate_bound (v : Vector) (R : ℝ)
    (hR : 0 ≤ R) (h : ∀ i, |(v i : ℝ)| ≤ R) : ‖toEuclidean v‖ ≤ 3 * R := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have h0 := sq_le_sq₀ (abs_nonneg (v 0 : ℝ)) hR |>.mpr (h 0)
  have h1 := sq_le_sq₀ (abs_nonneg (v 1 : ℝ)) hR |>.mpr (h 1)
  have h2 := sq_le_sq₀ (abs_nonneg (v 2 : ℝ)) hR |>.mpr (h 2)
  simp only [sq_abs] at h0 h1 h2
  simp [toEuclidean, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg R]

theorem exists_bounded_primitive_right_null (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hdet : A.det = 0) (hheight : ∀ i, A 2 i ≠ 0)
    (hproj : ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (X : ℤ) (hX : 0 ≤ X) (hbound : ∀ i j, |A i j| ≤ X) :
    ∃ w : Vector, IsPrimitive w ∧ A *ᵥ w = 0 ∧
      (∀ i, w i ≠ 0) ∧ ‖toEuclidean w‖ ≤ 6 * (X : ℝ) ^ 2 := by
  obtain ⟨w, hw, hk, hn, hb⟩ :=
    exists_primitive_right_null_of_projections A hdet hheight hproj X hX hbound
  refine ⟨w, hw, hk, hn, ?_⟩
  have h := norm_le_three_mul_of_coordinate_bound w (2 * (X : ℝ) ^ 2)
    (by positivity) (fun i => by exact_mod_cast hb i)
  nlinarith

lemma one_le_norm_of_ne_zero (v : Vector) (hv : v ≠ 0) : 1 ≤ ‖toEuclidean v‖ := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have hi1 : (1 : ℤ) ≤ |v i| := abs_pos.mpr hi
  calc
    (1 : ℝ) ≤ |(v i : ℝ)| := by exact_mod_cast hi1
    _ = ‖(toEuclidean v).ofLp i‖ := by simp [toEuclidean]
    _ ≤ ‖toEuclidean v‖ := PiLp.norm_apply_le _ _

lemma modulus_le_norm_of_coordinate_zero (q : ℕ) (x : Vector) (k : Fin 3)
    (hk : x k ≠ 0) (hmod : (x k : ZMod q) = 0) :
    (q : ℝ) ≤ ‖toEuclidean x‖ := by
  have hd : (q : ℤ) ∣ x k := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod
  have hab : (q : ℤ) ≤ |x k| :=
    Int.le_of_dvd (abs_pos.mpr hk) ((dvd_abs _ _).mpr hd)
  calc
    (q : ℝ) ≤ |(x k : ℝ)| := by exact_mod_cast hab
    _ = ‖(toEuclidean x).ofLp k‖ := by simp [toEuclidean]
    _ ≤ ‖toEuclidean x‖ := PiLp.norm_apply_le _ _

theorem modulus_le_norm_of_reduction_in_difference_line (q : ℕ) (x : Vector)
    (hx : ∀ k, x k ≠ 0) (i j : Fin 3)
    (hline : ∃ a : ZMod q, (fun k => (x k : ZMod q)) =
      a • (Pi.single i 1 - Pi.single j 1)) :
    (q : ℝ) ≤ ‖toEuclidean x‖ := by
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨a, ha⟩ := hline
  apply modulus_le_norm_of_coordinate_zero q x k (hx k)
  have hk := congrFun ha k
  simpa [Pi.single_apply, hki, hkj] using hk

lemma half_modulus_lt_shell_radius (q : ℕ) (x : Vector)
    (hx : ∀ k, x k ≠ 0) (i j : Fin 3)
    (hline : ∃ a : ZMod q, (fun k => (x k : ZMod q)) =
      a • (Pi.single i 1 - Pi.single j 1))
    (R : ℝ) (hR : ‖toEuclidean x‖ < 2 * R) : (q : ℝ) / 2 < R := by
  have h := modulus_le_norm_of_reduction_in_difference_line q x hx i j hline
  linarith

end Problem355.PrimitiveNormal

end OAI

-- OAI.Geometry.HeilbronnTriangle.CrossNormal
namespace OAI


namespace Problem355.CrossNormal

open Matrix
open scoped Matrix
open PrimitiveNormal

lemma toEuclidean_zsmul (g : ℤ) (w : Vector) :
    toEuclidean (g • w) = (g : ℝ) • toEuclidean w := by
  ext i
  simp [PrimitiveNormal.toEuclidean, Pi.smul_apply, smul_eq_mul]

theorem norm_cross_le (u v : Vector) :
    ‖toEuclidean (u ⨯₃ v)‖ ≤ ‖toEuclidean u‖ * ‖toEuclidean v‖ := by
  let d : ℝ := ∑ i : Fin 3, (u i : ℝ) * (v i : ℝ)
  have hlagrange : ‖toEuclidean (u ⨯₃ v)‖ ^ 2 + d ^ 2 =
      ‖toEuclidean u‖ ^ 2 * ‖toEuclidean v‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq]
    simp [PrimitiveNormal.toEuclidean, d, Fin.sum_univ_three, cross_apply]
    ring
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  calc
    ‖toEuclidean (u ⨯₃ v)‖ ^ 2 ≤
        ‖toEuclidean u‖ ^ 2 * ‖toEuclidean v‖ ^ 2 := by nlinarith [sq_nonneg d]
    _ = (‖toEuclidean u‖ * ‖toEuclidean v‖) ^ 2 := by ring

theorem norm_le_of_positive_factor {v w : Vector} {g : ℤ}
    (hg : 0 < g) (hscale : v = g • w) : ‖toEuclidean w‖ ≤ ‖toEuclidean v‖ := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  rw [hscale, toEuclidean_zsmul, norm_smul, Real.norm_eq_abs, abs_of_pos hgR]
  nlinarith [norm_nonneg (toEuclidean w)]

theorem determinant_eq_factor_dot {u v w : Vector} {g : ℤ}
    (hscale : u ⨯₃ v = g • w) (x : Vector) :
    Matrix.det ![x, u, v] = g * (x ⬝ᵥ w) := by
  rw [← triple_product_eq_det, hscale, dotProduct_smul, smul_eq_mul]

theorem determinant_eq_iff_difference_dot_zero {u v w : Vector} {g : ℤ}
    (hg : g ≠ 0) (hscale : u ⨯₃ v = g • w) (x z : Vector) :
    Matrix.det ![x, u, v] = Matrix.det ![z, u, v] ↔ (x - z) ⬝ᵥ w = 0 := by
  rw [determinant_eq_factor_dot hscale, determinant_eq_factor_dot hscale,
    sub_dotProduct, sub_eq_zero]
  constructor
  · exact mul_left_cancel₀ hg
  · intro h
    rw [h]

theorem exists_bounded_primitive_cross_factor (u v : Vector) (huv : u ⨯₃ v ≠ 0) :
    ∃ g : ℤ, 0 < g ∧ ∃ w : Vector, IsPrimitive w ∧ u ⨯₃ v = g • w ∧
      u ⬝ᵥ w = 0 ∧ v ⬝ᵥ w = 0 ∧
      ‖toEuclidean w‖ ≤ ‖toEuclidean u‖ * ‖toEuclidean v‖ ∧
      (∀ x z : Vector, Matrix.det ![x, u, v] = Matrix.det ![z, u, v] ↔
        (x - z) ⬝ᵥ w = 0) := by
  obtain ⟨g, hg, w, hw, hscale⟩ := exists_primitive_factor (u ⨯₃ v) huv
  have horth (x : Vector) (hx : x ⬝ᵥ u ⨯₃ v = 0) : x ⬝ᵥ w = 0 := by
    rw [hscale, dotProduct_smul, smul_eq_mul] at hx
    exact (mul_eq_zero.mp hx).resolve_left (ne_of_gt hg)
  refine ⟨g, hg, w, hw, hscale, horth u (dot_self_cross u v),
    horth v (dot_cross_self u v), ?_, ?_⟩
  · exact (norm_le_of_positive_factor hg hscale).trans (norm_cross_le u v)
  · exact determinant_eq_iff_difference_dot_zero (ne_of_gt hg) hscale

end Problem355.CrossNormal

end OAI

-- OAI.Geometry.HeilbronnTriangle.LatticeBox
namespace OAI


noncomputable section

namespace Problem355.LatticeBox

open Finset

def box (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(N : ℤ)) N)

@[simp] theorem mem_box {d N : ℕ} {v : Fin d → ℤ} :
    v ∈ box d N ↔ ∀ i, |v i| ≤ (N : ℤ) := by
  simp [box, abs_le]

@[simp] theorem card_box (d N : ℕ) :
    (box d N).card = (2 * N + 1) ^ d := by
  simp [box, Int.card_Icc]
  congr 1
  omega

theorem card_le_of_coord_bound {d N : ℕ} (S : Finset (Fin d → ℤ))
    (hS : ∀ v ∈ S, ∀ i, |v i| ≤ (N : ℤ)) :
    S.card ≤ (2 * N + 1) ^ d := by
  rw [← card_box]
  exact Finset.card_le_card (fun v hv => mem_box.mpr (hS v hv))

theorem int_abs_le_floor {a : ℤ} {R : ℝ} (h : |(a : ℝ)| ≤ R) :
    |a| ≤ (⌊R⌋₊ : ℤ) := by
  have hcast : (a.natAbs : ℝ) = |(a : ℝ)| := by
    simpa only [Int.cast_natCast, Int.cast_abs] using
      congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs a)
  have hn : a.natAbs ≤ ⌊R⌋₊ := Nat.le_floor (hcast ▸ h)
  rw [← Int.natCast_natAbs]
  exact_mod_cast hn

theorem card_le_of_real_coord_bound {d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (S : Finset (Fin d → ℤ))
    (hS : ∀ v ∈ S, ∀ i, |(v i : ℝ)| ≤ R) :
    (S.card : ℝ) ≤ (2 * R + 1) ^ d := by
  have hcount := card_le_of_coord_bound S
    (fun v hv i => int_abs_le_floor (hS v hv i))
  calc
    (S.card : ℝ) ≤ ((2 * ⌊R⌋₊ + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hcount
    _ = (2 * (⌊R⌋₊ : ℝ) + 1) ^ d := by norm_cast
    _ ≤ (2 * R + 1) ^ d := by
      gcongr
      exact Nat.floor_le hR

theorem card_le_twentyseven_mul_cube {R : ℝ} (hR : 1 ≤ R)
    (S : Finset (Fin 3 → ℤ))
    (hS : ∀ v ∈ S, ∀ i, |(v i : ℝ)| ≤ R) :
    (S.card : ℝ) ≤ 27 * R ^ 3 := by
  calc
    (S.card : ℝ) ≤ (2 * R + 1) ^ 3 :=
      card_le_of_real_coord_bound (by linarith) S hS
    _ ≤ (3 * R) ^ 3 := by gcongr; linarith
    _ = 27 * R ^ 3 := by ring

theorem card_le_onehundredtwentyfive_mul_cube {R : ℝ} (hR : 1 ≤ R)
    (S : Finset (Fin 3 → ℤ))
    (hS : ∀ v ∈ S, ∀ i, |(v i : ℝ)| ≤ 2 * R) :
    (S.card : ℝ) ≤ 125 * R ^ 3 := by
  calc
    (S.card : ℝ) ≤ (2 * (2 * R) + 1) ^ 3 :=
      card_le_of_real_coord_bound (by linarith) S hS
    _ ≤ (5 * R) ^ 3 := by gcongr; linarith
    _ = 125 * R ^ 3 := by ring

def realVector {d : ℕ} (v : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => (v i : ℝ))

theorem abs_coord_le_norm {d : ℕ} (v : Fin d → ℤ) (i : Fin d) :
    |(v i : ℝ)| ≤ ‖realVector v‖ := by
  simpa [realVector, Real.norm_eq_abs] using PiLp.norm_apply_le (realVector v) i

theorem card_le_of_norm_bound {R : ℝ} (hR : 1 ≤ R)
    (S : Finset (Fin 3 → ℤ))
    (hS : ∀ v ∈ S, ‖realVector v‖ ≤ R) :
    (S.card : ℝ) ≤ 27 * R ^ 3 :=
  card_le_twentyseven_mul_cube hR S
    (fun v hv i => (abs_coord_le_norm v i).trans (hS v hv))

theorem card_le_of_norm_bound_twice {R : ℝ} (hR : 1 ≤ R)
    (S : Finset (Fin 3 → ℤ))
    (hS : ∀ v ∈ S, ‖realVector v‖ ≤ 2 * R) :
    (S.card : ℝ) ≤ 125 * R ^ 3 :=
  card_le_onehundredtwentyfive_mul_cube hR S
    (fun v hv i => (abs_coord_le_norm v i).trans (hS v hv))

end Problem355.LatticeBox

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.NormalGroupCount
namespace OAI


noncomputable section

namespace Problem355.LatticeBox

open Finset

theorem card_le_sum_card_cover {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (r : α → β → Prop) [DecidableRel r]
    (hcover : ∀ a ∈ S, ∃ b ∈ T, r a b) :
    S.card ≤ ∑ b ∈ T, (S.filter (fun a => r a b)).card := by
  calc
    S.card ≤ (T.biUnion (fun b => S.filter (fun a => r a b))).card := by
      apply Finset.card_le_card
      intro a ha
      obtain ⟨b, hb, hab⟩ := hcover a ha
      exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨ha, hab⟩⟩
    _ ≤ ∑ b ∈ T, (S.filter (fun a => r a b)).card := Finset.card_biUnion_le

theorem normal_group_card_le {U Z C : ℝ} (hU : 1 ≤ U) (hC : 0 ≤ C)
    (P : (Fin 3 → ℤ) → Prop) (S : Finset (Fin 3 → ℤ))
    (hcover : ∀ y ∈ S, ∃ z : Fin 3 → ℤ,
      P z ∧ U ≤ ‖realVector z‖ ∧ ‖realVector z‖ ≤ 2 * U ∧ dotProduct z y = 0)
    (hplane : ∀ z, P z → U ≤ ‖realVector z‖ → ‖realVector z‖ ≤ 2 * U →
      ((S.filter (fun y => dotProduct z y = 0)).card : ℝ) ≤ C * U * Z ^ 2) :
    (S.card : ℝ) ≤ 125 * C * U ^ 4 * Z ^ 2 := by
  classical
  let T := (box 3 ⌊2 * U⌋₊).filter (fun z =>
    P z ∧ U ≤ ‖realVector z‖ ∧ ‖realVector z‖ ≤ 2 * U)
  have hT : ∀ z ∈ T, P z ∧ U ≤ ‖realVector z‖ ∧ ‖realVector z‖ ≤ 2 * U := by
    intro z hz
    exact (Finset.mem_filter.mp hz).2
  have hTcard : (T.card : ℝ) ≤ 125 * U ^ 3 :=
    card_le_of_norm_bound_twice hU T (fun z hz => (hT z hz).2.2)
  have hcoverT : ∀ y ∈ S, ∃ z ∈ T, dotProduct z y = 0 := by
    intro y hy
    obtain ⟨z, hzP, hzU, hz2U, hzy⟩ := hcover y hy
    refine ⟨z, Finset.mem_filter.mpr ⟨?_, hzP, hzU, hz2U⟩, hzy⟩
    apply mem_box.mpr
    intro i
    exact int_abs_le_floor ((abs_coord_le_norm z i).trans hz2U)
  have hnat := card_le_sum_card_cover S T (fun y z => dotProduct z y = 0) hcoverT
  have hreal : (S.card : ℝ) ≤
      ∑ z ∈ T, ((S.filter (fun y => dotProduct z y = 0)).card : ℝ) := by
    exact_mod_cast hnat
  calc
    (S.card : ℝ) ≤ ∑ z ∈ T, ((S.filter (fun y => dotProduct z y = 0)).card : ℝ) := hreal
    _ ≤ ∑ _z ∈ T, C * U * Z ^ 2 := by
      apply Finset.sum_le_sum
      intro z hz
      exact hplane z (hT z hz).1 (hT z hz).2.1 (hT z hz).2.2
    _ = (T.card : ℝ) * (C * U * Z ^ 2) := by simp
    _ ≤ (125 * U ^ 3) * (C * U * Z ^ 2) := by
      apply mul_le_mul_of_nonneg_right hTcard
      positivity
    _ = 125 * C * U ^ 4 * Z ^ 2 := by ring

theorem normal_group_card_le_of_plane_estimate {U Z C : ℝ}
    (hU : 1 ≤ U) (hC : 0 ≤ C)
    (P : (Fin 3 → ℤ) → Prop) (S : Finset (Fin 3 → ℤ))
    (hcover : ∀ y ∈ S, ∃ z : Fin 3 → ℤ,
      P z ∧ U ≤ ‖realVector z‖ ∧ ‖realVector z‖ ≤ 2 * U ∧ dotProduct z y = 0)
    (hplane : ∀ z, P z → U ≤ ‖realVector z‖ → ‖realVector z‖ ≤ 2 * U →
      ((S.filter (fun y => dotProduct z y = 0)).card : ℝ) ≤
        C * (4 * U * Z) ^ 2 / ‖realVector z‖) :
    (S.card : ℝ) ≤ 2000 * C * U ^ 4 * Z ^ 2 := by
  have hUpos : 0 < U := lt_of_lt_of_le zero_lt_one hU
  have hbound : (S.card : ℝ) ≤ 125 * (16 * C) * U ^ 4 * Z ^ 2 := by
    apply normal_group_card_le hU (by positivity) P S hcover
    intro z hzP hzU hz2U
    calc
      ((S.filter (fun y => dotProduct z y = 0)).card : ℝ) ≤
          C * (4 * U * Z) ^ 2 / ‖realVector z‖ := hplane z hzP hzU hz2U
      _ ≤ C * (4 * U * Z) ^ 2 / U :=
        div_le_div_of_nonneg_left (by positivity) hUpos hzU
      _ = (16 * C) * U * Z ^ 2 := by field_simp; ring
  nlinarith [hbound]

end Problem355.LatticeBox

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.LatticeReciprocal
namespace OAI


noncomputable section

namespace Problem355.LatticeBox

open Finset

theorem one_le_norm_realVector {d : ℕ} {v : Fin d → ℤ} (hv : v ≠ 0) :
    1 ≤ ‖realVector v‖ := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    apply hv
    ext i
    simpa using not_exists.mp h i
  have ha : (1 : ℤ) ≤ |v i| := Int.one_le_abs hi
  have har : (1 : ℝ) ≤ |(v i : ℝ)| := by exact_mod_cast ha
  exact har.trans (abs_coord_le_norm v i)

theorem reciprocal_cube_shell_le {R : ℝ} (hR : 1 ≤ R)
    (S : Finset (Fin 3 → ℤ))
    (hS : ∀ v ∈ S, R ≤ ‖realVector v‖ ∧ ‖realVector v‖ ≤ 2 * R) :
    ∑ v ∈ S, 1 / ‖realVector v‖ ^ 3 ≤ 125 := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hcount := card_le_of_norm_bound_twice hR S (fun v hv => (hS v hv).2)
  calc
    ∑ v ∈ S, 1 / ‖realVector v‖ ^ 3 ≤ ∑ _v ∈ S, 1 / R ^ 3 := by
      apply Finset.sum_le_sum
      intro v hv
      apply one_div_le_one_div_of_le (pow_pos hRpos 3)
      exact pow_le_pow_left₀ hRpos.le (hS v hv).1 3
    _ = (S.card : ℝ) / R ^ 3 := by simp [div_eq_mul_inv]
    _ ≤ 125 := (div_le_iff₀ (pow_pos hRpos 3)).mpr hcount

theorem reciprocal_cube_sum_lt_pow_le (m : ℕ) (S : Finset (Fin 3 → ℤ))
    (hS : ∀ v ∈ S, 1 ≤ ‖realVector v‖ ∧ ‖realVector v‖ < (2 : ℝ) ^ m) :
    ∑ v ∈ S, 1 / ‖realVector v‖ ^ 3 ≤ 125 * (m : ℝ) := by
  induction m generalizing S with
  | zero =>
      have hempty : S = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        have h := hS v hv
        simpa using not_lt_of_ge h.1 h.2
      simp [hempty]
  | succ m ih =>
      let A := S.filter (fun v => ‖realVector v‖ < (2 : ℝ) ^ m)
      let B := S.filter (fun v => ¬ ‖realVector v‖ < (2 : ℝ) ^ m)
      have hA : ∑ v ∈ A, 1 / ‖realVector v‖ ^ 3 ≤ 125 * (m : ℝ) := by
        apply ih
        intro v hv
        exact ⟨(hS v (Finset.mem_filter.mp hv).1).1, (Finset.mem_filter.mp hv).2⟩
      have hB : ∑ v ∈ B, 1 / ‖realVector v‖ ^ 3 ≤ 125 := by
        apply reciprocal_cube_shell_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvS, hvB⟩
        refine ⟨le_of_not_gt hvB, ?_⟩
        have hh := (hS v hvS).2.le
        simpa [pow_succ, mul_comm] using hh
      have hsplit : (∑ v ∈ A, 1 / ‖realVector v‖ ^ 3) +
          (∑ v ∈ B, 1 / ‖realVector v‖ ^ 3) =
          ∑ v ∈ S, 1 / ‖realVector v‖ ^ 3 := by
        exact Finset.sum_filter_add_sum_filter_not S _ _
      rw [← hsplit]
      push_cast
      linarith

theorem reciprocal_cube_sum_le_logb {R : ℝ} (hR : 1 ≤ R)
    (S : Finset (Fin 3 → ℤ))
    (hS : ∀ v ∈ S, v ≠ 0 ∧ ‖realVector v‖ ≤ R) :
    ∑ v ∈ S, 1 / ‖realVector v‖ ^ 3 ≤
      125 * (Real.logb 2 R + 1) := by
  let m := ⌊Real.logb 2 R⌋₊ + 1
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hlog : 0 ≤ Real.logb 2 R := Real.logb_nonneg (by norm_num) hR
  have hpow : R < (2 : ℝ) ^ m := by
    rw [← Real.rpow_natCast]
    apply (Real.logb_lt_iff_lt_rpow (by norm_num) hRpos).mp
    simpa [m] using Nat.lt_floor_add_one (Real.logb 2 R)
  calc
    ∑ v ∈ S, 1 / ‖realVector v‖ ^ 3 ≤ 125 * (m : ℝ) := by
      apply reciprocal_cube_sum_lt_pow_le
      intro v hv
      exact ⟨one_le_norm_realVector (hS v hv).1, (hS v hv).2.trans_lt hpow⟩
    _ ≤ 125 * (Real.logb 2 R + 1) := by
      have hfloor := Nat.floor_le hlog
      dsimp [m]
      push_cast
      nlinarith

theorem reciprocal_cube_sum_le_log {R : ℝ} (hR : 1 ≤ R)
    (S : Finset (Fin 3 → ℤ))
    (hS : ∀ v ∈ S, v ≠ 0 ∧ ‖realVector v‖ ≤ R) :
    ∑ v ∈ S, 1 / ‖realVector v‖ ^ 3 ≤
      (125 / Real.log 2) * Real.log (2 * R) := by
  calc
    ∑ v ∈ S, 1 / ‖realVector v‖ ^ 3 ≤ 125 * (Real.logb 2 R + 1) :=
      reciprocal_cube_sum_le_logb hR S hS
    _ = (125 / Real.log 2) * Real.log (2 * R) := by
      rw [Real.log_mul (by norm_num) (by linarith : R ≠ 0), Real.logb]
      field_simp
      ring

end Problem355.LatticeBox

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.AnisotropicGeometry
namespace OAI


noncomputable section

namespace Problem355.Anisotropic

open Matrix
open scoped Matrix
open PrimitiveNormal

abbrev IntVector := Fin 3 → ℤ

abbrev length (v : IntVector) : ℝ := ‖LatticeBox.realVector v‖

structure PlaneData (y : IntVector) where
  first : ℝ
  second : ℝ
  one_le_first : 1 ≤ first
  first_le_second : first ≤ second
  second_le_length : second ≤ length y
  first_le : ∀ v : IntVector, v ⬝ᵥ y = 0 → v ≠ 0 → first ≤ length v
  second_le : ∀ v w : IntVector, v ⬝ᵥ y = 0 → w ⬝ᵥ y = 0 →
    v ⨯₃ w ≠ 0 → second ≤ max (length v) (length w)
  shortest : ∃ z : IntVector, IsPrimitive z ∧ z ⬝ᵥ y = 0 ∧ length z = first
  large_count : ∀ (S : Finset IntVector) (R : ℝ), second ≤ R →
    (∀ v ∈ S, v ⬝ᵥ y = 0 ∧ length v ≤ R) →
    (S.card : ℝ) ≤ 9 * Real.pi * R ^ 2 / length y
  small_count : ∀ (S : Finset IntVector) (R : ℝ), first ≤ R → R < second →
    (∀ v ∈ S, v ⬝ᵥ y = 0 ∧ length v ≤ R) →
    (S.card : ℝ) ≤ 3 * R / first

theorem affine_plane_card_le (y : IntVector) (d : PlaneData y)
    (S : Finset IntVector) (center : EuclideanSpace ℝ (Fin 3))
    (R : ℝ) (hR : d.second ≤ R)
    (hsize : ∀ v ∈ S, ‖LatticeBox.realVector v - center‖ ≤ R)
    (hplane : ∀ v ∈ S, ∀ w ∈ S, (v - w) ⬝ᵥ y = 0) :
    (S.card : ℝ) ≤ 36 * Real.pi * R ^ 2 / length y := by
  classical
  have hR0 : 0 ≤ R := (show (0 : ℝ) ≤ 1 by norm_num).trans
    (d.one_le_first.trans (d.first_le_second.trans hR))
  by_cases hS : S.Nonempty
  · obtain ⟨w, hw⟩ := hS
    let T := S.image (fun v => v - w)
    have hcard : T.card = S.card := Finset.card_image_of_injective _
      (fun _ _ h => sub_left_inj.mp h)
    have hT (v : IntVector) (hv : v ∈ T) :
        v ⬝ᵥ y = 0 ∧ length v ≤ 2 * R := by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      refine ⟨hplane u hu w hw, ?_⟩
      have hcast : LatticeBox.realVector (u - w) =
          LatticeBox.realVector u - LatticeBox.realVector w := by
        ext i
        simp [LatticeBox.realVector]
      change ‖LatticeBox.realVector (u - w)‖ ≤ 2 * R
      rw [hcast]
      rw [show LatticeBox.realVector u - LatticeBox.realVector w =
        (LatticeBox.realVector u - center) - (LatticeBox.realVector w - center) by abel]
      exact (norm_sub_le _ _).trans (by linarith [hsize u hu, hsize w hw])
    have h := d.large_count T (2 * R) (by linarith) hT
    rw [hcard] at h
    convert h using 1; ring
  · have hzero : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    rw [hzero]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

end Problem355.Anisotropic

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.AnisotropicDyadic
namespace OAI


noncomputable section

open scoped BigOperators

namespace Problem355.Anisotropic

theorem card_dyadic_indices_le (S : Finset ℕ) {R : ℝ} (hR : 1 ≤ R)
    (hS : ∀ i ∈ S, (2 : ℝ) ^ i ≤ R) :
    (S.card : ℝ) ≤ Real.log (2 * R) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  have hquot : 0 ≤ Real.log R / Real.log 2 := div_nonneg hlogR hlog2.le
  have hi (i : ℕ) (hi : i ∈ S) : i ≤ ⌊Real.log R / Real.log 2⌋₊ := by
    apply Nat.le_floor
    apply (le_div_iff₀ hlog2).mpr
    calc
      (i : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ i) := (Real.log_pow 2 i).symm
      _ ≤ Real.log R := Real.log_le_log (by positivity) (hS i hi)
  have hs : S ⊆ Finset.range (⌊Real.log R / Real.log 2⌋₊ + 1) := by
    intro i hmem
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hi i hmem))
  have hc : (S.card : ℝ) ≤ (⌊Real.log R / Real.log 2⌋₊ : ℝ) + 1 := by
    exact_mod_cast (show S.card ≤ ⌊Real.log R / Real.log 2⌋₊ + 1 by
      simpa using Finset.card_le_card hs)
  calc
    (S.card : ℝ) ≤ (⌊Real.log R / Real.log 2⌋₊ : ℝ) + 1 := hc
    _ ≤ Real.log R / Real.log 2 + 1 := by
      linarith [Nat.floor_le hquot]
    _ = Real.log (2 * R) / Real.log 2 := by
      rw [Real.log_mul (by norm_num) (by linarith : R ≠ 0)]
      field_simp
      ring

theorem card_dyadic_pairs_le (S : Finset (ℕ × ℕ)) {R T : ℝ}
    (hR : 1 ≤ R) (hT : 1 ≤ T)
    (hS : ∀ p ∈ S, (2 : ℝ) ^ p.1 ≤ R ∧ (2 : ℝ) ^ p.2 ≤ T) :
    (S.card : ℝ) ≤
      (Real.log (2 * R) / Real.log 2) * (Real.log (2 * T) / Real.log 2) := by
  have hfst : ∀ i ∈ S.image Prod.fst, (2 : ℝ) ^ i ≤ R := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    exact (hS p hp).1
  have hsnd : ∀ i ∈ S.image Prod.snd, (2 : ℝ) ^ i ≤ T := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    exact (hS p hp).2
  have hsub : S ⊆ (S.image Prod.fst) ×ˢ (S.image Prod.snd) := by
    intro p hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  have hc : (S.card : ℝ) ≤
      ((S.image Prod.fst).card : ℝ) * ((S.image Prod.snd).card : ℝ) := by
    exact_mod_cast (show S.card ≤ (S.image Prod.fst).card * (S.image Prod.snd).card by
      simpa using Finset.card_le_card hsub)
  exact hc.trans (mul_le_mul (card_dyadic_indices_le _ hR hfst)
    (card_dyadic_indices_le _ hT hsnd) (by positivity)
    ((Nat.cast_nonneg _).trans (card_dyadic_indices_le _ hR hfst)))

theorem sum_le_of_dyadic_fibers {α : Type*} [DecidableEq α]
    (S : Finset α) (index : α → ℕ × ℕ) (weight : α → ℝ)
    {R T A : ℝ} (hR : 1 ≤ R) (hT : 1 ≤ T) (hA : 0 ≤ A)
    (hindex : ∀ x ∈ S, (2 : ℝ) ^ (index x).1 ≤ R ∧
      (2 : ℝ) ^ (index x).2 ≤ T)
    (hgroup : ∀ p ∈ S.image index,
      ∑ x ∈ S with index x = p, weight x ≤ A) :
    ∑ x ∈ S, weight x ≤
      A * (Real.log (2 * R) / Real.log 2) * (Real.log (2 * T) / Real.log 2) := by
  have hscales : ∀ p ∈ S.image index,
      (2 : ℝ) ^ p.1 ≤ R ∧ (2 : ℝ) ^ p.2 ≤ T := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact hindex x hx
  calc
    ∑ x ∈ S, weight x = ∑ p ∈ S.image index,
        ∑ x ∈ S with index x = p, weight x := by
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (fun x hx => Finset.mem_image_of_mem index hx) weight
    _ ≤ ∑ _p ∈ S.image index, A := Finset.sum_le_sum hgroup
    _ = A * ((S.image index).card : ℝ) := by simp [mul_comm]
    _ ≤ A * ((Real.log (2 * R) / Real.log 2) *
        (Real.log (2 * T) / Real.log 2)) :=
      mul_le_mul_of_nonneg_left (card_dyadic_pairs_le _ hR hT hscales) hA
    _ = _ := by ring

theorem thin_group_numeric {U Z R₁ R₂ R₃ C : ℝ}
    (hU : 0 < U) (hZ : 0 < Z) (hR : 0 ≤ R₃) (hUR : U ≤ R₃)
    (hC : 0 ≤ C) :
    C * U ^ 4 * Z ^ 2 * (R₁ ^ 2 / (U * Z)) *
        (R₂ ^ 2 / (U * Z)) * (R₃ / U) ≤ C * (R₁ * R₂ * R₃) ^ 2 := by
  have heq : C * U ^ 4 * Z ^ 2 * (R₁ ^ 2 / (U * Z)) *
      (R₂ ^ 2 / (U * Z)) * (R₃ / U) = C * R₁ ^ 2 * R₂ ^ 2 * R₃ * U := by
    field_simp
  rw [heq]
  have hmul := mul_le_mul_of_nonneg_left hUR
    (show 0 ≤ C * R₁ ^ 2 * R₂ ^ 2 * R₃ by positivity)
  nlinarith

theorem thin_normal_group_numeric {U Y R₁ R₂ R₃ C : ℝ}
    (hU : 0 < U) (hY : 0 < Y) (hR : 0 ≤ R₃) (hUR : U ≤ R₃)
    (hC : 0 ≤ C) :
    C * U ^ 2 * Y ^ 2 * (R₁ ^ 2 / Y) *
        (R₂ ^ 2 / Y) * (R₃ / U) ≤ C * (R₁ * R₂ * R₃) ^ 2 := by
  have heq : C * U ^ 2 * Y ^ 2 * (R₁ ^ 2 / Y) *
      (R₂ ^ 2 / Y) * (R₃ / U) = C * R₁ ^ 2 * R₂ ^ 2 * R₃ * U := by
    field_simp
  rw [heq]
  have hmul := mul_le_mul_of_nonneg_left hUR
    (show 0 ≤ C * R₁ ^ 2 * R₂ ^ 2 * R₃ by positivity)
  nlinarith

theorem dyadic_log_product_le {R₁ R₂ R₃ : ℝ}
    (h₂ : 1 ≤ R₂) (h₃ : 1 ≤ R₃) (h₂₁ : R₂ ≤ R₁) (h₃₁ : R₃ ≤ R₁) :
    (Real.log (2 * R₃) / Real.log 2) *
      (Real.log (2 * (R₂ * R₃)) / Real.log 2) ≤
        2 * (Real.log (2 * R₁) / Real.log 2) ^ 2 := by
  have h₁ : 1 ≤ R₁ := h₂.trans h₂₁
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 ≤ Real.log (2 * R₁) / Real.log 2 := by
    apply div_nonneg _ hlog2.le
    exact Real.log_nonneg (by linarith)
  have hleft : Real.log (2 * R₃) / Real.log 2 ≤
      Real.log (2 * R₁) / Real.log 2 := by
    apply div_le_div_of_nonneg_right _ hlog2.le
    exact Real.log_le_log (by linarith) (by linarith)
  have hmul : R₂ * R₃ ≤ R₁ * R₁ :=
    mul_le_mul h₂₁ h₃₁ (by linarith) (by linarith)
  have hright : Real.log (2 * (R₂ * R₃)) / Real.log 2 ≤
      2 * (Real.log (2 * R₁) / Real.log 2) := by
    have hp : 0 < 2 * (R₂ * R₃) := by positivity
    have hr : Real.log (2 * (R₂ * R₃)) ≤ 2 * Real.log (2 * R₁) := by
      calc
        Real.log (2 * (R₂ * R₃)) ≤ Real.log ((2 * R₁) ^ 2) :=
          Real.log_le_log hp (by nlinarith [sq_nonneg R₁])
        _ = _ := by rw [Real.log_pow]; norm_num
    have := div_le_div_of_nonneg_right hr hlog2.le
    simpa [mul_div_assoc] using this
  have hright0 : 0 ≤ Real.log (2 * (R₂ * R₃)) / Real.log 2 := by
    apply div_nonneg _ hlog2.le
    apply Real.log_nonneg
    nlinarith
  have hprod := mul_le_mul hleft hright hright0 hL
  nlinarith

theorem sum_le_of_dyadic_shell_estimates {α : Type*} [DecidableEq α]
    (S : Finset α) (u v weight : α → ℝ) {R T A : ℝ}
    (hR : 1 ≤ R) (hT : 1 ≤ T) (hA : 0 ≤ A)
    (hweight : ∀ x ∈ S, 0 ≤ weight x)
    (hvalue : ∀ x ∈ S, 1 ≤ u x ∧ u x ≤ R ∧ 1 ≤ v x ∧ v x ≤ T)
    (hshell : ∀ i j : ℕ,
      ∑ x ∈ S with ((2 : ℝ) ^ i ≤ u x ∧ u x < 2 ^ (i + 1) ∧
        (2 : ℝ) ^ j ≤ v x ∧ v x < 2 ^ (j + 1)), weight x ≤ A) :
    ∑ x ∈ S, weight x ≤
      A * (Real.log (2 * R) / Real.log 2) * (Real.log (2 * T) / Real.log 2) := by
  classical
  have hex : ∀ x : α, ∃ p : ℕ × ℕ, x ∈ S →
      (2 : ℝ) ^ p.1 ≤ u x ∧ u x < 2 ^ (p.1 + 1) ∧
      (2 : ℝ) ^ p.2 ≤ v x ∧ v x < 2 ^ (p.2 + 1) := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨i, hi, hi'⟩ := exists_nat_pow_near (hvalue x hx).1 (by norm_num : (1 : ℝ) < 2)
      obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near (hvalue x hx).2.2.1 (by norm_num : (1 : ℝ) < 2)
      exact ⟨(i,j), fun _ => ⟨hi, hi', hj, hj'⟩⟩
    · exact ⟨(0,0), fun h => (hx h).elim⟩
  choose index hindex using hex
  apply sum_le_of_dyadic_fibers S index weight hR hT hA
  · intro x hx
    exact ⟨(hindex x hx).1.trans (hvalue x hx).2.1,
      (hindex x hx).2.2.1.trans (hvalue x hx).2.2.2⟩
  · intro p hp
    have hsub : (S.filter fun x => index x = p) ⊆
        (S.filter fun x => (2 : ℝ) ^ p.1 ≤ u x ∧ u x < 2 ^ (p.1 + 1) ∧
          (2 : ℝ) ^ p.2 ≤ v x ∧ v x < 2 ^ (p.2 + 1)) := by
      intro x hx
      obtain ⟨hxS, hxp⟩ := Finset.mem_filter.mp hx
      apply Finset.mem_filter.mpr
      refine ⟨hxS, ?_⟩
      simpa [hxp] using hindex x hxS
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun x hx _ => hweight x (Finset.mem_filter.mp hx).1)).trans (hshell p.1 p.2)

theorem sum_le_of_single_dyadic_shell_estimates {α : Type*} [DecidableEq α]
    (S : Finset α) (u weight : α → ℝ) {R A : ℝ}
    (hR : 1 ≤ R) (hA : 0 ≤ A)
    (hweight : ∀ x ∈ S, 0 ≤ weight x)
    (hvalue : ∀ x ∈ S, 1 ≤ u x ∧ u x ≤ R)
    (hshell : ∀ i : ℕ,
      ∑ x ∈ S with ((2 : ℝ) ^ i ≤ u x ∧ u x < 2 ^ (i + 1)), weight x ≤ A) :
    ∑ x ∈ S, weight x ≤ A * (Real.log (2 * R) / Real.log 2) := by
  have h := sum_le_of_dyadic_shell_estimates S u (fun _ => 1) weight
    hR (by norm_num : (1 : ℝ) ≤ 1) hA hweight
    (fun x hx => ⟨(hvalue x hx).1, (hvalue x hx).2, le_rfl, le_rfl⟩)
  have hs : ∀ i j : ℕ,
      ∑ x ∈ S with ((2 : ℝ) ^ i ≤ u x ∧ u x < 2 ^ (i + 1) ∧
        (2 : ℝ) ^ j ≤ 1 ∧ (1 : ℝ) < 2 ^ (j + 1)), weight x ≤ A := by
    intro i j
    apply le_trans _ (hshell i)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      obtain ⟨hxS, hx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxS, hx.1, hx.2.1⟩
    · intro x hx _
      exact hweight x (Finset.mem_filter.mp hx).1
  simpa [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))] using h hs

end Problem355.Anisotropic

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.NormalFiberCount
namespace OAI


namespace Problem355.NormalFiberCount

theorem card_le_sum_fiber_bounds {α β : Type*} [DecidableEq β]
    (S : Finset α) (Y : Finset β) (f : α → β) (bound : β → ℝ)
    (hf : ∀ x ∈ S, f x ∈ Y)
    (hbound : ∀ y ∈ Y, ((S.filter (fun x => f x = y)).card : ℝ) ≤ bound y) :
    (S.card : ℝ) ≤ ∑ y ∈ Y, bound y := by
  classical
  have hcard := Finset.card_eq_sum_card_fiberwise hf
  calc
    (S.card : ℝ) = ∑ y ∈ Y, ((S.filter (fun x => f x = y)).card : ℝ) := by
      exact_mod_cast hcard
    _ ≤ _ := Finset.sum_le_sum hbound

theorem card_le_card_mul_fiber_bound {α β : Type*} [DecidableEq β]
    (S : Finset α) (Y : Finset β) (f : α → β) (bound : ℝ)
    (hf : ∀ x ∈ S, f x ∈ Y)
    (hbound : ∀ y ∈ Y, ((S.filter (fun x => f x = y)).card : ℝ) ≤ bound) :
    (S.card : ℝ) ≤ (Y.card : ℝ) * bound := by
  simpa using card_le_sum_fiber_bounds S Y f (fun _ => bound) hf hbound

theorem card_triples_le_mul {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset (α × β × γ)) (Y : Finset β) (Z : Finset γ)
    (B₁ B₂ B₃ : ℝ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hY : (Y.card : ℝ) ≤ B₂) (hZ : (Z.card : ℝ) ≤ B₃)
    (hproj : ∀ x ∈ S, x.2.1 ∈ Y ∧ x.2.2 ∈ Z)
    (hfirst : ∀ y ∈ Y, ∀ z ∈ Z,
      ((S.filter (fun x => x.2 = (y, z))).card : ℝ) ≤ B₁) :
    (S.card : ℝ) ≤ B₁ * B₂ * B₃ := by
  have hcount := card_le_card_mul_fiber_bound S (Y.product Z)
    (fun x => x.2) B₁ (fun x hx => Finset.mem_product.mpr (hproj x hx))
    (fun yz hyz => hfirst yz.1 (Finset.mem_product.mp hyz).1
      yz.2 (Finset.mem_product.mp hyz).2)
  have hprod : ((Y.product Z).card : ℝ) = (Y.card : ℝ) * (Z.card : ℝ) := by
    exact_mod_cast Finset.card_product Y Z
  have hcount' : (S.card : ℝ) ≤ (Y.card : ℝ) * (Z.card : ℝ) * B₁ := by
    rwa [hprod] at hcount
  calc
    (S.card : ℝ) ≤ (Y.card : ℝ) * (Z.card : ℝ) * B₁ := hcount'
    _ ≤ B₂ * B₃ * B₁ := by
      apply mul_le_mul_of_nonneg_right _ hB₁
      exact mul_le_mul hY hZ (Nat.cast_nonneg _) hB₂
    _ = B₁ * B₂ * B₃ := by ring

theorem count_le_log_of_normal_fibers {α : Type*}
    (S : Finset α) (Y : Finset (Fin 3 → ℤ)) (normal : α → Fin 3 → ℤ)
    (C R : ℝ) (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hnormal : ∀ x ∈ S, normal x ∈ Y)
    (hY : ∀ y ∈ Y, y ≠ 0 ∧ ‖LatticeBox.realVector y‖ ≤ R)
    (hfiber : ∀ y ∈ Y,
      ((S.filter (fun x => normal x = y)).card : ℝ) ≤
        C / ‖LatticeBox.realVector y‖ ^ 3) :
    (S.card : ℝ) ≤ C * ((125 / Real.log 2) * Real.log (2 * R)) := by
  calc
    (S.card : ℝ) ≤ ∑ y ∈ Y, C / ‖LatticeBox.realVector y‖ ^ 3 :=
      card_le_sum_fiber_bounds S Y normal _ hnormal hfiber
    _ = C * ∑ y ∈ Y, 1 / ‖LatticeBox.realVector y‖ ^ 3 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (LatticeBox.reciprocal_cube_sum_le_log hR Y hY) hC

theorem count_shortest_shell {α : Type*}
    (S : Finset α) (Y : Finset (Fin 3 → ℤ)) (normal : α → Fin 3 → ℤ)
    (C₀ C₁ R₁ R₂ R₃ U Z : ℝ)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hR₃ : 0 ≤ R₃)
    (hU : 0 < U) (hZ : 0 < Z) (hUR : U ≤ R₃)
    (hnormal : ∀ x ∈ S, normal x ∈ Y)
    (hY : (Y.card : ℝ) ≤ C₀ * U ^ 4 * Z ^ 2)
    (hfiber : ∀ y ∈ Y,
      ((S.filter (fun x => normal x = y)).card : ℝ) ≤
        C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃ / (U ^ 3 * Z ^ 2)) :
    (S.card : ℝ) ≤ C₀ * C₁ * (R₁ * R₂ * R₃) ^ 2 := by
  have hB : 0 ≤ C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃ / (U ^ 3 * Z ^ 2) := by positivity
  calc
    (S.card : ℝ) ≤ (Y.card : ℝ) *
        (C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃ / (U ^ 3 * Z ^ 2)) :=
      card_le_card_mul_fiber_bound S Y normal _ hnormal hfiber
    _ ≤ (C₀ * U ^ 4 * Z ^ 2) *
        (C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃ / (U ^ 3 * Z ^ 2)) :=
      mul_le_mul_of_nonneg_right hY hB
    _ = (C₀ * C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃) * U := by
      field_simp
    _ ≤ (C₀ * C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃) * R₃ :=
      mul_le_mul_of_nonneg_left hUR (by positivity)
    _ = C₀ * C₁ * (R₁ * R₂ * R₃) ^ 2 := by ring

end Problem355.NormalFiberCount

end OAI

-- OAI.Geometry.HeilbronnTriangle.DeterminantFibers
namespace OAI


namespace Problem355.DeterminantFibers

open scoped Matrix
open LatticeBox

@[simp] theorem realVector_sub {d : ℕ} (u v : Fin d → ℤ) :
    realVector (u - v) = realVector u - realVector v := by
  ext i
  simp [realVector]

theorem exists_translate_into_plane {d : ℕ} (S : Finset (Fin d → ℤ))
    (y : Fin d → ℤ) (c : ℤ) (R : ℝ)
    (hS : S.Nonempty)
    (hdot : ∀ u ∈ S, u ⬝ᵥ y = c)
    (hnorm : ∀ u ∈ S, ‖realVector u‖ ≤ R) :
    ∃ T : Finset (Fin d → ℤ), ∃ center : EuclideanSpace ℝ (Fin d),
      T.card = S.card ∧
      ∀ z ∈ T, z ⬝ᵥ y = 0 ∧ ‖realVector z - center‖ ≤ R := by
  classical
  obtain ⟨u₀, hu₀⟩ := hS
  refine ⟨S.image (fun u => u - u₀), -realVector u₀, ?_, ?_⟩
  · exact Finset.card_image_of_injective _ (fun u v h => sub_left_injective h)
  · intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    constructor
    · rw [sub_dotProduct, hdot u hu, hdot u₀ hu₀, sub_self]
    · simpa using hnorm u hu

theorem card_dot_fiber_le {d : ℕ} (S : Finset (Fin d → ℤ))
    (y : Fin d → ℤ) (c : ℤ) (R B : ℝ) (hB : 0 ≤ B)
    (hdot : ∀ u ∈ S, u ⬝ᵥ y = c)
    (hnorm : ∀ u ∈ S, ‖realVector u‖ ≤ R)
    (hplane : ∀ T : Finset (Fin d → ℤ), ∀ center : EuclideanSpace ℝ (Fin d),
      (∀ z ∈ T, z ⬝ᵥ y = 0 ∧ ‖realVector z - center‖ ≤ R) →
      (T.card : ℝ) ≤ B) :
    (S.card : ℝ) ≤ B := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simpa [hS] using hB
  · obtain ⟨T, center, hcard, hT⟩ := exists_translate_into_plane S y c R hS hdot hnorm
    simpa only [hcard] using hplane T center hT

theorem dot_eq_of_fixed_triple_product
    (u u₀ v w y : Fin 3 → ℤ) (a : ℤ) (ha : a ≠ 0)
    (hcross : v ⨯₃ w = a • y)
    (hdet : u ⬝ᵥ (v ⨯₃ w) = u₀ ⬝ᵥ (v ⨯₃ w)) :
    u ⬝ᵥ y = u₀ ⬝ᵥ y := by
  rw [hcross, dotProduct_smul, dotProduct_smul] at hdet
  exact mul_left_cancel₀ ha hdet

theorem card_determinant_fiber_le
    (S : Finset (Fin 3 → ℤ)) (v w y : Fin 3 → ℤ) (a t : ℤ)
    (ha : a ≠ 0) (hcross : v ⨯₃ w = a • y)
    (R B : ℝ) (hB : 0 ≤ B)
    (hdet : ∀ u ∈ S, u ⬝ᵥ (v ⨯₃ w) = t)
    (hnorm : ∀ u ∈ S, ‖realVector u‖ ≤ R)
    (hplane : ∀ T : Finset (Fin 3 → ℤ), ∀ center : EuclideanSpace ℝ (Fin 3),
      (∀ z ∈ T, z ⬝ᵥ y = 0 ∧ ‖realVector z - center‖ ≤ R) →
      (T.card : ℝ) ≤ B) :
    (S.card : ℝ) ≤ B := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simpa [hS] using hB
  · obtain ⟨u₀, hu₀⟩ := hS
    apply card_dot_fiber_le S y (u₀ ⬝ᵥ y) R B hB _ hnorm hplane
    intro u hu
    exact dot_eq_of_fixed_triple_product u u₀ v w y a ha hcross
      ((hdet u hu).trans (hdet u₀ hu₀).symm)

end Problem355.DeterminantFibers

end OAI

-- OAI.Geometry.HeilbronnTriangle.PlaneFiberAssembly
namespace OAI


namespace Problem355.PlaneFiberAssembly

open scoped Matrix
open LatticeBox

abbrev Vec := Fin 3 → ℤ
abbrev Triple := Vec × Vec × Vec

theorem triple_count_of_plane_counts
    (S : Finset Triple) (y : Vec) (t : ℤ) (R₁ R₂ R₃ B₁ B₂ B₃ : ℝ)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hdet : ∀ x ∈ S, x.1 ⬝ᵥ (x.2.1 ⨯₃ x.2.2) = t)
    (hcross : ∀ x ∈ S, ∃ a : ℤ, a ≠ 0 ∧ x.2.1 ⨯₃ x.2.2 = a • y)
    (hplane : ∀ x ∈ S, x.2.1 ⬝ᵥ y = 0 ∧ x.2.2 ⬝ᵥ y = 0)
    (hnorm : ∀ x ∈ S, ‖realVector x.1‖ ≤ R₁ ∧
      ‖realVector x.2.1‖ ≤ R₂ ∧ ‖realVector x.2.2‖ ≤ R₃)
    (hcount₁ : ∀ T : Finset Vec, ∀ center : EuclideanSpace ℝ (Fin 3),
      (∀ z ∈ T, z ⬝ᵥ y = 0 ∧ ‖realVector z - center‖ ≤ R₁) →
      (T.card : ℝ) ≤ B₁)
    (hcount₂ : ∀ T : Finset Vec,
      (∀ z ∈ T, z ⬝ᵥ y = 0 ∧ ‖realVector z‖ ≤ R₂) → (T.card : ℝ) ≤ B₂)
    (hcount₃ : ∀ T : Finset Vec,
      (∀ z ∈ T, z ⬝ᵥ y = 0 ∧ ‖realVector z‖ ≤ R₃) → (T.card : ℝ) ≤ B₃) :
    (S.card : ℝ) ≤ B₁ * B₂ * B₃ := by
  classical
  let Y := S.image (fun x => x.2.1)
  let Z := S.image (fun x => x.2.2)
  have hY : (Y.card : ℝ) ≤ B₂ := by
    apply hcount₂
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨(hplane x hx).1, (hnorm x hx).2.1⟩
  have hZ : (Z.card : ℝ) ≤ B₃ := by
    apply hcount₃
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨(hplane x hx).2, (hnorm x hx).2.2⟩
  apply NormalFiberCount.card_triples_le_mul S Y Z B₁ B₂ B₃ hB₁ hB₂ hY hZ
  · intro x hx
    exact ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
  · intro v hv w hw
    let F := S.filter (fun x => x.2 = (v, w))
    change (F.card : ℝ) ≤ B₁
    rcases F.eq_empty_or_nonempty with hF | hF
    · simpa [hF] using hB₁
    · obtain ⟨x₀, hx₀⟩ := hF
      have hx₀S := (Finset.mem_filter.mp hx₀).1
      have htail₀ := (Finset.mem_filter.mp hx₀).2
      obtain ⟨a, ha, haxy⟩ := hcross x₀ hx₀S
      have haxy' : v ⨯₃ w = a • y := by
        simpa only [htail₀] using haxy
      let U := F.image Prod.fst
      have hcard : U.card = F.card := by
        apply Finset.card_image_of_injOn
        intro x hx x' hx' hfirst
        apply Prod.ext hfirst
        exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx').2.symm
      have hU : (U.card : ℝ) ≤ B₁ := by
        apply DeterminantFibers.card_determinant_fiber_le U v w y a t ha haxy'
          R₁ B₁ hB₁ _ _ hcount₁
        · intro u hu
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
          have hd := hdet x (Finset.mem_filter.mp hx).1
          simpa only [(Finset.mem_filter.mp hx).2] using hd
        · intro u hu
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
          exact (hnorm x (Finset.mem_filter.mp hx).1).1
      simpa only [hcard] using hU

end Problem355.PlaneFiberAssembly

end OAI

-- OAI.Geometry.HeilbronnTriangle.IntegralPlaneLattice
namespace OAI


noncomputable section

namespace Problem355.IntegralPlaneLattice

open Module Matrix

abbrev Ambient := EuclideanSpace ℝ (Fin 3)

def stdBasis : Basis (Fin 3) ℝ Ambient := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

def standardLattice : Submodule ℤ Ambient := Submodule.span ℤ (Set.range stdBasis)

instance : DiscreteTopology standardLattice := by
  unfold standardLattice
  infer_instance

def castVec (x : Fin 3 → ℤ) : Ambient := WithLp.toLp 2 (fun i => (x i : ℝ))

@[simp] lemma castVec_apply (x : Fin 3 → ℤ) (i : Fin 3) : castVec x i = (x i : ℝ) := rfl

lemma stdBasis_repr (v : Ambient) (i : Fin 3) : stdBasis.repr v i = v i := rfl

lemma mem_standardLattice (v : Ambient) :
    v ∈ standardLattice ↔ ∀ i, ∃ z : ℤ, (z : ℝ) = v i := by
  change v ∈ Submodule.span ℤ (Set.range stdBasis) ↔ _
  rw [stdBasis.mem_span_iff_repr_mem ℤ v]
  simp [stdBasis_repr]

lemma castVec_mem (x : Fin 3 → ℤ) : castVec x ∈ standardLattice :=
  (mem_standardLattice _).mpr (fun i => ⟨x i, rfl⟩)

def realDot (x : Fin 3 → ℤ) : Ambient →ₗ[ℝ] ℝ where
  toFun v := ∑ i, (x i : ℝ) * v i
  map_add' v w := by simp [Finset.sum_add_distrib, mul_add]
  map_smul' t v := by simp [Finset.mul_sum, mul_left_comm]

@[simp] lemma realDot_apply (x : Fin 3 → ℤ) (v : Ambient) :
    realDot x v = ∑ i, (x i : ℝ) * v i := rfl

@[simp] lemma realDot_castVec (x z : Fin 3 → ℤ) :
    realDot x (castVec z) = (x ⬝ᵥ z : ℤ) := by
  simp [realDot, castVec, dotProduct]

def plane (x : Fin 3 → ℤ) : Submodule ℝ Ambient := (realDot x).ker

def lattice (x : Fin 3 → ℤ) : Submodule ℤ (plane x) :=
  standardLattice.comap ((plane x).subtype.restrictScalars ℤ)

instance lattice_discrete (x : Fin 3 → ℤ) : DiscreteTopology (lattice x) := by
  let : DiscreteTopology (standardLattice : Set Ambient) :=
    inferInstanceAs (DiscreteTopology standardLattice)
  exact DiscreteTopology.preimage_of_continuous_injective (standardLattice : Set Ambient)
    (LinearMap.continuous_of_finiteDimensional (plane x).subtype) (Submodule.injective_subtype _)

lemma realDot_stdBasis (x : Fin 3 → ℤ) (i : Fin 3) : realDot x (stdBasis i) = (x i : ℝ) := by
  simp [realDot, stdBasis, EuclideanSpace.basisFun_apply]

def projection (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) : Ambient →ₗ[ℝ] plane x :=
  (LinearMap.id - (realDot x).smulRight (castVec z)).codRestrict (plane x) (by
    intro v
    change realDot x (v - realDot x v • castVec z) = 0
    rw [map_sub, map_smul, realDot_castVec, hz]
    simp)

lemma projection_apply (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) (v : Ambient) :
    (projection x z hz v : Ambient) = v - realDot x v • castVec z := rfl

lemma projection_on_plane (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) (v : plane x) :
    projection x z hz v = v := by
  apply Subtype.ext
  change (v : Ambient) - realDot x v • castVec z = v
  have hv : realDot x v = 0 := v.property
  simp [hv]

lemma projection_basis_mem (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) (i : Fin 3) :
    projection x z hz (stdBasis i) ∈ lattice x := by
  change stdBasis i - realDot x (stdBasis i) • castVec z ∈ standardLattice
  rw [realDot_stdBasis]
  apply standardLattice.sub_mem
  · exact Submodule.subset_span ⟨i, rfl⟩
  · rw [Int.cast_smul_eq_zsmul ℝ]
    exact standardLattice.smul_mem _ (castVec_mem z)

lemma lattice_spans (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) :
    Submodule.span ℝ (lattice x : Set (plane x)) = ⊤ := by
  apply top_unique
  intro v hv
  rw [← projection_on_plane x z hz v, ← stdBasis.sum_repr (v : Ambient), map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (projection_basis_mem x z hz i))

lemma isZLattice (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) : IsZLattice ℝ (lattice x) :=
  ⟨lattice_spans x z hz⟩

lemma plane_finrank (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) :
    finrank ℝ (plane x) = 2 := by
  have hn : realDot x ≠ 0 := by
    intro h
    have he := LinearMap.congr_fun h (castVec z)
    change realDot x (castVec z) = 0 at he
    rw [realDot_castVec, hz] at he
    norm_num at he
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  change finrank ℝ (plane x) + 1 = finrank ℝ Ambient at h
  norm_num [Ambient] at h
  omega

lemma lattice_finrank (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) :
    finrank ℤ (lattice x) = 2 := by
  let := isZLattice x z hz
  rw [ZLattice.rank ℝ (lattice x), plane_finrank x z hz]

def basis (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) : Basis (Fin 2) ℤ (lattice x) := by
  letI := isZLattice x z hz
  exact (Module.finBasis ℤ (lattice x)).reindex (finCongr (lattice_finrank x z hz))

def integerDot (x : Fin 3 → ℤ) : (Fin 3 → ℤ) →ₗ[ℤ] ℤ where
  toFun v := x ⬝ᵥ v
  map_add' v w := by simp [dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' t v := by simp [dotProduct, Finset.mul_sum, mul_left_comm]

def integerPlane (x : Fin 3 → ℤ) : Submodule ℤ (Fin 3 → ℤ) := (integerDot x).ker

def kernelMap (x : Fin 3 → ℤ) : integerPlane x →ₗ[ℤ] lattice x where
  toFun v := ⟨⟨castVec v, by
    change realDot x (castVec v) = 0
    rw [realDot_castVec]
    have hv : x ⬝ᵥ (v : Fin 3 → ℤ) = 0 := v.property
    exact_mod_cast hv⟩, castVec_mem v⟩
  map_add' v w := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    simp [castVec]
  map_smul' t v := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    simp [castVec]

lemma kernelMap_injective (x : Fin 3 → ℤ) : Function.Injective (kernelMap x) := by
  intro u v h
  apply Subtype.ext
  funext i
  have he := congrArg (fun w : lattice x => ((w : plane x) : Ambient) i) h
  change (u.val i : ℝ) = (v.val i : ℝ) at he
  exact_mod_cast he

lemma kernelMap_surjective (x : Fin 3 → ℤ) : Function.Surjective (kernelMap x) := by
  intro y
  have hy : ((y : plane x) : Ambient) ∈ standardLattice := y.property
  choose z hz using (mem_standardLattice _).mp hy
  have he : castVec z = ((y : plane x) : Ambient) := by
    ext i
    exact hz i
  have hzker : z ∈ integerPlane x := by
    have hyker : realDot x ((y : plane x) : Ambient) = 0 := (y : plane x).property
    rw [← he, realDot_castVec] at hyker
    change x ⬝ᵥ z = 0
    exact_mod_cast hyker
  refine ⟨⟨z, hzker⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact he

def kernelEquiv (x : Fin 3 → ℤ) : integerPlane x ≃ₗ[ℤ] lattice x :=
  LinearEquiv.ofBijective (kernelMap x) ⟨kernelMap_injective x, kernelMap_surjective x⟩

def integerBasis (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) :
    Basis (Fin 2) ℤ (integerPlane x) := (basis x z hz).map (kernelEquiv x).symm

def castLinear : (Fin 3 → ℤ) →ₗ[ℤ] Ambient where
  toFun := castVec
  map_add' v w := by ext i; simp [castVec]
  map_smul' t v := by ext i; simp [castVec]

def realLattice (L : Submodule ℤ (Fin 3 → ℤ)) : Submodule ℤ Ambient := L.map castLinear

lemma realLattice_le_standard (L : Submodule ℤ (Fin 3 → ℤ)) :
    realLattice L ≤ standardLattice := by
  rintro y ⟨v, hv, rfl⟩
  exact castVec_mem v

instance realLattice_discrete (L : Submodule ℤ (Fin 3 → ℤ)) :
    DiscreteTopology (realLattice L) := by
  exact DiscreteTopology.of_subset (inferInstanceAs (DiscreteTopology standardLattice))
    (realLattice_le_standard L)

def latticeIn (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :
    Submodule ℤ (plane x) := (realLattice L).comap ((plane x).subtype.restrictScalars ℤ)

instance latticeIn_discrete (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :
    DiscreteTopology (latticeIn x L) := by
  let : DiscreteTopology (realLattice L : Set Ambient) :=
    inferInstanceAs (DiscreteTopology (realLattice L))
  exact DiscreteTopology.preimage_of_continuous_injective (realLattice L : Set Ambient)
    (LinearMap.continuous_of_finiteDimensional (plane x).subtype) (Submodule.injective_subtype _)

lemma latticeIn_spans (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℤ) (hE : E ≠ 0)
    (hL : ∀ v : Fin 3 → ℤ, E • v ∈ L) :
    Submodule.span ℝ (latticeIn x L : Set (plane x)) = ⊤ := by
  apply top_unique
  rw [← lattice_spans x z hz]
  apply Submodule.span_le.mpr
  intro v hv
  obtain ⟨u, hu⟩ := kernelMap_surjective x ⟨v, hv⟩
  have hm : E • v ∈ latticeIn x L := by
    change (E • (v : Ambient)) ∈ realLattice L
    refine ⟨E • u.val, hL u.val, ?_⟩
    rw [map_smul]
    have he := congrArg (fun w : lattice x => ((w : plane x) : Ambient)) hu
    change castVec u.val = (v : Ambient) at he
    exact congrArg (fun a : Ambient => E • a) he
  have hs : (E : ℝ) • v ∈ Submodule.span ℝ (latticeIn x L : Set (plane x)) := by
    rw [Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.subset_span hm
  exact (Submodule.smul_mem_iff _ (by exact_mod_cast hE : (E : ℝ) ≠ 0)).mp hs

lemma latticeIn_isZLattice (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℤ) (hE : E ≠ 0)
    (hL : ∀ v : Fin 3 → ℤ, E • v ∈ L) : IsZLattice ℝ (latticeIn x L) :=
  ⟨latticeIn_spans x z hz L E hE hL⟩

lemma latticeIn_finrank (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℤ) (hE : E ≠ 0)
    (hL : ∀ v : Fin 3 → ℤ, E • v ∈ L) : finrank ℤ (latticeIn x L) = 2 := by
  let := latticeIn_isZLattice x z hz L E hE hL
  rw [ZLattice.rank ℝ (latticeIn x L), plane_finrank x z hz]

def basisIn (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℤ) (hE : E ≠ 0)
    (hL : ∀ v : Fin 3 → ℤ, E • v ∈ L) : Basis (Fin 2) ℤ (latticeIn x L) := by
  letI := latticeIn_isZLattice x z hz L E hE hL
  exact (Module.finBasis ℤ (latticeIn x L)).reindex
    (finCongr (latticeIn_finrank x z hz L E hE hL))

def integerPlaneIn (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :
    Submodule ℤ (Fin 3 → ℤ) := L ⊓ integerPlane x

def kernelMapIn (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :
    integerPlaneIn x L →ₗ[ℤ] latticeIn x L where
  toFun v := ⟨⟨castVec v, by
    change realDot x (castVec v) = 0
    rw [realDot_castVec]
    have hv : x ⬝ᵥ (v : Fin 3 → ℤ) = 0 := v.property.2
    exact_mod_cast hv⟩, ⟨v.val, v.property.1, rfl⟩⟩
  map_add' v w := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    simp [castVec]
  map_smul' t v := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    simp [castVec]

lemma kernelMapIn_injective (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :
    Function.Injective (kernelMapIn x L) := by
  intro u v h
  apply Subtype.ext
  funext i
  have he := congrArg (fun w : latticeIn x L => ((w : plane x) : Ambient) i) h
  change (u.val i : ℝ) = (v.val i : ℝ) at he
  exact_mod_cast he

lemma kernelMapIn_surjective (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :
    Function.Surjective (kernelMapIn x L) := by
  intro y
  obtain ⟨v, hv, he⟩ := y.property
  have hvker : v ∈ integerPlane x := by
    have hyker : realDot x ((y : plane x) : Ambient) = 0 := (y : plane x).property
    change castVec v = ((y : plane x) : Ambient) at he
    rw [← he, realDot_castVec] at hyker
    change x ⬝ᵥ v = 0
    exact_mod_cast hyker
  refine ⟨⟨v, hv, hvker⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact he

def kernelEquivIn (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :
    integerPlaneIn x L ≃ₗ[ℤ] latticeIn x L :=
  LinearEquiv.ofBijective (kernelMapIn x L)
    ⟨kernelMapIn_injective x L, kernelMapIn_surjective x L⟩

def integerBasisIn (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℤ) (hE : E ≠ 0)
    (hL : ∀ v : Fin 3 → ℤ, E • v ∈ L) :
    Basis (Fin 2) ℤ (integerPlaneIn x L) :=
  (basisIn x z hz L E hE hL).map (kernelEquivIn x L).symm

lemma cast_integerBasisIn (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℤ) (hE : E ≠ 0)
    (hL : ∀ v : Fin 3 → ℤ, E • v ∈ L) (i : Fin 2) :
    castVec (integerBasisIn x z hz L E hE hL i : Fin 3 → ℤ) =
      ((basisIn x z hz L E hE hL i : plane x) : Ambient) := by
  exact congrArg (fun w : latticeIn x L => ((w : plane x) : Ambient))
    ((kernelEquivIn x L).apply_symm_apply (basisIn x z hz L E hE hL i))

end Problem355.IntegralPlaneLattice

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.LatticePacking
namespace OAI


open MeasureTheory MeasureTheory.Measure Set
open scoped Pointwise ENNReal

namespace Problem355.LatticePacking

theorem card_mul_measure_le {G E : Type*} [AddGroup G]
    [MeasurableSpace G] [MeasurableSpace E] [AddAction G E]
    [MeasurableVAdd G E] (μ : Measure E) [VAddInvariantMeasure G E μ]
    {F T : Set E} (hF : IsAddFundamentalDomain G F μ)
    (A : Finset G) (hAT : ∀ a ∈ A, a +ᵥ F ⊆ T) :
    (A.card : ℝ≥0∞) * μ F ≤ μ T := by
  calc
    (A.card : ℝ≥0∞) * μ F = ∑ a ∈ A, μ (a +ᵥ F) := by
      simp [measure_vadd, nsmul_eq_mul]
    _ = μ (⋃ a ∈ A, a +ᵥ F) := by
      symm
      exact measure_biUnion_finset₀
        (fun a _ b _ hab => hF.aedisjoint hab)
        (fun a _ => hF.nullMeasurableSet.vadd a)
    _ ≤ μ T := measure_mono (iUnion_subset fun a => iUnion_subset (hAT a))

theorem card_mul_measure_le_closedBall {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ]
    (L : AddSubgroup E) {F : Set E} (hF : IsAddFundamentalDomain L F μ)
    (A : Finset L) (c : E) (R D : ℝ)
    (hA : ∀ a ∈ A, (a : E) ∈ Metric.closedBall c R)
    (hFD : F ⊆ Metric.closedBall 0 D) :
    (A.card : ℝ≥0∞) * μ F ≤ μ (Metric.closedBall c (R + D)) := by
  apply card_mul_measure_le μ hF A
  intro a ha y hy
  obtain ⟨x, hx, rfl⟩ := hy
  have ha' : ‖(a : E) - c‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hA a ha
  have hx' : ‖x‖ ≤ D := by
    simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hFD hx
  change dist ((a : E) + x) c ≤ R + D
  rw [dist_eq_norm, show (a : E) + x - c = ((a : E) - c) + x by abel]
  exact (norm_add_le _ _).trans (add_le_add ha' hx')

theorem fundamentalDomain_subset_closedBall {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (b : Module.Basis ι ℝ E) :
    ZSpan.fundamentalDomain b ⊆ Metric.closedBall 0 (∑ i, ‖b i‖) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
  calc
    ‖x‖ = ‖∑ i, b.repr x i • b i‖ := congrArg norm (b.sum_repr x).symm
    _ ≤ ∑ i, ‖b.repr x i • b i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖b i‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hx i).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hx i).2.le

theorem card_mul_measure_le_basis {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] (μ : Measure E) [IsAddHaarMeasure μ]
    (b : Module.Basis ι ℝ E)
    (A : Finset (Submodule.span ℤ (Set.range b))) (c : E) (R : ℝ)
    (hA : ∀ a ∈ A, (a : E) ∈ Metric.closedBall c R) :
    (A.card : ℝ≥0∞) * μ (ZSpan.fundamentalDomain b) ≤
      μ (Metric.closedBall c (R + ∑ i, ‖b i‖)) := by
  exact card_mul_measure_le_closedBall μ
    (Submodule.span ℤ (Set.range b)).toAddSubgroup
    (ZSpan.isAddFundamentalDomain' b μ) A c R _ hA
    (fundamentalDomain_subset_closedBall b)

theorem plane_card_mul_area_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (b : Module.Basis (Fin 2) ℝ E)
    (A : Finset (Submodule.span ℤ (Set.range b)))
    (c : E) (R : ℝ) (hR : 0 ≤ R)
    (hA : ∀ a ∈ A, (a : E) ∈ Metric.closedBall c R)
    (hb : ∀ i, ‖b i‖ ≤ R) :
    (A.card : ℝ) * volume.real (ZSpan.fundamentalDomain b) ≤
      9 * Real.pi * R ^ 2 := by
  have hFD : ZSpan.fundamentalDomain b ⊆ Metric.closedBall 0 (2 * R) := by
    refine (fundamentalDomain_subset_closedBall b).trans (Metric.closedBall_subset_closedBall ?_)
    simpa [Fin.sum_univ_two, two_mul] using add_le_add (hb 0) (hb 1)
  have h := card_mul_measure_le_closedBall volume
    (Submodule.span ℤ (Set.range b)).toAddSubgroup
    (ZSpan.isAddFundamentalDomain' b volume) A c R (2 * R) hA hFD
  have hdim : Module.finrank ℝ E = 2 := by
    rw [Module.finrank_eq_card_basis b]
    simp
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hvol : volume (Metric.closedBall c (R + 2 * R)) =
      ENNReal.ofReal (R + 2 * R) ^ 2 * ENNReal.ofReal Real.pi := by
    simpa [hdim] using InnerProductSpace.volume_closedBall_of_dim_even
      (k := 1) (by simpa using hdim) c (R + 2 * R)
  rw [hvol] at h
  have h' := ENNReal.toReal_mono (by finiteness) h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ R + 2 * R),
    ENNReal.toReal_ofReal Real.pi_pos.le] at h'
  change (A.card : ℝ) * (volume (ZSpan.fundamentalDomain b)).toReal ≤ _
  nlinarith [h']

theorem card_le_relIndex_mul {E : Type*} [NormedAddCommGroup E]
    (H L : AddSubgroup E) [Finite (L ⧸ H.addSubgroupOf L)]
    (A : Finset L) (c : E) (R C : ℝ)
    (hA : ∀ a ∈ A, (a : E) ∈ Metric.closedBall c R)
    (hH : ∀ (B : Finset H) (d : E),
      (∀ b ∈ B, (b : E) ∈ Metric.closedBall d R) → (B.card : ℝ) ≤ C) :
    (A.card : ℝ) ≤ (H.relIndex L : ℝ) * C := by
  classical
  let Q := L ⧸ H.addSubgroupOf L
  let : Fintype Q := Fintype.ofFinite Q
  let f : L → Q := QuotientAddGroup.mk
  have hfiber (q : Q) : ((A.filter fun a => f a = q).card : ℝ) ≤ C := by
    let S := A.filter fun a => f a = q
    have hmem (a : L) (ha : a ∈ S) : (a - q.out : L) ∈ H.addSubgroupOf L := by
      apply QuotientAddGroup.eq_iff_sub_mem.mp
      exact (Finset.mem_filter.mp ha).2.trans (Quotient.out_eq q).symm
    let shift : {a // a ∈ S} → H := fun a =>
      ⟨(a.1 : E) - (q.out : E), hmem a.1 a.2⟩
    have hinj : Function.Injective shift := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      simpa only [shift, sub_left_inj] using (congrArg Subtype.val hab)
    let B := S.attach.image shift
    have hcard : B.card = S.card :=
      (Finset.card_image_of_injective _ hinj).trans Finset.card_attach
    rw [← hcard]
    apply hH B (c - (q.out : E))
    intro b hb
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
    change dist ((a.1 : E) - (q.out : E)) (c - (q.out : E)) ≤ R
    simpa only [dist_sub_right, Metric.mem_closedBall] using hA a.1 (Finset.mem_filter.mp a.2).1
  have hdecomp : A.card = ∑ q : Q, (A.filter fun a => f a = q).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  calc
    (A.card : ℝ) = ∑ q : Q, ((A.filter fun a => f a = q).card : ℝ) := by
      rw [hdecomp, Nat.cast_sum]
    _ ≤ ∑ _q : Q, C := Finset.sum_le_sum (fun q _ => hfiber q)
    _ = (H.relIndex L : ℝ) * C := by
      simp [AddSubgroup.relIndex, AddSubgroup.index, Q, Nat.card_eq_fintype_card,
        nsmul_eq_mul]

theorem plane_card_le_of_short_basis {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis (Fin 2) ℝ E)
    (hbL : ∀ i, b i ∈ L)
    (A : Finset L) (c : E) (R : ℝ) (hR : 0 ≤ R)
    (hA : ∀ a ∈ A, (a : E) ∈ Metric.closedBall c R)
    (hb : ∀ i, ‖b i‖ ≤ R) :
    (A.card : ℝ) ≤ 9 * Real.pi * R ^ 2 / ZLattice.covolume L := by
  let H := Submodule.span ℤ (Set.range b)
  have hHL : H ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hbL i
  have hHpos : 0 < ZLattice.covolume H := ZLattice.covolume_pos H volume
  have hLpos : 0 < ZLattice.covolume L := ZLattice.covolume_pos L volume
  have hratio := ZLattice.covolume_div_covolume_eq_relIndex' H L hHL
  have hindex : H.toAddSubgroup.relIndex L.toAddSubgroup ≠ 0 := by
    intro hz
    rw [hz, Nat.cast_zero] at hratio
    exact (ne_of_gt (div_pos hHpos hLpos)) hratio
  let : Finite (L.toAddSubgroup ⧸ H.toAddSubgroup.addSubgroupOf L.toAddSubgroup) :=
    AddSubgroup.index_ne_zero_iff_finite.mp hindex
  have hbound : (A.card : ℝ) ≤
      (H.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) *
        (9 * Real.pi * R ^ 2 / ZLattice.covolume H) := by
    apply card_le_relIndex_mul H.toAddSubgroup L.toAddSubgroup A c R _ hA
    intro B d hB
    apply (le_div_iff₀ hHpos).mpr
    have h := plane_card_mul_area_le b B d R hR hB hb
    have hvol : ZLattice.covolume H = volume.real (ZSpan.fundamentalDomain b) :=
      ZLattice.covolume_eq_measure_fundamentalDomain H volume
        (ZSpan.isAddFundamentalDomain b volume)
    rwa [hvol]
  exact calc
    (A.card : ℝ) ≤ (H.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) *
        (9 * Real.pi * R ^ 2 / ZLattice.covolume H) := hbound
    _ = 9 * Real.pi * R ^ 2 / ZLattice.covolume L := by
      rw [← hratio]
      field_simp

theorem plane_card_le_of_short_independent {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (v : Fin 2 → E) (hv : LinearIndependent ℝ v) (hvL : ∀ i, v i ∈ L)
    (A : Finset L) (c : E) (R : ℝ) (hR : 0 ≤ R)
    (hA : ∀ a ∈ A, (a : E) ∈ Metric.closedBall c R)
    (hvn : ∀ i, ‖v i‖ ≤ R) :
    (A.card : ℝ) ≤ 9 * Real.pi * R ^ 2 / ZLattice.covolume L := by
  let b := basisOfLinearIndependentOfCardEqFinrank hv (by simpa using hdim.symm)
  apply plane_card_le_of_short_basis L b (by simpa [b] using hvL) A c R hR hA
  simpa [b] using hvn

theorem card_tuples_le_pow {α : Type*} [DecidableEq α] {m : ℕ}
    (A : Finset (Fin m → α)) (C : ℝ)
    (hA : ∀ i, ((A.image (fun a => a i)).card : ℝ) ≤ C) :
    (A.card : ℝ) ≤ C ^ m := by
  classical
  let B : Fin m → Finset α := fun i => A.image (fun a => a i)
  have hsub : A ⊆ Fintype.piFinset B := by
    intro a ha
    exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_image.mpr ⟨a, ha, rfl⟩)
  have hcard : A.card ≤ ∏ i, (B i).card := by
    simpa only [Fintype.card_piFinset] using Finset.card_le_card hsub
  exact calc
    (A.card : ℝ) ≤ ∏ i, ((B i).card : ℝ) := by
      simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr hcard
    _ ≤ ∏ _i : Fin m, C :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hA i)
    _ = C ^ m := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem plane_spanning_triples_card_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (A : Finset (Fin 3 → L)) (R : ℝ) (hR : 0 ≤ R)
    (hA : ∀ a ∈ A, ∀ i, ‖(a i : E)‖ ≤ R)
    (hpair : ∀ a ∈ A, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : E), (a j : E)]) :
    (A.card : ℝ) ≤ (9 * Real.pi * R ^ 2 / ZLattice.covolume L) ^ 3 := by
  classical
  by_cases hne : A.Nonempty
  · obtain ⟨a, ha⟩ := hne
    obtain ⟨i, j, hij⟩ := hpair a ha
    let v : Fin 2 → E := ![(a i : E), (a j : E)]
    have hvL : ∀ k, v k ∈ L := by
      intro k
      fin_cases k <;> exact Subtype.coe_prop _
    have hvn : ∀ k, ‖v k‖ ≤ R := by
      intro k
      fin_cases k
      · exact hA a ha i
      · exact hA a ha j
    let B : Fin 3 → Finset L := fun k => A.image (fun t => t k)
    have hB (k : Fin 3) : ((B k).card : ℝ) ≤
        9 * Real.pi * R ^ 2 / ZLattice.covolume L := by
      apply plane_card_le_of_short_independent hdim L v hij hvL (B k) 0 R hR _ hvn
      intro u hu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hA t ht k
    exact card_tuples_le_pow A _ hB
  · have hzero : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst A
    simp only [Finset.card_empty, Nat.cast_zero]
    exact pow_nonneg (div_nonneg (by positivity) (ZLattice.covolume_pos L volume).le) 3

theorem affine_plane_card_le {P E : Type*}
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : P →ₗᵢ[ℝ] E) (hdim : Module.finrank ℝ P = 2)
    (L : Submodule ℤ P) [DiscreteTopology L] [IsZLattice ℝ L]
    (v : Fin 2 → P) (hv : LinearIndependent ℝ v) (hvL : ∀ i, v i ∈ L)
    (A : Finset E) (R : ℝ) (hR : 0 ≤ R)
    (hA : ∀ a ∈ A, ‖a‖ ≤ R) (hvn : ∀ i, ‖v i‖ ≤ R)
    (hdiff : ∀ a ∈ A, ∀ b ∈ A, ∃ u : L, e (u : P) = a - b) :
    (A.card : ℝ) ≤ 36 * Real.pi * R ^ 2 / ZLattice.covolume L := by
  classical
  rcases A.eq_empty_or_nonempty with hzero | ⟨a0, ha0⟩
  · subst A
    simp only [Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (by positivity) (ZLattice.covolume_pos L volume).le
  choose u hu using fun a : {a // a ∈ A} => hdiff a.1 a.2 a0 ha0
  have hinj : Function.Injective u := by
    intro a b hab
    have h := congrArg (fun w : L => e (w : P)) hab
    rw [hu a, hu b] at h
    exact Subtype.ext (sub_left_inj.mp h)
  let B : Finset L := A.attach.image u
  have hcard : B.card = A.card :=
    (Finset.card_image_of_injective _ hinj).trans Finset.card_attach
  have hB : ∀ b ∈ B, (b : P) ∈ Metric.closedBall 0 (2 * R) := by
    intro b hb
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero, ← e.norm_map (u a : P), hu a]
    exact (norm_sub_le _ _).trans (by linarith [hA a.1 a.2, hA a0 ha0])
  have hvn' : ∀ i, ‖v i‖ ≤ 2 * R := fun i => (hvn i).trans (by linarith)
  have hbound := plane_card_le_of_short_independent hdim L v hv hvL B 0 (2 * R)
    (by positivity) hB hvn'
  exact calc
    (A.card : ℝ) = (B.card : ℝ) := by rw [hcard]
    _ ≤ 9 * Real.pi * (2 * R) ^ 2 / ZLattice.covolume L := hbound
    _ = 36 * Real.pi * R ^ 2 / ZLattice.covolume L := by ring

theorem kernel_fiber_card_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hdim : Module.finrank ℝ f.ker = 2)
    [DiscreteTopology (ZLattice.comap ℝ Λ f.ker.subtype)]
    [IsZLattice ℝ (ZLattice.comap ℝ Λ f.ker.subtype)]
    (v : Fin 2 → f.ker) (hv : LinearIndependent ℝ v)
    (hvΛ : ∀ i, (v i : E) ∈ Λ)
    (A : Finset E) (R c : ℝ) (hR : 0 ≤ R)
    (hA : ∀ a ∈ A, ‖a‖ ≤ R) (hvn : ∀ i, ‖v i‖ ≤ R)
    (hΛ : ∀ a ∈ A, a ∈ Λ) (hf : ∀ a ∈ A, f a = c) :
    (A.card : ℝ) ≤ 36 * Real.pi * R ^ 2 /
      ZLattice.covolume (ZLattice.comap ℝ Λ f.ker.subtype) := by
  apply affine_plane_card_le f.ker.subtypeₗᵢ hdim
    (ZLattice.comap ℝ Λ f.ker.subtype) v hv hvΛ A R hR hA hvn
  intro a ha b hb
  have hab : a - b ∈ f.ker := by
    rw [LinearMap.mem_ker, map_sub, hf a ha, hf b hb, sub_self]
  exact ⟨⟨⟨a - b, hab⟩, Λ.sub_mem (hΛ a ha) (hΛ b hb)⟩, rfl⟩

end Problem355.LatticePacking

end OAI

-- OAI.Geometry.HeilbronnTriangle.PrimitiveLine
namespace OAI


noncomputable section

namespace Problem355.PrimitiveLine

theorem integral_scalar_of_bezout {ι : Type*} [Fintype ι]
    (x z w : ι → ℤ) (hx : (∑ i, x i * z i) = 1)
    (r : ℝ) (hw : ∀ i, (w i : ℝ) = r * (x i : ℝ)) :
    ∃ a : ℤ, (a : ℝ) = r ∧ ∀ i, w i = a * x i := by
  let a : ℤ := ∑ i, w i * z i
  have ha : (a : ℝ) = r := by
    dsimp [a]
    push_cast
    simp_rw [hw, mul_assoc]
    rw [← Finset.mul_sum]
    have hxR : (∑ i, (x i : ℝ) * (z i : ℝ)) = 1 := by exact_mod_cast hx
    rw [hxR, mul_one]
  refine ⟨a, ha, fun i => ?_⟩
  have hwi : (w i : ℝ) = ((a * x i : ℤ) : ℝ) := by
    push_cast
    rw [ha]
    exact hw i
  exact_mod_cast hwi

theorem card_integral_multiples_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (hv : v ≠ 0) (R : ℝ) (hR : 0 ≤ R) (S : Finset E)
    (hline : ∀ p ∈ S, ∃ z : ℤ, p = (z : ℝ) • v)
    (hball : ∀ p ∈ S, ‖p‖ ≤ R) :
    (S.card : ℝ) ≤ 1 + 2 * R / ‖v‖ := by
  classical
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let T : ℝ := R / ‖v‖
  let Q : Finset ℤ := Finset.Icc (-⌊T⌋) ⌊T⌋
  have hT : 0 ≤ T := div_nonneg hR hvnorm.le
  have hf : (0 : ℤ) ≤ ⌊T⌋ := Int.le_floor.mpr (by simpa using hT)
  have hsubset : S ⊆ Q.image (fun z : ℤ => (z : ℝ) • v) := by
    intro p hp
    obtain ⟨z, hz⟩ := hline p hp
    have hzabs : |(z : ℝ)| ≤ T := by
      apply (le_div_iff₀ hvnorm).mpr
      simpa only [hz, norm_smul, Real.norm_eq_abs] using hball p hp
    have hzu : z ≤ ⌊T⌋ := Int.le_floor.mpr ((le_abs_self _).trans hzabs)
    have hzl : -z ≤ ⌊T⌋ := Int.le_floor.mpr (by
      simpa only [Int.cast_neg] using (neg_le_abs (z : ℝ)).trans hzabs)
    apply Finset.mem_image.mpr
    refine ⟨z, ?_, hz.symm⟩
    change z ∈ Finset.Icc (-⌊T⌋) ⌊T⌋
    simp only [Finset.mem_Icc]
    omega
  have hcard : S.card ≤ Q.card :=
    (Finset.card_le_card hsubset).trans Finset.card_image_le
  have hnat : 0 ≤ ⌊T⌋ + 1 - (-⌊T⌋) := by omega
  calc
    (S.card : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hcard
    _ = 2 * (⌊T⌋ : ℝ) + 1 := by
      dsimp [Q]
      rw [Int.card_Icc]
      have heq := Int.toNat_of_nonneg hnat
      have heqR : (((⌊T⌋ + 1 - (-⌊T⌋)).toNat : ℕ) : ℝ) =
          ((⌊T⌋ + 1 - (-⌊T⌋) : ℤ) : ℝ) := by exact_mod_cast heq
      rw [heqR]
      push_cast
      ring
    _ ≤ 1 + 2 * T := by linarith [Int.floor_le T]
    _ = 1 + 2 * R / ‖v‖ := by dsimp [T]; ring

theorem integer_multiple_of_shortest {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : AddSubgroup E) {v w : E} (hv : v ≠ 0) (hvL : v ∈ L)
    (hshort : ∀ u ∈ L, u ≠ 0 → ‖v‖ ≤ ‖u‖)
    (hwL : w ∈ L) (hline : ∃ r : ℝ, w = r • v) :
    ∃ z : ℤ, w = (z : ℝ) • v := by
  obtain ⟨r, hr⟩ := hline
  let u : E := (r - (⌊r⌋ : ℝ)) • v
  have humem : u ∈ L := by
    change (r - (⌊r⌋ : ℝ)) • v ∈ L
    rw [sub_smul, ← hr, Int.cast_smul_eq_zsmul]
    exact L.sub_mem hwL (L.zsmul_mem hvL _)
  have hnonneg : 0 ≤ r - (⌊r⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le r)
  have hlt : r - (⌊r⌋ : ℝ) < 1 := by linarith [Int.lt_floor_add_one r]
  have hunorm : ‖u‖ < ‖v‖ := by
    change ‖(r - (⌊r⌋ : ℝ)) • v‖ < ‖v‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    nlinarith [norm_pos_iff.mpr hv]
  have hu : u = 0 := by
    by_contra hne
    exact (not_lt_of_ge (hshort u humem hne)) hunorm
  refine ⟨⌊r⌋, sub_eq_zero.mp ?_⟩
  calc
    w - (⌊r⌋ : ℝ) • v = u := by rw [hr, ← sub_smul]
    _ = 0 := hu

theorem card_lattice_line_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : AddSubgroup E) (v : E) (hv : v ≠ 0) (hvL : v ∈ L)
    (hshort : ∀ u ∈ L, u ≠ 0 → ‖v‖ ≤ ‖u‖)
    (R : ℝ) (hR : 0 ≤ R) (S : Finset E)
    (hmem : ∀ p ∈ S, p ∈ L)
    (hline : ∀ p ∈ S, ∃ r : ℝ, p = r • v)
    (hball : ∀ p ∈ S, ‖p‖ ≤ R) :
    (S.card : ℝ) ≤ 1 + 2 * R / ‖v‖ := by
  apply card_integral_multiples_le v hv R hR S _ hball
  intro p hp
  exact integer_multiple_of_shortest L hv hvL hshort (hmem p hp) (hline p hp)

theorem card_short_lattice_vectors_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : AddSubgroup E) (v : E) (hv : v ≠ 0) (hvL : v ∈ L)
    (hshort : ∀ u ∈ L, u ≠ 0 → ‖v‖ ≤ ‖u‖)
    (lambda₂ : ℝ)
    (hsecond : ∀ p ∈ L, ‖p‖ < lambda₂ → ∃ r : ℝ, p = r • v)
    (R : ℝ) (hR : 0 ≤ R) (hRsecond : R < lambda₂) (S : Finset E)
    (hmem : ∀ p ∈ S, p ∈ L) (hball : ∀ p ∈ S, ‖p‖ ≤ R) :
    (S.card : ℝ) ≤ 1 + 2 * R / ‖v‖ := by
  apply card_lattice_line_le L v hv hvL hshort R hR S hmem _ hball
  intro p hp
  exact hsecond p (hmem p hp) ((hball p hp).trans_lt hRsecond)

end Problem355.PrimitiveLine

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.SuccessiveVectors
namespace OAI


namespace Problem355.SuccessiveVectors

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

theorem exists_shortest_with_property (L : Submodule ℤ E) [DiscreteTopology L]
    (P : E → Prop) (hP : ∃ v ∈ L, P v) :
    ∃ v ∈ L, P v ∧ ∀ w ∈ L, P w → ‖v‖ ≤ ‖w‖ := by
  classical
  obtain ⟨x, hxL, hxP⟩ := hP
  have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  have hf : (Metric.closedBall (0 : E) ‖x‖ ∩ (L : Set E)).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall (AddSubgroup.isClosed_of_discreteTopology (U := L.toAddSubgroup))
  let S : Set E := {v | v ∈ L ∧ P v ∧ ‖v‖ ≤ ‖x‖}
  have hSfin : S.Finite := hf.subset (by
    intro v hv
    exact ⟨by simpa using hv.2.2, hv.1⟩)
  obtain ⟨v, hv, hmin⟩ := Set.exists_min_image S norm hSfin ⟨x, hxL, hxP, le_rfl⟩
  refine ⟨v, hv.1, hv.2.1, ?_⟩
  intro w hwL hwP
  by_cases hw : ‖w‖ ≤ ‖x‖
  · exact hmin w ⟨hwL, hwP, hw⟩
  · exact hv.2.2.trans (le_of_not_ge hw)

variable [NormedSpace ℝ E]

theorem exists_shortest_outside (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (W : Submodule ℝ E) (hW : W ≠ ⊤) :
    ∃ v ∈ L, v ∉ W ∧ 0 < ‖v‖ ∧
      ∀ w ∈ L, w ∉ W → ‖v‖ ≤ ‖w‖ := by
  have hex : ∃ v ∈ L, v ∉ W := by
    by_contra h
    have hle : Submodule.span ℝ (L : Set E) ≤ W := by
      apply Submodule.span_le.mpr
      intro v hv
      by_contra hvW
      exact h ⟨v, hv, hvW⟩
    rw [IsZLattice.span_top] at hle
    exact hW (top_le_iff.mp hle)
  obtain ⟨v, hvL, hvW, hmin⟩ := exists_shortest_with_property L (fun v => v ∉ W) hex
  refine ⟨v, hvL, hvW, norm_pos_iff.mpr ?_, hmin⟩
  intro hv0
  exact hvW (hv0 ▸ W.zero_mem)

def earlier {n : ℕ} (v : Fin n → E) (i : Fin n) : Set E :=
  v '' {j | j < i}

omit [NormedAddCommGroup E] [ProperSpace E] [NormedSpace ℝ E] in
lemma earlier_snoc_castSucc {n : ℕ} (v : Fin n → E) (x : E) (i : Fin n) :
    earlier (Fin.snoc v x) i.castSucc = earlier v i := by
  ext y
  constructor
  · rintro ⟨j, hj, rfl⟩
    revert hj
    refine Fin.lastCases ?_ (fun k hj => ?_) j
    · intro hj
      exact (not_lt_of_ge (Fin.le_last _) hj).elim
    · exact ⟨k, hj, by simp⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j.castSucc, hj, by simp⟩

omit [NormedAddCommGroup E] [ProperSpace E] [NormedSpace ℝ E] in
lemma earlier_snoc_last {n : ℕ} (v : Fin n → E) (x : E) :
    earlier (Fin.snoc v x) (Fin.last n) = Set.range v := by
  ext y
  constructor
  · rintro ⟨j, hj, rfl⟩
    revert hj
    refine Fin.lastCases ?_ (fun k _ => ?_) j
    · intro hj
      simp at hj
    · exact ⟨k, by simp⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j.castSucc, Fin.castSucc_lt_last j, by simp⟩

structure IsSuccessive (L : Submodule ℤ E) {n : ℕ} (v : Fin n → E) : Prop where
  mem_lattice : ∀ i, v i ∈ L
  independent : LinearIndependent ℝ v
  minimal : ∀ i, ∀ w ∈ L, w ∉ Submodule.span ℝ (earlier v i) → ‖v i‖ ≤ ‖w‖

theorem exists_successive (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] [FiniteDimensional ℝ E] (n : ℕ)
    (hn : n ≤ Module.finrank ℝ E) :
    ∃ v : Fin n → E, IsSuccessive L v := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    exact ⟨by intro i; exact i.elim0, linearIndependent_empty_type, by intro i; exact i.elim0⟩
  | succ n ih =>
    obtain ⟨v, hv⟩ := ih (Nat.le_of_succ_le hn)
    have hW : Submodule.span ℝ (Set.range v) ≠ ⊤ := by
      intro htop
      have hdim := finrank_span_eq_card hv.independent
      rw [htop] at hdim
      have hdim' : Module.finrank ℝ E = n := by simpa using hdim
      omega
    obtain ⟨x, hxL, hxW, _, hxmin⟩ := exists_shortest_outside L _ hW
    refine ⟨Fin.snoc v x, ?_⟩
    refine ⟨?_, linearIndependent_finSnoc.mpr ⟨hv.independent, hxW⟩, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hxL
      · simpa using hv.mem_lattice j
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [earlier_snoc_last, Fin.snoc_last] using hxmin
      · simpa only [earlier_snoc_castSucc, Fin.snoc_castSucc] using hv.minimal j

theorem exists_successive_basis (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] [FiniteDimensional ℝ E] :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E, IsSuccessive L b := by
  obtain ⟨v, hv⟩ := exists_successive L (Module.finrank ℝ E) le_rfl
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' v hv.independent (by simp), ?_⟩
  simpa only [coe_basisOfLinearIndependentOfCardEqFinrank'] using hv

omit [ProperSpace E] in

theorem IsSuccessive.monotone_norm {L : Submodule ℤ E} {n : ℕ} {v : Fin n → E}
    (hv : IsSuccessive L v) : Monotone (fun i => ‖v i‖) := by
  intro i j hij
  apply hv.minimal i (v j) (hv.mem_lattice j)
  exact hv.independent.notMem_span_image (not_lt_of_ge hij)

omit [ProperSpace E] in

theorem IsSuccessive.norm_pos {L : Submodule ℤ E} {n : ℕ} {v : Fin n → E}
    (hv : IsSuccessive L v) (i : Fin n) : 0 < ‖v i‖ :=
  norm_pos_iff.mpr (hv.independent.ne_zero i)

end Problem355.SuccessiveVectors

end OAI

-- OAI.Geometry.HeilbronnTriangle.LatticeLowerProduct
namespace OAI


noncomputable section

open MeasureTheory Module Submodule
open scoped BigOperators

namespace Problem355.LatticeLowerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ}

theorem volumeReal_fundamentalDomain_orthonormal (o : OrthonormalBasis (Fin n) ℝ E) :
    volume.real (ZSpan.fundamentalDomain o.toBasis) = 1 := by
  rw [measureReal_def,
    measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis volume)]
  change (volume (parallelepiped o)).toReal = 1
  rw [o.volume_parallelepiped]
  simp

theorem covolume_span_basis_le_prod_norm (b : Basis (Fin n) ℝ E) :
    ZLattice.covolume (Submodule.span ℤ (Set.range b)) ≤ ∏ i, ‖b i‖ := by
  let o := InnerProductSpace.gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis b) b
  have hvol : volume.real (ZSpan.fundamentalDomain o.toBasis) = 1 :=
    volumeReal_fundamentalDomain_orthonormal o
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain b volume),
    ZSpan.measureReal_fundamentalDomain b volume o.toBasis, hvol, mul_one]
  change |(InnerProductSpace.gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis b) b).toBasis.det b| ≤ _
  rw [InnerProductSpace.gramSchmidtOrthonormalBasis_det, Finset.abs_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro i _
  calc
    |@inner ℝ E _ (o i) (b i)| ≤ ‖o i‖ * ‖b i‖ := abs_real_inner_le_norm _ _
    _ = ‖b i‖ := by rw [o.norm_eq_one]; ring

theorem covolume_mono_reverse (L₁ L₂ : Submodule ℤ E)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂] (hL : L₁ ≤ L₂) :
    ZLattice.covolume L₂ ≤ ZLattice.covolume L₁ := by
  have hratio := ZLattice.covolume_div_covolume_eq_relIndex' L₁ L₂ hL
  have hpos : 0 < (L₁.toAddSubgroup.relIndex L₂.toAddSubgroup : ℝ) := by
    rw [← hratio]
    exact div_pos (ZLattice.covolume_pos L₁) (ZLattice.covolume_pos L₂)
  have hnat : 1 ≤ L₁.toAddSubgroup.relIndex L₂.toAddSubgroup := by
    have : 0 < L₁.toAddSubgroup.relIndex L₂.toAddSubgroup := by exact_mod_cast hpos
    omega
  have hone : (1 : ℝ) ≤ ZLattice.covolume L₁ / ZLattice.covolume L₂ := by
    rw [hratio]
    exact_mod_cast hnat
  have hh := (le_div_iff₀ (ZLattice.covolume_pos L₂)).mp hone
  simpa only [one_mul] using hh

theorem covolume_le_prod_norm (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin n) ℝ E) (hb : ∀ i, b i ∈ L) :
    ZLattice.covolume L ≤ ∏ i, ‖b i‖ := by
  have hspan : Submodule.span ℤ (Set.range b) ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hb i
  exact (covolume_mono_reverse _ _ hspan).trans (covolume_span_basis_le_prod_norm b)

theorem relIndex_span_basis_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin n) ℝ E) (hb : ∀ i, b i ∈ L) :
    ((Submodule.span ℤ (Set.range b)).toAddSubgroup.relIndex L.toAddSubgroup : ℝ) ≤
      (∏ i, ‖b i‖) / ZLattice.covolume L := by
  have hspan : Submodule.span ℤ (Set.range b) ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hb i
  rw [← ZLattice.covolume_div_covolume_eq_relIndex' _ _ hspan]
  exact div_le_div_of_nonneg_right (covolume_span_basis_le_prod_norm b)
    (ZLattice.covolume_pos L).le

end Problem355.LatticeLowerProduct

end

end OAI

