module

public import Pnt137

@[expose] public section

open Filter Finset Asymptotics
open scoped Chebyshev
namespace Erdos137

theorem smallLinear (k : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ 256*n →
    ∃ S : Finset ℕ, S ⊆ Ioc m (m+n) ∧ k ≤ S.card ∧ ∀ x ∈ S, x.Prime ∧ m+n < 2*x := by
  have ha := chebyshev_asymptotic.isLittleO.bound (show (0:ℝ) < 1/1024 by norm_num)
  have hb := (Real.isLittleO_log_id_atTop.const_mul_left (k:ℝ)).bound
    (show (0:ℝ) < 1/1024 by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually (ha.and hb))
  filter_upwards [eventually_ge_atTop (2*N+2)] with n hn
  intro m hm hmn
  let T := m+n
  let L := max m (T/2)
  have hT : T = m+n := rfl
  have hL : L = max m (T/2) := rfl
  have ht : L ≤ T := by omega
  have hd : 257*(L:ℝ) ≤ 256*(T:ℝ) := by exact_mod_cast (show 257*L ≤ 256*T by omega)
  have hpos : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  let S := T.primesLE \ L.primesLE
  have spec : ∀ x ∈ S, L < x ∧ x ≤ T ∧ x.Prime := by
    intro x hx
    obtain ⟨hT,hL⟩ := Finset.mem_sdiff.mp hx
    have hx' := Nat.mem_primesLE.mp hT
    exact ⟨lt_of_not_ge (fun h => hL (Nat.mem_primesLE.mpr ⟨h,hx'.2⟩)),hx'⟩
  refine ⟨S,fun x hx => mem_Ioc.mpr ?_,?_,fun x hx => ⟨(spec x hx).2.2,?_⟩⟩
  · obtain ⟨a,b,_⟩ := spec x hx
    omega
  · have hl := (hN L (by omega)).1
    obtain ⟨hu,hk⟩ := hN T (by omega)
    simp only [Pi.sub_apply, id_eq, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L),
      abs_of_nonneg hpos.le] at hl hu hk
    have sub : L.primesLE ⊆ T.primesLE := by
      intro x hx
      rw [Nat.mem_primesLE] at hx ⊢
      exact ⟨hx.1.trans ht,hx.2⟩
    have sum : θ T - θ L = ∑ x ∈ S, Real.log x := by
      rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
      exact (sub_eq_iff_eq_add.mpr (sum_sdiff sub).symm)
    by_contra! h
    have u : θ T - θ L ≤ (k:ℝ)*Real.log T := by
      rw [sum]
      calc
        _ ≤ ∑ _x ∈ S, Real.log T := sum_le_sum fun x hx =>
          Real.log_le_log (by exact_mod_cast (spec x hx).2.2.pos) (by exact_mod_cast (spec x hx).2.1)
        _ = (S.card:ℝ)*Real.log T := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h.le)
          (Real.log_nonneg (by exact_mod_cast (show 1 ≤ T by omega)))
    linarith [(abs_le.mp hl).2,(abs_le.mp hu).1,le_trans (le_abs_self _) hk]
  · have := (spec x hx).1
    omega

#print axioms smallLinear
end Erdos137
