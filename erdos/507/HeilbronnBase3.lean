module

public import HeilbronnBase2

/- OpenAI Math 0a7d702, Apache 2.0. -/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
-- OAI.Geometry.HeilbronnTriangle.AuxiliaryAffineWeights
namespace OAI

noncomputable section

namespace Problem355.AuxiliaryWeights

open scoped BigOperators

attribute [local instance] Classical.propDecidable

theorem sum_uniform_indicator {Ω : Type*} (A : Finset Ω) (P : Ω → Prop) :
    (∑ a : A, (A.card : ℝ)⁻¹ * (if P a.1 then 1 else 0)) =
      ((A.filter P).card : ℝ) / A.card := by
  classical
  rw [Finset.sum_coe_sort A (fun a : Ω => (A.card : ℝ)⁻¹ * (if P a then 1 else 0)),
    ← Finset.mul_sum, Finset.sum_boole]
  ring

theorem affine_pair_normalization {Q s p : ℝ} (hQ : 2 ≤ Q) (hs : 0 < s)
    (hp : p ≤ 2 * s ^ 2 / (Q * (Q - 1))) :
    (Q / s) ^ 3 * p ≤ 4 * (Q / s) := by
  have hQ0 : 0 < Q := by linarith
  have hD : 0 < Q * (Q - 1) := mul_pos hQ0 (by linarith)
  have hp' : p / 2 ≤ s ^ 2 / (Q * (Q - 1)) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    calc
      p ≤ 2 * s ^ 2 / (Q * (Q - 1)) := hp
      _ = (s ^ 2 / (Q * (Q - 1))) * 2 := by ring
  have hd : Q ^ 2 ≤ 2 * (Q * (Q - 1)) := by nlinarith
  have h := pair_weight_le hQ0.le hs hD hp' hd
  nlinarith

theorem affine_singleton_normalization {Q s p : ℝ} (hQ : 0 < Q) (hs : 0 < s)
    (hp : p ≤ 2 * s / Q) :
    (Q / s) ^ 3 * p ≤ 2 * (Q / s) ^ 2 := by
  calc
    (Q / s) ^ 3 * p ≤ (Q / s) ^ 3 * (2 * s / Q) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = 2 * (Q / s) ^ 2 := by field_simp

section FiniteField

variable {K : Type*} [Field K] [Fintype K]
  [finiteEquivalences : Fintype ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))]

theorem affine_pair_weight_le_four
    (p : AffineFamily K (Fin 3 → K) (Fin 2))
    (S : Finset (Fin 3 → K)) (hS : S.Nonempty)
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)))
    (hA : A.Nonempty)
    (hsize : Fintype.card ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)) ≤ 2 * A.card) :
    ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
      (((A.filter (fun e => ∀ i, e.symm (p.1 i) ∈ S)).card : ℝ) / A.card) ≤
      4 * ((Fintype.card K : ℝ) ^ 3 / S.card) := by
  classical
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hqpow : Fintype.card K ≤ Fintype.card K ^ 3 :=
    Nat.le_self_pow (by decide) _
  have h1 : 1 ≤ Fintype.card K ^ 3 := by omega
  have hp := affine_family_inverse_probability_le p S A hA hsize
  have hc : Nat.card (AffineFamily K (Fin 3 → K) (Fin 2)) =
      Fintype.card K ^ 3 * (Fintype.card K ^ 3 - 1) := by
    change Nat.card {p : Fin (1 + 1) → (Fin 3 → K) // AffineIndependent K p} = _
    rw [IndependentTupleCard.card_affineIndependent K (Fin 3 → K) (by simp)]
    simp [Nat.card_eq_fintype_card]
  simp only [Fintype.card_fin, hc, Nat.cast_mul, Nat.cast_sub h1,
    Nat.cast_pow, Nat.cast_one] at hp
  apply affine_pair_normalization
    (by exact_mod_cast (show 2 ≤ Fintype.card K ^ 3 by omega))
    (by exact_mod_cast hS.card_pos)
  convert hp using 1 <;> try ring_nf
  rw [mul_comm]
  congr 2
  congr 1
  ext e
  simp

theorem affine_singleton_weight_le_two
    (x : Fin 3 → K) (S : Finset (Fin 3 → K)) (hS : S.Nonempty)
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)))
    (hA : A.Nonempty)
    (hsize : Fintype.card ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)) ≤ 2 * A.card) :
    ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
      (((A.filter (fun e => e.symm x ∈ S)).card : ℝ) / A.card) ≤
      2 * ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 2 := by
  classical
  let p : AffineFamily K (Fin 3 → K) (Fin 1) :=
    ⟨fun _ => x, affineIndependent_of_subsingleton K _⟩
  have hp := affine_family_inverse_probability_le p S A hA hsize
  have hc : Nat.card (AffineFamily K (Fin 3 → K) (Fin 1)) = Fintype.card K ^ 3 := by
    change Nat.card {p : Fin (0 + 1) → (Fin 3 → K) // AffineIndependent K p} = _
    rw [IndependentTupleCard.card_affineIndependent K (Fin 3 → K) (by simp)]
    simp [Nat.card_eq_fintype_card]
  simp only [Fintype.card_fin, hc, Nat.cast_pow, pow_one] at hp
  apply affine_singleton_normalization (by positivity) (by exact_mod_cast hS.card_pos)
  convert hp using 1 <;> try ring_nf
  rw [mul_comm]
  congr 2
  congr 1
  ext e
  simp [p]

end FiniteField

variable {K : Type*} [Field K] [Fintype K]
  [finiteEquivalences : Fintype ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))]

def affineInclusionWeight
    (S : Finset (Fin 3 → K))
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)))
    (p : Fin 3 → (Fin 3 → K)) : ℝ :=
  ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
    (((A.filter (fun e => ∀ i, e.symm (p i) ∈ S)).card : ℝ) / A.card)

theorem affineInclusionWeight_nonneg {K : Type*} [Field K] [Fintype K]
    [Fintype ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))]
    (S : Finset (Fin 3 → K))
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)))
    (p : Fin 3 → (Fin 3 → K)) : 0 ≤ affineInclusionWeight S A p := by
  unfold affineInclusionWeight
  positivity

theorem affineInclusionWeight_eq_uniform_sum {K : Type*} [Field K] [Fintype K]
    [Fintype ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))]
    (S : Finset (Fin 3 → K))
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)))
    (p : Fin 3 → (Fin 3 → K)) :
    affineInclusionWeight S A p =
      ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
        (∑ e : A, (A.card : ℝ)⁻¹ *
          (if ∀ i, p i ∈ S.image (fun x => e.1 x) then 1 else 0)) := by
  classical
  have he (e : (Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)) :
      (∀ i, p i ∈ S.image e) ↔ (∀ i, e.symm (p i) ∈ S) := by
    constructor
    · intro h i
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (h i)
      simpa only [← hxe, e.symm_apply_apply] using hx
    · intro h i
      exact Finset.mem_image.mpr ⟨e.symm (p i), h i, e.apply_symm_apply (p i)⟩
  have hf : A.filter (fun e : (Fin 3 → K) ≃ᵃ[K] (Fin 3 → K) =>
      ∀ i, p i ∈ S.image (fun x => e x)) =
      A.filter (fun e => ∀ i, e.symm (p i) ∈ S) := by
    ext e
    simp only [Finset.mem_filter, he]
  simp_rw [he]
  unfold affineInclusionWeight
  congr 1
  convert (sum_uniform_indicator A
    (fun e : (Fin 3 → K) ≃ᵃ[K] (Fin 3 → K) =>
      ∀ i, e.symm (p i) ∈ S)).symm using 4 ; try simp
  ext e
  simp

theorem affineInclusionWeight_le_eight
    (S : Finset (Fin 3 → K)) (hS : S.Nonempty)
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))) (hA : A.Nonempty)
    (hsize : Fintype.card ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)) ≤ 2 * A.card)
    (p : Fin 3 → (Fin 3 → K)) (hp : AffineIndependent K p) :
    affineInclusionWeight S A p ≤ 8 := by
  exact affine_triple_weight_le_eight ⟨p, hp⟩ S hS A hA hsize

theorem affineInclusionWeight_le_four_of_ne
    (S : Finset (Fin 3 → K)) (hS : S.Nonempty)
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))) (hA : A.Nonempty)
    (hsize : Fintype.card ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)) ≤ 2 * A.card)
    (p : Fin 3 → (Fin 3 → K)) (i j : Fin 3) (hp : p i ≠ p j) :
    affineInclusionWeight S A p ≤ 4 * ((Fintype.card K : ℝ) ^ 3 / S.card) := by
  classical
  let t : AffineFamily K (Fin 3 → K) (Fin 2) :=
    ⟨![p i, p j], affineIndependent_of_ne K hp⟩
  have hsub : A.filter (fun e => ∀ k, e.symm (p k) ∈ S) ⊆
      A.filter (fun e => ∀ k, e.symm (t.1 k) ∈ S) := by
    intro e he
    obtain ⟨hea, he⟩ := Finset.mem_filter.mp he
    apply Finset.mem_filter.mpr
    refine ⟨hea, ?_⟩
    simpa only [Fin.forall_fin_two, t, Matrix.cons_val_zero,
      Matrix.cons_val_one] using And.intro (he i) (he j)
  have hc : ((A.filter (fun e => ∀ k, e.symm (p k) ∈ S)).card : ℝ) ≤
      (A.filter (fun e => ∀ k, e.symm (t.1 k) ∈ S)).card := by
    exact_mod_cast Finset.card_le_card hsub
  calc
    affineInclusionWeight S A p ≤
        ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
          (((A.filter (fun e => ∀ k, e.symm (t.1 k) ∈ S)).card : ℝ) / A.card) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hc (by positivity)) (by positivity)
    _ ≤ _ := affine_pair_weight_le_four t S hS A hA hsize

theorem affineInclusionWeight_le_two
    (S : Finset (Fin 3 → K)) (hS : S.Nonempty)
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))) (hA : A.Nonempty)
    (hsize : Fintype.card ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)) ≤ 2 * A.card)
    (p : Fin 3 → (Fin 3 → K)) :
    affineInclusionWeight S A p ≤ 2 * ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 2 := by
  classical
  have hsub : A.filter (fun e => ∀ k, e.symm (p k) ∈ S) ⊆
      A.filter (fun e => e.symm (p 0) ∈ S) := by
    intro e he
    obtain ⟨hea, he⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hea, he 0⟩
  have hc : ((A.filter (fun e => ∀ k, e.symm (p k) ∈ S)).card : ℝ) ≤
      (A.filter (fun e => e.symm (p 0) ∈ S)).card := by
    exact_mod_cast Finset.card_le_card hsub
  calc
    affineInclusionWeight S A p ≤
        ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
          (((A.filter (fun e => e.symm (p 0) ∈ S)).card : ℝ) / A.card) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hc (by positivity)) (by positivity)
    _ ≤ _ := affine_singleton_weight_le_two (p 0) S hS A hA hsize

end Problem355.AuxiliaryWeights

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.SmallDeterminantReduction
namespace OAI


namespace Problem355.SmallDeterminantReduction

theorem cast_ne_zero_of_abs_lt (q : ℕ) (t : ℤ) (ht : t ≠ 0)
    (hsmall : |t| < (q : ℤ)) : (t : ZMod q) ≠ 0 := by
  intro hzero
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd t q).mp hzero
  have hdabs : (q : ℤ) ∣ |t| := by
    obtain ⟨z, hz⟩ := hd
    refine ⟨|z|, ?_⟩
    rw [hz, abs_mul, abs_of_nonneg (Int.natCast_nonneg q)]
  have hle : (q : ℤ) ≤ |t| := Int.le_of_dvd (abs_pos.mpr ht) hdabs
  omega

theorem reduction_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (q : ℕ) (A : Matrix n n ℤ) (hdet : A.det ≠ 0)
    (hsmall : |A.det| < (q : ℤ)) :
    (A.map (Int.castRingHom (ZMod q))).det ≠ 0 := by
  change ((Int.castRingHom (ZMod q)).mapMatrix A).det ≠ 0
  rw [← (Int.castRingHom (ZMod q)).map_det]
  exact cast_ne_zero_of_abs_lt q A.det hdet hsmall

theorem reduction_columns_linearIndependent {n : Type*} [Fintype n] [DecidableEq n]
    (q : ℕ) [Fact q.Prime] (A : Matrix n n ℤ) (hdet : A.det ≠ 0)
    (hsmall : |A.det| < (q : ℤ)) :
    LinearIndependent (ZMod q) (fun j i => (A i j : ZMod q)) := by
  exact Matrix.linearIndependent_cols_of_det_ne_zero
    (reduction_det_ne_zero q A hdet hsmall)

theorem reduction_columns_affineIndependent {n : Type*} [Fintype n] [DecidableEq n]
    (q : ℕ) [Fact q.Prime] (A : Matrix n n ℤ) (hdet : A.det ≠ 0)
    (hsmall : |A.det| < (q : ℤ)) :
    AffineIndependent (ZMod q) (fun j i => (A i j : ZMod q)) :=
  (reduction_columns_linearIndependent q A hdet hsmall).affineIndependent

end Problem355.SmallDeterminantReduction

end OAI

-- OAI.Geometry.HeilbronnTriangle.SmallDeterminantWeight
namespace OAI


noncomputable section

namespace Problem355.SmallDeterminantWeight

theorem intCast_ne_zero_of_abs_lt {q : ℕ} {t : ℤ}
    (ht : t ≠ 0) (hsmall : |t| < (q : ℤ)) : (t : ZMod q) ≠ 0 := by
  intro hzero
  have hdvd : (q : ℤ) ∣ t := (ZMod.intCast_zmod_eq_zero_iff_dvd t q).mp hzero
  have hle := Int.le_abs_of_dvd ht hdvd
  omega

theorem det_map_ne_zero {q : ℕ} (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hdet : A.det ≠ 0) (hsmall : |A.det| < (q : ℤ)) :
    (A.map (Int.castRingHom (ZMod q))).det ≠ 0 := by
  have hd := (Int.castRingHom (ZMod q)).map_det A
  change (A.det : ZMod q) = (A.map (Int.castRingHom (ZMod q))).det at hd
  rw [← hd]
  exact intCast_ne_zero_of_abs_lt hdet hsmall

theorem affineIndependent_columns {q : ℕ} [Fact q.Prime]
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hdet : A.det ≠ 0) (hsmall : |A.det| < (q : ℤ)) :
    AffineIndependent (ZMod q) (fun j i => (A i j : ZMod q)) := by
  exact (Matrix.linearIndependent_cols_of_det_ne_zero
    (det_map_ne_zero A hdet hsmall)).affineIndependent

theorem weight_le_eight {q : ℕ} [Fact q.Prime]
    [Fintype ((Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q))]
    (S : Finset (Fin 3 → ZMod q)) (hS : S.Nonempty)
    (T : Finset ((Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q)))
    (hT : T.Nonempty)
    (hsize : Fintype.card ((Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q)) ≤
      2 * T.card)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hdet : A.det ≠ 0) (hsmall : |A.det| < (q : ℤ)) :
    AuxiliaryWeights.affineInclusionWeight S T (fun j i => (A i j : ZMod q)) ≤ 8 :=
  AuxiliaryWeights.affineInclusionWeight_le_eight S hS T hT hsize _
    (affineIndependent_columns A hdet hsmall)

theorem sum_weight_le_eight_mul_card {q : ℕ} [Fact q.Prime]
    [Fintype ((Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q))]
    (S : Finset (Fin 3 → ZMod q)) (hS : S.Nonempty)
    (T : Finset ((Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q)))
    (hT : T.Nonempty)
    (hsize : Fintype.card ((Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q)) ≤
      2 * T.card)
    (F : Finset (Matrix (Fin 3) (Fin 3) ℤ)) (t : ℤ)
    (ht : t ≠ 0) (hsmall : |t| < (q : ℤ))
    (hdet : ∀ A ∈ F, A.det = t) :
    (∑ A ∈ F, AuxiliaryWeights.affineInclusionWeight S T
      (fun j i => (A i j : ZMod q))) ≤ 8 * (F.card : ℝ) := by
  calc
    (∑ A ∈ F, AuxiliaryWeights.affineInclusionWeight S T
      (fun j i => (A i j : ZMod q))) ≤ ∑ _A ∈ F, (8 : ℝ) := by
      apply Finset.sum_le_sum
      intro A hA
      exact weight_le_eight S hS T hT hsize A
        (by simpa only [hdet A hA] using ht)
        (by simpa only [hdet A hA] using hsmall)
    _ = 8 * (F.card : ℝ) := by simp [mul_comm]

abbrev Space (q : ℕ) := Fin 3 → ZMod q
abbrev AffineGroup (q : ℕ) := Space q ≃ᵃ[ZMod q] Space q

variable (q : ℕ) [Fact q.Prime] [Fintype (AffineGroup q)]

theorem normalized_affine_weight_le_eight
    (M : Matrix (Fin 3) (Fin 3) ℤ) (hdet : M.det ≠ 0)
    (hsmall : |M.det| < (q : ℤ))
    (S : Finset (Space q)) (hS : S.Nonempty)
    (G : Finset (AffineGroup q)) (hG : G.Nonempty)
    (hsize : Fintype.card (AffineGroup q) ≤ 2 * G.card) :
    ((q : ℝ) ^ 3 / S.card) ^ 3 *
      (((G.filter (fun e => ∀ j, e.symm (fun i => (M i j : ZMod q)) ∈ S)).card : ℝ) /
        G.card) ≤ 8 := by
  classical
  let p : AuxiliaryWeights.AffineFamily (ZMod q) (Space q) (Fin 3) :=
    ⟨fun j i => (M i j : ZMod q),
      SmallDeterminantReduction.reduction_columns_affineIndependent q M hdet hsmall⟩
  simpa only [ZMod.card, p] using
    AuxiliaryWeights.affine_triple_weight_le_eight p S hS G hG hsize

theorem sum_normalized_affine_weight_le
    (T : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (hdet : ∀ M ∈ T, M.det ≠ 0 ∧ |M.det| < (q : ℤ))
    (S : Finset (Space q)) (hS : S.Nonempty)
    (G : Finset (AffineGroup q)) (hG : G.Nonempty)
    (hsize : Fintype.card (AffineGroup q) ≤ 2 * G.card) :
    (∑ M ∈ T, ((q : ℝ) ^ 3 / S.card) ^ 3 *
      (((G.filter (fun e => ∀ j, e.symm (fun i => (M i j : ZMod q)) ∈ S)).card : ℝ) /
        G.card)) ≤ 8 * T.card := by
  classical
  calc
    _ ≤ ∑ _M ∈ T, (8 : ℝ) := by
      apply Finset.sum_le_sum
      intro M hM
      exact normalized_affine_weight_le_eight q M (hdet M hM).1 (hdet M hM).2
        S hS G hG hsize
    _ = 8 * T.card := by simp [mul_comm]

end Problem355.SmallDeterminantWeight

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.RankOneMinors
namespace OAI


namespace Problem355.UnitPivot

variable {R : Type*} [CommRing R]
variable {m n : Type*}

def MinorsVanish (A : Matrix m n R) : Prop :=
  ∀ i k j l, A i j * A k l = A i l * A k j

theorem entry_eq_of_pivot_minor (A : Matrix m n R) (p : m) (q : n)
    (u : Rˣ) (hp : A p q = (u : R)) (i : m) (j : n)
    (hminor : A p q * A i j = A i q * A p j) :
    A i j = A i q * (↑(u⁻¹) : R) * A p j := by
  calc
    A i j = (↑(u⁻¹) : R) * ((u : R) * A i j) := by simp
    _ = (↑(u⁻¹) : R) * (A i q * A p j) := by rw [← hp, hminor]
    _ = A i q * (↑(u⁻¹) : R) * A p j := by ring

theorem minorsVanish_iff_pivot (A : Matrix m n R) (p : m) (q : n)
    (u : Rˣ) (hp : A p q = (u : R)) :
    MinorsVanish A ↔ ∀ i j, A p q * A i j = A i q * A p j := by
  constructor
  · intro h i j
    simpa [mul_comm] using h p i q j
  · intro h i k j l
    rw [entry_eq_of_pivot_minor A p q u hp i j (h i j),
      entry_eq_of_pivot_minor A p q u hp k l (h k l),
      entry_eq_of_pivot_minor A p q u hp i l (h i l),
      entry_eq_of_pivot_minor A p q u hp k j (h k j)]
    ring

theorem minorsVanish_iff_entries (A : Matrix m n R) (p : m) (q : n)
    (u : Rˣ) (hp : A p q = (u : R)) :
    MinorsVanish A ↔
      ∀ i j, A i j = A i q * (↑(u⁻¹) : R) * A p j := by
  constructor
  · intro h i j
    exact entry_eq_of_pivot_minor A p q u hp i j
      ((minorsVanish_iff_pivot A p q u hp).mp h i j)
  · intro h i k j l
    rw [h i j, h k l, h i l, h k j]
    ring

theorem eq_of_pivot_row_column (A C : Matrix m n R) (p : m) (q : n)
    (u : Rˣ) (hp : A p q = (u : R))
    (hA : MinorsVanish A) (hC : MinorsVanish C)
    (hrow : ∀ j, A p j = C p j) (hcol : ∀ i, A i q = C i q) :
    A = C := by
  have hpC : C p q = (u : R) := (hrow q).symm.trans hp
  ext i j
  rw [(minorsVanish_iff_entries A p q u hp).mp hA i j,
    (minorsVanish_iff_entries C p q u hpC).mp hC i j,
    hcol i, hrow j]

end Problem355.UnitPivot

end OAI

-- OAI.Geometry.HeilbronnTriangle.MinorInvariant
namespace OAI


namespace Problem355.UnitPivot

open Matrix

variable {R : Type*} [CommRing R]
variable {m n l : Type*}

theorem MinorsVanish.mul_left [Fintype m]
    {A : Matrix m n R} (hA : MinorsVanish A) (P : Matrix l m R) :
    MinorsVanish (P * A) := by
  intro i k j t
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  calc
    (P i b * A b j) * (P k a * A a t) =
        (P i b * P k a) * (A b j * A a t) := by ring
    _ = (P i b * P k a) * (A b t * A a j) := by rw [hA b a j t]
    _ = (P i b * A b t) * (P k a * A a j) := by ring

theorem minorsVanish_transpose_iff (A : Matrix m n R) :
    MinorsVanish A.transpose ↔ MinorsVanish A := by
  constructor <;> intro h i k j t
  · simpa only [Matrix.transpose_apply, mul_comm] using h j t i k
  · simpa only [Matrix.transpose_apply, mul_comm] using h j t i k

theorem MinorsVanish.mul_right [Fintype n]
    {A : Matrix m n R} (hA : MinorsVanish A) (Q : Matrix n l R) :
    MinorsVanish (A * Q) := by
  apply (minorsVanish_transpose_iff _).mp
  rw [Matrix.transpose_mul]
  exact ((minorsVanish_transpose_iff A).mpr hA).mul_left Q.transpose

theorem minorsVanish_unit_mul_iff [Fintype m] [DecidableEq m]
    (P : Matrix.GeneralLinearGroup m R) (A : Matrix m n R) :
    MinorsVanish ((P : Matrix m m R) * A) ↔ MinorsVanish A := by
  constructor
  · intro h
    have hh := h.mul_left (↑(P⁻¹) : Matrix m m R)
    simpa only [← Matrix.mul_assoc, P.inv_mul, Matrix.one_mul] using hh
  · exact fun h => h.mul_left _

theorem minorsVanish_mul_unit_iff [Fintype n] [DecidableEq n]
    (A : Matrix m n R) (Q : Matrix.GeneralLinearGroup n R) :
    MinorsVanish (A * (Q : Matrix n n R)) ↔ MinorsVanish A := by
  constructor
  · intro h
    have hh := h.mul_right (↑(Q⁻¹) : Matrix n n R)
    simpa only [Matrix.mul_assoc, Q.mul_inv, Matrix.mul_one] using hh
  · exact fun h => h.mul_right _

theorem minorsVanish_equivalent_iff [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (P : Matrix.GeneralLinearGroup m R) (Q : Matrix.GeneralLinearGroup n R)
    (A : Matrix m n R) :
    MinorsVanish ((P : Matrix m m R) * A * (Q : Matrix n n R)) ↔
      MinorsVanish A := by
  rw [minorsVanish_mul_unit_iff, minorsVanish_unit_mul_iff]

theorem minorsVanish_diagonal_three_iff (D E : R) :
    MinorsVanish (Matrix.diagonal ![1, D, E]) ↔ D = 0 ∧ E = 0 := by
  rw [minorsVanish_iff_pivot _ 0 0 (1 : Rˣ) (by simp)]
  constructor
  · intro h
    exact ⟨by simpa using h 1 1, by simpa using h 2 2⟩
  · rintro ⟨rfl, rfl⟩ i j
    fin_cases i <;> fin_cases j <;> simp

theorem minorsVanish_diagonal_prime_power_iff
    {p b e j : ℕ} (hp : p.Prime) (hbe : b ≤ e) :
    MinorsVanish (Matrix.diagonal
      ![1, ((p ^ b : ℕ) : ZMod (p ^ j)), ((p ^ e : ℕ) : ZMod (p ^ j))]) ↔
      j ≤ b := by
  rw [minorsVanish_diagonal_three_iff]
  simp only [ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right hp.one_lt]
  omega

theorem minorsVanish_map_of_diagonal_form_iff
    {S : Type*} [CommRing S] (f : R →+* S)
    (D E : R) (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (C : Matrix (Fin 3) (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * Matrix.diagonal ![1, D, E] *
      (Q : Matrix (Fin 3) (Fin 3) R)) :
    MinorsVanish (C.map f) ↔ f D = 0 ∧ f E = 0 := by
  have hd : (Matrix.diagonal ![1, D, E]).map f = Matrix.diagonal ![1, f D, f E] := by
    rw [Matrix.diagonal_map (map_zero f)]
    congr 1
    funext i
    fin_cases i <;> simp
  have hmap : C.map f =
      (Matrix.GeneralLinearGroup.map f P : Matrix (Fin 3) (Fin 3) S) *
        Matrix.diagonal ![1, f D, f E] *
        (Matrix.GeneralLinearGroup.map f Q : Matrix (Fin 3) (Fin 3) S) := by
    rw [hC, Matrix.map_mul, Matrix.map_mul]
    rw [hd]
    rfl
  rw [hmap, minorsVanish_equivalent_iff, minorsVanish_diagonal_three_iff]

theorem minorsVanish_reduce_prime_power_iff
    {p k b e j : ℕ} (hp : p.Prime) (hbe : b ≤ e) (hjk : j ≤ k)
    (P Q : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)))
    (C : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)))
    (hC : C = (P : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) *
      Matrix.diagonal ![1, ((p ^ b : ℕ) : ZMod (p ^ k)),
        ((p ^ e : ℕ) : ZMod (p ^ k))] *
      (Q : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)))) :
    MinorsVanish (C.map (ZMod.castHom (Nat.pow_dvd_pow p hjk) (ZMod (p ^ j)))) ↔
      j ≤ b := by
  rw [minorsVanish_map_of_diagonal_form_iff _ _ _ P Q C hC]
  simp only [map_natCast, ZMod.natCast_eq_zero_iff,
    Nat.pow_dvd_pow_iff_le_right hp.one_lt]
  omega

theorem smaller_exponent_eq_of_diagonal_forms
    {p k b₁ e₁ b₂ e₂ : ℕ} (hp : p.Prime)
    (hbe₁ : b₁ ≤ e₁) (he₁ : e₁ ≤ k) (hbe₂ : b₂ ≤ e₂) (he₂ : e₂ ≤ k)
    (P₁ Q₁ P₂ Q₂ : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)))
    (C : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)))
    (hC₁ : C = (P₁ : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) *
      Matrix.diagonal ![1, ((p ^ b₁ : ℕ) : ZMod (p ^ k)),
        ((p ^ e₁ : ℕ) : ZMod (p ^ k))] *
      (Q₁ : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))))
    (hC₂ : C = (P₂ : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) *
      Matrix.diagonal ![1, ((p ^ b₂ : ℕ) : ZMod (p ^ k)),
        ((p ^ e₂ : ℕ) : ZMod (p ^ k))] *
      (Q₂ : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)))) : b₁ = b₂ := by
  apply Nat.le_antisymm
  · exact (minorsVanish_reduce_prime_power_iff hp hbe₂ (hbe₁.trans he₁)
      P₂ Q₂ C hC₂).mp
      ((minorsVanish_reduce_prime_power_iff hp hbe₁ (hbe₁.trans he₁)
        P₁ Q₁ C hC₁).mpr le_rfl)
  · exact (minorsVanish_reduce_prime_power_iff hp hbe₁ (hbe₂.trans he₂)
      P₁ Q₁ C hC₁).mp
      ((minorsVanish_reduce_prime_power_iff hp hbe₂ (hbe₂.trans he₂)
        P₂ Q₂ C hC₂).mpr le_rfl)

end Problem355.UnitPivot

end OAI

-- OAI.Geometry.HeilbronnTriangle.PrimePowerFactors
namespace OAI


namespace Problem355.PrimePowerFactors

theorem exists_pow_mul_unit {p : ℕ} (hp : p.Prime) (k : ℕ)
    (x : ZMod (p ^ k)) :
    ∃ e ≤ k, ∃ u : (ZMod (p ^ k))ˣ,
      x = (p : ZMod (p ^ k)) ^ e * (u : ZMod (p ^ k)) := by
  obtain ⟨d, hd, v, hv, hx⟩ := ZMod.eq_unit_mul_divisor x
  obtain ⟨e, he, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  obtain ⟨u, rfl⟩ := hv
  exact ⟨e, he, u, by simpa [Nat.cast_pow, mul_comm] using hx⟩

theorem exists_least_power_factor {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ℕ} (hp : p.Prime) (k : ℕ) (x : ι → ZMod (p ^ k)) :
    ∃ i : ι, ∃ e ≤ k, ∃ u : (ZMod (p ^ k))ˣ,
      x i = (p : ZMod (p ^ k)) ^ e * (u : ZMod (p ^ k)) ∧
      ∀ j, (p : ZMod (p ^ k)) ^ e ∣ x j := by
  classical
  choose e he u hu using fun i => exists_pow_mul_unit hp k (x i)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image Finset.univ e Finset.univ_nonempty
  refine ⟨i, e i, he i, u i, hu i, ?_⟩
  intro j
  rw [hu j]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (hmin j (Finset.mem_univ j))) _

theorem exists_dvd_all {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ℕ} (hp : p.Prime) (k : ℕ) (x : ι → ZMod (p ^ k)) :
    ∃ i : ι, ∀ j, x i ∣ x j := by
  obtain ⟨i, e, he, u, hu, hdiv⟩ := exists_least_power_factor hp k x
  refine ⟨i, fun j => ?_⟩
  rw [hu]
  obtain ⟨z, hz⟩ := hdiv j
  refine ⟨(↑(u⁻¹) : ZMod (p ^ k)) * z, ?_⟩
  simpa [mul_assoc] using hz

theorem pow_dvd_pow_iff {p : ℕ} (hp : p.Prime) {k b e : ℕ}
    (hb : b ≤ k) :
    ((p : ZMod (p ^ k)) ^ b ∣ (p : ZMod (p ^ k)) ^ e) ↔ b ≤ e := by
  constructor
  · intro hd
    by_contra hbe
    have heb : e + 1 ≤ b := by omega
    have hek : e + 1 ≤ k := heb.trans hb
    let f : ZMod (p ^ k) →+* ZMod (p ^ (e + 1)) :=
      ZMod.castHom (pow_dvd_pow p hek) (ZMod (p ^ (e + 1)))
    have hzero : (p : ZMod (p ^ (e + 1))) ^ b = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow p heb
    obtain ⟨z, hz⟩ := hd
    have hcast := congrArg f hz
    have hsmallzero : (p : ZMod (p ^ (e + 1))) ^ e = 0 := by
      simpa only [map_pow, map_natCast, map_mul, hzero, zero_mul] using hcast
    have hnat : p ^ (e + 1) ∣ p ^ e := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simpa only [Nat.cast_pow] using hsmallzero
    have hbad := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hnat
    omega
  · exact fun hbe => pow_dvd_pow _ hbe

theorem pow_dvd_pow_mul_unit_iff {p : ℕ} (hp : p.Prime) {k b e : ℕ}
    (hb : b ≤ k) (u : (ZMod (p ^ k))ˣ) :
    ((p : ZMod (p ^ k)) ^ b ∣ (p : ZMod (p ^ k)) ^ e * ↑u) ↔ b ≤ e := by
  rw [← pow_dvd_pow_iff hp hb]
  constructor
  · intro hd
    simpa [mul_assoc] using dvd_mul_of_dvd_left hd (↑(u⁻¹) : ZMod (p ^ k))
  · exact fun hd => dvd_mul_of_dvd_left hd _

theorem exists_ordered_factors {p : ℕ} (hp : p.Prime) (k : ℕ)
    (x y : ZMod (p ^ k)) (hxy : x ∣ y) :
    ∃ b e : ℕ, b ≤ e ∧ e ≤ k ∧
      ∃ u v : (ZMod (p ^ k))ˣ,
        x = (p : ZMod (p ^ k)) ^ b * ↑u ∧
        y = (p : ZMod (p ^ k)) ^ e * ↑v := by
  obtain ⟨b, hb, u, hx⟩ := exists_pow_mul_unit hp k x
  obtain ⟨e, he, v, hy⟩ := exists_pow_mul_unit hp k y
  refine ⟨b, e, ?_, he, u, v, hx, hy⟩
  apply (pow_dvd_pow_mul_unit_iff hp hb v).mp
  rw [← hy]
  apply dvd_trans ?_ hxy
  rw [hx]
  exact dvd_mul_right _ _

end Problem355.PrimePowerFactors

end OAI

-- OAI.Geometry.HeilbronnTriangle.DividingPivot
namespace OAI


namespace Problem355.DividingPivot

variable {R : Type*} [CommRing R]

def lowerShear (t : R) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![1, 0; -t, 1]
  inv := !![1, 0; t, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

def upperShear (s : R) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![1, -s; 0, 1]
  inv := !![1, s; 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem reduce_dividing_pivot (C : Matrix (Fin 2) (Fin 2) R) (s t : R)
    (hs : C 0 1 = C 0 0 * s) (ht : C 1 0 = t * C 0 0) :
    (lowerShear t : Matrix (Fin 2) (Fin 2) R) * C *
      (upperShear s : Matrix (Fin 2) (Fin 2) R) =
        Matrix.diagonal ![C 0 0, C 1 1 - t * C 0 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerShear, upperShear, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_succ, hs, ht]
  ring

theorem divides_remaining_pivot (C : Matrix (Fin 2) (Fin 2) R) (t : R)
    (hb : C 0 0 ∣ C 0 1) (hd : C 0 0 ∣ C 1 1) :
    C 0 0 ∣ C 1 1 - t * C 0 1 :=
  dvd_sub hd (dvd_mul_of_dvd_right hb t)

theorem undo_reduction {M : Type*} [Monoid M] (P Q : Mˣ) (C D : M)
    (h : (P : M) * C * (Q : M) = D) :
    C = (P⁻¹ : Mˣ) * D * (Q⁻¹ : Mˣ) := by
  rw [← h]
  simp [← mul_assoc]

theorem exists_dividing_pivot_factorization (C : Matrix (Fin 2) (Fin 2) R)
    (h : ∀ i j, C 0 0 ∣ C i j) :
    ∃ (d : R) (P Q : (Matrix (Fin 2) (Fin 2) R)ˣ),
      C 0 0 ∣ d ∧
      C = (P : Matrix (Fin 2) (Fin 2) R) * Matrix.diagonal ![C 0 0, d] *
        (Q : Matrix (Fin 2) (Fin 2) R) := by
  obtain ⟨s, hs⟩ := h 0 1
  obtain ⟨t, ht⟩ := h 1 0
  refine ⟨C 1 1 - t * C 0 1, (lowerShear t)⁻¹, (upperShear s)⁻¹,
    divides_remaining_pivot C t (h 0 1) (h 1 1), ?_⟩
  exact undo_reduction _ _ _ _
    (reduce_dividing_pivot C s t hs (by simpa [mul_comm] using ht))

end Problem355.DividingPivot

end OAI

-- OAI.Geometry.HeilbronnTriangle.TwoByTwoPivot
namespace OAI

namespace Problem355.TwoByTwoPivot
variable {R : Type*} [CommRing R]
def swapUnit : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
def pivotUnit (i : Fin 2) : (Matrix (Fin 2) (Fin 2) R)ˣ :=
  if i = 0 then 1 else swapUnit
theorem pivotUnit_mul_apply (A : Matrix (Fin 2) (Fin 2) R) (i a b : Fin 2) :
    ((pivotUnit (R := R) i : Matrix (Fin 2) (Fin 2) R) * A) a b =
      A (Equiv.swap 0 i a) b := by
  fin_cases i <;> fin_cases a <;>
    simp [pivotUnit, swapUnit, Matrix.mul_apply, Fin.sum_univ_two]
theorem mul_pivotUnit_apply (A : Matrix (Fin 2) (Fin 2) R) (j a b : Fin 2) :
    (A * (pivotUnit (R := R) j : Matrix (Fin 2) (Fin 2) R)) a b =
      A a (Equiv.swap 0 j b) := by
  fin_cases j <;> fin_cases b <;>
    simp [pivotUnit, swapUnit, Matrix.mul_apply, Fin.sum_univ_two]
theorem move_pivot_apply (A : Matrix (Fin 2) (Fin 2) R) (i j a b : Fin 2) :
    ((pivotUnit (R := R) i : Matrix (Fin 2) (Fin 2) R) * A *
      (pivotUnit (R := R) j : Matrix (Fin 2) (Fin 2) R)) a b =
      A (Equiv.swap 0 i a) (Equiv.swap 0 j b) := by
  rw [mul_pivotUnit_apply, pivotUnit_mul_apply]
theorem move_dividing_entry (A : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2)
    (h : ∀ a b, A i j ∣ A a b) :
    ∃ P Q : (Matrix (Fin 2) (Fin 2) R)ˣ,
      ((P : Matrix (Fin 2) (Fin 2) R) * A * Q) 0 0 = A i j ∧
      ∀ a b, ((P : Matrix (Fin 2) (Fin 2) R) * A * Q) 0 0 ∣
        ((P : Matrix (Fin 2) (Fin 2) R) * A * Q) a b := by
  refine ⟨pivotUnit i, pivotUnit j, ?_, ?_⟩
  · simp only [move_pivot_apply, Equiv.swap_apply_left]
  · intro a b
    simpa only [move_pivot_apply, Equiv.swap_apply_left] using
      h (Equiv.swap 0 i a) (Equiv.swap 0 j b)
end Problem355.TwoByTwoPivot

end OAI

-- OAI.Geometry.HeilbronnTriangle.TwoByTwoSmith
namespace OAI


namespace Problem355.TwoByTwoSmith
variable {R : Type*} [CommRing R]

def diagonalUnit (u v : Rˣ) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := Matrix.diagonal ![(u : R), (v : R)]
  inv := Matrix.diagonal ![(↑(u⁻¹) : R), (↑(v⁻¹) : R)]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply]

theorem diagonal_factor (x y : R) (u v : Rˣ) :
    Matrix.diagonal ![x * ↑u, y * ↑v] =
      Matrix.diagonal ![x, y] * (diagonalUnit u v : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalUnit, Matrix.mul_apply, Matrix.diagonal_apply]

theorem exists_ordered_diagonal (A : Matrix (Fin 2) (Fin 2) R)
    (h : ∃ i j, ∀ a b, A i j ∣ A a b) :
    ∃ (x y : R) (P Q : (Matrix (Fin 2) (Fin 2) R)ˣ),
      x ∣ y ∧ A = (P : Matrix (Fin 2) (Fin 2) R) *
        Matrix.diagonal ![x, y] * (Q : Matrix (Fin 2) (Fin 2) R) := by
  obtain ⟨i, j, hij⟩ := h
  obtain ⟨S, T, hpivot, hdiv⟩ := TwoByTwoPivot.move_dividing_entry A i j hij
  let C := (S : Matrix (Fin 2) (Fin 2) R) * A * (T : Matrix (Fin 2) (Fin 2) R)
  obtain ⟨d, P, Q, hd, hfac⟩ := DividingPivot.exists_dividing_pivot_factorization C hdiv
  refine ⟨C 0 0, d, S⁻¹ * P, Q * T⁻¹, hd, ?_⟩
  have hu := DividingPivot.undo_reduction S T A
    ((P : Matrix (Fin 2) (Fin 2) R) * Matrix.diagonal ![C 0 0, d] * Q) hfac
  simpa only [Units.val_mul, mul_assoc] using hu

theorem exists_prime_power_diagonal {p : ℕ} (hp : p.Prime) (k : ℕ)
    (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) :
    ∃ b e : ℕ, b ≤ e ∧ e ≤ k ∧
      ∃ P Q : (Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))ˣ,
        A = (P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) *
          Matrix.diagonal ![(p : ZMod (p ^ k)) ^ b, (p : ZMod (p ^ k)) ^ e] *
          (Q : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) := by
  obtain ⟨ij, hij⟩ := PrimePowerFactors.exists_dvd_all hp k
    (fun ij : Fin 2 × Fin 2 => A ij.1 ij.2)
  obtain ⟨x, y, P, Q, hxy, hfac⟩ := exists_ordered_diagonal A
    ⟨ij.1, ij.2, fun a b => hij (a, b)⟩
  obtain ⟨b, e, hbe, hek, u, v, hx, hy⟩ :=
    PrimePowerFactors.exists_ordered_factors hp k x y hxy
  refine ⟨b, e, hbe, hek, P, diagonalUnit u v * Q, ?_⟩
  rw [hx, hy, diagonal_factor] at hfac
  simpa only [Units.val_mul, mul_assoc] using hfac

end Problem355.TwoByTwoSmith

end OAI

-- OAI.Geometry.HeilbronnTriangle.PivotAssembly
namespace OAI


namespace Problem355.PivotAssembly

open Matrix

variable {R : Type*} [CommRing R]

theorem exists_unit_pivot_reduction
    (C : Matrix (Fin 3) (Fin 3) R) (h : IsUnit (C 0 0)) :
    ∃ P Q : Matrix (Fin 3) (Fin 3) R,
      IsUnit P.det ∧ IsUnit Q.det ∧
      ∃ a b c d : R, P * C * Q = !![1, 0, 0; 0, a, b; 0, c, d] := by
  obtain ⟨u, hu⟩ := h
  let v : R := ↑u⁻¹
  have huv : C 0 0 * v = 1 := by simp [v, ← hu]
  have hvu : v * C 0 0 = 1 := by simp [v, ← hu]
  have hvux (x : R) : v * (C 0 0 * x) = x := by rw [← mul_assoc, hvu, one_mul]
  let P : Matrix (Fin 3) (Fin 3) R :=
    !![v, 0, 0; -(C 1 0 * v), 1, 0; -(C 2 0 * v), 0, 1]
  let Q : Matrix (Fin 3) (Fin 3) R :=
    !![1, -(v * C 0 1), -(v * C 0 2); 0, 1, 0; 0, 0, 1]
  refine ⟨P, Q, ?_, ?_,
    C 1 1 - C 1 0 * v * C 0 1,
    C 1 2 - C 1 0 * v * C 0 2,
    C 2 1 - C 2 0 * v * C 0 1,
    C 2 2 - C 2 0 * v * C 0 2, ?_⟩
  · simp [P, v, Matrix.det_fin_three]
  · simp [Q, Matrix.det_fin_three]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, add_mul,
        mul_assoc, hvu] <;> ring_nf <;>
      simp [pow_two, mul_assoc, hvux] <;> ring

def embedTwo (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, 0, 0; 0, A 0 0, A 0 1; 0, A 1 0, A 1 1]

theorem embedTwo_mul (A B : Matrix (Fin 2) (Fin 2) R) :
    embedTwo (A * B) = embedTwo A * embedTwo B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [embedTwo, Matrix.mul_apply, Fin.sum_univ_succ]

theorem det_embedTwo (A : Matrix (Fin 2) (Fin 2) R) :
    (embedTwo A).det = A.det := by
  simp [embedTwo, Matrix.det_fin_three, Matrix.det_fin_two]

theorem embedTwo_diagonal (a b : R) :
    embedTwo (Matrix.diagonal ![a, b]) = Matrix.diagonal ![1, a, b] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [embedTwo, Matrix.diagonal]

theorem exists_diagonal_of_two_by_two (rel : R → R → Prop)
    (hdiag : ∀ A : Matrix (Fin 2) (Fin 2) R,
      ∃ P Q : Matrix (Fin 2) (Fin 2) R,
        IsUnit P.det ∧ IsUnit Q.det ∧ ∃ a b : R,
          rel a b ∧ P * A * Q = Matrix.diagonal ![a, b])
    (C : Matrix (Fin 3) (Fin 3) R) (h : IsUnit (C 0 0)) :
    ∃ P Q : Matrix (Fin 3) (Fin 3) R,
      IsUnit P.det ∧ IsUnit Q.det ∧ ∃ a b : R,
        rel a b ∧ P * C * Q = Matrix.diagonal ![1, a, b] := by
  obtain ⟨P, Q, hP, hQ, a, b, c, d, hblock⟩ := exists_unit_pivot_reduction C h
  let A : Matrix (Fin 2) (Fin 2) R := !![a, b; c, d]
  obtain ⟨P', Q', hP', hQ', x, y, hxy, heq⟩ := hdiag A
  refine ⟨embedTwo P' * P, Q * embedTwo Q', ?_, ?_, x, y, hxy, ?_⟩
  · rw [Matrix.det_mul, det_embedTwo]
    exact hP'.mul hP
  · rw [Matrix.det_mul, det_embedTwo]
    exact hQ.mul hQ'
  · calc
      (embedTwo P' * P) * C * (Q * embedTwo Q') =
          embedTwo P' * (P * C * Q) * embedTwo Q' := by noncomm_ring
      _ = embedTwo P' * embedTwo A * embedTwo Q' := by rw [hblock]; rfl
      _ = embedTwo (P' * A * Q') := by rw [embedTwo_mul, embedTwo_mul]
      _ = Matrix.diagonal ![1, x, y] := by rw [heq, embedTwo_diagonal]

theorem factorization_of_reduction {n : Type*} [Fintype n] [DecidableEq n]
    (C D P Q : Matrix n n R) (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (h : P * C * Q = D) :
    ∃ U V : Matrix.GeneralLinearGroup n R,
      C = (U : Matrix n n R) * D * (V : Matrix n n R) := by
  obtain ⟨u, rfl⟩ := (Matrix.isUnit_iff_isUnit_det P).2 hP
  obtain ⟨v, rfl⟩ := (Matrix.isUnit_iff_isUnit_det Q).2 hQ
  refine ⟨u⁻¹, v⁻¹, ?_⟩
  rw [← h]
  calc
    C = ((↑u⁻¹ : Matrix n n R) * ↑u) * C * (↑v * ↑v⁻¹) := by simp
    _ = ↑u⁻¹ * (↑u * C * ↑v) * ↑v⁻¹ := by noncomm_ring

theorem exists_factorization_of_two_by_two (rel : R → R → Prop)
    (hdiag : ∀ A : Matrix (Fin 2) (Fin 2) R,
      ∃ P Q : Matrix (Fin 2) (Fin 2) R,
        IsUnit P.det ∧ IsUnit Q.det ∧ ∃ a b : R,
          rel a b ∧ P * A * Q = Matrix.diagonal ![a, b])
    (C : Matrix (Fin 3) (Fin 3) R) (h : IsUnit (C 0 0)) :
    ∃ U V : Matrix.GeneralLinearGroup (Fin 3) R, ∃ a b : R,
      rel a b ∧ C = (U : Matrix (Fin 3) (Fin 3) R) *
        Matrix.diagonal ![1, a, b] * (V : Matrix (Fin 3) (Fin 3) R) := by
  obtain ⟨P, Q, hP, hQ, a, b, hab, heq⟩ :=
    exists_diagonal_of_two_by_two rel hdiag C h
  obtain ⟨U, V, hUV⟩ := factorization_of_reduction C _ P Q hP hQ heq
  exact ⟨U, V, a, b, hab, hUV⟩

theorem exists_factorization_of_two_by_two_units (rel : R → R → Prop)
    (hdiag : ∀ A : Matrix (Fin 2) (Fin 2) R,
      ∃ P Q : Matrix.GeneralLinearGroup (Fin 2) R, ∃ a b : R,
        rel a b ∧ A = (P : Matrix (Fin 2) (Fin 2) R) *
          Matrix.diagonal ![a, b] * (Q : Matrix (Fin 2) (Fin 2) R))
    (C : Matrix (Fin 3) (Fin 3) R) (h : IsUnit (C 0 0)) :
    ∃ U V : Matrix.GeneralLinearGroup (Fin 3) R, ∃ a b : R,
      rel a b ∧ C = (U : Matrix (Fin 3) (Fin 3) R) *
        Matrix.diagonal ![1, a, b] * (V : Matrix (Fin 3) (Fin 3) R) := by
  apply exists_factorization_of_two_by_two rel ?_ C h
  intro A
  obtain ⟨P, Q, a, b, hab, heq⟩ := hdiag A
  refine ⟨↑P⁻¹, ↑Q⁻¹, Matrix.isUnits_det_units P⁻¹,
    Matrix.isUnits_det_units Q⁻¹, a, b, hab, ?_⟩
  rw [heq]
  simp [← Matrix.mul_assoc]

end Problem355.PivotAssembly

end OAI

-- OAI.Geometry.HeilbronnTriangle.PrimePowerData
namespace OAI


namespace Problem355

structure PrimePowerData (p k : ℕ) (C : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) where
  b : ℕ
  e : ℕ
  b_le_e : b ≤ e
  e_le_k : e ≤ k
  left : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k))
  right : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k))
  diagonalization : C = (left : Matrix _ _ _) *
    Matrix.diagonal ![1, ((p ^ b : ℕ) : ZMod (p ^ k)),
      ((p ^ e : ℕ) : ZMod (p ^ k))] * (right : Matrix _ _ _)

namespace PrimePowerData

variable {p k : ℕ} {C : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))}

theorem nonempty_of_unit (hp : p.Prime) (hunit : IsUnit (C 0 0)) :
    Nonempty (PrimePowerData p k C) := by
  let rel : ZMod (p ^ k) → ZMod (p ^ k) → Prop := fun x y =>
    ∃ b e : ℕ, b ≤ e ∧ e ≤ k ∧
      x = (p : ZMod (p ^ k)) ^ b ∧ y = (p : ZMod (p ^ k)) ^ e
  have hdiag : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)),
      ∃ P Q : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ k)),
      ∃ x y : ZMod (p ^ k), rel x y ∧
        A = (P : Matrix _ _ _) * Matrix.diagonal ![x, y] * (Q : Matrix _ _ _) := by
    intro A
    obtain ⟨b, e, hbe, hek, P, Q, hA⟩ := TwoByTwoSmith.exists_prime_power_diagonal hp k A
    exact ⟨P, Q, _, _, ⟨b, e, hbe, hek, rfl, rfl⟩, hA⟩
  obtain ⟨P, Q, x, y, hrel, hC⟩ :=
    PivotAssembly.exists_factorization_of_two_by_two_units rel hdiag C hunit
  obtain ⟨b, e, hbe, hek, hx, hy⟩ := hrel
  refine ⟨⟨b, e, hbe, hek, P, Q, ?_⟩⟩
  rw [hx, hy] at hC
  simpa only [Nat.cast_pow] using hC

noncomputable def ofUnit (hp : p.Prime) (hunit : IsUnit (C 0 0)) :
    PrimePowerData p k C :=
  Classical.choice (nonempty_of_unit hp hunit)

lemma b_le_k (d : PrimePowerData p k C) : d.b ≤ k :=
  d.b_le_e.trans d.e_le_k

theorem row_lattice_index (d : PrimePowerData p k C) (hp : p ≠ 0) :
    (RowLattice.integerRowLattice (p ^ k) C).index = p ^ d.b * p ^ d.e := by
  let : NeZero p := ⟨hp⟩
  apply RowLattice.integerRowLattice_index_prime_power p k d.b d.e
    d.b_le_k d.e_le_k C d.left d.right
  simpa only [DiagonalStabilizer.diagonal3, Nat.cast_pow] using d.diagonalization

theorem multiple_mem_row_lattice (d : PrimePowerData p k C) (v : Fin 3 → ℤ) :
    (p ^ d.e) • v ∈ RowLattice.integerRowLattice (p ^ k) C := by
  apply RowLattice.nsmul_mem_integerRowLattice_prime_power p k d.b d.e
    d.b_le_e C d.left d.right _ v
  simpa only [DiagonalStabilizer.diagonal3, Nat.cast_pow] using d.diagonalization

theorem orbit_lower_bound (d : PrimePowerData p k C) (hp : p.Prime) (hk : 0 < k) :
    (21 / 64 : ℝ) * ((p ^ k : ℕ) : ℝ) ^ 8 /
      (((p ^ d.b : ℕ) : ℝ) ^ 3 * ((p ^ d.e : ℕ) : ℝ) ^ 2) ≤
        (Nat.card (Section04Orbit.slOrbit C) : ℝ) :=
  Section04Orbit.slOrbit_lower_bound hp hk d.b_le_k d.e_le_k
    C d.left d.right d.diagonalization

theorem minors_vanish_iff (d : PrimePowerData p k C) (hp : p.Prime)
    {j : ℕ} (hj : j ≤ k) :
    UnitPivot.MinorsVanish
      (C.map (ZMod.castHom (Nat.pow_dvd_pow p hj) (ZMod (p ^ j)))) ↔ j ≤ d.b :=
  UnitPivot.minorsVanish_reduce_prime_power_iff hp d.b_le_e hj
    d.left d.right C d.diagonalization

theorem b_unique (d d' : PrimePowerData p k C) (hp : p.Prime) : d.b = d'.b := by
  apply Nat.le_antisymm
  · exact (d'.minors_vanish_iff hp d.b_le_k).mp
      ((d.minors_vanish_iff hp d.b_le_k).mpr le_rfl)
  · exact (d.minors_vanish_iff hp d'.b_le_k).mp
      ((d'.minors_vanish_iff hp d'.b_le_k).mpr le_rfl)

theorem e_unique (d d' : PrimePowerData p k C) (hp : p.Prime) : d.e = d'.e := by
  have hindex := (d.row_lattice_index hp.ne_zero).symm.trans
    (d'.row_lattice_index hp.ne_zero)
  rw [d.b_unique d' hp] at hindex
  exact Nat.pow_right_injective hp.two_le
    (Nat.mul_left_cancel (pow_pos hp.pos _) hindex)

end PrimePowerData

end Problem355

end OAI

-- OAI.Geometry.HeilbronnTriangle.AuxiliaryCap
namespace OAI


namespace Problem355.AuxiliaryCap

variable {F : Type*} [Field F]

def quad (η x y : F) : F := x ^ 2 - η * y ^ 2

theorem quad_eq_zero_iff {η : F} (hη : ¬ IsSquare η) (x y : F) :
    quad η x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hy : y = 0 := by
      by_contra hy
      apply hη
      refine ⟨x / y, ?_⟩
      have hxy : x ^ 2 = η * y ^ 2 := sub_eq_zero.mp h
      have heq : η = (x / y) ^ 2 := by
        rw [div_pow, eq_div_iff (pow_ne_zero 2 hy)]
        exact hxy.symm
      simpa [pow_two] using heq
    refine ⟨?_, hy⟩
    simpa [quad, hy] using h
  · rintro ⟨rfl, rfl⟩
    simp [quad]

def graph (η : F) : Set (Fin 3 → F) :=
  {p | p 2 = quad η (p 0) (p 1)}

def linePoint (p q : Fin 3 → F) (t : F) : Fin 3 → F :=
  fun i => p i + t * (q i - p i)

theorem linePoint_mem_graph_iff {η : F} (hη : ¬ IsSquare η)
    {p q : Fin 3 → F} (hp : p ∈ graph η) (hq : q ∈ graph η)
    (hpq : p ≠ q) (t : F) :
    linePoint p q t ∈ graph η ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro ht
    have hqdiff : quad η (q 0 - p 0) (q 1 - p 1) ≠ 0 := by
      intro hzero
      obtain ⟨hx, hy⟩ := (quad_eq_zero_iff hη _ _).mp hzero
      have hx' : p 0 = q 0 := (sub_eq_zero.mp hx).symm
      have hy' : p 1 = q 1 := (sub_eq_zero.mp hy).symm
      apply hpq
      funext i
      fin_cases i
      · exact hx'
      · exact hy'
      · exact hp.trans ((congrArg₂ (quad η) hx' hy').trans hq.symm)
    have hprod : t * (t - 1) * quad η (q 0 - p 0) (q 1 - p 1) = 0 := by
      calc
        t * (t - 1) * quad η (q 0 - p 0) (q 1 - p 1) =
            quad η (linePoint p q t 0) (linePoint p q t 1) -
              linePoint p q t 2 := by
                change p 2 = quad η (p 0) (p 1) at hp
                change q 2 = quad η (q 0) (q 1) at hq
                dsimp [linePoint]
                rw [hp, hq]
                dsimp [quad]
                ring
        _ = 0 := sub_eq_zero.mpr ht.symm
    rcases (mul_eq_zero.mp hprod).resolve_right hqdiff with h
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  · rintro (rfl | rfl)
    · simpa [graph, linePoint] using hp
    · simpa [graph, linePoint] using hq

theorem linePoint_eq_lineMap (p q : Fin 3 → F) (t : F) :
    linePoint p q t = AffineMap.lineMap p q t := by
  ext i
  simp [linePoint, AffineMap.lineMap_apply, add_comm]

theorem not_collinear_graph {η : F} (hη : ¬ IsSquare η)
    {p q r : Fin 3 → F} (hp : p ∈ graph η) (hq : q ∈ graph η)
    (hr : r ∈ graph η) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ Collinear F ({p, q, r} : Set (Fin 3 → F)) := by
  intro hcol
  have hrline := hcol.mem_affineSpan_of_mem_of_ne
    (by simp : p ∈ ({p, q, r} : Set (Fin 3 → F)))
    (by simp : q ∈ ({p, q, r} : Set (Fin 3 → F)))
    (by simp : r ∈ ({p, q, r} : Set (Fin 3 → F))) hpq
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hrline
  have htgraph : linePoint p q t ∈ graph η := by
    rw [linePoint_eq_lineMap, ht]
    exact hr
  rcases (linePoint_mem_graph_iff hη hp hq hpq t).mp htgraph with ht0 | ht1
  · subst t
    exact hpr (by simpa using ht)
  · subst t
    exact hqr (by simpa using ht)

def graphEquiv (η : F) : (F × F) ≃ graph η where
  toFun xy := ⟨![xy.1, xy.2, quad η xy.1 xy.2], by simp [graph]⟩
  invFun p := (p.val 0, p.val 1)
  left_inv xy := by simp
  right_inv p := by
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact p.property.symm

theorem card_graph [Fintype F] (η : F) :
    Nat.card (graph η) = Fintype.card F ^ 2 := by
  rw [Nat.card_congr (graphEquiv η).symm, Nat.card_prod,
    Nat.card_eq_fintype_card, pow_two]

def IsCap (S : Set (Fin 3 → F)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r →
    ¬ Collinear F ({p, q, r} : Set (Fin 3 → F))

theorem IsCap.mono {S T : Set (Fin 3 → F)} (hS : IsCap S) (hTS : T ⊆ S) :
    IsCap T := by
  intro p hp q hq r hr hpq hpr hqr
  exact hS p (hTS hp) q (hTS hq) r (hTS hr) hpq hpr hqr

theorem IsCap.image {S : Set (Fin 3 → F)} (hS : IsCap S)
    (f : (Fin 3 → F) →ᵃ[F] (Fin 3 → F)) (hf : Function.Injective f) :
    IsCap (f '' S) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ hpq hpr hqr
  have hcol := hS p hp q hq r hr
    (fun h => hpq (congrArg f h)) (fun h => hpr (congrArg f h))
    (fun h => hqr (congrArg f h))
  have hai := (affineIndependent_iff_not_collinear_set).mpr hcol
  have himage := hai.map' f hf
  apply (affineIndependent_iff_not_collinear_set).mp
  convert himage using 1
  funext i
  fin_cases i <;> rfl

theorem IsCap.translate {S : Set (Fin 3 → F)} (hS : IsCap S) (a : Fin 3 → F) :
    IsCap ((fun p => a + p) '' S) := by
  exact hS.image (AffineEquiv.constVAdd F (Fin 3 → F) a).toAffineMap
    (AffineEquiv.constVAdd F (Fin 3 → F) a).injective

theorem isCap_graph {η : F} (hη : ¬ IsSquare η) : IsCap (graph η) := by
  intro p hp q hq r hr hpq hpr hqr
  exact not_collinear_graph hη hp hq hr hpq hpr hqr

noncomputable def graphFinset [Fintype F] (η : F) : Finset (Fin 3 → F) :=
  (Set.toFinite (graph η)).toFinset

@[simp] theorem mem_graphFinset [Fintype F] (η : F) (p : Fin 3 → F) :
    p ∈ graphFinset η ↔ p ∈ graph η := by
  simp [graphFinset]

@[simp] theorem card_graphFinset [Fintype F] (η : F) :
    (graphFinset η).card = Fintype.card F ^ 2 := by
  rw [graphFinset, ← Set.ncard_eq_toFinset_card]
  exact card_graph η

theorem exists_finset_cap [Fintype F] (hF : ringChar F ≠ 2) :
    ∃ S : Finset (Fin 3 → F), S.card = Fintype.card F ^ 2 ∧ IsCap (S : Set (Fin 3 → F)) := by
  obtain ⟨η, hη⟩ := FiniteField.exists_nonsquare hF
  refine ⟨graphFinset η, card_graphFinset η, ?_⟩
  simpa [graphFinset] using isCap_graph hη

theorem exists_graph_cap [Finite F] (hF : ringChar F ≠ 2) :
    ∃ η : F, ∀ p ∈ graph η, ∀ q ∈ graph η, p ≠ q →
      ∀ t : F, linePoint p q t ∈ graph η ↔ t = 0 ∨ t = 1 := by
  obtain ⟨η, hη⟩ := FiniteField.exists_nonsquare hF
  exact ⟨η, fun _ hp _ hq hpq t => linePoint_mem_graph_iff hη hp hq hpq t⟩

end Problem355.AuxiliaryCap

end OAI

-- OAI.Geometry.HeilbronnTriangle.ShortRelations
namespace OAI


namespace Problem355.ShortRelations

open scoped BigOperators

theorem intCast_ne_zero_of_abs_lt {q : ℕ} {x : ℤ}
    (hx : x ≠ 0) (hbound : |x| < (q : ℤ)) : (x : ZMod q) ≠ 0 := by
  intro hcast
  exact hx (Int.eq_zero_of_abs_lt_dvd
    ((ZMod.intCast_zmod_eq_zero_iff_dvd x q).1 hcast) hbound)

theorem sum_smul_ne_zero_of_sum_eq_zero
    {ι V : Type*} [Fintype ι] {q : ℕ}
    [AddCommGroup V] [Module (ZMod q) V]
    {p : ι → V} (hp : AffineIndependent (ZMod q) p)
    {x : ι → ℤ} (hsum : ∑ i, x i = 0)
    (hshort : ∀ i, |x i| < (q : ℤ)) (hne : x ≠ 0) :
    (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  classical
  intro hrel
  have hsum' : ∑ i, (x i : ZMod q) = 0 := by
    simpa only [Int.cast_sum, Int.cast_zero] using
      congrArg (fun z : ℤ => (z : ZMod q)) hsum
  have hz : ∀ i, (x i : ZMod q) = 0 := by
    intro i
    exact hp.eq_zero_of_sum_eq_zero hsum' hrel i (Finset.mem_univ i)
  apply hne
  funext i
  exact Int.eq_zero_of_abs_lt_dvd
    ((ZMod.intCast_zmod_eq_zero_iff_dvd (x i) q).1 (hz i)) (hshort i)

theorem sum_smul_ne_zero_of_bounded_coefficients
    {ι V : Type*} [Fintype ι] {q H : ℕ}
    [AddCommGroup V] [Module (ZMod q) V]
    {p : ι → V} (hp : AffineIndependent (ZMod q) p)
    {x : ι → ℤ} (hsum : ∑ i, x i = 0)
    (hshort : ∀ i, |x i| ≤ (H : ℤ)) (hHq : H < q) (hne : x ≠ 0) :
    (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  apply sum_smul_ne_zero_of_sum_eq_zero hp hsum ?_ hne
  intro i
  exact lt_of_le_of_lt (hshort i) (by exact_mod_cast hHq)

theorem mulVec_ne_zero_of_sum_eq_zero
    {m ι : Type*} [Fintype ι] {q : ℕ}
    {A : Matrix m ι (ZMod q)}
    (hA : AffineIndependent (ZMod q) (fun j => fun i => A i j))
    {x : ι → ℤ} (hsum : ∑ j, x j = 0)
    (hshort : ∀ j, |x j| < (q : ℤ)) (hne : x ≠ 0) :
    A.mulVec (fun j => (x j : ZMod q)) ≠ 0 := by
  have h := sum_smul_ne_zero_of_sum_eq_zero hA hsum hshort hne
  convert h using 1
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

end Problem355.ShortRelations

end OAI

-- OAI.Geometry.HeilbronnTriangle.AllowedShifts
namespace OAI


noncomputable section

namespace Problem355.Auxiliary

open Finset

section FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def badShifts (M S : Finset F) : Finset F :=
  M.biUnion fun m => S.image fun x => m⁻¹ * x

def allowedShifts (M S : Finset F) : Finset F :=
  univ \ badShifts M S

omit [Fintype F] in
lemma mem_badShifts_iff (M S : Finset F)
    (hM : ∀ m ∈ M, m ≠ 0) (a : F) :
    a ∈ badShifts M S ↔ ∃ m ∈ M, m * a ∈ S := by
  simp only [badShifts, mem_biUnion, mem_image]
  constructor
  · rintro ⟨m, hm, x, hx, rfl⟩
    exact ⟨m, hm, by simpa only [mul_inv_cancel_left₀ (hM m hm)] using hx⟩
  · rintro ⟨m, hm, hma⟩
    exact ⟨m, hm, m * a, hma, inv_mul_cancel_left₀ (hM m hm) a⟩

lemma mem_allowedShifts_iff (M S : Finset F)
    (hM : ∀ m ∈ M, m ≠ 0) (a : F) :
    a ∈ allowedShifts M S ↔ ∀ m ∈ M, m * a ∉ S := by
  simp [allowedShifts, mem_badShifts_iff M S hM a]

omit [Fintype F] in
lemma card_badShifts_le (M S : Finset F) :
    (badShifts M S).card ≤ M.card * S.card := by
  exact card_biUnion_le_card_mul M _ S.card fun _ _ => card_image_le

lemma card_le_allowedShifts_add (M S : Finset F) :
    Fintype.card F ≤ (allowedShifts M S).card + M.card * S.card := by
  have h := card_sdiff_add_card_eq_card (subset_univ (badShifts M S))
  rw [card_univ] at h
  calc
    Fintype.card F = (allowedShifts M S).card + (badShifts M S).card := h.symm
    _ ≤ _ := Nat.add_le_add_left (card_badShifts_le M S) _

end FiniteField

def integerWindow (q R : ℕ) : Finset (ZMod q) := by
  classical
  exact (Icc (-(R : ℤ)) (R : ℤ)).image fun z : ℤ => (z : ZMod q)

lemma card_integerWindow_le (q R : ℕ) :
    (integerWindow q R).card ≤ 2 * R + 1 := by
  classical
  calc
    (integerWindow q R).card ≤ (Icc (-(R : ℤ)) (R : ℤ)).card := by
      unfold integerWindow
      exact card_image_le
    _ = 2 * R + 1 := by rw [Int.card_Icc]; omega

lemma intCast_mem_integerWindow (q R : ℕ) (z : ℤ)
    (hz : |z| ≤ (R : ℤ)) : (z : ZMod q) ∈ integerWindow q R := by
  classical
  unfold integerWindow
  apply mem_image.mpr
  exact ⟨z, mem_Icc.mpr (abs_le.mp hz), rfl⟩

def positiveMultipliers (q H : ℕ) : Finset (ZMod q) := by
  classical
  exact (Icc 1 (3 * H)).image fun m : ℕ => (m : ZMod q)

lemma card_positiveMultipliers_le (q H : ℕ) :
    (positiveMultipliers q H).card ≤ 3 * H := by
  classical
  calc
    (positiveMultipliers q H).card ≤ (Icc 1 (3 * H)).card := by
      unfold positiveMultipliers
      exact card_image_le
    _ = 3 * H := by simp

lemma positiveMultipliers_ne_zero (q H : ℕ) (hq : 3 * H < q) :
    ∀ m ∈ positiveMultipliers q H, m ≠ 0 := by
  classical
  intro m hm
  unfold positiveMultipliers at hm
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
  intro hz
  exact Nat.not_dvd_of_pos_of_lt (mem_Icc.mp hn).1
    (lt_of_le_of_lt (mem_Icc.mp hn).2 hq) ((ZMod.natCast_eq_zero_iff n q).mp hz)

lemma card_allowed_auxiliary_shifts (q H w : ℕ) [Fact q.Prime] :
    q ≤ (allowedShifts (positiveMultipliers q H) (integerWindow q (3 * H * w))).card +
      3 * H * (6 * H * w + 1) := by
  classical
  have h := card_le_allowedShifts_add (positiveMultipliers q H)
    (integerWindow q (3 * H * w))
  rw [ZMod.card] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  calc
    (positiveMultipliers q H).card * (integerWindow q (3 * H * w)).card
        ≤ (3 * H) * (2 * (3 * H * w) + 1) :=
      Nat.mul_le_mul (card_positiveMultipliers_le q H)
        (card_integerWindow_le q (3 * H * w))
    _ = _ := by ring

lemma auxiliary_bad_count_lt_half (q H w : ℕ) (hH : 1 ≤ H)
    (hq : 2000 * H ^ 2 ≤ q) (hw : 1000 * H ^ 2 * w ≤ q) :
    2 * (3 * H * (6 * H * w + 1)) < q := by
  have hsq : H ≤ H ^ 2 := by nlinarith
  have hprod : 0 ≤ H ^ 2 * w := Nat.zero_le _
  nlinarith

lemma auxiliary_multiplier_range (q H : ℕ) (hH : 1 ≤ H)
    (hq : 2000 * H ^ 2 ≤ q) : 3 * H < q := by
  have hsq : H ≤ H ^ 2 := by nlinarith
  nlinarith

lemma auxiliary_allowed_card_gt_half (q H w : ℕ) [Fact q.Prime]
    (hH : 1 ≤ H) (hq : 2000 * H ^ 2 ≤ q)
    (hw : 1000 * H ^ 2 * w ≤ q) :
    q < 2 * (allowedShifts (positiveMultipliers q H)
      (integerWindow q (3 * H * w))).card := by
  have hc := card_allowed_auxiliary_shifts q H w
  have hb := auxiliary_bad_count_lt_half q H w hH hq hw
  omega

lemma exists_auxiliary_allowed_shift (q H w : ℕ) [Fact q.Prime]
    (hH : 1 ≤ H) (hq : 2000 * H ^ 2 ≤ q)
    (hw : 1000 * H ^ 2 * w ≤ q) :
    ∃ a : ZMod q, ∀ m : ℕ, 1 ≤ m → m ≤ 3 * H →
      (m : ZMod q) * a ∉ integerWindow q (3 * H * w) := by
  classical
  have hc := auxiliary_allowed_card_gt_half q H w hH hq hw
  have hp : 0 < (allowedShifts (positiveMultipliers q H)
      (integerWindow q (3 * H * w))).card := by omega
  obtain ⟨a, ha⟩ := card_pos.mp hp
  refine ⟨a, ?_⟩
  have ha' := (mem_allowedShifts_iff _ _
    (positiveMultipliers_ne_zero q H (auxiliary_multiplier_range q H hH hq)) a).mp ha
  intro m hm1 hmH
  apply ha'
  unfold positiveMultipliers
  exact mem_image.mpr ⟨m, mem_Icc.mpr ⟨hm1, hmH⟩, rfl⟩

lemma neg_mem_integerWindow {q R : ℕ} {a : ZMod q}
    (ha : a ∈ integerWindow q R) : -a ∈ integerWindow q R := by
  classical
  unfold integerWindow at *
  obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
  refine mem_image.mpr ⟨-z, ?_, by simp⟩
  apply mem_Icc.mpr
  have hz' := abs_le.mpr (mem_Icc.mp hz)
  exact abs_le.mp (by simpa only [abs_neg] using hz')

lemma int_mul_not_mem_integerWindow (q H R : ℕ) (a : ZMod q)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a ∉ integerWindow q R)
    (m : ℤ) (hm0 : m ≠ 0) (hm : |m| ≤ (3 * H : ℕ)) :
    (m : ZMod q) * a ∉ integerWindow q R := by
  have hn0 : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm0
  have hnH : m.natAbs ≤ 3 * H := by
    have h : (m.natAbs : ℤ) ≤ (3 * H : ℕ) := by
      simpa only [Int.natCast_natAbs] using hm
    exact_mod_cast h
  have hne := ha m.natAbs hn0 hnH
  by_cases hnonneg : 0 ≤ m
  · have heq : (m.natAbs : ZMod q) = (m : ZMod q) := by
      have h := congrArg (fun z : ℤ => (z : ZMod q)) (Int.natAbs_of_nonneg hnonneg)
      simpa using h
    simpa only [heq] using hne
  · have heq : (m.natAbs : ZMod q) = -(m : ZMod q) := by
      have h : (m.natAbs : ℤ) = -m := by
        rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hnonneg)]
      have h' := congrArg (fun z : ℤ => (z : ZMod q)) h
      simpa using h'
    intro hmem
    apply hne
    rw [heq, neg_mul]
    exact neg_mem_integerWindow hmem

lemma abs_sum_three_le (f : Fin 3 → ℤ) (B : ℤ)
    (hf : ∀ i, |f i| ≤ B) : |∑ i, f i| ≤ 3 * B := by
  calc
    |∑ i, f i| ≤ ∑ i, |f i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, B := sum_le_sum fun i _ => hf i
    _ = 3 * B := by simp

lemma shifted_scalar_short_relation_ne_zero (q H w : ℕ) (a : ZMod q)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a ∉ integerWindow q (3 * H * w))
    (x v : Fin 3 → ℤ) (hx : ∀ i, |x i| ≤ (H : ℤ))
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ (w : ℤ))
    (hsum : ∑ i, x i ≠ 0) :
    (∑ i, (x i : ZMod q) * (a + (v i : ZMod q))) ≠ 0 := by
  intro hrel
  have hm : |∑ i, x i| ≤ (3 * H : ℕ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using abs_sum_three_le x (H : ℤ) hx
  have hforbid := int_mul_not_mem_integerWindow q H (3 * H * w) a ha
    (∑ i, x i) hsum hm
  have hb : |∑ i, x i * v i| ≤ (3 * H * w : ℕ) := by
    have hb' := abs_sum_three_le (fun i => x i * v i) ((H : ℤ) * w) (by
      intro i
      rw [abs_mul, abs_of_nonneg (hv i).1]
      exact mul_le_mul (hx i) (hv i).2 (hv i).1 (by positivity))
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hb'
  have heq : ((∑ i, x i : ℤ) : ZMod q) * a =
      ((-(∑ i, x i * v i) : ℤ) : ZMod q) := by
    push_cast
    rw [eq_neg_iff_add_eq_zero]
    simpa only [sum_mul, mul_add, sum_add_distrib] using hrel
  apply hforbid
  rw [heq]
  apply intCast_mem_integerWindow
  simpa only [abs_neg] using hb

lemma exists_auxiliary_allowed_shift_div (q H : ℕ) [Fact q.Prime]
    (hH : 1 ≤ H) (hq : 2000 * H ^ 2 ≤ q) :
    ∃ a : ZMod q, ∀ m : ℕ, 1 ≤ m → m ≤ 3 * H →
      (m : ZMod q) * a ∉
        integerWindow q (3 * H * (q / (1000 * H ^ 2))) := by
  exact exists_auxiliary_allowed_shift q H _ hH hq (Nat.mul_div_le _ _)

lemma shifted_vector_short_relation_ne_zero (q H w : ℕ)
    (a : Fin 3 → ZMod q)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a 0 ∉ integerWindow q (3 * H * w))
    (x : Fin 3 → ℤ) (v : Fin 3 → Fin 3 → ℤ)
    (hx : ∀ i, |x i| ≤ (H : ℤ))
    (hv : ∀ i, 0 ≤ v i 0 ∧ v i 0 ≤ (w : ℤ))
    (hsum : ∑ i, x i ≠ 0)
    (G : (Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q)) :
    (∑ i, (x i : ZMod q) • G (a + fun j => (v i j : ZMod q))) ≠ 0 := by
  intro hrel
  have hrel' : (∑ i, (x i : ZMod q) • (a + fun j => (v i j : ZMod q))) = 0 := by
    apply G.injective
    simpa only [map_sum, map_smul, map_zero] using hrel
  have hzero := congrFun hrel' 0
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul] at hzero
  exact shifted_scalar_short_relation_ne_zero q H w (a 0) ha x (fun i => v i 0)
    hx hv hsum hzero

section VectorShifts

variable {F : Type*} [Fintype F] [DecidableEq F]

def vectorShifts (S : Finset F) : Finset (Fin 3 → F) :=
  (S.product (univ.product univ)).image fun p : F × F × F => ![p.1, p.2.1, p.2.2]

lemma mem_vectorShifts_iff (S : Finset F) (a : Fin 3 → F) :
    a ∈ vectorShifts S ↔ a 0 ∈ S := by
  unfold vectorShifts
  constructor
  · rintro h
    obtain ⟨⟨x, y, z⟩, hxyz, rfl⟩ := mem_image.mp h
    exact (mem_product.mp hxyz).1
  · intro ha
    refine mem_image.mpr ⟨(a 0, a 1, a 2), by simp [ha], ?_⟩
    funext i
    fin_cases i <;> rfl

lemma card_vectorShifts (S : Finset F) :
    (vectorShifts S).card = S.card * Fintype.card F ^ 2 := by
  unfold vectorShifts
  rw [card_image_of_injective]
  · simp [pow_two]
  · intro p r h
    apply Prod.ext
    · simpa using congrFun h (0 : Fin 3)
    · apply Prod.ext
      · simpa using congrFun h (1 : Fin 3)
      · simpa using congrFun h (2 : Fin 3)

end VectorShifts

lemma auxiliary_allowed_vector_card_gt_half (q H w : ℕ) [Fact q.Prime]
    (hH : 1 ≤ H) (hq : 2000 * H ^ 2 ≤ q)
    (hw : 1000 * H ^ 2 * w ≤ q) :
    q ^ 3 < 2 * (vectorShifts (allowedShifts (positiveMultipliers q H)
      (integerWindow q (3 * H * w)))).card := by
  rw [card_vectorShifts, ZMod.card]
  have hc := auxiliary_allowed_card_gt_half q H w hH hq hw
  have hqpos : 0 < q := (Fact.out : q.Prime).pos
  have h := Nat.mul_lt_mul_of_pos_right hc (pow_pos hqpos 2)
  nlinarith

end Problem355.Auxiliary

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.TranslateAverage
namespace OAI


open scoped BigOperators

namespace Problem355.TranslateAverage

variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] in

theorem image_inter_card (S B : Finset G) (a : G) :
    ((S.image (a + ·)) ∩ B).card = (S.filter (fun x => a + x ∈ B)).card := by
  have hset : (S.image (a + ·)) ∩ B =
      (S.filter (fun x => a + x ∈ B)).image (a + ·) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hB⟩
      exact ⟨y, ⟨hy, hB⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hB⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, hB⟩
  rw [hset, Finset.card_image_of_injective]
  exact (Equiv.addLeft a).injective

theorem sum_image_inter_card (S B : Finset G) :
    ∑ a : G, ((S.image (a + ·)) ∩ B).card = S.card * B.card := by
  simp_rw [image_inter_card, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hin : ∀ x : G, (∑ a : G, if a + x ∈ B then 1 else 0 : ℕ) = B.card := by
    intro x
    calc
      (∑ a : G, if a + x ∈ B then 1 else 0 : ℕ) =
          ∑ a : G, if a ∈ B then 1 else 0 :=
        Equiv.sum_comp (Equiv.addRight x) (fun a => if a ∈ B then (1 : ℕ) else 0)
      _ = B.card := by simp
  simp_rw [hin]
  simp

theorem exists_large_image_inter (S B : Finset G) :
    ∃ a : G, S.card * B.card ≤ Fintype.card G * ((S.image (a + ·)) ∩ B).card := by
  have hsum : (∑ _a : G, S.card * B.card) ≤
      ∑ a : G, Fintype.card G * ((S.image (a + ·)) ∩ B).card := by
    calc
      (∑ _a : G, S.card * B.card) = Fintype.card G * (S.card * B.card) := by simp
      _ = Fintype.card G * (∑ a : G, ((S.image (a + ·)) ∩ B).card) := by
        rw [sum_image_inter_card]
      _ ≤ ∑ a : G, Fintype.card G * ((S.image (a + ·)) ∩ B).card := by
        rw [Finset.mul_sum]
  obtain ⟨a, _, ha⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨a, ha⟩

theorem exists_large_image_inter_real (S B : Finset G) :
    ∃ a : G, (S.card : ℝ) * B.card / Fintype.card G ≤
      (((S.image (a + ·)) ∩ B).card : ℝ) := by
  obtain ⟨a, ha⟩ := exists_large_image_inter S B
  refine ⟨a, (div_le_iff₀ ?_).2 ?_⟩
  · exact_mod_cast Fintype.card_pos
  · have h : (S.card : ℝ) * B.card ≤
        (Fintype.card G : ℝ) * ((S.image (a + ·)) ∩ B).card := by
      exact_mod_cast ha
    simpa only [mul_comm] using h

theorem exists_subset_image_inter (S B : Finset G) :
    ∃ (a : G) (T : Finset G), T ⊆ B ∧ T ⊆ S.image (a + ·) ∧
      (S.card : ℝ) * B.card / Fintype.card G ≤ (T.card : ℝ) := by
  obtain ⟨a, ha⟩ := exists_large_image_inter_real S B
  exact ⟨a, (S.image (a + ·)) ∩ B, Finset.inter_subset_right,
    Finset.inter_subset_left, ha⟩

end Problem355.TranslateAverage

end OAI

-- OAI.Geometry.HeilbronnTriangle.CapInBox
namespace OAI


namespace Problem355.AuxiliaryCap

variable {F : Type*} [Field F] [Fintype F]

theorem exists_cap_subset (hF : ringChar F ≠ 2) (B : Finset (Fin 3 → F)) :
    ∃ S : Finset (Fin 3 → F), S ⊆ B ∧
      B.card ≤ Fintype.card F * S.card ∧ IsCap (S : Set (Fin 3 → F)) := by
  classical
  obtain ⟨G, hG, hcap⟩ := exists_finset_cap hF
  obtain ⟨a, ha⟩ := TranslateAverage.exists_large_image_inter G B
  refine ⟨G.image (a + ·) ∩ B, Finset.inter_subset_right, ?_, ?_⟩
  · rw [hG, Fintype.card_fun, Fintype.card_fin] at ha
    have hmul : Fintype.card F ^ 2 * B.card ≤
        Fintype.card F ^ 2 *
          (Fintype.card F * (G.image (a + ·) ∩ B).card) := by
      simpa [pow_succ, mul_assoc] using ha
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos Fintype.card_pos 2)
  · apply (hcap.translate a).mono
    intro p hp
    obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hp).1
    exact ⟨q, hq, heq⟩

theorem exists_cap_subset_real (hF : ringChar F ≠ 2) (B : Finset (Fin 3 → F)) :
    ∃ S : Finset (Fin 3 → F), S ⊆ B ∧
      (B.card : ℝ) / Fintype.card F ≤ S.card ∧ IsCap (S : Set (Fin 3 → F)) := by
  obtain ⟨S, hS, hcard, hcap⟩ := exists_cap_subset hF B
  refine ⟨S, hS, ?_, hcap⟩
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := F))).mpr
  exact_mod_cast (by simpa [mul_comm] using hcard : B.card ≤ S.card * Fintype.card F)

noncomputable def residueInterval (q w : ℕ) : Finset (ZMod q) := by
  classical
  exact (Finset.range w).image (fun x : ℕ => (x : ZMod q))

theorem card_residueInterval {q w : ℕ} (hw : w ≤ q) :
    (residueInterval q w).card = w := by
  classical
  calc
    (residueInterval q w).card = (Finset.range w).card := by
      apply Finset.card_image_iff.mpr
      intro a ha b hb hab
      have hav : a < q := lt_of_lt_of_le (Finset.mem_range.mp ha) hw
      have hbv : b < q := lt_of_lt_of_le (Finset.mem_range.mp hb) hw
      have hv := congrArg ZMod.val hab
      simpa [ZMod.val_natCast_of_lt hav, ZMod.val_natCast_of_lt hbv] using hv
    _ = w := Finset.card_range w

@[simp] theorem mem_residueInterval {q w : ℕ} [NeZero q] (hw : w ≤ q) (x : ZMod q) :
    x ∈ residueInterval q w ↔ x.val < w := by
  classical
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have haw := Finset.mem_range.mp ha
    simpa [ZMod.val_natCast_of_lt (lt_of_lt_of_le haw hw)] using haw
  · intro hx
    exact Finset.mem_image.mpr ⟨x.val, Finset.mem_range.mpr hx, ZMod.natCast_zmod_val x⟩

noncomputable def residueBox (q w : ℕ) : Finset (Fin 3 → ZMod q) :=
  Fintype.piFinset (fun _ => residueInterval q w)

@[simp] theorem card_residueBox {q w : ℕ} (hw : w ≤ q) :
    (residueBox q w).card = w ^ 3 := by
  rw [residueBox, Fintype.card_piFinset_const, card_residueInterval hw]

@[simp] theorem mem_residueBox {q w : ℕ} [NeZero q] (hw : w ≤ q)
    (p : Fin 3 → ZMod q) : p ∈ residueBox q w ↔ ∀ i, (p i).val < w := by
  simp [residueBox, Fintype.mem_piFinset, mem_residueInterval hw]

theorem exists_cap_in_residueBox {q w : ℕ} [Fact q.Prime]
    (hq : q ≠ 2) (hw : w ≤ q) :
    ∃ S : Finset (Fin 3 → ZMod q),
      (∀ p ∈ S, ∀ i, (p i).val < w) ∧ w ^ 3 ≤ q * S.card ∧
      IsCap (S : Set (Fin 3 → ZMod q)) := by
  have hchar : ringChar (ZMod q) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hq
  obtain ⟨S, hSB, hcard, hcap⟩ := exists_cap_subset hchar (residueBox q w)
  refine ⟨S, ?_, ?_, hcap⟩
  · intro p hp
    exact (mem_residueBox hw p).mp (hSB hp)
  · simpa [card_residueBox hw, ZMod.card] using hcard

theorem exists_cap_in_residueBox_real {q w : ℕ} [Fact q.Prime]
    (hq : q ≠ 2) (hw : w ≤ q) :
    ∃ S : Finset (Fin 3 → ZMod q),
      (∀ p ∈ S, ∀ i, (p i).val < w) ∧ (w : ℝ) ^ 3 / q ≤ S.card ∧
      IsCap (S : Set (Fin 3 → ZMod q)) := by
  obtain ⟨S, hS, hcard, hcap⟩ := exists_cap_in_residueBox hq hw
  refine ⟨S, hS, ?_, hcap⟩
  apply (div_le_iff₀ (by exact_mod_cast (Fact.out : q.Prime).pos)).mpr
  exact_mod_cast (by simpa [mul_comm] using hcard : w ^ 3 ≤ S.card * q)

end Problem355.AuxiliaryCap

end OAI

-- OAI.Geometry.HeilbronnTriangle.AuxiliarySet
namespace OAI


namespace Problem355.AuxiliarySet

open scoped BigOperators

variable {F : Type*} [Field F]

theorem affineIndependent_of_mem_cap
    {S : Set (Fin 3 → F)} (hS : AuxiliaryCap.IsCap S)
    {p : Fin 3 → (Fin 3 → F)} (hp : ∀ i, p i ∈ S)
    (hinj : Function.Injective p) : AffineIndependent F p := by
  have hcol := hS (p 0) (hp 0) (p 1) (hp 1) (p 2) (hp 2)
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
  have h := affineIndependent_iff_not_collinear_set.mpr hcol
  convert h using 1
  funext i
  fin_cases i <;> rfl

noncomputable def transformed (S : Finset (Fin 3 → F)) (a : Fin 3 → F)
    (G : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) : Finset (Fin 3 → F) := by
  classical
  exact S.image (fun v => G (a + v))

@[simp] theorem mem_transformed (S : Finset (Fin 3 → F)) (a : Fin 3 → F)
    (G : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (u : Fin 3 → F) :
    u ∈ transformed S a G ↔ ∃ v ∈ S, G (a + v) = u := by
  classical
  simp [transformed]

@[simp] theorem card_transformed (S : Finset (Fin 3 → F)) (a : Fin 3 → F)
    (G : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    (transformed S a G).card = S.card := by
  classical
  apply Finset.card_image_iff.mpr
  intro v hv w hw heq
  exact add_left_cancel (G.injective heq)

theorem isCap_transformed {S : Finset (Fin 3 → F)}
    (hS : AuxiliaryCap.IsCap (S : Set (Fin 3 → F)))
    (a : Fin 3 → F) (G : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    AuxiliaryCap.IsCap (transformed S a G : Set (Fin 3 → F)) := by
  have h := (hS.translate a).image G.toAffineEquiv.toAffineMap G.injective
  convert h using 1
  ext v
  simp only [Finset.mem_coe, mem_transformed, Set.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨a + w, ⟨w, hw, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, rfl⟩

theorem zero_not_mem_transformed {S : Finset (Fin 3 → F)} {a : Fin 3 → F}
    (ha : ∀ v ∈ S, a + v ≠ 0)
    (G : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    (0 : Fin 3 → F) ∉ transformed S a G := by
  rintro h
  obtain ⟨v, hv, hzero⟩ := (mem_transformed S a G 0).mp h
  exact ha v hv (G.map_eq_zero_iff.mp hzero)

theorem short_sum_zero_relation_excluded
    {q H : ℕ} [Fact q.Prime]
    {S : Finset (Fin 3 → ZMod q)}
    (hS : AuxiliaryCap.IsCap (S : Set (Fin 3 → ZMod q)))
    (a : Fin 3 → ZMod q)
    (G : (Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q))
    {p : Fin 3 → (Fin 3 → ZMod q)}
    (hp : ∀ i, p i ∈ transformed S a G) (hinj : Function.Injective p)
    {x : Fin 3 → ℤ} (hsum : ∑ i, x i = 0)
    (hshort : ∀ i, |x i| ≤ (H : ℤ)) (hHq : H < q) (hne : x ≠ 0) :
    (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  exact ShortRelations.sum_smul_ne_zero_of_bounded_coefficients
    (affineIndependent_of_mem_cap (isCap_transformed hS a G) hp hinj)
    hsum hshort hHq hne

theorem short_nonzero_sum_relation_excluded
    {q H w : ℕ} [Fact q.Prime]
    {S : Finset (Fin 3 → ZMod q)}
    (hbox : ∀ v ∈ S, (v 0).val < w)
    (a : Fin 3 → ZMod q)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a 0 ∉ Auxiliary.integerWindow q (3 * H * w))
    (G : (Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q))
    {p : Fin 3 → (Fin 3 → ZMod q)}
    (hp : ∀ i, p i ∈ transformed S a G)
    {x : Fin 3 → ℤ} (hsum : ∑ i, x i ≠ 0)
    (hshort : ∀ i, |x i| ≤ (H : ℤ)) :
    (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  classical
  choose v hv heq using fun i => (mem_transformed S a G (p i)).mp (hp i)
  let z : Fin 3 → Fin 3 → ℤ := fun i j => (v i j).val
  have hz : ∀ i, (fun j => (z i j : ZMod q)) = v i := by
    intro i
    funext j
    simp [z]
  have hb : ∀ i, 0 ≤ z i 0 ∧ z i 0 ≤ (w : ℤ) := by
    intro i
    constructor
    · exact Int.natCast_nonneg _
    · dsimp [z]
      exact_mod_cast (hbox (v i) (hv i)).le
  have h := Auxiliary.shifted_vector_short_relation_ne_zero q H w a ha x z
    hshort hb hsum G
  simpa only [hz, heq] using h

theorem zero_not_mem_of_allowed
    {q H w : ℕ} [Fact q.Prime] (hH : 1 ≤ H)
    {S : Finset (Fin 3 → ZMod q)}
    (hbox : ∀ v ∈ S, (v 0).val < w)
    (a : Fin 3 → ZMod q)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a 0 ∉ Auxiliary.integerWindow q (3 * H * w))
    (G : (Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q)) :
    (0 : Fin 3 → ZMod q) ∉ transformed S a G := by
  intro hzero
  have h := short_nonzero_sum_relation_excluded hbox a ha G
    (p := fun _ => 0) (fun _ => hzero) (x := ![1, 0, 0])
    (by norm_num [Fin.sum_univ_succ])
    (by
      intro i
      fin_cases i
      · simpa using (show (1 : ℤ) ≤ H by exact_mod_cast hH)
      · simp
      · simp)
  exact h (by simp)

theorem short_relation_excluded
    {q H w : ℕ} [Fact q.Prime]
    {S : Finset (Fin 3 → ZMod q)}
    (hS : AuxiliaryCap.IsCap (S : Set (Fin 3 → ZMod q)))
    (hbox : ∀ v ∈ S, (v 0).val < w)
    (a : Fin 3 → ZMod q)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a 0 ∉ Auxiliary.integerWindow q (3 * H * w))
    (G : (Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q))
    {p : Fin 3 → (Fin 3 → ZMod q)}
    (hp : ∀ i, p i ∈ transformed S a G) (hinj : Function.Injective p)
    {x : Fin 3 → ℤ} (hshort : ∀ i, |x i| ≤ (H : ℤ))
    (hHq : H < q) (hne : x ≠ 0) :
    (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  by_cases hsum : ∑ i, x i = 0
  · exact short_sum_zero_relation_excluded hS a G hp hinj hsum hshort hHq hne
  · exact short_nonzero_sum_relation_excluded hbox a ha G hp hsum hshort

theorem transformed_properties
    {q H w : ℕ} [Fact q.Prime] (hH : 1 ≤ H) (hHq : H < q)
    {S : Finset (Fin 3 → ZMod q)}
    (hS : AuxiliaryCap.IsCap (S : Set (Fin 3 → ZMod q)))
    (hbox : ∀ v ∈ S, (v 0).val < w)
    (a : Fin 3 → ZMod q)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a 0 ∉ Auxiliary.integerWindow q (3 * H * w))
    (G : (Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q)) :
    (transformed S a G).card = S.card ∧
      (0 : Fin 3 → ZMod q) ∉ transformed S a G ∧
      AuxiliaryCap.IsCap (transformed S a G : Set (Fin 3 → ZMod q)) ∧
      ∀ p : Fin 3 → (Fin 3 → ZMod q),
        (∀ i, p i ∈ transformed S a G) → Function.Injective p →
        ∀ x : Fin 3 → ℤ, (∀ i, |x i| ≤ (H : ℤ)) → x ≠ 0 →
          (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  refine ⟨card_transformed S a G, zero_not_mem_of_allowed hH hbox a ha G,
    isCap_transformed hS a G, ?_⟩
  intro p hp hinj x hx hne
  exact short_relation_excluded hS hbox a ha G hp hinj hx hHq hne

theorem exists_set_excluding_short_relations
    {q H w : ℕ} [Fact q.Prime] (hH : 1 ≤ H)
    (hq : 2000 * H ^ 2 ≤ q) (hw : 1000 * H ^ 2 * w ≤ q)
    {S : Finset (Fin 3 → ZMod q)}
    (hS : AuxiliaryCap.IsCap (S : Set (Fin 3 → ZMod q)))
    (hbox : ∀ v ∈ S, (v 0).val < w) :
    ∃ V : Finset (Fin 3 → ZMod q), V.card = S.card ∧
      (0 : Fin 3 → ZMod q) ∉ V ∧
      AuxiliaryCap.IsCap (V : Set (Fin 3 → ZMod q)) ∧
      ∀ p : Fin 3 → (Fin 3 → ZMod q),
        (∀ i, p i ∈ V) → Function.Injective p →
        ∀ x : Fin 3 → ℤ, (∀ i, |x i| ≤ (H : ℤ)) → x ≠ 0 →
          (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  obtain ⟨a₀, ha₀⟩ := Auxiliary.exists_auxiliary_allowed_shift q H w hH hq hw
  let a : Fin 3 → ZMod q := ![a₀, 0, 0]
  let G := LinearEquiv.refl (ZMod q) (Fin 3 → ZMod q)
  refine ⟨transformed S a G, transformed_properties hH ?_ hS hbox a ?_ G⟩
  · have h := Auxiliary.auxiliary_multiplier_range q H hH hq
    omega
  · simpa only [a, Matrix.cons_val_zero] using ha₀

theorem le_twice_mul_div {q d : ℕ} (hd : 0 < d) (hdq : d ≤ q) :
    q ≤ 2 * d * (q / d) := by
  have hquot : 1 ≤ q / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hdq)
  have hrem := Nat.mod_lt q hd
  have hsplit := Nat.mod_add_div q d
  have hprod : d ≤ d * (q / d) := by
    simpa using Nat.mul_le_mul_left d hquot
  nlinarith

theorem exists_large_auxiliary_set
    {q H : ℕ} [Fact q.Prime] (hH : 1 ≤ H) (hq : 2000 * H ^ 2 ≤ q) :
    ∃ V : Finset (Fin 3 → ZMod q),
      q ^ 2 ≤ 2000 ^ 3 * H ^ 6 * V.card ∧
      (0 : Fin 3 → ZMod q) ∉ V ∧
      AuxiliaryCap.IsCap (V : Set (Fin 3 → ZMod q)) ∧
      ∀ p : Fin 3 → (Fin 3 → ZMod q),
        (∀ i, p i ∈ V) → Function.Injective p →
        ∀ x : Fin 3 → ℤ, (∀ i, |x i| ≤ (H : ℤ)) → x ≠ 0 →
          (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  let w := q / (1000 * H ^ 2)
  have hHsq : 1 ≤ H ^ 2 := by nlinarith
  have hd : 0 < 1000 * H ^ 2 := by positivity
  have hdq : 1000 * H ^ 2 ≤ q := by omega
  have hq2 : q ≠ 2 := by omega
  have hwq : w ≤ q := Nat.div_le_self _ _
  obtain ⟨S, hbox, hsize, hcap⟩ := AuxiliaryCap.exists_cap_in_residueBox hq2 hwq
  have hw : 1000 * H ^ 2 * w ≤ q := Nat.mul_div_le _ _
  obtain ⟨V, hcard, hzero, hVcap, hrel⟩ :=
    exists_set_excluding_short_relations hH hq hw hcap (fun v hv => hbox v hv 0)
  refine ⟨V, ?_, hzero, hVcap, hrel⟩
  rw [hcard]
  have hfloor : q ≤ 2000 * H ^ 2 * w := by
    calc
      q ≤ 2 * (1000 * H ^ 2) * w := le_twice_mul_div hd hdq
      _ = 2000 * H ^ 2 * w := by ring
  have hcube : q ^ 3 ≤ (2000 * H ^ 2 * w) ^ 3 := by gcongr
  have hmul : q * q ^ 2 ≤ q * (2000 ^ 3 * H ^ 6 * S.card) := by
    calc
      q * q ^ 2 = q ^ 3 := by ring
      _ ≤ (2000 * H ^ 2 * w) ^ 3 := hcube
      _ = (2000 ^ 3 * H ^ 6) * w ^ 3 := by ring
      _ ≤ (2000 ^ 3 * H ^ 6) * (q * S.card) := Nat.mul_le_mul_left _ hsize
      _ = q * (2000 ^ 3 * H ^ 6 * S.card) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Fact.out : q.Prime).pos

theorem exists_large_auxiliary_set_real
    {q H : ℕ} [Fact q.Prime] (hH : 1 ≤ H) (hq : 2000 * H ^ 2 ≤ q) :
    ∃ V : Finset (Fin 3 → ZMod q),
      (q : ℝ) ^ 2 / (2000 ^ 3 * (H : ℝ) ^ 6) ≤ V.card ∧ V.Nonempty ∧
      (0 : Fin 3 → ZMod q) ∉ V ∧
      AuxiliaryCap.IsCap (V : Set (Fin 3 → ZMod q)) ∧
      ∀ p : Fin 3 → (Fin 3 → ZMod q),
        (∀ i, p i ∈ V) → Function.Injective p →
        ∀ x : Fin 3 → ℤ, (∀ i, |x i| ≤ (H : ℤ)) → x ≠ 0 →
          (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  obtain ⟨V, hsize, hzero, hcap, hrel⟩ := exists_large_auxiliary_set hH hq
  have hHp : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hsizeR : (q : ℝ) ^ 2 ≤ (2000 ^ 3 * (H : ℝ) ^ 6) * V.card := by
    exact_mod_cast hsize
  have hVpos : 0 < V.card := by
    by_contra hnot
    have hv : V.card = 0 := by omega
    have hqp : 0 < q ^ 2 := pow_pos (Fact.out : q.Prime).pos 2
    simp only [hv, mul_zero] at hsize
    omega
  refine ⟨V, ?_, Finset.card_pos.mp hVpos, hzero, hcap, hrel⟩
  exact (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hsizeR)

end Problem355.AuxiliarySet

end OAI

-- OAI.Geometry.HeilbronnTriangle.AuxiliarySamplingLaw
namespace OAI


noncomputable section

namespace Problem355.AuxiliarySampling

open scoped BigOperators

structure Law (q H : ℕ) [Fact q.Prime] where
  Outcome : Type
  outcomeFintype : Fintype Outcome
  weight : Outcome → ℝ
  sets : Outcome → Finset (Fin 3 → ZMod q)
  size : ℕ
  size_pos : 0 < size
  weight_nonneg : ∀ ω, 0 ≤ weight ω
  weight_sum : @Finset.sum Outcome ℝ _ (@Finset.univ Outcome outcomeFintype) weight = 1
  sets_card : ∀ ω, (sets ω).card = size
  size_lower : q ^ 2 ≤ 2000 ^ 3 * H ^ 6 * size
  zero_not_mem : ∀ ω, (0 : Fin 3 → ZMod q) ∉ sets ω
  isCap : ∀ ω, AuxiliaryCap.IsCap (sets ω : Set (Fin 3 → ZMod q))
  short_relation : ∀ ω (p : Fin 3 → (Fin 3 → ZMod q)),
    (∀ i, p i ∈ sets ω) → Function.Injective p →
    ∀ x : Fin 3 → ℤ, (∀ i, |x i| ≤ (H : ℤ)) → x ≠ 0 →
      (∑ i, (x i : ZMod q) • p i) ≠ 0
  weight_le_eight : ∀ p : Fin 3 → (Fin 3 → ZMod q),
    AffineIndependent (ZMod q) p →
    @LiftingProbability.auxiliaryWeight Outcome (Fin 3 → ZMod q) outcomeFintype
      q size weight sets p ≤ 8
  weight_le_four : ∀ (p : Fin 3 → (Fin 3 → ZMod q)) (i j : Fin 3), p i ≠ p j →
    @LiftingProbability.auxiliaryWeight Outcome (Fin 3 → ZMod q) outcomeFintype
      q size weight sets p ≤ 4 * ((q : ℝ) ^ 3 / size)
  weight_le_two : ∀ p : Fin 3 → (Fin 3 → ZMod q),
    @LiftingProbability.auxiliaryWeight Outcome (Fin 3 → ZMod q) outcomeFintype
      q size weight sets p ≤ 2 * ((q : ℝ) ^ 3 / size) ^ 2

attribute [instance] Law.outcomeFintype

private theorem affine_apply_inputShift {q : ℕ} [Fact q.Prime]
    (e : (Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q))
    (x : Fin 3 → ZMod q) :
    e x = (AffineTripleOrbit.inputShiftEquiv e).1
      ((AffineTripleOrbit.inputShiftEquiv e).2 + x) := by
  have h := congrArg
    (fun f : (Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q) => f x)
    (AffineTripleOrbit.inputShiftEquiv.symm_apply_apply e)
  exact h.symm.trans (AffineTripleOrbit.inputShiftEquiv_symm_apply
    (AffineTripleOrbit.inputShiftEquiv e).1 (AffineTripleOrbit.inputShiftEquiv e).2 x)

theorem nonempty_law_of_cap {q H w : ℕ} [Fact q.Prime]
    (hH : 1 ≤ H) (hHq : H < q)
    (S : Finset (Fin 3 → ZMod q)) (hS : S.Nonempty)
    (hcap : AuxiliaryCap.IsCap (S : Set (Fin 3 → ZMod q)))
    (hbox : ∀ v ∈ S, (v 0).val < w)
    (hsize : q ^ 2 ≤ 2000 ^ 3 * H ^ 6 * S.card)
    (A : Finset (Fin 3 → ZMod q)) (hA : q ^ 3 ≤ 2 * A.card)
    (hallowed : ∀ a ∈ A, ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a 0 ∉ Auxiliary.integerWindow q (3 * H * w)) :
    Nonempty (Law q H) := by
  classical
  let Aff := (Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q)
  let : Finite Aff := Finite.of_injective
    (fun e : Aff => (e : (Fin 3 → ZMod q) → (Fin 3 → ZMod q)))
    DFunLike.coe_injective
  let : Fintype Aff := Fintype.ofFinite Aff
  let T : Finset Aff := AuxiliaryWeights.affineMapsWithInputShift A
  have hA' : Fintype.card (Fin 3 → ZMod q) ≤ 2 * A.card := by
    simpa using hA
  have hT : T.Nonempty := AuxiliaryWeights.affineMapsWithInputShift_nonempty A hA'
  have hTsize : Fintype.card Aff ≤ 2 * T.card :=
    AuxiliaryWeights.affineMapsWithInputShift_halfDensity A hA'
  let μ : T → ℝ := fun _ => (T.card : ℝ)⁻¹
  let V : T → Finset (Fin 3 → ZMod q) := fun e => S.image e.1
  have hV (e : T) : V e = AuxiliarySet.transformed S
      (AffineTripleOrbit.inputShiftEquiv e.1).2
      (AffineTripleOrbit.inputShiftEquiv e.1).1 := by
    ext y
    simp only [V, Finset.mem_image, AuxiliarySet.mem_transformed]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (affine_apply_inputShift e.1 x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, affine_apply_inputShift e.1 x⟩
  have hall (e : T) : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * (AffineTripleOrbit.inputShiftEquiv e.1).2 0 ∉
        Auxiliary.integerWindow q (3 * H * w) := by
    apply hallowed
    exact (Finset.mem_filter.mp e.2).2
  have hprops (e : T) := AuxiliarySet.transformed_properties hH hHq hcap hbox
    (AffineTripleOrbit.inputShiftEquiv e.1).2 (hall e)
    (AffineTripleOrbit.inputShiftEquiv e.1).1
  have hW (p : Fin 3 → (Fin 3 → ZMod q)) :
      LiftingProbability.auxiliaryWeight q S.card μ V p =
        AuxiliaryWeights.affineInclusionWeight S T p := by
    rw [AuxiliaryWeights.affineInclusionWeight_eq_uniform_sum]
    simp only [LiftingProbability.auxiliaryWeight, LiftingProbability.inclusionMass,
      ZMod.card]
    congr 1
    apply Finset.sum_congr rfl
    intro e he
    simp only [LiftingProbability.TripleIn, μ, V, Finset.mem_image]
    split_ifs <;> simp_all
  refine ⟨{
    Outcome := T
    outcomeFintype := inferInstance
    weight := μ
    sets := V
    size := S.card
    size_pos := hS.card_pos
    weight_nonneg := ?_
    weight_sum := ?_
    sets_card := ?_
    size_lower := hsize
    zero_not_mem := ?_
    isCap := ?_
    short_relation := ?_
    weight_le_eight := ?_
    weight_le_four := ?_
    weight_le_two := ?_ }⟩
  · intro e
    dsimp [μ]
    positivity
  · simp only [μ, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hT.card_pos.ne')
  · intro e
    rw [hV]
    exact (hprops e).1
  · intro e
    rw [hV]
    exact (hprops e).2.1
  · intro e
    rw [hV]
    exact (hprops e).2.2.1
  · intro e p hp hinj x hx hne
    exact (hprops e).2.2.2 p (fun i => hV e ▸ hp i) hinj x hx hne
  · intro p hp
    rw [hW]
    exact AuxiliaryWeights.affineInclusionWeight_le_eight S hS T hT hTsize p hp
  · intro p i j hp
    rw [hW]
    simpa only [ZMod.card] using
      AuxiliaryWeights.affineInclusionWeight_le_four_of_ne S hS T hT hTsize p i j hp
  · intro p
    rw [hW]
    simpa only [ZMod.card] using
      AuxiliaryWeights.affineInclusionWeight_le_two S hS T hT hTsize p

theorem nonempty_law {q H : ℕ} [Fact q.Prime]
    (hH : 1 ≤ H) (hq : 2000 * H ^ 2 ≤ q) : Nonempty (Law q H) := by
  classical
  let w := q / (1000 * H ^ 2)
  have hd : 0 < 1000 * H ^ 2 := by positivity
  have hdq : 1000 * H ^ 2 ≤ q := by omega
  have hwq : w ≤ q := Nat.div_le_self _ _
  have hq2 : q ≠ 2 := by
    have hHsq : 1 ≤ H ^ 2 := by nlinarith
    omega
  obtain ⟨S, hbox, hsize, hcap⟩ := AuxiliaryCap.exists_cap_in_residueBox hq2 hwq
  have hfloor : q ≤ 2000 * H ^ 2 * w := by
    calc
      q ≤ 2 * (1000 * H ^ 2) * w := AuxiliarySet.le_twice_mul_div hd hdq
      _ = 2000 * H ^ 2 * w := by ring
  have hc : q ^ 2 ≤ 2000 ^ 3 * H ^ 6 * S.card := by
    have hcube : q ^ 3 ≤ (2000 * H ^ 2 * w) ^ 3 := by gcongr
    have hm : q * q ^ 2 ≤ q * (2000 ^ 3 * H ^ 6 * S.card) := by
      calc
        q * q ^ 2 = q ^ 3 := by ring
        _ ≤ (2000 * H ^ 2 * w) ^ 3 := hcube
        _ = (2000 ^ 3 * H ^ 6) * w ^ 3 := by ring
        _ ≤ (2000 ^ 3 * H ^ 6) * (q * S.card) := Nat.mul_le_mul_left _ hsize
        _ = q * (2000 ^ 3 * H ^ 6 * S.card) := by ring
    exact Nat.le_of_mul_le_mul_left hm (Fact.out : q.Prime).pos
  have hS : S.Nonempty := by
    apply Finset.card_pos.mp
    by_contra hn
    have hz : S.card = 0 := by omega
    have hp : 0 < q ^ 2 := pow_pos (Fact.out : q.Prime).pos 2
    simp only [hz, mul_zero] at hc
    omega
  let A := Auxiliary.vectorShifts (Auxiliary.allowedShifts
    (Auxiliary.positiveMultipliers q H) (Auxiliary.integerWindow q (3 * H * w)))
  have hw : 1000 * H ^ 2 * w ≤ q := Nat.mul_div_le _ _
  have hA : q ^ 3 ≤ 2 * A.card :=
    (Auxiliary.auxiliary_allowed_vector_card_gt_half q H w hH hq hw).le
  have hmult : 3 * H < q := Auxiliary.auxiliary_multiplier_range q H hH hq
  apply nonempty_law_of_cap hH (by omega) S hS hcap (fun v hv => hbox v hv 0) hc A hA
  intro a ha n hn hnH
  have ha' := (Auxiliary.mem_vectorShifts_iff _ a).mp ha
  have ha'' := (Auxiliary.mem_allowedShifts_iff _ _
    (Auxiliary.positiveMultipliers_ne_zero q H hmult) (a 0)).mp ha'
  apply ha''
  exact Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn, hnH⟩, rfl⟩

end Problem355.AuxiliarySampling

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.NonzeroAuxiliaryCount
namespace OAI


noncomputable section
namespace Problem355.NonzeroAuxiliaryCount

open NonzeroWeightedCount
open scoped BigOperators

def countConstant : ℝ := 8 * boxConstant

lemma countConstant_pos : 0 < countConstant := mul_pos (by norm_num) boxConstant_pos

theorem weighted_orbit_count
    {B k q : ℕ} (hB : 0 < B) [Fact q.Prime]
    [Fintype ((Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q))]
    (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))) (d : PrimePowerData B k C)
    (U : Finset (Fin 3 → ZMod q)) (hU : U.Nonempty)
    (T : Finset ((Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q)))
    (hT : T.Nonempty)
    (hsize : Fintype.card ((Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q)) ≤
      2 * T.card)
    (N : ℝ) (hN : 1 ≤ N) (S : Finset IntMatrix)
    (horbit : ∀ A ∈ S, A.map (Int.castRingHom (ZMod (B ^ k))) ∈
      Section04Orbit.slOrbit C)
    (hbox : ∀ A ∈ S, ∀ j, Homogeneous.InBox N (fun i => (A i j : ℝ)))
    (t : ℤ) (ht : t ≠ 0) (htq : |t| < (q : ℤ)) (hdet : ∀ A ∈ S, A.det = t) :
    (∑ A ∈ S, AuxiliaryWeights.affineInclusionWeight U T
      (fun j i => (A i j : ZMod q))) ≤
        countConstant * Real.log (2 * N) ^ 2 * N ^ 6 /
          ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2 := by
  apply NonzeroWeightedCount.weighted_orbit_count B k d.b d.e hB d.b_le_k d.e_le_k
    d.b_le_e C d.left d.right _ N hN S horbit hbox t ht hdet _ 8 (by norm_num)
  · intro A hA
    exact SmallDeterminantWeight.weight_le_eight U hU T hT hsize A
      (by simpa only [hdet A hA] using ht) (by simpa only [hdet A hA] using htq)
  · simpa only [DiagonalStabilizer.diagonal3, Nat.cast_pow] using d.diagonalization

theorem weighted_law_count
    {B k q H : ℕ} (hB : 0 < B) [Fact q.Prime]
    (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))) (d : PrimePowerData B k C)
    (aux : AuxiliarySampling.Law q H)
    (N : ℝ) (hN : 1 ≤ N) (S : Finset IntMatrix)
    (horbit : ∀ A ∈ S, A.map (Int.castRingHom (ZMod (B ^ k))) ∈
      Section04Orbit.slOrbit C)
    (hbox : ∀ A ∈ S, ∀ j, Homogeneous.InBox N (fun i => (A i j : ℝ)))
    (t : ℤ) (ht : t ≠ 0) (htq : |t| < (q : ℤ)) (hdet : ∀ A ∈ S, A.det = t) :
    (∑ A ∈ S, LiftingProbability.auxiliaryWeight q aux.size aux.weight aux.sets
      (fun j i => (A i j : ZMod q))) ≤
        countConstant * Real.log (2 * N) ^ 2 * N ^ 6 /
          ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2 := by
  apply NonzeroWeightedCount.weighted_orbit_count B k d.b d.e hB d.b_le_k d.e_le_k
    d.b_le_e C d.left d.right _ N hN S horbit hbox t ht hdet _ 8 (by norm_num)
  · intro A hA
    apply aux.weight_le_eight
    exact SmallDeterminantWeight.affineIndependent_columns A
      (by simpa only [hdet A hA] using ht) (by simpa only [hdet A hA] using htq)
  · simpa only [DiagonalStabilizer.diagonal3, Nat.cast_pow] using d.diagonalization

end Problem355.NonzeroAuxiliaryCount

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.WeightedNormalReduction
namespace OAI


namespace Problem355.PrimitiveNormal

open Matrix
open scoped Matrix BigOperators

noncomputable def normalBox (X : ℤ) : Finset Vector := by
  classical
  exact (Finset.Icc (fun _ => -(2 * X ^ 2)) (fun _ => 2 * X ^ 2)).filter
    (fun w => IsPrimitive w ∧ ∀ i, w i ≠ 0)

lemma mem_normalBox (X : ℤ) (w : Vector) : w ∈ normalBox X ↔
    IsPrimitive w ∧ (∀ i, w i ≠ 0) ∧ (∀ i, |w i| ≤ 2 * X ^ 2) := by
  simp only [normalBox, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hp, hn⟩
    exact ⟨hp, hn, fun i => abs_le.mpr ⟨hlo i, hhi i⟩⟩
  · rintro ⟨hp, hn, hb⟩
    exact ⟨⟨fun i => (abs_le.mp (hb i)).1, fun i => (abs_le.mp (hb i)).2⟩, hp, hn⟩

lemma normalBox_norm_bounds {X : ℤ} {w : Vector} (hw : w ∈ normalBox X) :
    1 ≤ ‖toEuclidean w‖ ∧ ‖toEuclidean w‖ ≤ 6 * (X : ℝ) ^ 2 := by
  obtain ⟨hp, _, hb⟩ := (mem_normalBox X w).mp hw
  refine ⟨one_le_norm_of_ne_zero w hp.ne_zero, ?_⟩
  have h := norm_le_three_mul_of_coordinate_bound w (2 * (X : ℝ) ^ 2)
    (by positivity) (fun i => by exact_mod_cast hb i)
  nlinarith

lemma exists_normalBox_kernel (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hdet : A.det = 0) (hheight : ∀ i, A 2 i ≠ 0)
    (hproj : ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (X : ℤ) (hX : 0 ≤ X) (hbound : ∀ i j, |A i j| ≤ X) :
    ∃ w ∈ normalBox X, A *ᵥ w = 0 := by
  obtain ⟨w, hp, hk, hn, hb⟩ :=
    exists_primitive_right_null_of_projections A hdet hheight hproj X hX hbound
  exact ⟨w, (mem_normalBox X w).mpr ⟨hp, hn, hb⟩, hk⟩

theorem weighted_count_le_sum_normal_fibers
    (S : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (W : Matrix (Fin 3) (Fin 3) ℤ → ℝ) (hW : ∀ A ∈ S, 0 ≤ W A)
    (hdet : ∀ A ∈ S, A.det = 0) (hheight : ∀ A ∈ S, ∀ i, A 2 i ≠ 0)
    (hproj : ∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (X : ℤ) (hX : 0 ≤ X) (hbound : ∀ A ∈ S, ∀ i j, |A i j| ≤ X) :
    (∑ A ∈ S, W A) ≤
      ∑ w ∈ normalBox X, ∑ A ∈ S.filter (fun A => A *ᵥ w = 0), W A := by
  classical
  calc
    (∑ A ∈ S, W A) ≤ ∑ A ∈ S, ∑ w ∈ normalBox X,
        if A *ᵥ w = 0 then W A else 0 := by
      apply Finset.sum_le_sum
      intro A hA
      obtain ⟨w, hw, hk⟩ := exists_normalBox_kernel A (hdet A hA) (hheight A hA)
        (hproj A hA) X hX (hbound A hA)
      have hs := Finset.single_le_sum (s := normalBox X)
        (f := fun w => if A *ᵥ w = 0 then W A else 0)
        (fun x hx => by split_ifs <;> first | exact hW A hA | rfl) hw
      simpa [hk] using hs
    _ = ∑ w ∈ normalBox X, ∑ A ∈ S.filter (fun A => A *ᵥ w = 0), W A := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w hw
      rw [Finset.sum_filter]

end Problem355.PrimitiveNormal

end OAI

-- OAI.Geometry.HeilbronnTriangle.ZeroNormalDyadic
namespace OAI


namespace Problem355.PrimitiveNormal

open Matrix
open scoped Matrix BigOperators

theorem weighted_count_le_of_normal_shell_bound
    (S : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (W : Matrix (Fin 3) (Fin 3) ℤ → ℝ) (hW : ∀ A ∈ S, 0 ≤ W A)
    (hdet : ∀ A ∈ S, A.det = 0) (hheight : ∀ A ∈ S, ∀ i, A 2 i ≠ 0)
    (hproj : ∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (X : ℤ) (hX : 1 ≤ X) (hbound : ∀ A ∈ S, ∀ i j, |A i j| ≤ X)
    {K : ℝ} (hK : 0 ≤ K)
    (hshell : ∀ i : ℕ,
      ∑ w ∈ (normalBox X).filter (fun w =>
        (2 : ℝ) ^ i ≤ ‖toEuclidean w‖ ∧ ‖toEuclidean w‖ < 2 ^ (i + 1)),
        ∑ A ∈ S.filter (fun A => A *ᵥ w = 0), W A ≤ K) :
    ∑ A ∈ S, W A ≤ K * (Real.log (12 * (X : ℝ) ^ 2) / Real.log 2) := by
  classical
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hR : (1 : ℝ) ≤ 6 * (X : ℝ) ^ 2 := by nlinarith
  have hagg := Anisotropic.sum_le_of_single_dyadic_shell_estimates
    (normalBox X) (fun w => ‖toEuclidean w‖)
    (fun w => ∑ A ∈ S.filter (fun A => A *ᵥ w = 0), W A)
    hR hK
    (fun w _ => Finset.sum_nonneg (fun A hA => hW A (Finset.mem_filter.mp hA).1))
    (fun w hw => normalBox_norm_bounds hw) hshell
  have hcover := weighted_count_le_sum_normal_fibers S W hW hdet hheight hproj
    X (by omega) hbound
  simpa only [show (2 : ℝ) * (6 * (X : ℝ) ^ 2) = 12 * (X : ℝ) ^ 2 by ring] using
    hcover.trans hagg

lemma normal_range_log_le {X : ℝ} (hX : 1 ≤ X) :
    Real.log (12 * X ^ 2) / Real.log 2 ≤
      4 * (Real.log (2 * X) / Real.log 2) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hpos : 0 < 12 * X ^ 2 := by positivity
  have hsq : 1 ≤ X ^ 2 := by nlinarith
  have hfour : 12 * X ^ 2 ≤ (2 * X) ^ 4 := by
    nlinarith [sq_nonneg (X ^ 2 - 1)]
  have hlog := Real.log_le_log hpos hfour
  rw [Real.log_pow] at hlog
  have hquot := div_le_div_of_nonneg_right hlog hlog2.le
  simpa [mul_div_assoc] using hquot

theorem weighted_count_le_log_of_normal_shell_bound
    (S : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (W : Matrix (Fin 3) (Fin 3) ℤ → ℝ) (hW : ∀ A ∈ S, 0 ≤ W A)
    (hdet : ∀ A ∈ S, A.det = 0) (hheight : ∀ A ∈ S, ∀ i, A 2 i ≠ 0)
    (hproj : ∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (X : ℤ) (hX : 1 ≤ X) (hbound : ∀ A ∈ S, ∀ i j, |A i j| ≤ X)
    {K : ℝ} (hK : 0 ≤ K)
    (hshell : ∀ i : ℕ,
      ∑ w ∈ (normalBox X).filter (fun w =>
        (2 : ℝ) ^ i ≤ ‖toEuclidean w‖ ∧ ‖toEuclidean w‖ < 2 ^ (i + 1)),
        ∑ A ∈ S.filter (fun A => A *ᵥ w = 0), W A ≤ K) :
    ∑ A ∈ S, W A ≤ 4 * K * (Real.log (2 * (X : ℝ)) / Real.log 2) := by
  have h := weighted_count_le_of_normal_shell_bound S W hW hdet hheight hproj
    X hX hbound hK hshell
  have hxR : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hmul := mul_le_mul_of_nonneg_left (normal_range_log_le hxR) hK
  calc
    _ ≤ K * (Real.log (12 * (X : ℝ) ^ 2) / Real.log 2) := h
    _ ≤ K * (4 * (Real.log (2 * (X : ℝ)) / Real.log 2)) := hmul
    _ = _ := by ring

end Problem355.PrimitiveNormal

end OAI

-- OAI.Geometry.HeilbronnTriangle.ZeroCountNormalization
namespace OAI


noncomputable section
namespace Problem355.ZeroCountNormalization

open Matrix
open scoped BigOperators Matrix

attribute [local instance] Classical.propDecidable

theorem log_four_mul_le_two_log_two_mul {N : ℝ} (hN : 1 ≤ N) :
    Real.log (4 * N) ≤ 2 * Real.log (2 * N) := by
  have hpos : 0 < 4 * N := by positivity
  have hscale : 4 * N ≤ (2 * N) ^ 2 := by nlinarith
  have h := Real.log_le_log hpos hscale
  simpa only [Real.log_pow, Nat.cast_ofNat] using h

theorem normal_log_le_squared_log {N : ℝ} (hN : 1 ≤ N) :
    Real.log (4 * N) / Real.log 2 ≤
      (2 / (Real.log 2) ^ 2) * (Real.log (2 * N)) ^ 2 := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlower : Real.log (2 : ℝ) ≤ Real.log (2 * N) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hratio : 1 ≤ Real.log (2 * N) / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr (by simpa using hlower)
  calc
    Real.log (4 * N) / Real.log 2 ≤
        (2 * Real.log (2 * N)) / Real.log 2 :=
      div_le_div_of_nonneg_right (log_four_mul_le_two_log_two_mul hN) hlog2.le
    _ = 2 * (Real.log (2 * N) / Real.log 2) := by ring
    _ ≤ 2 * (Real.log (2 * N) / Real.log 2) ^ 2 := by nlinarith
    _ = (2 / (Real.log 2) ^ 2) * (Real.log (2 * N)) ^ 2 := by ring

theorem count_le_squared_log_of_one_log {mass C N I : ℝ}
    (hN : 1 ≤ N) (hC : 0 ≤ C)
    (hcount : mass ≤ 4 * (C * N ^ 6 / I ^ 2) *
      (Real.log (4 * N) / Real.log 2)) :
    mass ≤ (8 * C / (Real.log 2) ^ 2) *
      (Real.log (2 * N)) ^ 2 * N ^ 6 / I ^ 2 := by
  calc
    mass ≤ 4 * (C * N ^ 6 / I ^ 2) *
        (Real.log (4 * N) / Real.log 2) := hcount
    _ ≤ 4 * (C * N ^ 6 / I ^ 2) *
        ((2 / (Real.log 2) ^ 2) * (Real.log (2 * N)) ^ 2) :=
      mul_le_mul_of_nonneg_left (normal_log_le_squared_log hN) (by positivity)
    _ = _ := by ring

theorem weighted_count_le_squared_log_of_normal_shell_bound
    (S : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (W : Matrix (Fin 3) (Fin 3) ℤ → ℝ) (hW : ∀ A ∈ S, 0 ≤ W A)
    (hdet : ∀ A ∈ S, A.det = 0) (hheight : ∀ A ∈ S, ∀ i, A 2 i ≠ 0)
    (hproj : ∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (N : ℕ) (hN : 1 ≤ N)
    (hbound : ∀ A ∈ S, ∀ i j, |A i j| ≤ 2 * (N : ℤ))
    (C I : ℝ) (hC : 0 ≤ C)
    (hshell : ∀ i : ℕ,
      ∑ w ∈ (PrimitiveNormal.normalBox (2 * (N : ℤ))).filter (fun w =>
        (2 : ℝ) ^ i ≤ ‖PrimitiveNormal.toEuclidean w‖ ∧
          ‖PrimitiveNormal.toEuclidean w‖ < 2 ^ (i + 1)),
        ∑ A ∈ S.filter (fun A => A *ᵥ w = 0), W A ≤ C * (N : ℝ) ^ 6 / I ^ 2) :
    ∑ A ∈ S, W A ≤ (8 * C / (Real.log 2) ^ 2) *
      (Real.log (2 * (N : ℝ))) ^ 2 * (N : ℝ) ^ 6 / I ^ 2 := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  apply count_le_squared_log_of_one_log hNR hC
  have hX : (1 : ℤ) ≤ 2 * (N : ℤ) := by omega
  have h := PrimitiveNormal.weighted_count_le_log_of_normal_shell_bound S W hW
    hdet hheight hproj (2 * (N : ℤ)) hX hbound
    (show 0 ≤ C * (N : ℝ) ^ 6 / I ^ 2 by positivity) hshell
  have harg : (2 : ℝ) * ((2 * (N : ℤ) : ℤ) : ℝ) = 4 * (N : ℝ) := by
    push_cast
    ring
  rw [harg] at h
  exact h

theorem normalization_constant_nonneg {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ 8 * C / (Real.log 2) ^ 2 := by positivity

theorem normalization_constant_pos {C : ℝ} (hC : 0 < C) :
    0 < 8 * C / (Real.log 2) ^ 2 := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  positivity

end Problem355.ZeroCountNormalization

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.LatticeShell
namespace OAI


namespace Problem355.LatticeShell

open Finset

theorem sum_powers_le_twice_last (B : ℝ) (hB : 2 ≤ B)
    (f : ℕ → ℕ) (hf : ∀ j, f j + 1 ≤ f (j + 1)) (e : ℕ) :
    ∑ j ∈ range (e + 1), B ^ f j ≤ 2 * B ^ f e := by
  have hB0 : 0 ≤ B := by linarith
  induction e with
  | zero =>
    simp only [zero_add, sum_range_one]
    linarith [pow_nonneg hB0 (f 0)]
  | succ e ih =>
    rw [sum_range_succ]
    have hstep : 2 * B ^ f e ≤ B ^ f (e + 1) := by
      calc
        2 * B ^ f e ≤ B * B ^ f e :=
          mul_le_mul_of_nonneg_right hB (pow_nonneg hB0 _)
        _ = B ^ (f e + 1) := by rw [pow_succ]; ring
        _ ≤ B ^ f (e + 1) := pow_le_pow_right₀ (by linarith) (hf e)
    linarith

theorem sum_divisor_exponents_le (B : ℝ) (hB : 2 ≤ B)
    (b e : ℕ) (hbe : b ≤ e) :
    ∑ j ∈ range (e + 1), B ^ (2 * j - (j - b)) ≤ 2 * B ^ (b + e) := by
  have hstep : ∀ j : ℕ,
      (2 * j - (j - b)) + 1 ≤ 2 * (j + 1) - (j + 1 - b) := by
    intro j
    omega
  have hlast : 2 * e - (e - b) = b + e := by omega
  simpa only [hlast] using
    sum_powers_le_twice_last B hB (fun j => 2 * j - (j - b)) hstep e

theorem card_box_residue_le {d : ℕ} (s : Finset (Fin d → ℤ))
    (lo hi q : ℤ) (hq : 0 < q) (r : Fin d → ℤ)
    (hbox : ∀ x ∈ s, ∀ i, lo ≤ x i ∧ x i ≤ hi)
    (hres : ∀ x ∈ s, ∀ i, x i % q = r i) :
    s.card ≤ (hi / q + 1 - lo / q).toNat ^ d := by
  classical
  let F : ↥s → (Fin d → ↥(Icc (lo / q) (hi / q))) := fun x i =>
    ⟨x.val i / q, mem_Icc.mpr
      ⟨Int.ediv_le_ediv hq (hbox x.val x.property i).1,
       Int.ediv_le_ediv hq (hbox x.val x.property i).2⟩⟩
  have hF : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    funext i
    have hdiv : x.val i / q = y.val i / q :=
      congrArg Subtype.val (congrFun hxy i)
    calc
      x.val i = x.val i % q + q * (x.val i / q) :=
        (Int.emod_add_mul_ediv _ _).symm
      _ = y.val i % q + q * (y.val i / q) := by
        rw [hdiv, hres x.val x.property i, hres y.val y.property i]
      _ = y.val i := Int.emod_add_mul_ediv _ _
  have hc := Fintype.card_le_of_injective F hF
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
    Int.card_Icc] using hc

theorem symmetric_quotient_length_le (R q : ℕ) (hq : 0 < q) :
    ((R : ℤ) / q + 1 - (-(R : ℤ)) / q).toNat ≤ 2 * (R / q) + 2 := by
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  apply Int.toNat_le.mpr
  rw [Int.neg_ediv]
  have hs : (q : ℤ).sign = 1 := Int.sign_eq_one_of_pos hqz
  rw [hs]
  push_cast
  rw [← Int.natCast_ediv]
  split_ifs <;> omega

theorem card_symmetric_box_residue_le {d : ℕ} (s : Finset (Fin d → ℤ))
    (R q : ℕ) (hq : 0 < q) (r : Fin d → ℤ)
    (hbox : ∀ x ∈ s, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hres : ∀ x ∈ s, ∀ i, x i % (q : ℤ) = r i) :
    s.card ≤ (2 * (R / q) + 2) ^ d := by
  calc
    s.card ≤ ((R : ℤ) / q + 1 - (-(R : ℤ)) / q).toNat ^ d :=
      card_box_residue_le s (-(R : ℤ)) R q (by exact_mod_cast hq) r hbox hres
    _ ≤ (2 * (R / q) + 2) ^ d :=
      Nat.pow_le_pow_left (symmetric_quotient_length_le R q hq) d

theorem card_symmetric_box_zmod_residue_le {d : ℕ}
    (s : Finset (Fin d → ℤ)) (R q : ℕ) (hq : 0 < q)
    (r : Fin d → ZMod q)
    (hbox : ∀ x ∈ s, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hres : ∀ x ∈ s, ∀ i, (x i : ZMod q) = r i) :
    s.card ≤ (2 * (R / q) + 2) ^ d := by
  let : NeZero q := ⟨by omega⟩
  apply card_symmetric_box_residue_le s R q hq (fun i => ((r i).val : ℤ)) hbox
  intro x hx i
  rw [← ZMod.val_intCast, hres x hx i]

theorem card_symmetric_box_residues_le {d : ℕ}
    (s : Finset (Fin d → ℤ)) (R q : ℕ) (hq : 0 < q)
    (T : Finset (Fin d → ZMod q))
    (hbox : ∀ x ∈ s, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hres : ∀ x ∈ s, (fun i => (x i : ZMod q)) ∈ T) :
    s.card ≤ (2 * (R / q) + 2) ^ d * T.card := by
  classical
  apply card_le_mul_card_image_of_maps_to hres
  intro r hr
  apply card_symmetric_box_zmod_residue_le _ R q hq r
  · intro x hx i
    exact hbox x (mem_filter.mp hx).1 i
  · intro x hx i
    exact congrFun (mem_filter.mp hx).2 i

theorem card_symmetric_box_residues_le_real {d : ℕ}
    (s : Finset (Fin d → ℤ)) (R q : ℕ) (hq : 0 < q) (hqR : q ≤ R)
    (T : Finset (Fin d → ZMod q))
    (hbox : ∀ x ∈ s, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hres : ∀ x ∈ s, (fun i => (x i : ZMod q)) ∈ T) :
    (s.card : ℝ) ≤ (4 * (R : ℝ) / (q : ℝ)) ^ d * (T.card : ℝ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hratio : 1 ≤ (R : ℝ) / (q : ℝ) := by
    apply (le_div_iff₀ hq0).mpr
    simpa using (show (q : ℝ) ≤ R by exact_mod_cast hqR)
  have hdiv : ((R / q : ℕ) : ℝ) ≤ (R : ℝ) / (q : ℝ) := Nat.cast_div_le
  have hfactor : ((2 * (R / q) + 2 : ℕ) : ℝ) ≤ 4 * (R : ℝ) / (q : ℝ) := by
    push_cast
    rw [mul_div_assoc]
    linarith
  have hcount : (s.card : ℝ) ≤
      ((2 * (R / q) + 2 : ℕ) : ℝ) ^ d * (T.card : ℝ) := by
    exact_mod_cast card_symmetric_box_residues_le s R q hq T hbox hres
  exact hcount.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hfactor d) (by positivity))

theorem card_symmetric_box_of_residue_density_le {d : ℕ}
    (s : Finset (Fin d → ℤ)) (R q : ℕ) (hq : 0 < q) (hqR : q ≤ R)
    (T : Finset (Fin d → ZMod q)) (D : ℝ) (hD : 0 < D)
    (hbox : ∀ x ∈ s, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hres : ∀ x ∈ s, (fun i => (x i : ZMod q)) ∈ T)
    (hT : (T.card : ℝ) ≤ (q : ℝ) ^ d / D) :
    (s.card : ℝ) ≤ 4 ^ d * (R : ℝ) ^ d / D := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  calc
    (s.card : ℝ) ≤ (4 * (R : ℝ) / (q : ℝ)) ^ d * (T.card : ℝ) :=
      card_symmetric_box_residues_le_real s R q hq hqR T hbox hres
    _ ≤ (4 * (R : ℝ) / (q : ℝ)) ^ d * ((q : ℝ) ^ d / D) :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    _ = 4 ^ d * (R : ℝ) ^ d / D := by
      rw [div_pow, mul_pow]
      field_simp

end Problem355.LatticeShell

end OAI

-- OAI.Geometry.HeilbronnTriangle.ZeroMomentSum
namespace OAI


noncomputable section

open scoped BigOperators

namespace Problem355.ZeroMoment

theorem geometric_sum_le {B : ℝ} (hB : 2 ≤ B) (e : ℕ) :
    ∑ j ∈ Finset.range (e + 1), B ^ j ≤ 2 * B ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hp : 0 ≤ B ^ e := pow_nonneg (by linarith) _
      nlinarith

theorem diagonal_sum_le {B : ℝ} (hB : 2 ≤ B) (b e : ℕ) :
    ∑ j ∈ Finset.range (e + 1), B ^ (2 * j - (j - b)) ≤
      2 * B ^ (b + e) := by
  have hB1 : 1 ≤ B := by linarith
  calc
    ∑ j ∈ Finset.range (e + 1), B ^ (2 * j - (j - b)) ≤
        ∑ j ∈ Finset.range (e + 1), B ^ (b + j) := by
      apply Finset.sum_le_sum
      intro j hj
      exact pow_le_pow_right₀ hB1 (by omega)
    _ = B ^ b * ∑ j ∈ Finset.range (e + 1), B ^ j := by
      simp_rw [pow_add]
      rw [Finset.mul_sum]
    _ ≤ B ^ b * (2 * B ^ e) :=
      mul_le_mul_of_nonneg_left (geometric_sum_le hB e) (by positivity)
    _ = 2 * B ^ (b + e) := by rw [pow_add]; ring

theorem cubic_moment_of_tail {α : Type*} [DecidableEq α]
    (S : Finset α) (v : α → ℕ) {B A : ℝ} (b e : ℕ)
    (hB : 2 ≤ B) (hA : 0 ≤ A)
    (hv : ∀ x ∈ S, v x ≤ e)
    (htail : ∀ j ≤ e,
      ((S.filter fun x => j ≤ v x).card : ℝ) ≤ A / B ^ (j + (j - b))) :
    ∑ x ∈ S, B ^ (3 * v x) ≤ 2 * A * B ^ (b + e) := by
  have hB0 : 0 < B := by linarith
  have hterm (x : α) (hx : x ∈ S) :
      B ^ (3 * v x) ≤ ∑ j ∈ Finset.range (e + 1),
        if j ≤ v x then B ^ (3 * j) else 0 := by
    have hmem : v x ∈ Finset.range (e + 1) := by
      simpa using Nat.lt_succ_of_le (hv x hx)
    simpa using Finset.single_le_sum
      (f := fun j => if j ≤ v x then B ^ (3 * j) else 0)
      (fun j hj => by split_ifs <;> positivity) hmem
  calc
    ∑ x ∈ S, B ^ (3 * v x) ≤
        ∑ x ∈ S, ∑ j ∈ Finset.range (e + 1),
          if j ≤ v x then B ^ (3 * j) else 0 :=
      Finset.sum_le_sum hterm
    _ = ∑ j ∈ Finset.range (e + 1),
        B ^ (3 * j) * ((S.filter fun x => j ≤ v x).card : ℝ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.sum_filter]
      simp [mul_comm]
    _ ≤ ∑ j ∈ Finset.range (e + 1),
        B ^ (3 * j) * (A / B ^ (j + (j - b))) := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left (htail j (by simpa using hj))
      positivity
    _ = A * ∑ j ∈ Finset.range (e + 1), B ^ (2 * j - (j - b)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have he : 3 * j - (j + (j - b)) = 2 * j - (j - b) := by omega
      rw [← he, pow_sub₀ B hB0.ne' (by omega)]
      simp only [div_eq_mul_inv]
      ring
    _ ≤ A * (2 * B ^ (b + e)) :=
      mul_le_mul_of_nonneg_left (diagonal_sum_le hB b e) hA
    _ = 2 * A * B ^ (b + e) := by ring

end Problem355.ZeroMoment

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.LatticeMoment
namespace OAI


namespace Problem355.LatticeMoment

open Finset

theorem cubic_moment_of_residue_counts
    (S : Finset (Fin 3 → ℤ)) (v : (Fin 3 → ℤ) → ℕ)
    (B R b e : ℕ) (hB : 2 ≤ B) (hR : B ^ e ≤ R)
    (T : ∀ j : ℕ, Finset (Fin 3 → ZMod (B ^ j)))
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hv : ∀ x ∈ S, v x ≤ e)
    (hres : ∀ j ≤ e, ∀ x ∈ S, j ≤ v x →
      (fun i => (x i : ZMod (B ^ j))) ∈ T j)
    (hT : ∀ j ≤ e, ((T j).card : ℝ) ≤
      (B : ℝ) ^ (3 * j) / (B : ℝ) ^ (j + (j - b))) :
    ∑ x ∈ S, (B : ℝ) ^ (3 * v x) ≤
      128 * (R : ℝ) ^ 3 * (B : ℝ) ^ (b + e) := by
  classical
  have hB0 : 0 < B := by omega
  have hBR : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have htail : ∀ j ≤ e,
      ((S.filter fun x => j ≤ v x).card : ℝ) ≤
        (64 * (R : ℝ) ^ 3) / (B : ℝ) ^ (j + (j - b)) := by
    intro j hj
    have hq : 0 < B ^ j := pow_pos hB0 _
    have hqR : B ^ j ≤ R :=
      (Nat.pow_le_pow_right (by omega : 1 ≤ B) hj).trans hR
    have hdensity : ((T j).card : ℝ) ≤
        ((B ^ j : ℕ) : ℝ) ^ 3 / (B : ℝ) ^ (j + (j - b)) := by
      simpa only [Nat.cast_pow, ← pow_mul, Nat.mul_comm j 3] using hT j hj
    have hc := LatticeShell.card_symmetric_box_of_residue_density_le
      (S.filter fun x => j ≤ v x) R (B ^ j) hq hqR (T j)
      ((B : ℝ) ^ (j + (j - b))) (by positivity)
      (fun x hx i => hbox x (mem_filter.mp hx).1 i)
      (fun x hx => hres j hj x (mem_filter.mp hx).1 (mem_filter.mp hx).2)
      hdensity
    norm_num only [show (4 : ℝ) ^ 3 = 64 by norm_num] at hc
    exact hc
  calc
    ∑ x ∈ S, (B : ℝ) ^ (3 * v x) ≤
        2 * (64 * (R : ℝ) ^ 3) * (B : ℝ) ^ (b + e) :=
      ZeroMoment.cubic_moment_of_tail S v b e hBR (by positivity) hv htail
    _ = 128 * (R : ℝ) ^ 3 * (B : ℝ) ^ (b + e) := by ring

theorem cubic_divisor_moment_of_residue_counts
    (S : Finset (Fin 3 → ℤ)) (g : (Fin 3 → ℤ) → ℕ)
    (B R b e : ℕ) (hB : B.Prime) (hR : B ^ e ≤ R)
    (T : ∀ j : ℕ, Finset (Fin 3 → ZMod (B ^ j)))
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hg : ∀ x ∈ S, g x ∣ B ^ e)
    (hres : ∀ j ≤ e, ∀ x ∈ S, B ^ j ∣ g x →
      (fun i => (x i : ZMod (B ^ j))) ∈ T j)
    (hT : ∀ j ≤ e, ((T j).card : ℝ) ≤
      (B : ℝ) ^ (3 * j) / (B : ℝ) ^ (j + (j - b))) :
    ∑ x ∈ S, (g x : ℝ) ^ 3 ≤
      128 * (R : ℝ) ^ 3 * (B : ℝ) ^ (b + e) := by
  classical
  have hex : ∀ x : Fin 3 → ℤ, ∃ a ≤ e, x ∈ S → g x = B ^ a := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨a, ha, hga⟩ := (Nat.dvd_prime_pow hB).mp (hg x hx)
      exact ⟨a, ha, fun _ => hga⟩
    · exact ⟨0, Nat.zero_le _, fun h => (hx h).elim⟩
  choose v hv hgv using hex
  have hm := cubic_moment_of_residue_counts S v B R b e hB.two_le hR T hbox
    (fun x _ => hv x) (fun j hj x hx hjv => hres j hj x hx (by
      rw [hgv x hx]
      exact Nat.pow_dvd_pow B hjv)) hT
  calc
    ∑ x ∈ S, (g x : ℝ) ^ 3 = ∑ x ∈ S, (B : ℝ) ^ (3 * v x) := by
      apply sum_congr rfl
      intro x hx
      rw [hgv x hx, Nat.cast_pow, ← pow_mul, Nat.mul_comm (v x) 3]
    _ ≤ 128 * (R : ℝ) ^ 3 * (B : ℝ) ^ (b + e) := hm

end Problem355.LatticeMoment

end OAI

-- OAI.Geometry.HeilbronnTriangle.DiagonalKernel
namespace OAI


namespace Problem355.DiagonalKernel

open scoped BigOperators Matrix

variable {R ι : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]

abbrev Kernel (A : Matrix ι ι R) := {x : ι → R // A.mulVec x = 0}

def diagonalKernelEquiv (d : ι → R) :
    Kernel (Matrix.diagonal d) ≃ (∀ i, {x : R // d i * x = 0}) where
  toFun x i := ⟨x.1 i, by
    have h := congrFun x.2 i
    simpa only [Matrix.mulVec_diagonal, Pi.zero_apply] using h⟩
  invFun x := ⟨fun i => (x i).1, by
    funext i
    simpa only [Matrix.mulVec_diagonal, Pi.zero_apply] using (x i).2⟩
  left_inv x := by rfl
  right_inv x := by rfl

def unitMulVecEquiv (Q : (Matrix ι ι R)ˣ) : (ι → R) ≃ (ι → R) where
  toFun := (Q : Matrix ι ι R).mulVec
  invFun := ((Q⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R).mulVec
  left_inv x := by
    rw [Matrix.mulVec_mulVec]
    simp
  right_inv x := by
    rw [Matrix.mulVec_mulVec]
    simp

def changeKernelEquiv (A : Matrix ι ι R) (P Q : (Matrix ι ι R)ˣ) :
    Kernel ((P : Matrix ι ι R) * A * (Q : Matrix ι ι R)) ≃ Kernel A := by
  apply Equiv.subtypeEquiv (unitMulVecEquiv Q)
  intro x
  change (((P : Matrix ι ι R) * A * (Q : Matrix ι ι R)).mulVec x = 0) ↔
    A.mulVec ((Q : Matrix ι ι R).mulVec x) = 0
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact (Matrix.mulVec_injective_of_isUnit P.isUnit).eq_iff' (by simp)

theorem natCard_kernel_change (A : Matrix ι ι R) (P Q : (Matrix ι ι R)ˣ) :
    Nat.card (Kernel ((P : Matrix ι ι R) * A * (Q : Matrix ι ι R))) =
      Nat.card (Kernel A) :=
  Nat.card_congr (changeKernelEquiv A P Q)

section Cardinality

variable [Fintype R] [DecidableEq R]

theorem card_kernel_diagonal (d : ι → R) :
    Fintype.card (Kernel (Matrix.diagonal d)) =
      ∏ i, Fintype.card {x : R // d i * x = 0} := by
  classical
  rw [Fintype.card_congr (diagonalKernelEquiv d), Fintype.card_pi]

theorem card_kernel_change (A : Matrix ι ι R) (P Q : (Matrix ι ι R)ˣ) :
    Fintype.card (Kernel ((P : Matrix ι ι R) * A * (Q : Matrix ι ι R))) =
      Fintype.card (Kernel A) :=
  Fintype.card_congr (changeKernelEquiv A P Q)

theorem card_kernel_diagonal_three (D E : R) :
    Fintype.card (Kernel (Matrix.diagonal ![1, D, E])) =
      Fintype.card {x : R // D * x = 0} *
        Fintype.card {x : R // E * x = 0} := by
  rw [card_kernel_diagonal]
  simp [Fin.prod_univ_succ]

end Cardinality

theorem card_pow_annihilator (B j b : ℕ) [NeZero B] :
    Nat.card {x : ZMod (B ^ j) // (B : ZMod (B ^ j)) ^ b * x = 0} =
      B ^ min b j := by
  rcases le_total b j with h | h
  · simpa only [Nat.min_eq_left h] using zmod_card_pow_mul_eq_zero B j b h
  · simpa only [Nat.cast_pow, Nat.gcd_eq_left (pow_dvd_pow B h),
      Nat.min_eq_right h] using zmod_card_mul_eq_zero (B ^ j) (B ^ b)

theorem card_kernel_diagonal_prime_power (B j b e : ℕ) [NeZero B]
    (hje : j ≤ e) :
    Nat.card (Kernel (Matrix.diagonal
      ![1, (B : ZMod (B ^ j)) ^ b, (B : ZMod (B ^ j)) ^ e])) =
        B ^ (j + min b j) := by
  classical
  rw [Nat.card_eq_fintype_card, card_kernel_diagonal_three,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    card_pow_annihilator, card_pow_annihilator,
    Nat.min_eq_right hje, pow_add]
  exact Nat.mul_comm _ _

theorem card_kernel_diagonal_prime_power_density (B j b e : ℕ) [NeZero B]
    (hje : j ≤ e) :
    Nat.card (Kernel (Matrix.diagonal
      ![1, (B : ZMod (B ^ j)) ^ b, (B : ZMod (B ^ j)) ^ e])) *
          B ^ (j + (j - b)) = (B ^ j) ^ 3 := by
  rw [card_kernel_diagonal_prime_power B j b e hje, ← pow_add, ← pow_mul]
  congr 1
  omega

theorem card_kernel_prime_power_density (B j b e : ℕ) [NeZero B]
    (hje : j ≤ e) (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ j)))
    (P Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ j)))ˣ)
    (hC : C = (P : Matrix _ _ _) *
      Matrix.diagonal ![1, (B : ZMod (B ^ j)) ^ b, (B : ZMod (B ^ j)) ^ e] *
        (Q : Matrix _ _ _)) :
    Nat.card (Kernel C) * B ^ (j + (j - b)) = (B ^ j) ^ 3 := by
  rw [hC, natCard_kernel_change]
  exact card_kernel_diagonal_prime_power_density B j b e hje

theorem card_kernel_reduction_density (B k j b e : ℕ) [NeZero B]
    (hjk : j ≤ k) (hje : j ≤ e)
    (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))
    (P Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))ˣ)
    (hC : C = (P : Matrix _ _ _) *
      Matrix.diagonal ![1, (B : ZMod (B ^ k)) ^ b, (B : ZMod (B ^ k)) ^ e] *
        (Q : Matrix _ _ _)) :
    Nat.card (Kernel (C.map
      (ZMod.castHom (pow_dvd_pow B hjk) (ZMod (B ^ j))))) *
        B ^ (j + (j - b)) = (B ^ j) ^ 3 := by
  let f : ZMod (B ^ k) →+* ZMod (B ^ j) :=
    ZMod.castHom (pow_dvd_pow B hjk) (ZMod (B ^ j))
  have hd : (Matrix.diagonal
      ![1, (B : ZMod (B ^ k)) ^ b, (B : ZMod (B ^ k)) ^ e]).map f =
      Matrix.diagonal ![1, (B : ZMod (B ^ j)) ^ b, (B : ZMod (B ^ j)) ^ e] := by
    ext i l
    by_cases h : i = l
    · subst l
      fin_cases i <;> simp
    · simp [h]
  apply card_kernel_prime_power_density B j b e hje (C.map f)
    (Units.map f.mapMatrix.toMonoidHom P) (Units.map f.mapMatrix.toMonoidHom Q)
  change C.map f = (P : Matrix _ _ _).map f *
    Matrix.diagonal ![1, (B : ZMod (B ^ j)) ^ b, (B : ZMod (B ^ j)) ^ e] *
      (Q : Matrix _ _ _).map f
  simpa only [Matrix.map_mul, hd] using congrArg (fun A => A.map f) hC

end Problem355.DiagonalKernel

end OAI

-- OAI.Geometry.HeilbronnTriangle.IntegralKernelMoment
namespace OAI


namespace Problem355.LatticeMoment

theorem cast_mulVec_eq_zero_of_dvd_rows {m d : ℕ}
    (C : Matrix (Fin m) (Fin d) ℤ) (x : Fin d → ℤ) (g q : ℕ)
    (hqg : q ∣ g) (hrows : ∀ i, (g : ℤ) ∣ (C.mulVec x) i) :
    (C.map (Int.castRingHom (ZMod q))).mulVec (fun i => (x i : ZMod q)) = 0 := by
  ext i
  have hqgz : (q : ℤ) ∣ (g : ℤ) := by exact_mod_cast hqg
  have hz : ((C.mulVec x) i : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (hqgz.trans (hrows i))
  simpa [Matrix.mulVec, dotProduct] using hz

theorem cubic_divisor_moment_of_diagonal_reductions
    (S : Finset (Fin 3 → ℤ)) (g : (Fin 3 → ℤ) → ℕ)
    (C : Matrix (Fin 3) (Fin 3) ℤ)
    (B R b e : ℕ) (hB : B.Prime) (hR : B ^ e ≤ R)
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hg : ∀ x ∈ S, g x ∣ B ^ e)
    (hrows : ∀ x ∈ S, ∀ i, (g x : ℤ) ∣ (C.mulVec x) i)
    (hdiag : ∀ j ≤ e,
      ∃ P Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ j)))ˣ,
        C.map (Int.castRingHom (ZMod (B ^ j))) =
          (P : Matrix _ _ _) * Matrix.diagonal
            ![1, (B : ZMod (B ^ j)) ^ b, (B : ZMod (B ^ j)) ^ e] *
              (Q : Matrix _ _ _)) :
    ∑ x ∈ S, (g x : ℝ) ^ 3 ≤
      128 * (R : ℝ) ^ 3 * (B : ℝ) ^ (b + e) := by
  classical
  let : NeZero B := ⟨hB.ne_zero⟩
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB.pos
  let T : ∀ j : ℕ, Finset (Fin 3 → ZMod (B ^ j)) := fun j =>
    Finset.univ.filter fun x => (C.map (Int.castRingHom (ZMod (B ^ j)))).mulVec x = 0
  apply cubic_divisor_moment_of_residue_counts S g B R b e hB hR T hbox hg
  · intro j hj x hx hjg
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      cast_mulVec_eq_zero_of_dvd_rows C x (g x) (B ^ j) hjg (hrows x hx)⟩
  · intro j hj
    obtain ⟨P, Q, hC⟩ := hdiag j hj
    have hc := DiagonalKernel.card_kernel_prime_power_density B j b e hj
      (C.map (Int.castRingHom (ZMod (B ^ j)))) P Q hC
    have htc : (T j).card = Nat.card
        (DiagonalKernel.Kernel (C.map (Int.castRingHom (ZMod (B ^ j))))) := by
      simp [T, DiagonalKernel.Kernel, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hc' : (T j).card * B ^ (j + (j - b)) = B ^ (3 * j) := by
      rw [htc]
      simpa only [← pow_mul, Nat.mul_comm j 3] using hc
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < (B : ℝ) ^ (j + (j - b)))).mpr
    exact_mod_cast hc'.le

theorem divisor_cube_le_index_mul_modulus_sq
    (B b e k g : ℕ) (hB : 0 < B) (hek : e ≤ k) (hg : g ∣ B ^ e) :
    g ^ 3 ≤ (B ^ b * B ^ e) * (B ^ k) ^ 2 := by
  have hgE : g ≤ B ^ e := Nat.le_of_dvd (pow_pos hB _) hg
  have hEH : B ^ e ≤ B ^ k := Nat.pow_le_pow_right hB hek
  have hD : 1 ≤ B ^ b := pow_pos hB _
  calc
    g ^ 3 ≤ (B ^ e) ^ 3 := Nat.pow_le_pow_left hgE 3
    _ = B ^ e * (B ^ e) ^ 2 := by ring
    _ ≤ B ^ e * (B ^ k) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hEH 2)
    _ ≤ (B ^ b * B ^ e) * (B ^ k) ^ 2 := by
      apply Nat.mul_le_mul_right
      simpa using Nat.mul_le_mul_right (B ^ e) hD

theorem divisor_cube_div_index_le_modulus_sq
    (B b e k g : ℕ) (hB : 0 < B) (hek : e ≤ k) (hg : g ∣ B ^ e) :
    (g : ℝ) ^ 3 / ((B : ℝ) ^ b * (B : ℝ) ^ e) ≤ ((B : ℝ) ^ k) ^ 2 := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  apply (div_le_iff₀ (by positivity)).mpr
  have h := divisor_cube_le_index_mul_modulus_sq B b e k g hB hek hg
  have h' : (g : ℝ) ^ 3 ≤
      ((B : ℝ) ^ b * (B : ℝ) ^ e) * ((B : ℝ) ^ k) ^ 2 := by exact_mod_cast h
  simpa only [mul_comm] using h'

theorem cubic_divisor_moment_of_diagonal_form
    (S : Finset (Fin 3 → ℤ)) (g : (Fin 3 → ℤ) → ℕ)
    (C : Matrix (Fin 3) (Fin 3) ℤ)
    (B R b e k : ℕ) (hB : B.Prime) (hR : B ^ e ≤ R) (hek : e ≤ k)
    (P Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))ˣ)
    (hC : C.map (Int.castRingHom (ZMod (B ^ k))) =
      (P : Matrix _ _ _) * Matrix.diagonal
        ![1, (B : ZMod (B ^ k)) ^ b, (B : ZMod (B ^ k)) ^ e] *
          (Q : Matrix _ _ _))
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hg : ∀ x ∈ S, g x ∣ B ^ e)
    (hrows : ∀ x ∈ S, ∀ i, (g x : ℤ) ∣ (C.mulVec x) i) :
    ∑ x ∈ S, (g x : ℝ) ^ 3 ≤
      128 * (R : ℝ) ^ 3 * (B : ℝ) ^ (b + e) := by
  classical
  let : NeZero B := ⟨hB.ne_zero⟩
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB.pos
  let T : ∀ j : ℕ, Finset (Fin 3 → ZMod (B ^ j)) := fun j =>
    Finset.univ.filter fun x => (C.map (Int.castRingHom (ZMod (B ^ j)))).mulVec x = 0
  apply cubic_divisor_moment_of_residue_counts S g B R b e hB hR T hbox hg
  · intro j hj x hx hjg
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      cast_mulVec_eq_zero_of_dvd_rows C x (g x) (B ^ j) hjg (hrows x hx)⟩
  · intro j hj
    have hc := DiagonalKernel.card_kernel_reduction_density B k j b e
      (hj.trans hek) hj (C.map (Int.castRingHom (ZMod (B ^ k)))) P Q hC
    have hmap : (C.map (Int.castRingHom (ZMod (B ^ k)))).map
        (ZMod.castHom (pow_dvd_pow B (hj.trans hek)) (ZMod (B ^ j))) =
        C.map (Int.castRingHom (ZMod (B ^ j))) := by
      ext i l
      simp
    rw [hmap] at hc
    have htc : (T j).card = Nat.card
        (DiagonalKernel.Kernel (C.map (Int.castRingHom (ZMod (B ^ j))))) := by
      simp [T, DiagonalKernel.Kernel, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hc' : (T j).card * B ^ (j + (j - b)) = B ^ (3 * j) := by
      rw [htc]
      simpa only [← pow_mul, Nat.mul_comm j 3] using hc
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < (B : ℝ) ^ (j + (j - b)))).mpr
    exact_mod_cast hc'.le

end Problem355.LatticeMoment

end OAI

-- OAI.Geometry.HeilbronnTriangle.PairingDivisor
namespace OAI


namespace Problem355.PairingDivisor

variable {ι : Type*} [Fintype ι]

def dotHom (x : ι → ℤ) : (ι → ℤ) →+ ℤ :=
  (dotProductBilin ℤ ℤ x).toAddMonoidHom

@[simp] theorem dotHom_apply (x v : ι → ℤ) : dotHom x v = dotProduct x v := rfl

theorem exists_pairing_divisor
    (L : AddSubgroup (ι → ℤ)) (x z : ι → ℤ) (hprimitive : dotProduct x z = 1)
    (E : ℕ) (hE : 0 < E) (hcontain : ∀ v : ι → ℤ, E • v ∈ L) :
    ∃ g : ℕ, 0 < g ∧ g ∣ E ∧
      L.map (dotHom x) = AddSubgroup.zmultiples (g : ℤ) ∧
      (∀ v ∈ L, (g : ℤ) ∣ dotProduct x v) ∧
      ∃ u ∈ L, dotProduct x u = (g : ℤ) := by
  have hEimage : (E : ℤ) ∈ L.map (dotHom x) := by
    apply AddSubgroup.mem_map.mpr
    refine ⟨E • z, hcontain z, ?_⟩
    change dotProduct x (E • z) = (E : ℤ)
    rw [dotProduct_smul, hprimitive]
    simp
  obtain ⟨a, ha⟩ :=
    (L.map (dotHom x)).isAddCyclic_iff_exists_zmultiples_eq_top.mp inferInstance
  have ha0 : a ≠ 0 := by
    intro hz
    have hbad := hEimage
    rw [← ha, hz] at hbad
    have heq : (E : ℤ) = 0 := by simpa using hbad
    exact (Nat.ne_of_gt hE) (by exact_mod_cast heq)
  have hmap : L.map (dotHom x) = AddSubgroup.zmultiples (a.natAbs : ℤ) :=
    ((Int.zmultiples_natAbs a).trans ha).symm
  have hdivE : (a.natAbs : ℤ) ∣ (E : ℤ) := by
    apply Int.mem_zmultiples_iff.mp
    rw [← hmap]
    exact hEimage
  refine ⟨a.natAbs, Int.natAbs_pos.mpr ha0, by exact_mod_cast hdivE, hmap, ?_, ?_⟩
  · intro v hv
    apply Int.mem_zmultiples_iff.mp
    rw [← hmap]
    exact AddSubgroup.mem_map.mpr ⟨v, hv, rfl⟩
  · have hgmem : (a.natAbs : ℤ) ∈ L.map (dotHom x) := by
      rw [hmap]
      exact AddSubgroup.mem_zmultiples _
    obtain ⟨u, hu, heq⟩ := AddSubgroup.mem_map.mp hgmem
    exact ⟨u, hu, heq⟩

theorem integer_subgroup_eq_zmultiples_index (H : AddSubgroup ℤ) :
    H = AddSubgroup.zmultiples (H.index : ℤ) := by
  obtain ⟨a, ha⟩ := H.isAddCyclic_iff_exists_zmultiples_eq_top.mp inferInstance
  have hindex : H.index = a.natAbs := by rw [← ha, Int.index_zmultiples]
  rw [hindex, Int.zmultiples_natAbs]
  exact ha.symm

noncomputable def pairingDivisor (L : AddSubgroup (ι → ℤ)) (x : ι → ℤ) : ℕ :=
  (L.map (dotHom x)).index

theorem pairing_image (L : AddSubgroup (ι → ℤ)) (x : ι → ℤ) :
    L.map (dotHom x) = AddSubgroup.zmultiples (pairingDivisor L x : ℤ) :=
  integer_subgroup_eq_zmultiples_index _

theorem pairingDivisor_dvd_pairing (L : AddSubgroup (ι → ℤ)) (x v : ι → ℤ)
    (hv : v ∈ L) : (pairingDivisor L x : ℤ) ∣ dotProduct x v := by
  apply Int.mem_zmultiples_iff.mp
  rw [← pairing_image]
  exact AddSubgroup.mem_map.mpr ⟨v, hv, rfl⟩

theorem exists_pairing_eq_divisor (L : AddSubgroup (ι → ℤ)) (x : ι → ℤ) :
    ∃ u ∈ L, dotProduct x u = (pairingDivisor L x : ℤ) := by
  have hgmem : (pairingDivisor L x : ℤ) ∈ L.map (dotHom x) := by
    rw [pairing_image]
    exact AddSubgroup.mem_zmultiples _
  exact AddSubgroup.mem_map.mp hgmem

theorem dvd_pairingDivisor_iff (L : AddSubgroup (ι → ℤ)) (x : ι → ℤ) (d : ℕ) :
    d ∣ pairingDivisor L x ↔ ∀ v ∈ L, (d : ℤ) ∣ dotProduct x v := by
  constructor
  · intro hd v hv
    have hdInt : (d : ℤ) ∣ (pairingDivisor L x : ℤ) := by exact_mod_cast hd
    exact hdInt.trans (pairingDivisor_dvd_pairing L x v hv)
  · intro hd
    obtain ⟨u, hu, heq⟩ := exists_pairing_eq_divisor L x
    have h := hd u hu
    rw [heq] at h
    exact_mod_cast h

theorem pairingDivisor_pos_and_dvd
    (L : AddSubgroup (ι → ℤ)) (x z : ι → ℤ) (hprimitive : dotProduct x z = 1)
    (E : ℕ) (hE : 0 < E) (hcontain : ∀ v : ι → ℤ, E • v ∈ L) :
    0 < pairingDivisor L x ∧ pairingDivisor L x ∣ E := by
  obtain ⟨g, hg, hdiv, himage, _, _⟩ :=
    exists_pairing_divisor L x z hprimitive E hE hcontain
  have heq : pairingDivisor L x = g := by
    unfold pairingDivisor
    rw [himage, Int.index_zmultiples, Int.natAbs_natCast]
  exact heq.symm ▸ ⟨hg, hdiv⟩

end Problem355.PairingDivisor

end OAI

-- OAI.Geometry.HeilbronnTriangle.PairingMoment
namespace OAI


namespace Problem355.LatticeMoment

open PairingDivisor

theorem pairing_divisor_moment_of_diagonal_form
    (S : Finset (Fin 3 → ℤ)) (L : AddSubgroup (Fin 3 → ℤ))
    (C : Matrix (Fin 3) (Fin 3) ℤ)
    (B R b e k : ℕ) (hB : B.Prime) (hR : B ^ e ≤ R) (hek : e ≤ k)
    (P Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))ˣ)
    (hC : C.map (Int.castRingHom (ZMod (B ^ k))) =
      (P : Matrix _ _ _) * Matrix.diagonal
        ![1, (B : ZMod (B ^ k)) ^ b, (B : ZMod (B ^ k)) ^ e] *
          (Q : Matrix _ _ _))
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hprimitive : ∀ x ∈ S, ∃ z : Fin 3 → ℤ, dotProduct x z = 1)
    (hcontain : ∀ v : Fin 3 → ℤ, (B ^ e) • v ∈ L)
    (hrows : ∀ i, C i ∈ L) :
    ∑ x ∈ S, (pairingDivisor L x : ℝ) ^ 3 ≤
      128 * (R : ℝ) ^ 3 * (B : ℝ) ^ (b + e) := by
  apply cubic_divisor_moment_of_diagonal_form S (pairingDivisor L) C
    B R b e k hB hR hek P Q hC hbox
  · intro x hx
    obtain ⟨z, hz⟩ := hprimitive x hx
    exact (pairingDivisor_pos_and_dvd L x z hz (B ^ e)
      (pow_pos hB.pos _) hcontain).2
  · intro x hx i
    simpa only [Matrix.mulVec, dotProduct_comm] using
      pairingDivisor_dvd_pairing L x (C i) (hrows i)

theorem pairing_divisor_cube_div_index_le
    (L : AddSubgroup (Fin 3 → ℤ)) (x z : Fin 3 → ℤ)
    (B b e k : ℕ) (hB : 0 < B) (hek : e ≤ k)
    (hprimitive : dotProduct x z = 1)
    (hcontain : ∀ v : Fin 3 → ℤ, (B ^ e) • v ∈ L) :
    (pairingDivisor L x : ℝ) ^ 3 / ((B : ℝ) ^ b * (B : ℝ) ^ e) ≤
      ((B : ℝ) ^ k) ^ 2 := by
  exact divisor_cube_div_index_le_modulus_sq B b e k (pairingDivisor L x) hB hek
    (pairingDivisor_pos_and_dvd L x z hprimitive (B ^ e)
      (pow_pos hB _) hcontain).2

end Problem355.LatticeMoment

end OAI

-- OAI.Geometry.HeilbronnTriangle.AffineShellCount
namespace OAI


namespace Problem355.ZeroShell

open scoped BigOperators

theorem affine_shell_sum_le {α : Type*} (S : Finset α)
    (f g len J : α → ℝ) (R I A C : ℝ)
    (hR : 0 < R) (hI : 0 < I) (hA : 0 ≤ A)
    (hg : ∀ x ∈ S, 0 < g x) (hlen : ∀ x ∈ S, R ≤ len x)
    (hJ : ∀ x ∈ S, J x = I * len x / g x)
    (hf : ∀ x ∈ S, f x ≤ A / (J x) ^ 3)
    (hmoment : ∑ x ∈ S, (g x) ^ 3 ≤ C * R ^ 3 * I) :
    ∑ x ∈ S, f x ≤ A * C / I ^ 2 := by
  have hpoint : ∀ x ∈ S, f x ≤ (A / (I ^ 3 * R ^ 3)) * (g x) ^ 3 := by
    intro x hx
    have hgx := hg x hx
    have hlx : 0 < len x := lt_of_lt_of_le hR (hlen x hx)
    have hlen3 : R ^ 3 ≤ (len x) ^ 3 := pow_le_pow_left₀ hR.le (hlen x hx) 3
    have hden : I ^ 3 * R ^ 3 ≤ I ^ 3 * (len x) ^ 3 :=
      mul_le_mul_of_nonneg_left hlen3 (pow_nonneg hI.le 3)
    calc
      f x ≤ A / (J x) ^ 3 := hf x hx
      _ = (A * (g x) ^ 3) / (I ^ 3 * (len x) ^ 3) := by
        rw [hJ x hx]
        field_simp
      _ ≤ (A * (g x) ^ 3) / (I ^ 3 * R ^ 3) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = (A / (I ^ 3 * R ^ 3)) * (g x) ^ 3 := by ring
  calc
    (∑ x ∈ S, f x) ≤ ∑ x ∈ S, (A / (I ^ 3 * R ^ 3)) * (g x) ^ 3 :=
      Finset.sum_le_sum hpoint
    _ = (A / (I ^ 3 * R ^ 3)) * ∑ x ∈ S, (g x) ^ 3 := by rw [Finset.mul_sum]
    _ ≤ (A / (I ^ 3 * R ^ 3)) * (C * R ^ 3 * I) :=
      mul_le_mul_of_nonneg_left hmoment (by positivity)
    _ = A * C / I ^ 2 := by
      field_simp

theorem uniform_shell_sum_le {α : Type*} (S : Finset α)
    (f g len J : α → ℝ) (R I A C H : ℝ)
    (hR : 0 < R) (hI : 0 < I) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hg : ∀ x ∈ S, 0 < g x) (hlen : ∀ x ∈ S, R ≤ len x)
    (hJ : ∀ x ∈ S, J x = I * len x / g x)
    (hf : ∀ x ∈ S, f x ≤ A / (J x) ^ 3)
    (hdivisor : ∀ x ∈ S, (g x) ^ 3 ≤ H * I)
    (hcard : (S.card : ℝ) ≤ C * R ^ 3) :
    ∑ x ∈ S, f x ≤ A * (C * H) / I ^ 2 := by
  apply affine_shell_sum_le S f g len J R I A (C * H) hR hI hA hg hlen hJ hf
  calc
    (∑ x ∈ S, (g x) ^ 3) ≤ ∑ _x ∈ S, H * I := Finset.sum_le_sum hdivisor
    _ = (S.card : ℝ) * (H * I) := by simp [nsmul_eq_mul]
    _ ≤ (C * R ^ 3) * (H * I) := mul_le_mul_of_nonneg_right hcard (mul_nonneg hH hI.le)
    _ = C * H * R ^ 3 * I := by ring

end Problem355.ZeroShell

end OAI

-- OAI.Geometry.HeilbronnTriangle.ZeroAffineShell
namespace OAI


namespace Problem355.ZeroAffineShell

open scoped BigOperators Matrix
open PairingDivisor PrimitiveNormal

theorem pairing_moment_euclidean_shell
    (S : Finset (Fin 3 → ℤ)) (L : AddSubgroup (Fin 3 → ℤ))
    (C : Matrix (Fin 3) (Fin 3) ℤ)
    (B R b e k : ℕ) (hB : B.Prime) (hR : B ^ e ≤ 2 * R) (hek : e ≤ k)
    (P Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))ˣ)
    (hC : C.map (Int.castRingHom (ZMod (B ^ k))) =
      (P : Matrix _ _ _) * Matrix.diagonal
        ![1, (B : ZMod (B ^ k)) ^ b, (B : ZMod (B ^ k)) ^ e] *
          (Q : Matrix _ _ _))
    (hnorm : ∀ x ∈ S, ‖toEuclidean x‖ < 2 * (R : ℝ))
    (hprimitive : ∀ x ∈ S, IsPrimitive x)
    (hcontain : ∀ v : Fin 3 → ℤ, (B ^ e) • v ∈ L)
    (hrows : ∀ i, C i ∈ L) :
    ∑ x ∈ S, (pairingDivisor L x : ℝ) ^ 3 ≤
      1024 * (R : ℝ) ^ 3 * (B : ℝ) ^ (b + e) := by
  have hbox : ∀ x ∈ S, ∀ i, -((2 * R : ℕ) : ℤ) ≤ x i ∧
      x i ≤ ((2 * R : ℕ) : ℤ) := by
    intro x hx i
    have hcoord : |(x i : ℝ)| ≤ ‖toEuclidean x‖ := by
      change ‖(toEuclidean x).ofLp i‖ ≤ ‖toEuclidean x‖
      exact PiLp.norm_apply_le _ _
    have hbound : |(x i : ℝ)| ≤ (2 * R : ℕ) := by
      push_cast
      exact hcoord.trans (hnorm x hx).le
    have hz : |x i| ≤ ((2 * R : ℕ) : ℤ) := by exact_mod_cast hbound
    exact abs_le.mp hz
  have hm := LatticeMoment.pairing_divisor_moment_of_diagonal_form
    S L C B (2 * R) b e k hB hR hek P Q hC hbox
    (fun x hx => (isPrimitive_iff_exists_dot_eq_one x).mp (hprimitive x hx))
    hcontain hrows
  convert hm using 1
  push_cast
  ring

private lemma row_cubic_constant (W N J : ℝ) :
    W * (9 * Real.pi * (4 * N) ^ 2 / J) ^ 3 =
      (W * (144 * Real.pi) ^ 3 * N ^ 6) / J ^ 3 := by
  ring

theorem weighted_spanning_triples_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (T : Finset (Fin 3 → L)) (W : (Fin 3 → L) → ℝ)
    (N W₀ : ℝ) (hN : 0 ≤ N) (hW₀ : 0 ≤ W₀)
    (hW : ∀ a ∈ T, W a ≤ W₀)
    (hshort : ∀ a ∈ T, ∀ i, ‖(a i : E)‖ ≤ 4 * N)
    (hpair : ∀ a ∈ T, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : E), (a j : E)]) :
    (∑ a ∈ T, W a) ≤ (W₀ * (144 * Real.pi) ^ 3 * N ^ 6) /
      ZLattice.covolume L ^ 3 := by
  have hc := LatticePacking.plane_spanning_triples_card_le hdim L T (4 * N)
    (by positivity) hshort hpair
  generalize hJ : ZLattice.covolume L MeasureTheory.volume = J at hc ⊢
  calc
    (∑ a ∈ T, W a) ≤ ∑ _a ∈ T, W₀ := Finset.sum_le_sum hW
    _ = W₀ * (T.card : ℝ) := by simp [mul_comm]
    _ ≤ W₀ * (9 * Real.pi * (4 * N) ^ 2 / J) ^ 3 :=
      mul_le_mul_of_nonneg_left hc hW₀
    _ = _ := row_cubic_constant W₀ N (J)

theorem weighted_lattice_fibre_le
    (x z : Fin 3 → ℤ) (hz : dotProduct x z = 1)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℕ) (hE : 0 < E)
    (hcontain : ∀ v : Fin 3 → ℤ, E • v ∈ L)
    (T : Finset (Fin 3 → IntegralPlaneLattice.latticeIn x L))
    (W : (Fin 3 → IntegralPlaneLattice.latticeIn x L) → ℝ)
    (N W₀ : ℝ) (hN : 0 ≤ N) (hW₀ : 0 ≤ W₀)
    (hW : ∀ a ∈ T, W a ≤ W₀)
    (hshort : ∀ a ∈ T, ∀ i,
      ‖(a i : IntegralPlaneLattice.plane x)‖ ≤ 4 * N)
    (hpair : ∀ a ∈ T, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : IntegralPlaneLattice.plane x),
        (a j : IntegralPlaneLattice.plane x)]) :
    (∑ a ∈ T, W a) ≤ (W₀ * (144 * Real.pi) ^ 3 * N ^ 6) /
      ZLattice.covolume (IntegralPlaneLattice.latticeIn x L) ^ 3 := by
  let := IntegralPlaneLattice.latticeIn_isZLattice x z hz L
    (E : ℤ) (by exact_mod_cast Nat.ne_of_gt hE)
    (by simpa only [Nat.cast_smul_eq_nsmul] using hcontain)
  exact weighted_spanning_triples_le (IntegralPlaneLattice.plane_finrank x z hz)
    (IntegralPlaneLattice.latticeIn x L) T W N W₀ hN hW₀ hW hshort hpair

theorem canonical_pairing_covolume
    (x : Fin 3 → ℤ) (hx : IsPrimitive x)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℕ) (hE : 0 < E)
    (hcontain : ∀ v : Fin 3 → ℤ, E • v ∈ L) :
    ZLattice.covolume (IntegralPlaneLattice.latticeIn x L) =
      (L.toAddSubgroup.index : ℝ) * ‖toEuclidean x‖ /
        (pairingDivisor L.toAddSubgroup x : ℝ) := by
  obtain ⟨z, hz⟩ := (isPrimitive_iff_exists_dot_eq_one x).mp hx
  have hg := (pairingDivisor_pos_and_dvd L.toAddSubgroup x z hz E hE hcontain).1
  obtain ⟨u, hu, hval⟩ := exists_pairing_eq_divisor L.toAddSubgroup x
  have hc := IntegralPlaneLattice.latticeIn_covolume x z hz L (E : ℤ)
    (by exact_mod_cast Nat.ne_of_gt hE)
    (by simpa only [Nat.cast_smul_eq_nsmul] using hcontain)
    (pairingDivisor L.toAddSubgroup x : ℤ) (by exact_mod_cast hg)
    (fun v => pairingDivisor_dvd_pairing L.toAddSubgroup x v v.property)
    ⟨u, hu⟩ hval
  simpa only [Int.cast_natCast, IntegralPlaneLattice.castVec,
    PrimitiveNormal.toEuclidean] using hc

theorem weighted_lattice_shell_le
    (S : Finset (Fin 3 → ℤ)) (L : Submodule ℤ (Fin 3 → ℤ))
    (C : Matrix (Fin 3) (Fin 3) ℤ)
    (B R b e k : ℕ) (hB : B.Prime) (hRpos : 0 < R)
    (hR : B ^ e ≤ 2 * R) (hek : e ≤ k)
    (P Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))ˣ)
    (hC : C.map (Int.castRingHom (ZMod (B ^ k))) =
      (P : Matrix _ _ _) * Matrix.diagonal
        ![1, (B : ZMod (B ^ k)) ^ b, (B : ZMod (B ^ k)) ^ e] *
          (Q : Matrix _ _ _))
    (hnorm : ∀ x ∈ S, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (hprimitive : ∀ x ∈ S, IsPrimitive x)
    (hcontain : ∀ v : Fin 3 → ℤ, (B ^ e) • v ∈ L)
    (hrows : ∀ i, C i ∈ L)
    (T : ∀ x : Fin 3 → ℤ, Finset (Fin 3 → IntegralPlaneLattice.latticeIn x L))
    (W : ∀ x : Fin 3 → ℤ, (Fin 3 → IntegralPlaneLattice.latticeIn x L) → ℝ)
    (N W₀ : ℝ) (hN : 0 ≤ N) (hW₀ : 0 ≤ W₀)
    (hW : ∀ x ∈ S, ∀ a ∈ T x, W x a ≤ W₀)
    (hshort : ∀ x ∈ S, ∀ a ∈ T x, ∀ i,
      ‖(a i : IntegralPlaneLattice.plane x)‖ ≤ 4 * N)
    (hpair : ∀ x ∈ S, ∀ a ∈ T x, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : IntegralPlaneLattice.plane x),
        (a j : IntegralPlaneLattice.plane x)])
    (hindex : L.toAddSubgroup.index = B ^ (b + e)) :
    (∑ x ∈ S, ∑ a ∈ T x, W x a) ≤
      (W₀ * (144 * Real.pi) ^ 3 * N ^ 6) * 1024 /
        ((B : ℝ) ^ (b + e)) ^ 2 := by
  classical
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB.pos
  have hE : (B ^ e : ℕ) > 0 := pow_pos hB.pos _
  apply ZeroShell.affine_shell_sum_le S
    (fun x => ∑ a ∈ T x, W x a)
    (fun x => (pairingDivisor L.toAddSubgroup x : ℝ))
    (fun x => ‖toEuclidean x‖)
    (fun x => ZLattice.covolume (IntegralPlaneLattice.latticeIn x L))
    (R : ℝ) ((B : ℝ) ^ (b + e))
    (W₀ * (144 * Real.pi) ^ 3 * N ^ 6) 1024
    (by exact_mod_cast hRpos) (by positivity) (by positivity)
  · intro x hx
    obtain ⟨z, hz⟩ := (isPrimitive_iff_exists_dot_eq_one x).mp (hprimitive x hx)
    exact_mod_cast (pairingDivisor_pos_and_dvd L.toAddSubgroup x z hz
      (B ^ e) hE hcontain).1
  · exact fun x hx => (hnorm x hx).1
  · intro x hx
    rw [canonical_pairing_covolume x (hprimitive x hx) L (B ^ e) hE hcontain,
      hindex, Nat.cast_pow]
  · intro x hx
    obtain ⟨z, hz⟩ := (isPrimitive_iff_exists_dot_eq_one x).mp (hprimitive x hx)
    exact weighted_lattice_fibre_le x z hz L (B ^ e) hE hcontain
      (T x) (W x) N W₀ hN hW₀ (hW x hx) (hshort x hx) (hpair x hx)
  · exact pairing_moment_euclidean_shell S L.toAddSubgroup C B R b e k
      hB hR hek P Q hC (fun x hx => (hnorm x hx).2) hprimitive hcontain hrows

theorem weighted_lattice_shell_le_of_short_exclusion
    (S : Finset (Fin 3 → ℤ)) (L : Submodule ℤ (Fin 3 → ℤ))
    (C : Matrix (Fin 3) (Fin 3) ℤ)
    (B R b e k : ℕ) (hB : B.Prime) (hRpos : 0 < R)
    (hek : e ≤ k)
    (P Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))ˣ)
    (hC : C.map (Int.castRingHom (ZMod (B ^ k))) =
      (P : Matrix _ _ _) * Matrix.diagonal
        ![1, (B : ZMod (B ^ k)) ^ b, (B : ZMod (B ^ k)) ^ e] *
          (Q : Matrix _ _ _))
    (hnorm : ∀ x ∈ S, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (hprimitive : ∀ x ∈ S, IsPrimitive x)
    (hcontain : ∀ v : Fin 3 → ℤ, (B ^ e) • v ∈ L)
    (hrows : ∀ i, C i ∈ L)
    (T : ∀ x : Fin 3 → ℤ, Finset (Fin 3 → IntegralPlaneLattice.latticeIn x L))
    (W : ∀ x : Fin 3 → ℤ, (Fin 3 → IntegralPlaneLattice.latticeIn x L) → ℝ)
    (N W₀ : ℝ) (hN : 0 ≤ N) (hW₀ : 0 ≤ W₀)
    (hW : ∀ x ∈ S, ∀ a ∈ T x, W x a ≤ W₀)
    (hshort : ∀ x ∈ S, ∀ a ∈ T x, ∀ i,
      ‖(a i : IntegralPlaneLattice.plane x)‖ ≤ 4 * N)
    (hpair : ∀ x ∈ S, ∀ a ∈ T x, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : IntegralPlaneLattice.plane x),
        (a j : IntegralPlaneLattice.plane x)])
    (hexclude : ∀ x ∈ S, ∀ a ∈ T x, 0 < W x a →
      ((B : ℝ) ^ k) ^ 2 < ‖toEuclidean x‖)
    (hindex : L.toAddSubgroup.index = B ^ (b + e)) :
    (∑ x ∈ S, ∑ a ∈ T x, W x a) ≤
      (W₀ * (144 * Real.pi) ^ 3 * N ^ 6) * 1024 /
        ((B : ℝ) ^ (b + e)) ^ 2 := by
  by_cases hR : B ^ e ≤ 2 * R
  · exact weighted_lattice_shell_le S L C B R b e k hB hRpos hR hek
      P Q hC hnorm hprimitive hcontain hrows T W N W₀ hN hW₀
      hW hshort hpair hindex
  · have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB.one_le
    have hpow1 : (1 : ℝ) ≤ (B : ℝ) ^ k := one_le_pow₀ hB1
    have hEH : (B : ℝ) ^ e ≤ (B : ℝ) ^ k := pow_le_pow_right₀ hB1 hek
    have hsmall : (2 : ℝ) * (R : ℝ) < (B : ℝ) ^ e := by
      exact_mod_cast (Nat.lt_of_not_ge hR)
    have hwzero : ∀ x ∈ S, ∀ a ∈ T x, W x a ≤ 0 := by
      intro x hx a ha
      apply le_of_not_gt
      intro hw
      have hs := (hnorm x hx).2
      have hl := hexclude x hx a ha hw
      nlinarith
    calc
      (∑ x ∈ S, ∑ a ∈ T x, W x a) ≤ 0 :=
        Finset.sum_nonpos (fun x hx => Finset.sum_nonpos (hwzero x hx))
      _ ≤ _ := by positivity

end Problem355.ZeroAffineShell

end OAI

-- OAI.Geometry.HeilbronnTriangle.PrimePowerRowData
namespace OAI


noncomputable section

namespace Problem355.PrimePowerRowData

open Matrix PrimitiveNormal PairingDivisor

def integerLift {h : ℕ} (C : Matrix (Fin 3) (Fin 3) (ZMod h)) :
    Matrix (Fin 3) (Fin 3) ℤ :=
  C.map (fun z => (z.val : ℤ))

@[simp] theorem integerLift_reduction {h : ℕ} [NeZero h]
    (C : Matrix (Fin 3) (Fin 3) (ZMod h)) :
    (integerLift C).map (Int.castRingHom (ZMod h)) = C := by
  ext i j
  simp [integerLift]

abbrev rowModule {h : ℕ} (C : Matrix (Fin 3) (Fin 3) (ZMod h)) :
    Submodule ℤ (Fin 3 → ℤ) :=
  (RowLattice.integerRowLattice h C).toIntSubmodule

variable {B k : ℕ} {C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))}

theorem integerLift_row_mem (hB : B.Prime) (i : Fin 3) :
    integerLift C i ∈ rowModule C := by
  let : NeZero B := ⟨hB.ne_zero⟩
  exact RowLattice.row_mem_integerRowLattice_of_reduction_eq (B ^ k)
    (integerLift C) C 1 (by simpa only [Matrix.one_mul] using integerLift_reduction C) i

theorem integerLift_diagonalization (d : PrimePowerData B k C) (hB : B.Prime) :
    (integerLift C).map (Int.castRingHom (ZMod (B ^ k))) =
      (d.left : Matrix _ _ _) * Matrix.diagonal
        ![1, (B : ZMod (B ^ k)) ^ d.b, (B : ZMod (B ^ k)) ^ d.e] *
          (d.right : Matrix _ _ _) := by
  let : NeZero B := ⟨hB.ne_zero⟩
  rw [integerLift_reduction]
  simpa only [Nat.cast_pow] using d.diagonalization

theorem rowModule_index (d : PrimePowerData B k C) (hB : B.Prime) :
    (rowModule C).toAddSubgroup.index = B ^ (d.b + d.e) := by
  change (RowLattice.integerRowLattice (B ^ k) C).index = _
  rw [d.row_lattice_index hB.ne_zero, pow_add]

theorem larger_divisor_nsmul_mem (d : PrimePowerData B k C) (v : Fin 3 → ℤ) :
    (B ^ d.e) • v ∈ rowModule C :=
  d.multiple_mem_row_lattice v

theorem larger_divisor_zsmul_mem (d : PrimePowerData B k C) (v : Fin 3 → ℤ) :
    ((B ^ d.e : ℕ) : ℤ) • v ∈ rowModule C := by
  simpa only [Nat.cast_smul_eq_nsmul] using larger_divisor_nsmul_mem d v

theorem larger_divisor_isUnit (d : PrimePowerData B k C) {q : ℕ}
    (hcop : (B ^ k).Coprime q) :
    IsUnit (((B ^ d.e : ℕ) : ℤ) : ZMod q) := by
  have he : (B ^ d.e).Coprime q :=
    hcop.of_dvd_left (Nat.pow_dvd_pow B d.e_le_k)
  simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime (B ^ d.e) q).mpr he

theorem pairing_pos_and_dvd (d : PrimePowerData B k C) (hB : B.Prime)
    (x : Fin 3 → ℤ) (hx : IsPrimitive x) :
    0 < pairingDivisor (rowModule C).toAddSubgroup x ∧
      pairingDivisor (rowModule C).toAddSubgroup x ∣ B ^ d.e := by
  obtain ⟨z, hz⟩ := (isPrimitive_iff_exists_dot_eq_one x).mp hx
  exact pairingDivisor_pos_and_dvd (rowModule C).toAddSubgroup x z hz
    (B ^ d.e) (pow_pos hB.pos _) (larger_divisor_nsmul_mem d)

theorem pairing_cube_le (d : PrimePowerData B k C) (hB : B.Prime)
    (x : Fin 3 → ℤ) (hx : IsPrimitive x) :
    (pairingDivisor (rowModule C).toAddSubgroup x : ℝ) ^ 3 ≤
      ((B : ℝ) ^ (d.b + d.e)) * ((B : ℝ) ^ k) ^ 2 := by
  obtain ⟨z, hz⟩ := (isPrimitive_iff_exists_dot_eq_one x).mp hx
  have h := LatticeMoment.pairing_divisor_cube_div_index_le
    (rowModule C).toAddSubgroup x z B d.b d.e k hB.pos d.e_le_k hz
    (larger_divisor_nsmul_mem d)
  have hpos : 0 < (B : ℝ) ^ d.b * (B : ℝ) ^ d.e := by
    have : (0 : ℝ) < B := by exact_mod_cast hB.pos
    positivity
  have hd := (div_le_iff₀ hpos).mp h
  simpa only [pow_add, mul_comm] using hd

theorem plane_covolume (d : PrimePowerData B k C) (hB : B.Prime)
    (x : Fin 3 → ℤ) (hx : IsPrimitive x) :
    ZLattice.covolume (IntegralPlaneLattice.latticeIn x (rowModule C)) =
      ((B : ℝ) ^ (d.b + d.e)) * ‖toEuclidean x‖ /
        (pairingDivisor (rowModule C).toAddSubgroup x : ℝ) := by
  rw [ZeroAffineShell.canonical_pairing_covolume x hx (rowModule C)
    (B ^ d.e) (pow_pos hB.pos _) (larger_divisor_nsmul_mem d),
    rowModule_index d hB]
  push_cast
  rfl

theorem orbit_rows_mem (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : A.map (Int.castRingHom (ZMod (B ^ k))) ∈ Section04Orbit.slOrbit C)
    (i : Fin 3) : A i ∈ rowModule C :=
  OrbitRowLattice.row_mem_integerRowLattice_of_reduction_mem_slOrbit (B ^ k) C A hA i

end Problem355.PrimePowerRowData

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.PlaneRowTransport
namespace OAI


noncomputable section

namespace Problem355.PlaneRowTransport

open Matrix IntegralPlaneLattice

abbrev IntMatrix := Matrix (Fin 3) (Fin 3) ℤ

abbrev PlaneMatrices (x : Fin 3 → ℤ) := {A : IntMatrix // A *ᵥ x = 0}

def rows (x : Fin 3 → ℤ) (A : PlaneMatrices x) (i : Fin 3) : lattice x :=
  ⟨⟨castVec (A.val i), by
    change realDot x (castVec (A.val i)) = 0
    rw [realDot_castVec]
    have hi : A.val i ⬝ᵥ x = 0 := congrFun A.property i
    rw [dotProduct_comm] at hi
    exact_mod_cast hi⟩, castVec_mem _⟩

@[simp] theorem rows_coordinate (x : Fin 3 → ℤ) (A : PlaneMatrices x)
    (i j : Fin 3) : (((rows x A i : lattice x) : plane x) : Ambient) j =
      (A.val i j : ℝ) := rfl

theorem rows_injective (x : Fin 3 → ℤ) : Function.Injective (rows x) := by
  intro A B h
  apply Subtype.ext
  ext i j
  have hc := congrArg (fun f : Fin 3 → lattice x =>
    (((f i : lattice x) : plane x) : Ambient) j) h
  change (A.val i j : ℝ) = (B.val i j : ℝ) at hc
  exact_mod_cast hc

theorem linearIndependent_of_minor_ne_zero (u v : Ambient) (s t : Fin 3)
    (hminor : u s * v t - u t * v s ≠ 0) :
    LinearIndependent ℝ ![u, v] := by
  rw [linearIndependent_fin2]
  constructor
  · intro hv
    have hv' : v = 0 := hv
    apply hminor
    simp [hv']
  · intro a ha
    have ha' : a • v = u := ha
    have hs := congrArg (fun w : Ambient => w s) ha'
    have ht := congrArg (fun w : Ambient => w t) ha'
    change a * v s = u s at hs
    change a * v t = u t at ht
    apply hminor
    rw [← hs, ← ht]
    ring

theorem rows_pair_linearIndependent_of_minor
    (x : Fin 3 → ℤ) (A : PlaneMatrices x) (i j s t : Fin 3)
    (hminor : A.val i s * A.val j t - A.val i t * A.val j s ≠ 0) :
    LinearIndependent ℝ ![(rows x A i : plane x), (rows x A j : plane x)] := by
  have hm : castVec (A.val i) s * castVec (A.val j) t -
      castVec (A.val i) t * castVec (A.val j) s ≠ 0 := by
    simp only [castVec_apply]
    exact_mod_cast hminor
  apply LinearIndependent.of_comp (plane x).subtype
  convert linearIndependent_of_minor_ne_zero (castVec (A.val i))
    (castVec (A.val j)) s t hm using 1
  ext a
  fin_cases a <;> rfl

theorem rows_span_eq_top_of_minor
    (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1)
    (A : PlaneMatrices x) (i j s t : Fin 3)
    (hminor : A.val i s * A.val j t - A.val i t * A.val j s ≠ 0) :
    Submodule.span ℝ (Set.range (fun a => (rows x A a : plane x))) = ⊤ := by
  have hlin := rows_pair_linearIndependent_of_minor x A i j s t hminor
  have hspan := hlin.span_eq_top_of_card_eq_finrank
    (by simpa using (plane_finrank x z hz).symm)
  apply top_unique
  rw [← hspan]
  apply Submodule.span_mono
  rintro v ⟨a, rfl⟩
  fin_cases a
  · exact ⟨i, rfl⟩
  · exact ⟨j, rfl⟩

@[simp] theorem norm_rows (x : Fin 3 → ℤ) (A : PlaneMatrices x) (i : Fin 3) :
    ‖rows x A i‖ = ‖castVec (A.val i)‖ := rfl

theorem norm_rows_le_of_coordinate_bounds
    (x : Fin 3 → ℤ) (A : PlaneMatrices x) (i : Fin 3)
    {R : ℝ} (hR : 0 ≤ R) (hA : ∀ j, |(A.val i j : ℝ)| ≤ R) :
    ‖rows x A i‖ ≤ Real.sqrt 3 * R := by
  rw [norm_rows]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hR)).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [EuclideanSpace.norm_sq_eq]
  calc
    ∑ j, ‖(castVec (A.val i)).ofLp j‖ ^ 2 ≤ ∑ _j : Fin 3, R ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      apply (sq_le_sq₀ (norm_nonneg _) hR).mpr
      simpa only [Real.norm_eq_abs, castVec, WithLp.ofLp_toLp] using hA j
    _ = 3 * R ^ 2 := by simp

theorem card_rows_image (x : Fin 3 → ℤ) (S : Finset (PlaneMatrices x)) :
    (S.image (rows x)).card = S.card := by
  classical
  exact Finset.card_image_of_injective S (rows_injective x)

def projectedColumn (A : IntMatrix) (j : Fin 3) : ℝ × ℝ :=
  ((A 0 j : ℝ) / (A 2 j : ℝ), (A 1 j : ℝ) / (A 2 j : ℝ))

theorem exists_minor_of_projected_columns_ne
    (A : IntMatrix) (s t : Fin 3)
    (hs : A 2 s ≠ 0) (ht : A 2 t ≠ 0)
    (hne : projectedColumn A s ≠ projectedColumn A t) :
    ∃ i : Fin 3, i ≠ 2 ∧ A i s * A 2 t - A i t * A 2 s ≠ 0 := by
  by_contra h
  push Not at h
  have h₀ := sub_eq_zero.mp (h 0 (by decide))
  have h₁ := sub_eq_zero.mp (h 1 (by decide))
  have hsR : (A 2 s : ℝ) ≠ 0 := by exact_mod_cast hs
  have htR : (A 2 t : ℝ) ≠ 0 := by exact_mod_cast ht
  apply hne
  apply Prod.ext
  · apply (div_eq_div_iff hsR htR).mpr
    exact_mod_cast h₀
  · apply (div_eq_div_iff hsR htR).mpr
    exact_mod_cast h₁

theorem rows_span_eq_top_of_projected_columns_ne
    (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1)
    (A : PlaneMatrices x) (s t : Fin 3)
    (hs : A.val 2 s ≠ 0) (ht : A.val 2 t ≠ 0)
    (hne : projectedColumn A.val s ≠ projectedColumn A.val t) :
    Submodule.span ℝ (Set.range (fun a => (rows x A a : plane x))) = ⊤ := by
  obtain ⟨i, _, hi⟩ := exists_minor_of_projected_columns_ne A.val s t hs ht hne
  exact rows_span_eq_top_of_minor x z hz A i 2 s t hi

theorem norm_rows_le_four_mul
    (x : Fin 3 → ℤ) (A : PlaneMatrices x) (i : Fin 3)
    {N : ℝ} (hN : 0 ≤ N) (hA : ∀ j, |(A.val i j : ℝ)| ≤ 2 * N) :
    ‖rows x A i‖ ≤ 4 * N := by
  have hrow := norm_rows_le_of_coordinate_bounds x A i (by positivity) hA
  have hsqrt : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hm := mul_le_mul_of_nonneg_right hsqrt (show 0 ≤ 2 * N by positivity)
  exact hrow.trans (by nlinarith)

abbrev MatricesIn (x : Fin 3 → ℤ) (Γ : Submodule ℤ (plane x)) :=
  {A : PlaneMatrices x // ∀ i, (rows x A i : plane x) ∈ Γ}

def rowsIn (x : Fin 3 → ℤ) (Γ : Submodule ℤ (plane x))
    (A : MatricesIn x Γ) (i : Fin 3) : Γ :=
  ⟨(rows x A.val i : plane x), A.property i⟩

@[simp] theorem rowsIn_coe (x : Fin 3 → ℤ) (Γ : Submodule ℤ (plane x))
    (A : MatricesIn x Γ) (i : Fin 3) :
    (rowsIn x Γ A i : plane x) = (rows x A.val i : plane x) := rfl

theorem rowsIn_injective (x : Fin 3 → ℤ) (Γ : Submodule ℤ (plane x)) :
    Function.Injective (rowsIn x Γ) := by
  intro A B h
  apply Subtype.ext
  apply rows_injective x
  funext i
  apply Subtype.ext
  exact congrArg (fun f : Fin 3 → Γ => (f i : plane x)) h

theorem card_rowsIn_image (x : Fin 3 → ℤ) (Γ : Submodule ℤ (plane x))
    (S : Finset (MatricesIn x Γ)) :
    (S.image (rowsIn x Γ)).card = S.card := by
  classical
  exact Finset.card_image_of_injective S (rowsIn_injective x Γ)

end Problem355.PlaneRowTransport

end

end OAI

