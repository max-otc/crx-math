module

public import HeilbronnBase3

/- OpenAI Math 0a7d702, Apache 2.0. -/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 120000
-- OAI.Geometry.HeilbronnTriangle.RowLatticeMatrices
namespace OAI


noncomputable section

namespace Problem355.RowLatticeMatrices

open Matrix IntegralPlaneLattice

abbrev IntMatrix := Matrix (Fin 3) (Fin 3) ℤ

abbrev RowMatrices (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :=
  {A : IntMatrix // A *ᵥ x = 0 ∧ ∀ i, A i ∈ L}

def rowsEquiv (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :
    RowMatrices x L ≃ (Fin 3 → latticeIn x L) where
  toFun A i := kernelEquivIn x L ⟨A.val i, A.property.2 i, by
    change x ⬝ᵥ A.val i = 0
    rw [dotProduct_comm]
    exact congrFun A.property.1 i⟩
  invFun u := ⟨fun i => ((kernelEquivIn x L).symm (u i)).val, by
    constructor
    · funext i
      change (((kernelEquivIn x L).symm (u i)).val) ⬝ᵥ x = 0
      rw [dotProduct_comm]
      exact ((kernelEquivIn x L).symm (u i)).property.2
    · intro i
      exact ((kernelEquivIn x L).symm (u i)).property.1⟩
  left_inv A := by
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val ((kernelEquivIn x L).symm_apply_apply
      ⟨A.val i, A.property.2 i, by
        change x ⬝ᵥ A.val i = 0
        rw [dotProduct_comm]
        exact congrFun A.property.1 i⟩)
  right_inv u := by
    funext i
    exact (kernelEquivIn x L).apply_symm_apply (u i)

@[simp] theorem rowsEquiv_coordinate (x : Fin 3 → ℤ)
    (L : Submodule ℤ (Fin 3 → ℤ)) (A : RowMatrices x L) (i j : Fin 3) :
    (((rowsEquiv x L A i : plane x) : Ambient) j) = (A.val i j : ℝ) := rfl

@[simp] theorem rowsEquiv_norm (x : Fin 3 → ℤ)
    (L : Submodule ℤ (Fin 3 → ℤ)) (A : RowMatrices x L) (i : Fin 3) :
    ‖rowsEquiv x L A i‖ = ‖castVec (A.val i)‖ := rfl

theorem rowsEquiv_independent_of_minor (x : Fin 3 → ℤ)
    (L : Submodule ℤ (Fin 3 → ℤ)) (A : RowMatrices x L) (i j s t : Fin 3)
    (hm : A.val i s * A.val j t - A.val i t * A.val j s ≠ 0) :
    LinearIndependent ℝ ![(rowsEquiv x L A i : plane x),
      (rowsEquiv x L A j : plane x)] := by
  exact PlaneRowTransport.rows_pair_linearIndependent_of_minor x
    ⟨A.val, A.property.1⟩ i j s t hm

theorem rowsEquiv_independent_of_projections (x : Fin 3 → ℤ)
    (L : Submodule ℤ (Fin 3 → ℤ)) (A : RowMatrices x L) (s t : Fin 3)
    (hs : A.val 2 s ≠ 0) (ht : A.val 2 t ≠ 0)
    (hne : PlaneRowTransport.projectedColumn A.val s ≠
      PlaneRowTransport.projectedColumn A.val t) :
    ∃ i j : Fin 3, LinearIndependent ℝ ![(rowsEquiv x L A i : plane x),
      (rowsEquiv x L A j : plane x)] := by
  obtain ⟨i, _, hi⟩ := PlaneRowTransport.exists_minor_of_projected_columns_ne
    A.val s t hs ht hne
  exact ⟨i, 2, rowsEquiv_independent_of_minor x L A i 2 s t hi⟩

theorem rowsEquiv_norm_le_four_mul (x : Fin 3 → ℤ)
    (L : Submodule ℤ (Fin 3 → ℤ)) (A : RowMatrices x L) (i : Fin 3)
    {N : ℝ} (hN : 0 ≤ N) (hA : ∀ j, |(A.val i j : ℝ)| ≤ 2 * N) :
    ‖rowsEquiv x L A i‖ ≤ 4 * N := by
  exact PlaneRowTransport.norm_rows_le_four_mul x ⟨A.val, A.property.1⟩ i hN hA

def rowFamily (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ))
    (S : Finset IntMatrix) (hS : ∀ A ∈ S, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L) :
    Finset (Fin 3 → latticeIn x L) := by
  classical
  exact S.attach.image (fun A => rowsEquiv x L ⟨A.val, hS A.val A.property⟩)

@[simp] theorem mem_rowFamily (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ))
    (S : Finset IntMatrix) (hS : ∀ A ∈ S, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L)
    (u : Fin 3 → latticeIn x L) :
    u ∈ rowFamily x L S hS ↔ ((rowsEquiv x L).symm u).val ∈ S := by
  classical
  constructor
  · intro hu
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hu
    simp
  · intro hu
    apply Finset.mem_image.mpr
    refine ⟨⟨((rowsEquiv x L).symm u).val, hu⟩, Finset.mem_attach _ _, ?_⟩
    change rowsEquiv x L ((rowsEquiv x L).symm u) = u
    exact (rowsEquiv x L).apply_symm_apply u

theorem card_rowFamily (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ))
    (S : Finset IntMatrix) (hS : ∀ A ∈ S, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L) :
    (rowFamily x L S hS).card = S.card := by
  classical
  rw [rowFamily, Finset.card_image_of_injective]
  · exact Finset.card_attach
  · intro A B h
    apply Subtype.ext
    exact congrArg (fun M : RowMatrices x L => M.val) ((rowsEquiv x L).injective h)

theorem sum_rowFamily (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ))
    (S : Finset IntMatrix) (hS : ∀ A ∈ S, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L)
    (W : IntMatrix → ℝ) :
    ∑ u ∈ rowFamily x L S hS, W ((rowsEquiv x L).symm u).val =
      ∑ A ∈ S, W A := by
  classical
  rw [rowFamily, Finset.sum_image]
  · simp only [Equiv.symm_apply_apply]
    exact Finset.sum_attach S W
  · intro A hA B hB h
    apply Subtype.ext
    exact congrArg (fun M : RowMatrices x L => M.val) ((rowsEquiv x L).injective h)

theorem rowFamily_norm_le_four_mul (x : Fin 3 → ℤ)
    (L : Submodule ℤ (Fin 3 → ℤ)) (S : Finset IntMatrix)
    (hS : ∀ A ∈ S, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L)
    {N : ℝ} (hN : 0 ≤ N)
    (hbound : ∀ A ∈ S, ∀ i j, |(A i j : ℝ)| ≤ 2 * N) :
    ∀ u ∈ rowFamily x L S hS, ∀ i, ‖(u i : plane x)‖ ≤ 4 * N := by
  intro u hu i
  have hm := (mem_rowFamily x L S hS u).mp hu
  have h := rowsEquiv_norm_le_four_mul x L ((rowsEquiv x L).symm u) i hN
    (hbound _ hm i)
  change ‖u i‖ ≤ 4 * N
  simpa only [Equiv.apply_symm_apply] using h

theorem rowFamily_independent_of_projections (x : Fin 3 → ℤ)
    (L : Submodule ℤ (Fin 3 → ℤ)) (S : Finset IntMatrix)
    (hS : ∀ A ∈ S, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L)
    (hproj : ∀ A ∈ S, ∃ s t : Fin 3, A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t) :
    ∀ u ∈ rowFamily x L S hS, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(u i : plane x), (u j : plane x)] := by
  intro u hu
  have hm := (mem_rowFamily x L S hS u).mp hu
  obtain ⟨s, t, hs, ht, hne⟩ := hproj _ hm
  have h := rowsEquiv_independent_of_projections x L ((rowsEquiv x L).symm u)
    s t hs ht hne
  simpa only [Equiv.apply_symm_apply] using h

end Problem355.RowLatticeMatrices

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.MatrixAffineShell
namespace OAI


noncomputable section

namespace Problem355.MatrixAffineShell

open scoped BigOperators Matrix
open Matrix RowLatticeMatrices PrimitiveNormal

theorem weighted_matrix_shell_le
    (S : Finset (Fin 3 → ℤ)) (L : Submodule ℤ (Fin 3 → ℤ))
    (C : IntMatrix) (B R b e k : ℕ) (hB : B.Prime) (hRpos : 0 < R)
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
    (F : (Fin 3 → ℤ) → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L)
    (W : (Fin 3 → ℤ) → IntMatrix → ℝ)
    (N W₀ : ℝ) (hN : 0 ≤ N) (hW₀ : 0 ≤ W₀)
    (hW : ∀ x ∈ S, ∀ A ∈ F x, W x A ≤ W₀)
    (hcoord : ∀ x ∈ S, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ S, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (hindex : L.toAddSubgroup.index = B ^ (b + e)) :
    (∑ x ∈ S, ∑ A ∈ F x, W x A) ≤
      (W₀ * (144 * Real.pi) ^ 3 * N ^ 6) * 1024 /
        ((B : ℝ) ^ (b + e)) ^ 2 := by
  let T := fun x => rowFamily x L (F x) (hF x)
  let V := fun x u => W x ((rowsEquiv x L).symm u).val
  have h := ZeroAffineShell.weighted_lattice_shell_le S L C B R b e k
    hB hRpos hR hek P Q hC hnorm hprimitive hcontain hrows T V N W₀
    hN hW₀
    (fun x hx u hu => hW x hx _ ((mem_rowFamily x L (F x) (hF x) u).mp hu))
    (fun x hx => rowFamily_norm_le_four_mul x L (F x) (hF x) hN (hcoord x hx))
    (fun x hx => rowFamily_independent_of_projections x L (F x) (hF x) (hproj x hx))
    hindex
  have heq : (∑ x ∈ S, ∑ u ∈ T x, V x u) = ∑ x ∈ S, ∑ A ∈ F x, W x A := by
    apply Finset.sum_congr rfl
    intro x hx
    exact sum_rowFamily x L (F x) (hF x) (W x)
  rw [heq] at h
  exact h

theorem weighted_matrix_shell_le_of_short_exclusion
    (S : Finset (Fin 3 → ℤ)) (L : Submodule ℤ (Fin 3 → ℤ))
    (C : IntMatrix) (B R b e k : ℕ) (hB : B.Prime) (hRpos : 0 < R)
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
    (F : (Fin 3 → ℤ) → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L)
    (W : (Fin 3 → ℤ) → IntMatrix → ℝ)
    (N W₀ : ℝ) (hN : 0 ≤ N) (hW₀ : 0 ≤ W₀)
    (hW : ∀ x ∈ S, ∀ A ∈ F x, W x A ≤ W₀)
    (hcoord : ∀ x ∈ S, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ S, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (hexclude : ∀ x ∈ S, ∀ A ∈ F x, 0 < W x A →
      ((B : ℝ) ^ k) ^ 2 < ‖toEuclidean x‖)
    (hindex : L.toAddSubgroup.index = B ^ (b + e)) :
    (∑ x ∈ S, ∑ A ∈ F x, W x A) ≤
      (W₀ * (144 * Real.pi) ^ 3 * N ^ 6) * 1024 /
        ((B : ℝ) ^ (b + e)) ^ 2 := by
  let T := fun x => rowFamily x L (F x) (hF x)
  let V := fun x u => W x ((rowsEquiv x L).symm u).val
  have h := ZeroAffineShell.weighted_lattice_shell_le_of_short_exclusion S L C B R b e k
    hB hRpos hek P Q hC hnorm hprimitive hcontain hrows T V N W₀
    hN hW₀
    (fun x hx u hu => hW x hx _ ((mem_rowFamily x L (F x) (hF x) u).mp hu))
    (fun x hx => rowFamily_norm_le_four_mul x L (F x) (hF x) hN (hcoord x hx))
    (fun x hx => rowFamily_independent_of_projections x L (F x) (hF x) (hproj x hx))
    (fun x hx u hu hpos => hexclude x hx _
      ((mem_rowFamily x L (F x) (hF x) u).mp hu) hpos)
    hindex
  have heq : (∑ x ∈ S, ∑ u ∈ T x, V x u) = ∑ x ∈ S, ∑ A ∈ F x, W x A := by
    apply Finset.sum_congr rfl
    intro x hx
    exact sum_rowFamily x L (F x) (hF x) (W x)
  rw [heq] at h
  exact h

end Problem355.MatrixAffineShell

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.ZeroEqualAdditional
namespace OAI


noncomputable section

open MeasureTheory

namespace Problem355.ZeroEqualAdditional

theorem fiber_bound {X I h q r g W : ℝ}
    (hI : 0 < I) (hq : 0 < q) (hr : 0 < r) (hg : 0 < g)
    (hW : 0 ≤ W) (hpairing : g ^ 3 ≤ I * h ^ 2) :
    W * (9 * Real.pi * X ^ 2 / (q * (I * r / g))) ^ 3 ≤
      W * (9 * Real.pi) ^ 3 * X ^ 6 * h ^ 2 / (q ^ 3 * I ^ 2 * r ^ 3) := by
  have hid : W * (9 * Real.pi * X ^ 2 / (q * (I * r / g))) ^ 3 =
      (W * (9 * Real.pi) ^ 3 * X ^ 6 / (q ^ 3 * I ^ 3 * r ^ 3)) * g ^ 3 := by
    field_simp
  rw [hid]
  calc
    (W * (9 * Real.pi) ^ 3 * X ^ 6 / (q ^ 3 * I ^ 3 * r ^ 3)) * g ^ 3 ≤
        (W * (9 * Real.pi) ^ 3 * X ^ 6 / (q ^ 3 * I ^ 3 * r ^ 3)) * (I * h ^ 2) :=
      mul_le_mul_of_nonneg_left hpairing (by positivity)
    _ = W * (9 * Real.pi) ^ 3 * X ^ 6 * h ^ 2 / (q ^ 3 * I ^ 2 * r ^ 3) := by
      field_simp

theorem sum_shell_bound (S : Finset (Fin 3 → ℤ)) (R X I h q W : ℝ)
    (hR : 1 ≤ R) (hI : 0 < I) (hq : 0 < q) (hW : 0 ≤ W)
    (g F : (Fin 3 → ℤ) → ℝ)
    (hshell : ∀ x ∈ S, R ≤ ‖LatticeBox.realVector x‖ ∧
      ‖LatticeBox.realVector x‖ ≤ 2 * R)
    (hg : ∀ x ∈ S, 0 < g x)
    (hpairing : ∀ x ∈ S, g x ^ 3 ≤ I * h ^ 2)
    (hF : ∀ x ∈ S, F x ≤
      W * (9 * Real.pi * X ^ 2 /
        (q * (I * ‖LatticeBox.realVector x‖ / g x))) ^ 3) :
    ∑ x ∈ S, F x ≤
      125 * W * (9 * Real.pi) ^ 3 * X ^ 6 * h ^ 2 / (q ^ 3 * I ^ 2) := by
  have hRp : 0 < R := by linarith
  let C := W * (9 * Real.pi) ^ 3 * X ^ 6 * h ^ 2 /
    (q ^ 3 * I ^ 2 * R ^ 3)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound (x : Fin 3 → ℤ) (hx : x ∈ S) : F x ≤ C := by
    have hr : 0 < ‖LatticeBox.realVector x‖ := hRp.trans_le (hshell x hx).1
    refine (hF x hx).trans ((fiber_bound hI hq hr (hg x hx) hW (hpairing x hx)).trans ?_)
    dsimp [C]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    gcongr
    exact (hshell x hx).1
  have hc : (S.card : ℝ) ≤ 125 * R ^ 3 :=
    LatticeBox.card_le_onehundredtwentyfive_mul_cube hR S
      (fun x hx i => (LatticeBox.abs_coord_le_norm x i).trans (hshell x hx).2)
  calc
    ∑ x ∈ S, F x ≤ ∑ _x ∈ S, C := Finset.sum_le_sum hbound
    _ = (S.card : ℝ) * C := by simp
    _ ≤ (125 * R ^ 3) * C := mul_le_mul_of_nonneg_right hc hC
    _ = 125 * W * (9 * Real.pi) ^ 3 * X ^ 6 * h ^ 2 / (q ^ 3 * I ^ 2) := by
      dsimp [C]
      field_simp

theorem weighted_lattice_shell_bound
    (S : Finset (Fin 3 → ℤ)) (R X I h q W : ℝ)
    (hR : 1 ≤ R) (hX : 0 ≤ X) (hI : 0 < I) (hq : 0 < q) (hW : 0 ≤ W)
    (g : (Fin 3 → ℤ) → ℝ)
    (K : (x : Fin 3 → ℤ) → Submodule ℤ (IntegralPlaneLattice.plane x))
    [∀ x, DiscreteTopology (K x)] [∀ x, IsZLattice ℝ (K x)]
    (A : (x : Fin 3 → ℤ) → Finset (Fin 3 → K x))
    (weight : (x : Fin 3 → ℤ) → (Fin 3 → K x) → ℝ)
    (hdim : ∀ x ∈ S, Module.finrank ℝ (IntegralPlaneLattice.plane x) = 2)
    (hshell : ∀ x ∈ S, R ≤ ‖LatticeBox.realVector x‖ ∧
      ‖LatticeBox.realVector x‖ ≤ 2 * R)
    (hg : ∀ x ∈ S, 0 < g x)
    (hpairing : ∀ x ∈ S, g x ^ 3 ≤ I * h ^ 2)
    (hcovol : ∀ x ∈ S, ZLattice.covolume (K x) =
      q * (I * ‖LatticeBox.realVector x‖ / g x))
    (hweight : ∀ x ∈ S, ∀ a ∈ A x, weight x a ≤ W)
    (hnorm : ∀ x ∈ S, ∀ a ∈ A x, ∀ i,
      ‖(a i : IntegralPlaneLattice.plane x)‖ ≤ X)
    (hpair : ∀ x ∈ S, ∀ a ∈ A x, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : IntegralPlaneLattice.plane x),
        (a j : IntegralPlaneLattice.plane x)]) :
    ∑ x ∈ S, ∑ a ∈ A x, weight x a ≤
      125 * W * (9 * Real.pi) ^ 3 * X ^ 6 * h ^ 2 / (q ^ 3 * I ^ 2) := by
  apply sum_shell_bound S R X I h q W hR hI hq hW g
    (fun x => ∑ a ∈ A x, weight x a) hshell hg hpairing
  intro x hx
  have hc := LatticePacking.plane_spanning_triples_card_le
    (hdim x hx) (K x) (A x) X hX (hnorm x hx) (hpair x hx)
  rw [hcovol x hx] at hc
  calc
    ∑ a ∈ A x, weight x a ≤ ∑ _a ∈ A x, W :=
      Finset.sum_le_sum (hweight x hx)
    _ = W * ((A x).card : ℝ) := by simp [mul_comm]
    _ ≤ W * (9 * Real.pi * X ^ 2 /
        (q * (I * ‖LatticeBox.realVector x‖ / g x))) ^ 3 :=
      mul_le_mul_of_nonneg_left hc hW

end Problem355.ZeroEqualAdditional

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.PlaneReduction
namespace OAI


namespace Problem355.PlaneReduction

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

lemma intCast_sum_mul (q : ℕ) (x y : ι → ℤ) :
    ((∑ i, x i * y i : ℤ) : ZMod q) =
      ∑ i, (x i : ZMod q) * (y i : ZMod q) := by
  simp

theorem lift_orthogonal (q : ℕ) (x z : ι → ℤ)
    (hz : ∑ i, x i * z i = 1) (v : ι → ZMod q)
    (hv : ∑ i, (x i : ZMod q) * v i = 0) :
    ∃ w : ι → ℤ, (∑ i, x i * w i = 0) ∧
      ∀ i, (w i : ZMod q) = v i := by
  classical
  choose a ha using fun i => ZMod.intCast_surjective (v i)
  let t : ℤ := ∑ i, x i * a i
  have ht : (t : ZMod q) = 0 := by
    simpa [t, ha] using hv
  refine ⟨fun i => a i - t * z i, ?_, ?_⟩
  · calc
      (∑ i, x i * (a i - t * z i)) =
          (∑ i, x i * a i) - t * (∑ i, x i * z i) := by
            simp only [mul_sub, Finset.sum_sub_distrib,
              Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = 0 := by rw [hz]; simp [t]
  · intro i
    simp [ht, ha]

theorem lift_orthogonal_scaled (q : ℕ) (x z : ι → ℤ)
    (hz : ∑ i, x i * z i = 1) (E : ℤ)
    (hE : IsUnit (E : ZMod q)) (v : ι → ZMod q)
    (hv : ∑ i, (x i : ZMod q) * v i = 0) :
    ∃ w : ι → ℤ, (∑ i, x i * w i = 0) ∧
      ∀ i, ((E * w i : ℤ) : ZMod q) = v i := by
  obtain ⟨u, hu⟩ := hE
  let v' : ι → ZMod q := fun i => (↑(u⁻¹) : ZMod q) * v i
  have hv' : ∑ i, (x i : ZMod q) * v' i = 0 := by
    calc
      (∑ i, (x i : ZMod q) * v' i) =
          (↑(u⁻¹) : ZMod q) * ∑ i, (x i : ZMod q) * v i := by
            simp only [v', Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = 0 := by rw [hv, mul_zero]
  obtain ⟨w, hw, hred⟩ := lift_orthogonal q x z hz v' hv'
  refine ⟨w, hw, ?_⟩
  intro i
  rw [Int.cast_mul, hred, ← hu]
  simp [v', ← mul_assoc]

theorem lift_orthogonal_mem (q : ℕ) (x z : ι → ℤ)
    (hz : ∑ i, x i * z i = 1) (E : ℤ)
    (hE : IsUnit (E : ZMod q)) (Λ : Submodule ℤ (ι → ℤ))
    (hΛ : ∀ w : ι → ℤ, E • w ∈ Λ) (v : ι → ZMod q)
    (hv : ∑ i, (x i : ZMod q) * v i = 0) :
    ∃ w : ι → ℤ, w ∈ Λ ∧ (∑ i, x i * w i = 0) ∧
      ∀ i, (w i : ZMod q) = v i := by
  obtain ⟨w, hw, hred⟩ := lift_orthogonal_scaled q x z hz E hE v hv
  refine ⟨E • w, hΛ w, ?_, ?_⟩
  · change (∑ i, x i * (E * w i)) = 0
    calc
      (∑ i, x i * (E * w i)) = E * ∑ i, x i * w i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = 0 := by rw [hw, mul_zero]
  · exact hred

theorem normal_reduction_ne_zero (q : ℕ) [Nontrivial (ZMod q)]
    (x z : ι → ℤ) (hz : ∑ i, x i * z i = 1) :
    (fun i => (x i : ZMod q)) ≠ 0 := by
  intro hx
  have hcast : (∑ i, (x i : ZMod q) * (z i : ZMod q)) = 1 := by
    simpa using congrArg (fun a : ℤ => (a : ZMod q)) hz
  have hxi : ∀ i, (x i : ZMod q) = 0 := fun i => congrFun hx i
  simp [hxi] at hcast

theorem annihilator_of_split_kernel {R : Type*} [CommRing R]
    (x z δ : ι → R) (hz : x ⬝ᵥ z = 1)
    (hδ : ∀ v : ι → R, x ⬝ᵥ v = 0 → δ ⬝ᵥ v = 0) :
    δ = (δ ⬝ᵥ z) • x := by
  apply dotProduct_eq
  intro v
  have hker : x ⬝ᵥ (v - (x ⬝ᵥ v) • z) = 0 := by
    simp [dotProduct_sub, dotProduct_smul, hz]
  have hd := hδ _ hker
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at hd
  rw [smul_dotProduct, smul_eq_mul]
  exact (sub_eq_zero.mp hd).trans (mul_comm _ _)

theorem exists_in_kernel_not_annihilated_of_split {R : Type*} [CommRing R]
    (x z δ : ι → R) (hz : x ⬝ᵥ z = 1)
    (hδ : ∀ a : R, δ ≠ a • x) :
    ∃ v : ι → R, x ⬝ᵥ v = 0 ∧ δ ⬝ᵥ v ≠ 0 := by
  by_contra! h
  exact hδ _ (annihilator_of_split_kernel x z δ hz h)

theorem exists_in_kernel_not_annihilated {F : Type*} [Field F]
    (x δ : ι → F) (hx : x ≠ 0) (hδ : ∀ a : F, δ ≠ a • x) :
    ∃ v : ι → F, x ⬝ᵥ v = 0 ∧ δ ⬝ᵥ v ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  apply exists_in_kernel_not_annihilated_of_split x
    (Pi.single i (x i)⁻¹) δ _ hδ
  simp [dotProduct_single, hi]

end Problem355.PlaneReduction

end OAI

-- OAI.Geometry.HeilbronnTriangle.PlaneFunctional
namespace OAI


noncomputable section

namespace Problem355.PlaneFunctional

variable {ι K : Type*} [Fintype ι] [Field K]

theorem exists_kernel_dot_eq_one (x d : ι → K) (hx : x ≠ 0)
    (hd : ¬ ∃ a : K, d = a • x) :
    ∃ v : ι → K, dotProduct x v = 0 ∧ dotProduct d v = 1 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    apply hx
    funext i
    exact h i
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ (d i / x i) * x j := by
    by_contra! h
    apply hd
    refine ⟨d i / x i, ?_⟩
    funext j
    exact h j
  let u : ι → K := Pi.single j 1 - (x j / x i) • Pi.single i 1
  have hxu : dotProduct x u = 0 := by
    dsimp only [u]
    rw [dotProduct_sub, dotProduct_smul]
    simp only [dotProduct_single, mul_one, smul_eq_mul]
    rw [div_mul_cancel₀ _ hi, sub_self]
  have hduval : dotProduct d u = d j - (d i / x i) * x j := by
    dsimp only [u]
    rw [dotProduct_sub, dotProduct_smul]
    simp only [dotProduct_single, mul_one, smul_eq_mul]
    ring
  have hdu : dotProduct d u ≠ 0 := by
    rw [hduval]
    exact sub_ne_zero.mpr hj
  refine ⟨(dotProduct d u)⁻¹ • u, ?_, ?_⟩
  · rw [dotProduct_smul, hxu, smul_zero]
  · rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hdu]

def modularDotHom (q : ℕ) (d : ι → ZMod q) : (ι → ℤ) →+ ZMod q where
  toFun u := dotProduct d (fun i => (u i : ZMod q))
  map_zero' := by simp [dotProduct]
  map_add' u v := by
    simp only [Pi.add_apply, Int.cast_add, dotProduct, mul_add, Finset.sum_add_distrib]

theorem modularDot_surjective_of_plane_surjective (q : ℕ) [Fact q.Prime]
    (x d : ι → ZMod q) (hx : x ≠ 0)
    (hd : ¬ ∃ a : ZMod q, d = a • x)
    (L : AddSubgroup (ι → ℤ))
    (hL : ∀ v : ι → ZMod q, dotProduct x v = 0 →
      ∃ w : L, ∀ i, ((w : ι → ℤ) i : ZMod q) = v i) :
    Function.Surjective ((modularDotHom q d).comp L.subtype) := by
  obtain ⟨v, hxv, hdv⟩ := exists_kernel_dot_eq_one x d hx hd
  intro a
  have hxa : dotProduct x (a • v) = 0 := by
    rw [dotProduct_smul, hxv, smul_zero]
  obtain ⟨w, hw⟩ := hL (a • v) hxa
  refine ⟨w, ?_⟩
  change dotProduct d (fun i => ((w : ι → ℤ) i : ZMod q)) = a
  simp only [hw]
  rw [dotProduct_smul, hdv, smul_eq_mul, mul_one]

theorem modular_equation_index (q : ℕ) [Fact q.Prime]
    (x d : ι → ZMod q) (hx : x ≠ 0)
    (hd : ¬ ∃ a : ZMod q, d = a • x)
    (L : AddSubgroup (ι → ℤ))
    (hL : ∀ v : ι → ZMod q, dotProduct x v = 0 →
      ∃ w : L, ∀ i, ((w : ι → ℤ) i : ZMod q) = v i) :
    (((modularDotHom q d).comp L.subtype).ker).index = q := by
  rw [AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.mpr
      (modularDot_surjective_of_plane_surjective q x d hx hd L hL),
    AddSubgroup.card_top]
  simpa only [Nat.card_eq_fintype_card] using ZMod.card q

end Problem355.PlaneFunctional

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.EqualCoordinatePlane
namespace OAI


noncomputable section

namespace Problem355.PlaneFunctional

variable {ι K : Type*} [Fintype ι] [Field K]

def coordinateDifference (i j : ι) : ι → K := by
  classical
  exact Pi.single i 1 - Pi.single j 1

@[simp] theorem coordinateDifference_dot (i j : ι) (v : ι → K) :
    dotProduct (coordinateDifference i j) v = v i - v j := by
  classical
  simp only [coordinateDifference, sub_dotProduct, single_dotProduct, one_mul]

omit [Fintype ι] in
theorem coordinateDifference_ne_zero {i j : ι} (hij : i ≠ j) :
    (coordinateDifference i j : ι → K) ≠ 0 := by
  classical
  intro h
  have hi := congrFun h i
  simp [coordinateDifference, hij] at hi

omit [Fintype ι] in

theorem not_exists_smul_swap (x d : ι → K) (hd : d ≠ 0)
    (hx : ¬ ∃ a : K, x = a • d) : ¬ ∃ a : K, d = a • x := by
  rintro ⟨a, ha⟩
  have hapos : a ≠ 0 := by
    intro hz
    apply hd
    simpa [hz] using ha
  apply hx
  refine ⟨a⁻¹, ?_⟩
  rw [ha, smul_smul, inv_mul_cancel₀ hapos, one_smul]

def equalCoordinateSubgroup (q : ℕ) [Fact q.Prime] (L : AddSubgroup (ι → ℤ)) (i j : ι) :
    AddSubgroup L :=
  ((modularDotHom q (coordinateDifference i j)).comp L.subtype).ker

@[simp] theorem mem_equalCoordinateSubgroup (q : ℕ) [Fact q.Prime] (L : AddSubgroup (ι → ℤ))
    (i j : ι) (v : L) :
    v ∈ equalCoordinateSubgroup q L i j ↔
      (((v : ι → ℤ) i : ℤ) : ZMod q) = (((v : ι → ℤ) j : ℤ) : ZMod q) := by
  change dotProduct (coordinateDifference i j)
    (fun a => (((v : ι → ℤ) a : ℤ) : ZMod q)) = 0 ↔ _
  rw [coordinateDifference_dot, sub_eq_zero]

theorem equalCoordinateSubgroup_index (q : ℕ) [Fact q.Prime]
    (x : ι → ZMod q) (hx : x ≠ 0) (i j : ι) (hij : i ≠ j)
    (hspan : ¬ ∃ a : ZMod q, x = a • coordinateDifference i j)
    (L : AddSubgroup (ι → ℤ))
    (hL : ∀ v : ι → ZMod q, dotProduct x v = 0 →
      ∃ w : L, ∀ a, ((w : ι → ℤ) a : ZMod q) = v a) :
    (equalCoordinateSubgroup q L i j).index = q := by
  exact modular_equation_index q x (coordinateDifference i j) hx
    (not_exists_smul_swap x (coordinateDifference i j)
      (coordinateDifference_ne_zero hij) hspan) L hL

end Problem355.PlaneFunctional

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.PlaneLines
namespace OAI


noncomputable section

namespace Problem355.PlaneLines

open scoped LinearAlgebra.Projectivization

variable {K V A : Type*} [Field K] [Finite K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup A]

omit [FiniteDimensional K V] in

theorem card_lines (hV : Module.finrank K V = 2) :
    Nat.card (ℙ K V) = Nat.card K + 1 :=
  Projectivization.card_of_finrank_two K V hV

theorem line_index (hV : Module.finrank K V = 2) (p : ℙ K V) :
    p.submodule.toAddSubgroup.index = Nat.card K := by
  have hp : Nat.card p.submodule = Nat.card K := by
    rw [Module.natCard_eq_pow_finrank (K := K), p.finrank_submodule, pow_one]
  have hcardV : Nat.card V = Nat.card K ^ 2 := by
    rw [Module.natCard_eq_pow_finrank (K := K), hV]
  have hindex := p.submodule.toAddSubgroup.card_mul_index
  change Nat.card p.submodule * p.submodule.toAddSubgroup.index = Nat.card V at hindex
  rw [hp, hcardV, pow_two] at hindex
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hindex

theorem line_preimage_index (hV : Module.finrank K V = 2)
    (f : A →+ V) (hf : Function.Surjective f) (p : ℙ K V) :
    (p.submodule.toAddSubgroup.comap f).index = Nat.card K := by
  rw [AddSubgroup.index_comap_of_surjective _ hf]
  exact line_index hV p

omit [Finite K] in

theorem exists_line_containing (hV : Module.finrank K V = 2)
    (W : Submodule K V) (hW : Module.finrank K W ≤ 1) :
    ∃ p : ℙ K V, W ≤ p.submodule := by
  by_cases hzero : Module.finrank K W = 0
  · have : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank K V)
    obtain ⟨p⟩ : Nonempty (ℙ K V) := inferInstance
    exact ⟨p, by rw [Submodule.finrank_eq_zero.mp hzero]; exact bot_le⟩
  · have hone : Module.finrank K W = 1 := by omega
    exact ⟨Projectivization.mk'' W hone, by simp⟩

omit [Finite K] in

theorem exists_line_containing_rows {κ : Type*} (hV : Module.finrank K V = 2)
    (rows : κ → V)
    (hrows : Module.finrank K (Submodule.span K (Set.range rows)) ≤ 1) :
    ∃ p : ℙ K V, ∀ i, rows i ∈ p.submodule := by
  obtain ⟨p, hp⟩ := exists_line_containing hV (Submodule.span K (Set.range rows)) hrows
  exact ⟨p, fun i => hp (Submodule.subset_span (Set.mem_range_self i))⟩

def normalMap (x : Fin 3 → K) : (Fin 3 → K) →ₗ[K] K := dotProductBilin K K x

omit [Finite K] in

theorem normalMap_surjective (x : Fin 3 → K) (hx : x ≠ 0) :
    Function.Surjective (normalMap x) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    apply hx
    funext i
    exact h i
  intro a
  refine ⟨Pi.single i (a / x i), ?_⟩
  change dotProduct x (Pi.single i (a / x i)) = a
  rw [dotProduct_single]
  field_simp

omit [Finite K] in

theorem normal_plane_finrank (x : Fin 3 → K) (hx : x ≠ 0) :
    Module.finrank K (normalMap x).ker = 2 := by
  have h := (normalMap x).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (normalMap_surjective x hx),
    finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] at h
  norm_num at h
  omega

theorem card_normal_plane_lines (x : Fin 3 → K) (hx : x ≠ 0) :
    Nat.card (ℙ K (normalMap x).ker) = Nat.card K + 1 :=
  card_lines (normal_plane_finrank x hx)

def lineRows {κ : Type*} (s : Finset (κ → V)) (p : ℙ K V) : Finset (κ → V) := by
  classical
  exact s.filter fun rows => ∀ i, rows i ∈ p.submodule

theorem card_rows_le_lines_mul [Finite V] {κ : Type*}
    (hV : Module.finrank K V = 2) (s : Finset (κ → V)) (B : ℕ)
    (hrows : ∀ rows ∈ s,
      Module.finrank K (Submodule.span K (Set.range rows)) ≤ 1)
    (hcount : ∀ p : ℙ K V,
      (lineRows s p).card ≤ B) :
    s.card ≤ (Nat.card K + 1) * B := by
  classical
  let : Fintype (ℙ K V) := Fintype.ofFinite (ℙ K V)
  let parts : ℙ K V → Finset (κ → V) :=
    fun p => lineRows s p
  have hcover : s ⊆ Finset.univ.biUnion parts := by
    intro rows hrow
    obtain ⟨p, hp⟩ := exists_line_containing_rows hV rows (hrows rows hrow)
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, by
      change rows ∈ lineRows s p
      simp only [lineRows, Finset.mem_filter]
      exact ⟨hrow, hp⟩⟩
  calc
    s.card ≤ (Finset.univ.biUnion parts).card := Finset.card_le_card hcover
    _ ≤ (Finset.univ : Finset (ℙ K V)).card * B :=
      Finset.card_biUnion_le_card_mul _ parts B (fun p _ => hcount p)
    _ = (Nat.card K + 1) * B := by
      rw [Finset.card_univ, Fintype.card_eq_nat_card, card_lines hV]

def lineFiber {α κ : Type*} (s : Finset α) (rows : α → κ → V)
    (p : ℙ K V) : Finset α := by
  classical
  exact s.filter fun a => ∀ i, rows a i ∈ p.submodule

theorem card_family_le_lines_mul [Finite V] {α κ : Type*}
    (hV : Module.finrank K V = 2) (s : Finset α) (rows : α → κ → V) (B : ℕ)
    (hrank : ∀ a ∈ s,
      Module.finrank K (Submodule.span K (Set.range (rows a))) ≤ 1)
    (hcount : ∀ p : ℙ K V, (lineFiber (K := K) s rows p).card ≤ B) :
    s.card ≤ (Nat.card K + 1) * B := by
  classical
  let : Fintype (ℙ K V) := Fintype.ofFinite (ℙ K V)
  have hcover : s ⊆ Finset.univ.biUnion (lineFiber (K := K) s rows) := by
    intro a ha
    obtain ⟨p, hp⟩ := exists_line_containing_rows hV (rows a) (hrank a ha)
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, by
      simp only [lineFiber, Finset.mem_filter]
      exact ⟨ha, hp⟩⟩
  calc
    s.card ≤ (Finset.univ.biUnion (lineFiber (K := K) s rows)).card := Finset.card_le_card hcover
    _ ≤ (Finset.univ : Finset (ℙ K V)).card * B :=
      Finset.card_biUnion_le_card_mul _ _ B (fun p _ => hcount p)
    _ = (Nat.card K + 1) * B := by
      rw [Finset.card_univ, Fintype.card_eq_nat_card, card_lines hV]

end Problem355.PlaneLines

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.IntegralPlaneReduction
namespace OAI


noncomputable section
namespace Problem355.IntegralPlaneReduction

abbrev Vector := Fin 3 → ℤ

def integralNormal (x : Vector) : Vector →ₗ[ℤ] ℤ := dotProductBilin ℤ ℤ x

def integralPlane (Λ : Submodule ℤ Vector) (x : Vector) : Submodule ℤ Vector :=
  Λ ⊓ (integralNormal x).ker

def reducedNormal (q : ℕ) (x : Vector) : Fin 3 → ZMod q := fun i => (x i : ZMod q)

@[simp] theorem mem_integralPlane (Λ : Submodule ℤ Vector) (x v : Vector) :
    v ∈ integralPlane Λ x ↔ v ∈ Λ ∧ dotProduct x v = 0 := Iff.rfl

def reductionHom (q : ℕ) [Fact q.Prime] (Λ : Submodule ℤ Vector) (x : Vector) :
    integralPlane Λ x →+ (PlaneLines.normalMap (reducedNormal q x)).ker where
  toFun v := ⟨fun i => ((v : Vector) i : ZMod q), by
    change dotProduct (reducedNormal q x) (fun i => ((v : Vector) i : ZMod q)) = 0
    have h := congrArg (fun z : ℤ => (z : ZMod q)) v.property.2
    simpa [integralNormal, reducedNormal, dotProduct] using h⟩
  map_zero' := by ext i; simp
  map_add' u v := by ext i; simp

@[simp] theorem reductionHom_apply (q : ℕ) [Fact q.Prime] (Λ : Submodule ℤ Vector) (x : Vector)
    (v : integralPlane Λ x) (i : Fin 3) :
    ((reductionHom q Λ x v : (PlaneLines.normalMap (reducedNormal q x)).ker) :
      Fin 3 → ZMod q) i = ((v : Vector) i : ZMod q) := rfl

theorem reductionHom_surjective (q : ℕ) [Fact q.Prime] (Λ : Submodule ℤ Vector) (x z : Vector)
    (hz : dotProduct x z = 1) (E : ℤ) (hE : IsUnit (E : ZMod q))
    (hΛ : ∀ w : Vector, E • w ∈ Λ) :
    Function.Surjective (reductionHom q Λ x) := by
  intro v
  obtain ⟨w, hwΛ, hwx, hwred⟩ := PlaneReduction.lift_orthogonal_mem q x z hz E hE Λ hΛ
    (v : Fin 3 → ZMod q) v.property
  refine ⟨⟨w, hwΛ, hwx⟩, ?_⟩
  apply Subtype.ext
  exact funext hwred

theorem reducedNormal_ne_zero (q : ℕ) [Nontrivial (ZMod q)] (x z : Vector)
    (hz : dotProduct x z = 1) : reducedNormal q x ≠ 0 :=
  PlaneReduction.normal_reduction_ne_zero q x z hz

open scoped LinearAlgebra.Projectivization

def lineLattice (q : ℕ) [Fact q.Prime] (Λ : Submodule ℤ Vector) (x : Vector)
    (p : ℙ (ZMod q) (PlaneLines.normalMap (reducedNormal q x)).ker) :
    AddSubgroup (integralPlane Λ x) :=
  p.submodule.toAddSubgroup.comap (reductionHom q Λ x)

theorem lineLattice_index (q : ℕ) [Fact q.Prime] (Λ : Submodule ℤ Vector) (x z : Vector)
    (hz : dotProduct x z = 1) (E : ℤ) (hE : IsUnit (E : ZMod q))
    (hΛ : ∀ w : Vector, E • w ∈ Λ)
    (p : ℙ (ZMod q) (PlaneLines.normalMap (reducedNormal q x)).ker) :
    (lineLattice q Λ x p).index = q := by
  have h := PlaneLines.line_preimage_index
    (PlaneLines.normal_plane_finrank (reducedNormal q x) (reducedNormal_ne_zero q x z hz))
    (reductionHom q Λ x) (reductionHom_surjective q Λ x z hz E hE hΛ) p
  simpa [lineLattice, Nat.card_eq_fintype_card, ZMod.card] using h

theorem card_lines (q : ℕ) [Fact q.Prime] (x z : Vector) (hz : dotProduct x z = 1) :
    Nat.card (ℙ (ZMod q) (PlaneLines.normalMap (reducedNormal q x)).ker) = q + 1 := by
  simpa [Nat.card_eq_fintype_card, ZMod.card] using
    PlaneLines.card_normal_plane_lines (reducedNormal q x) (reducedNormal_ne_zero q x z hz)

theorem equalCoordinate_index (q : ℕ) [Fact q.Prime] (Λ : Submodule ℤ Vector)
    (x z : Vector) (hz : dotProduct x z = 1) (E : ℤ) (hE : IsUnit (E : ZMod q))
    (hΛ : ∀ w : Vector, E • w ∈ Λ) (i j : Fin 3) (hij : i ≠ j)
    (hspan : ¬ ∃ a : ZMod q,
      reducedNormal q x = a • PlaneFunctional.coordinateDifference i j) :
    (PlaneFunctional.equalCoordinateSubgroup q (integralPlane Λ x).toAddSubgroup i j).index = q := by
  apply PlaneFunctional.equalCoordinateSubgroup_index q (reducedNormal q x)
    (reducedNormal_ne_zero q x z hz) i j hij hspan
  intro v hv
  obtain ⟨w, hwΛ, hwx, hwred⟩ :=
    PlaneReduction.lift_orthogonal_mem q x z hz E hE Λ hΛ v hv
  exact ⟨⟨w, hwΛ, hwx⟩, hwred⟩

end Problem355.IntegralPlaneReduction

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.FiniteIndexPlane
namespace OAI


namespace Problem355.FiniteIndexPlane

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E]

theorem discrete_of_le (Γ L : Submodule ℤ E) [DiscreteTopology L]
    (hΓL : Γ ≤ L) : DiscreteTopology Γ := by
  apply DiscreteTopology.of_continuous_injective
    (f := Submodule.inclusion hΓL) _ (Submodule.inclusion_injective hΓL)
  change Continuous (fun x : Γ => (⟨x.1, hΓL x.2⟩ : L))
  fun_prop

theorem relIndex_nsmul_mem (Γ L : Submodule ℤ E) (x : E) (hx : x ∈ L) :
    Γ.toAddSubgroup.relIndex L.toAddSubgroup • x ∈ Γ := by
  exact (Γ.toAddSubgroup.addSubgroupOf L.toAddSubgroup).nsmul_index_mem
    (⟨x, hx⟩ : L.toAddSubgroup)

theorem isZLattice_of_relIndex_ne_zero [NormedSpace ℝ E] (Γ L : Submodule ℤ E)
    [DiscreteTopology Γ] [DiscreteTopology L] [IsZLattice ℝ L]
    (hindex : Γ.toAddSubgroup.relIndex L.toAddSubgroup ≠ 0) :
    IsZLattice ℝ Γ := by
  constructor
  apply top_unique
  rw [← IsZLattice.span_top (K := ℝ) (L := L)]
  apply Submodule.span_le.mpr
  intro x hx
  change x ∈ Submodule.span ℝ (Γ : Set E)
  have hmem := Submodule.subset_span (R := ℝ) (relIndex_nsmul_mem Γ L x hx)
  have hreal : (Γ.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) ≠ 0 := by
    exact_mod_cast hindex
  have hscaled := (Submodule.span ℝ (Γ : Set E)).smul_mem
    (Γ.toAddSubgroup.relIndex L.toAddSubgroup : ℝ)⁻¹ hmem
  simpa only [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hreal, one_smul] using hscaled

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem covolume_eq_index_mul (Γ L : Submodule ℤ E)
    [DiscreteTopology Γ] [DiscreteTopology L] [IsZLattice ℝ Γ] [IsZLattice ℝ L]
    (hΓL : Γ ≤ L) :
    ZLattice.covolume Γ =
      (Γ.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) * ZLattice.covolume L := by
  have hvol := ZLattice.covolume_pos L volume
  exact (div_eq_iff hvol.ne').mp
    (ZLattice.covolume_div_covolume_eq_relIndex' Γ L hΓL)

theorem spanning_triples_card_le (hdim : Module.finrank ℝ E = 2)
    (Γ L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hΓL : Γ ≤ L) (m : ℕ) (hm : 0 < m)
    (hindex : Γ.toAddSubgroup.relIndex L.toAddSubgroup = m)
    (A : Finset (Fin 3 → Γ)) (R : ℝ) (hR : 0 ≤ R)
    (hA : ∀ a ∈ A, ∀ i, ‖(a i : E)‖ ≤ R)
    (hpair : ∀ a ∈ A, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : E), (a j : E)]) :
    (A.card : ℝ) ≤
      (9 * Real.pi * R ^ 2 / ((m : ℝ) * ZLattice.covolume L)) ^ 3 := by
  let : DiscreteTopology Γ := discrete_of_le Γ L hΓL
  let : IsZLattice ℝ Γ := isZLattice_of_relIndex_ne_zero Γ L (by omega)
  have h := LatticePacking.plane_spanning_triples_card_le hdim Γ A R hR hA hpair
  rwa [covolume_eq_index_mul Γ L hΓL, hindex] at h

end Problem355.FiniteIndexPlane

end OAI

-- OAI.Geometry.HeilbronnTriangle.EqualCoordinatePacking
namespace OAI


noncomputable section

namespace Problem355.EqualCoordinatePacking

open IntegralPlaneLattice

abbrev Vector := Fin 3 → ℤ

def embedding (x : Vector) (L : Submodule ℤ Vector) :
    integerPlaneIn x L →ₗ[ℤ] plane x :=
  (latticeIn x L).subtype.comp (kernelEquivIn x L).toLinearMap

theorem embedding_injective (x : Vector) (L : Submodule ℤ Vector) :
    Function.Injective (embedding x L) :=
  (Submodule.subtype_injective _).comp (kernelEquivIn x L).injective

@[simp] theorem embedding_coe (x : Vector) (L : Submodule ℤ Vector)
    (v : integerPlaneIn x L) :
    ((embedding x L v : plane x) : Ambient) = castVec v := rfl

def equalLattice (q : ℕ) [Fact q.Prime] (x : Vector)
    (L : Submodule ℤ Vector) (i j : Fin 3) : Submodule ℤ (plane x) :=
  ((PlaneFunctional.equalCoordinateSubgroup q (integerPlaneIn x L).toAddSubgroup i j).map
    (embedding x L).toAddMonoidHom).toIntSubmodule

theorem equalLattice_le (q : ℕ) [Fact q.Prime] (x : Vector)
    (L : Submodule ℤ Vector) (i j : Fin 3) :
    equalLattice q x L i j ≤ latticeIn x L := by
  rintro v ⟨w, hw, rfl⟩
  exact (kernelEquivIn x L w).property

theorem equalLattice_relIndex (q : ℕ) [Fact q.Prime]
    (x z : Vector) (hz : dotProduct x z = 1)
    (L : Submodule ℤ Vector) (E : ℤ) (hE : IsUnit (E : ZMod q))
    (hL : ∀ v : Vector, E • v ∈ L) (i j : Fin 3) (hij : i ≠ j)
    (hspan : ¬ ∃ a : ZMod q, (fun k => (x k : ZMod q)) =
      a • PlaneFunctional.coordinateDifference i j) :
    (equalLattice q x L i j).toAddSubgroup.relIndex (latticeIn x L).toAddSubgroup = q := by
  have htop : (⊤ : AddSubgroup (integerPlaneIn x L)).map
      (embedding x L).toAddMonoidHom = (latticeIn x L).toAddSubgroup := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (kernelEquivIn x L w).property
    · intro hv
      refine ⟨(kernelEquivIn x L).symm ⟨v, hv⟩, trivial, ?_⟩
      exact congrArg (fun w : latticeIn x L => (w : plane x))
        ((kernelEquivIn x L).apply_symm_apply ⟨v, hv⟩)
  change ((PlaneFunctional.equalCoordinateSubgroup q
    (integerPlaneIn x L).toAddSubgroup i j).map (embedding x L).toAddMonoidHom).relIndex
      (latticeIn x L).toAddSubgroup = q
  rw [← htop, AddSubgroup.relIndex_map_map_of_injective _ _ (embedding_injective x L),
    AddSubgroup.relIndex_top_right]
  exact IntegralPlaneReduction.equalCoordinate_index q L x z hz E hE hL i j hij hspan

def row (q : ℕ) [Fact q.Prime] (x : Vector) (L : Submodule ℤ Vector)
    (i j : Fin 3) (v : integerPlaneIn x L)
    (hv : ((v : Vector) i : ZMod q) = ((v : Vector) j : ZMod q)) :
    equalLattice q x L i j :=
  ⟨embedding x L v, ⟨v,
    (PlaneFunctional.mem_equalCoordinateSubgroup q
      (integerPlaneIn x L).toAddSubgroup i j v).mpr hv, rfl⟩⟩

theorem matrices_card_le (q : ℕ) [Fact q.Prime]
    (x z : Vector) (hz : dotProduct x z = 1)
    (L : Submodule ℤ Vector) (E : ℤ) (hE : IsUnit (E : ZMod q))
    (hL : ∀ v : Vector, E • v ∈ L) (i j : Fin 3) (hij : i ≠ j)
    (hspan : ¬ ∃ a : ZMod q, (fun k => (x k : ZMod q)) =
      a • PlaneFunctional.coordinateDifference i j)
    (A : Finset (Fin 3 → Vector)) (R : ℝ) (hR : 0 ≤ R)
    (hrow : ∀ a ∈ A, ∀ k, a k ∈ integerPlaneIn x L)
    (hcoord : ∀ a ∈ A, ∀ k, (a k i : ZMod q) = (a k j : ZMod q))
    (hnorm : ∀ a ∈ A, ∀ k, ‖castVec (a k)‖ ≤ R)
    (hpair : ∀ a ∈ A, ∃ k l : Fin 3,
      LinearIndependent ℝ ![castVec (a k), castVec (a l)]) :
    (A.card : ℝ) ≤
      (9 * Real.pi * R ^ 2 / ((q : ℝ) * ZLattice.covolume (latticeIn x L))) ^ 3 := by
  classical
  have hEne : E ≠ 0 := by
    intro he
    have hu := hE.ne_zero
    simp [he] at hu
  let : IsZLattice ℝ (latticeIn x L) := latticeIn_isZLattice x z hz L E hEne hL
  let T : {a // a ∈ A} → Fin 3 → equalLattice q x L i j := fun a k =>
    row q x L i j ⟨a.val k, hrow a.val a.property k⟩ (hcoord a.val a.property k)
  have hTinj : Function.Injective T := by
    intro a b hab
    apply Subtype.ext
    funext k t
    have he := congrArg
      (fun v : equalLattice q x L i j => ((v : plane x) : Ambient) t)
      (congrFun hab k)
    change (a.val k t : ℝ) = (b.val k t : ℝ) at he
    exact_mod_cast he
  have hcard : (A.attach.image T).card = A.card := by
    rw [Finset.card_image_of_injective _ hTinj, Finset.card_attach]
  have hbound := FiniteIndexPlane.spanning_triples_card_le
    (plane_finrank x z hz) (equalLattice q x L i j) (latticeIn x L)
    (equalLattice_le q x L i j) q (Fact.out : q.Prime).pos
    (equalLattice_relIndex q x z hz L E hE hL i j hij hspan)
    (A.attach.image T) R hR
    (by
      intro b hb k
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact hnorm a.val a.property k)
    (by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨k, l, hkl⟩ := hpair a.val a.property
      refine ⟨k, l, LinearIndependent.of_comp (plane x).subtype ?_⟩
      convert hkl using 1
      ext t
      fin_cases t <;> rfl)
  rwa [hcard] at hbound

end Problem355.EqualCoordinatePacking

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.ZeroEqualMatrices
namespace OAI


noncomputable section

namespace Problem355.ZeroEqualAdditional

open IntegralPlaneLattice

theorem weighted_matrix_shell_bound
    (q : ℕ) [Fact q.Prime] (L : Submodule ℤ (Fin 3 → ℤ))
    (E : ℤ) (hE : IsUnit (E : ZMod q)) (hL : ∀ v, E • v ∈ L)
    (i j : Fin 3) (hij : i ≠ j)
    (S : Finset (Fin 3 → ℤ)) (z : (Fin 3 → ℤ) → (Fin 3 → ℤ))
    (hz : ∀ x ∈ S, dotProduct x (z x) = 1)
    (hspan : ∀ x ∈ S, ¬ ∃ a : ZMod q, (fun k => (x k : ZMod q)) =
      a • PlaneFunctional.coordinateDifference i j)
    (A : (Fin 3 → ℤ) → Finset (Fin 3 → Fin 3 → ℤ))
    (weight : (Fin 3 → Fin 3 → ℤ) → ℝ)
    (R X I h W : ℝ) (hR : 1 ≤ R) (hX : 0 ≤ X) (hI : 0 < I) (hW : 0 ≤ W)
    (g : (Fin 3 → ℤ) → ℝ)
    (hshell : ∀ x ∈ S, R ≤ ‖LatticeBox.realVector x‖ ∧
      ‖LatticeBox.realVector x‖ ≤ 2 * R)
    (hg : ∀ x ∈ S, 0 < g x)
    (hpairing : ∀ x ∈ S, g x ^ 3 ≤ I * h ^ 2)
    (hcovol : ∀ x ∈ S, ZLattice.covolume (latticeIn x L) =
      I * ‖LatticeBox.realVector x‖ / g x)
    (hrow : ∀ x ∈ S, ∀ a ∈ A x, ∀ k, a k ∈ integerPlaneIn x L)
    (hcoord : ∀ x ∈ S, ∀ a ∈ A x, ∀ k, (a k i : ZMod q) = (a k j : ZMod q))
    (hnorm : ∀ x ∈ S, ∀ a ∈ A x, ∀ k, ‖castVec (a k)‖ ≤ X)
    (hpair : ∀ x ∈ S, ∀ a ∈ A x, ∃ k l : Fin 3,
      LinearIndependent ℝ ![castVec (a k), castVec (a l)])
    (hweight : ∀ x ∈ S, ∀ a ∈ A x, weight a ≤ W) :
    ∑ x ∈ S, ∑ a ∈ A x, weight a ≤
      125 * W * (9 * Real.pi) ^ 3 * X ^ 6 * h ^ 2 / ((q : ℝ) ^ 3 * I ^ 2) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  apply sum_shell_bound S R X I h q W hR hI hq hW g
    (fun x => ∑ a ∈ A x, weight a) hshell hg hpairing
  intro x hx
  have hc := EqualCoordinatePacking.matrices_card_le q x (z x) (hz x hx)
    L E hE hL i j hij (hspan x hx) (A x) X hX
    (hrow x hx) (hcoord x hx) (hnorm x hx) (hpair x hx)
  rw [hcovol x hx] at hc
  calc
    ∑ a ∈ A x, weight a ≤ ∑ _a ∈ A x, W := Finset.sum_le_sum (hweight x hx)
    _ = W * ((A x).card : ℝ) := by simp [mul_comm]
    _ ≤ W * (9 * Real.pi * X ^ 2 /
        ((q : ℝ) * (I * ‖LatticeBox.realVector x‖ / g x))) ^ 3 :=
      mul_le_mul_of_nonneg_left hc hW

end Problem355.ZeroEqualAdditional

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.RowLatticeEqualShell
namespace OAI


noncomputable section

namespace Problem355.RowLatticeEqualShell

open Matrix IntegralPlaneLattice PrimitiveNormal PairingDivisor
open scoped BigOperators

theorem weighted_matrix_shell_bound
    (q : ℕ) [Fact q.Prime] (L : Submodule ℤ (Fin 3 → ℤ))
    (E : ℕ) (hE : 0 < E) (hEq : IsUnit (E : ZMod q))
    (hcontain : ∀ v : Fin 3 → ℤ, E • v ∈ L)
    (i j : Fin 3) (hij : i ≠ j)
    (S : Finset (Fin 3 → ℤ))
    (hprimitive : ∀ x ∈ S, IsPrimitive x)
    (hspan : ∀ x ∈ S, ¬ ∃ a : ZMod q, (fun k => (x k : ZMod q)) =
      a • PlaneFunctional.coordinateDifference i j)
    (F : (Fin 3 → ℤ) → Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (hF : ∀ x ∈ S, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ k, A k ∈ L)
    (W : Matrix (Fin 3) (Fin 3) ℤ → ℝ)
    (R N I h W₀ : ℝ) (hR : 1 ≤ R) (hN : 0 ≤ N)
    (hI : 0 < I) (hW₀ : 0 ≤ W₀)
    (hindex : (L.toAddSubgroup.index : ℝ) = I)
    (hEbound : (E : ℝ) ^ 3 ≤ I * h ^ 2)
    (hshell : ∀ x ∈ S, R ≤ ‖toEuclidean x‖ ∧ ‖toEuclidean x‖ ≤ 2 * R)
    (hequal : ∀ x ∈ S, ∀ A ∈ F x, ∀ k, (A k i : ZMod q) = (A k j : ZMod q))
    (hcoord : ∀ x ∈ S, ∀ A ∈ F x, ∀ k l, |(A k l : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ S, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (hW : ∀ x ∈ S, ∀ A ∈ F x, W A ≤ W₀) :
    (∑ x ∈ S, ∑ A ∈ F x, W A) ≤
      125 * (144 * Real.pi) ^ 3 * W₀ * N ^ 6 * h ^ 2 /
        ((q : ℝ) ^ 3 * I ^ 2) := by
  classical
  let z : (Fin 3 → ℤ) → Fin 3 → ℤ := fun x =>
    if hx : IsPrimitive x then
      Classical.choose ((isPrimitive_iff_exists_dot_eq_one x).mp hx)
    else 0
  have hz : ∀ x ∈ S, dotProduct x (z x) = 1 := by
    intro x hx
    dsimp [z]
    rw [dite_eq_left (hprimitive x hx)]
    exact Classical.choose_spec ((isPrimitive_iff_exists_dot_eq_one x).mp
      (hprimitive x hx))
  let g : (Fin 3 → ℤ) → ℝ := fun x => (pairingDivisor L.toAddSubgroup x : ℝ)
  have hgdata (x : Fin 3 → ℤ) (hx : x ∈ S) :
      0 < pairingDivisor L.toAddSubgroup x ∧ pairingDivisor L.toAddSubgroup x ∣ E :=
    pairingDivisor_pos_and_dvd L.toAddSubgroup x (z x) (hz x hx) E hE hcontain
  have hg : ∀ x ∈ S, 0 < g x := by
    intro x hx
    dsimp [g]
    exact_mod_cast (hgdata x hx).1
  have hg3 : ∀ x ∈ S, g x ^ 3 ≤ I * h ^ 2 := by
    intro x hx
    have hle : g x ≤ (E : ℝ) := by
      dsimp [g]
      exact_mod_cast Nat.le_of_dvd hE (hgdata x hx).2
    exact (pow_le_pow_left₀ (hg x hx).le hle 3).trans hEbound
  have hcov : ∀ x ∈ S, ZLattice.covolume (latticeIn x L) =
      I * ‖LatticeBox.realVector x‖ / g x := by
    intro x hx
    have hc := ZeroAffineShell.canonical_pairing_covolume x (hprimitive x hx)
      L E hE hcontain
    rw [hindex] at hc
    exact hc
  have hrow : ∀ x ∈ S, ∀ A ∈ F x, ∀ k, A k ∈ integerPlaneIn x L := by
    intro x hx A hA k
    refine ⟨(hF x hx A hA).2 k, ?_⟩
    change x ⬝ᵥ A k = 0
    rw [dotProduct_comm]
    exact congrFun (hF x hx A hA).1 k
  have hnorm : ∀ x ∈ S, ∀ A ∈ F x, ∀ k, ‖castVec (A k)‖ ≤ 4 * N := by
    intro x hx A hA k
    exact PlaneRowTransport.norm_rows_le_four_mul x
      ⟨A, (hF x hx A hA).1⟩ k hN (hcoord x hx A hA k)
  have hpair : ∀ x ∈ S, ∀ A ∈ F x, ∃ k l : Fin 3,
      LinearIndependent ℝ ![castVec (A k), castVec (A l)] := by
    intro x hx A hA
    obtain ⟨s, t, hs, ht, hne⟩ := hproj x hx A hA
    obtain ⟨k, _, hk⟩ := PlaneRowTransport.exists_minor_of_projected_columns_ne
      A s t hs ht hne
    refine ⟨k, 2, PlaneRowTransport.linearIndependent_of_minor_ne_zero
      (castVec (A k)) (castVec (A 2)) s t ?_⟩
    simp only [castVec_apply]
    exact_mod_cast hk
  have hb := ZeroEqualAdditional.weighted_matrix_shell_bound q L (E : ℤ)
    (by simpa using hEq) (by simpa only [Nat.cast_smul_eq_nsmul] using hcontain)
    i j hij S z hz hspan F W R (4 * N) I h W₀ hR (by positivity) hI hW₀
    g hshell hg hg3 hcov hrow hequal hnorm hpair hW
  calc
    _ ≤ 125 * W₀ * (9 * Real.pi) ^ 3 * (4 * N) ^ 6 * h ^ 2 /
        ((q : ℝ) ^ 3 * I ^ 2) := hb
    _ = _ := by ring

end Problem355.RowLatticeEqualShell

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.LatticeResidues
namespace OAI


namespace Problem355.LatticeResidues

open Finset

theorem eq_of_ediv_eq_of_emod_eq {a b q : ℤ}
    (hdiv : a / q = b / q) (hmod : a % q = b % q) : a = b := by
  calc
    a = a / q * q + a % q := (Int.ediv_mul_add_emod a q).symm
    _ = b / q * q + b % q := by rw [hdiv, hmod]
    _ = b := Int.ediv_mul_add_emod b q

theorem card_residue_interval_le (S : Finset ℤ) (lo hi q r : ℤ)
    (hq : 0 < q)
    (hS : ∀ x ∈ S, lo ≤ x ∧ x ≤ hi ∧ x % q = r) :
    S.card ≤ (hi / q - lo / q + 1).toNat := by
  have hinj : Set.InjOn (fun x : ℤ => x / q) S := by
    intro a ha b hb hab
    exact eq_of_ediv_eq_of_emod_eq hab ((hS a ha).2.2.trans (hS b hb).2.2.symm)
  have hsub : S.image (fun x : ℤ => x / q) ⊆ Icc (lo / q) (hi / q) := by
    intro x hx
    rcases mem_image.mp hx with ⟨a, ha, rfl⟩
    exact mem_Icc.mpr ⟨Int.ediv_le_ediv hq (hS a ha).1,
      Int.ediv_le_ediv hq (hS a ha).2.1⟩
  calc
    S.card = (S.image (fun x : ℤ => x / q)).card := (card_image_of_injOn hinj).symm
    _ ≤ (Icc (lo / q) (hi / q)).card := card_le_card hsub
    _ = (hi / q - lo / q + 1).toNat := by
      rw [Int.card_Icc]
      congr 1
      omega

theorem card_residue_box_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset (ι → ℤ)) (lo hi r : ι → ℤ) (q : ℤ)
    (hq : 0 < q)
    (hS : ∀ x ∈ S, ∀ i, lo i ≤ x i ∧ x i ≤ hi i ∧ x i % q = r i) :
    S.card ≤ ∏ i, (hi i / q - lo i / q + 1).toNat := by
  classical
  let T : ι → Finset ℤ := fun i => (Icc (lo i) (hi i)).filter (fun x => x % q = r i)
  have hsub : S ⊆ Fintype.piFinset T := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hS x hx i).1, (hS x hx i).2.1⟩,
      (hS x hx i).2.2⟩
  calc
    S.card ≤ (Fintype.piFinset T).card := card_le_card hsub
    _ = ∏ i, (T i).card := Fintype.card_piFinset T
    _ ≤ ∏ i, (hi i / q - lo i / q + 1).toNat := by
      apply prod_le_prod
      intro i _
      apply card_residue_interval_le (T i) (lo i) (hi i) q (r i) hq
      intro x hx
      rcases mem_filter.mp hx with ⟨hbox, hmod⟩
      exact ⟨(mem_Icc.mp hbox).1, (mem_Icc.mp hbox).2, hmod⟩

theorem card_residue_cube_le (d : ℕ) (S : Finset (Fin d → ℤ))
    (lo hi q : ℤ) (r : Fin d → ℤ) (hq : 0 < q)
    (hS : ∀ x ∈ S, ∀ i, lo ≤ x i ∧ x i ≤ hi ∧ x i % q = r i) :
    S.card ≤ (hi / q - lo / q + 1).toNat ^ d := by
  simpa using card_residue_box_le S (fun _ => lo) (fun _ => hi) r q hq hS

theorem card_residue_classes_cube_le (d : ℕ) (S A : Finset (Fin d → ℤ))
    (lo hi q : ℤ) (hq : 0 < q)
    (hbox : ∀ x ∈ S, ∀ i, lo ≤ x i ∧ x i ≤ hi)
    (hres : ∀ x ∈ S, (fun i => x i % q) ∈ A) :
    S.card ≤ A.card * (hi / q - lo / q + 1).toNat ^ d := by
  classical
  calc
    S.card = ∑ r ∈ A, (S.filter (fun x => (fun i => x i % q) = r)).card :=
      card_eq_sum_card_fiberwise hres
    _ ≤ ∑ _r ∈ A, (hi / q - lo / q + 1).toNat ^ d := by
      apply sum_le_sum
      intro r _hr
      apply card_residue_cube_le d _ lo hi q r hq
      intro x hx i
      rcases mem_filter.mp hx with ⟨hxS, hxres⟩
      exact ⟨(hbox x hxS i).1, (hbox x hxS i).2, congrFun hxres i⟩
    _ = A.card * (hi / q - lo / q + 1).toNat ^ d := by simp

theorem symmetric_quotient_bound (R q : ℤ) (_hR : 0 ≤ R) (hq : 0 < q) :
    (R / q - (-R) / q + 1).toNat ≤ (2 * (R / q) + 2).toNat := by
  apply Int.toNat_le_toNat
  rw [Int.neg_ediv]
  have hsign : q.sign = 1 := Int.sign_eq_one_of_pos hq
  rw [hsign]
  split_ifs <;> omega

theorem card_symmetric_residue_classes_le (d : ℕ) (S A : Finset (Fin d → ℤ))
    (R q : ℤ) (hR : 0 ≤ R) (hq : 0 < q)
    (hbox : ∀ x ∈ S, ∀ i, -R ≤ x i ∧ x i ≤ R)
    (hres : ∀ x ∈ S, (fun i => x i % q) ∈ A) :
    S.card ≤ A.card * (2 * (R / q) + 2).toNat ^ d := by
  exact (card_residue_classes_cube_le d S A (-R) R q hq hbox hres).trans
    (Nat.mul_le_mul_left A.card (Nat.pow_le_pow_left (symmetric_quotient_bound R q hR hq) d))

theorem card_symmetric_residue_classes_mul_pow_le (d : ℕ)
    (S A : Finset (Fin d → ℤ)) (R q : ℕ) (hq : 0 < q) (hqR : q ≤ R)
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ (R : ℤ))
    (hres : ∀ x ∈ S, (fun i => x i % (q : ℤ)) ∈ A) :
    S.card * q ^ d ≤ A.card * (4 * R) ^ d := by
  have hs : S.card ≤ A.card * (2 * (R / q) + 2) ^ d := by
    have h := card_symmetric_residue_classes_le d S A (R : ℤ) (q : ℤ)
      (by positivity) (by exact_mod_cast hq) hbox hres
    rw [← Int.natCast_ediv, ← Nat.cast_ofNat, ← Nat.cast_mul,
      ← Nat.cast_ofNat, ← Nat.cast_add, Int.toNat_natCast] at h
    exact h
  have hscale : (2 * (R / q) + 2) * q ≤ 4 * R := by
    have hfloor : R / q * q ≤ R := Nat.div_mul_le_self R q
    nlinarith
  calc
    S.card * q ^ d ≤ (A.card * (2 * (R / q) + 2) ^ d) * q ^ d :=
      Nat.mul_le_mul_right (q ^ d) hs
    _ = A.card * ((2 * (R / q) + 2) * q) ^ d := by rw [mul_pow]; ring
    _ ≤ A.card * (4 * R) ^ d :=
      Nat.mul_le_mul_left A.card (Nat.pow_le_pow_left hscale d)

theorem card_thin_residue_classes_mul_sq_le
    (S A : Finset (Fin 3 → ℤ)) (R q : ℕ) (hq : 0 < q) (hqR : q ≤ R)
    (hA : A.card ≤ q)
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ (R : ℤ))
    (hres : ∀ x ∈ S, (fun i => x i % (q : ℤ)) ∈ A) :
    S.card * q ^ 2 ≤ (4 * R) ^ 3 := by
  have h := card_symmetric_residue_classes_mul_pow_le 3 S A R q hq hqR hbox hres
  have h' : (S.card * q ^ 2) * q ≤ ((4 * R) ^ 3) * q := by
    calc
      (S.card * q ^ 2) * q = S.card * q ^ 3 := by ring
      _ ≤ A.card * (4 * R) ^ 3 := h
      _ ≤ q * (4 * R) ^ 3 := Nat.mul_le_mul_right _ hA
      _ = ((4 * R) ^ 3) * q := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right h' hq

theorem card_modular_line_mul_sq_le
    (S : Finset (Fin 3 → ℤ)) (R q : ℕ) (hq : 0 < q) (hqR : q ≤ R)
    (delta : Fin 3 → ZMod q)
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ (R : ℤ))
    (hline : ∀ x ∈ S, ∃ a : ZMod q, ∀ i, (x i : ZMod q) = a * delta i) :
    S.card * q ^ 2 ≤ (4 * R) ^ 3 := by
  classical
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let A : Finset (Fin 3 → ℤ) :=
    univ.image (fun a : ZMod q => fun i => ((a * delta i).val : ℤ))
  apply card_thin_residue_classes_mul_sq_le S A R q hq hqR
  · calc
      A.card ≤ (univ : Finset (ZMod q)).card := card_image_le
      _ = q := by simp
  · exact hbox
  · intro x hx
    obtain ⟨a, ha⟩ := hline x hx
    apply mem_image.mpr
    refine ⟨a, mem_univ _, ?_⟩
    funext i
    rw [← ha i, ZMod.val_intCast]

end Problem355.LatticeResidues

end OAI

-- OAI.Geometry.HeilbronnTriangle.SpecialNormals
namespace OAI


namespace Problem355.SpecialNormals

variable {ι : Type*} [DecidableEq ι]

theorem outside_coordinate_zero {R : Type*} [CommRing R]
    (v : ι → R) (i j k : ι) (hki : k ≠ i) (hkj : k ≠ j)
    (hv : v ∈ Submodule.span R {Pi.single i (1 : R) - Pi.single j 1}) :
    v k = 0 := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv
  have hk := congrFun ha k
  simpa [hki, hkj, Ne.symm hki, Ne.symm hkj] using hk.symm

theorem outside_coordinate_dvd (q : ℕ) (x : ι → ℤ)
    (i j k : ι) (hki : k ≠ i) (hkj : k ≠ j)
    (hx : (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1}) :
    (q : ℤ) ∣ x k := by
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x k) q).mp
    (outside_coordinate_zero _ i j k hki hkj hx)

theorem modulus_le_outside_natAbs (q : ℕ) (x : ι → ℤ)
    (i j k : ι) (hki : k ≠ i) (hkj : k ≠ j) (hxk : x k ≠ 0)
    (hx : (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1}) :
    q ≤ (x k).natAbs := by
  simpa using Int.natAbs_le_of_dvd_ne_zero
    (outside_coordinate_dvd q x i j k hki hkj hx) hxk

theorem half_modulus_lt_shell (q : ℕ) (x : ι → ℤ)
    (i j k : ι) (hki : k ≠ i) (hkj : k ≠ j) (hxk : x k ≠ 0)
    (hx : (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1})
    (R : ℝ) (hR : ((x k).natAbs : ℝ) < 2 * R) :
    (q : ℝ) / 2 < R := by
  have hq : (q : ℝ) ≤ (x k).natAbs := by
    exact_mod_cast modulus_le_outside_natAbs q x i j k hki hkj hxk hx
  linarith

theorem card_difference_line {q : ℕ} [Fact q.Prime]
    {i j : ι} (hij : i ≠ j) :
    Nat.card (Submodule.span (ZMod q)
      {(Pi.single i (1 : ZMod q) - Pi.single j 1 : ι → ZMod q)}) = q := by
  have hd : (Pi.single i (1 : ZMod q) - Pi.single j 1 : ι → ZMod q) ≠ 0 := by
    intro hz
    have hi := congrFun hz i
    simp [hij] at hi
  rw [← Nat.card_congr (LinearEquiv.toSpanNonzeroSingleton (ZMod q)
    (ι → ZMod q) _ hd).toEquiv, Nat.card_eq_fintype_card, ZMod.card]

theorem card_le_modulus_mul_fiber_bound [Fintype ι]
    {q : ℕ} [Fact q.Prime] {i j : ι} (hij : i ≠ j)
    (S : Finset (ι → ℤ)) (M : ℕ)
    (hS : ∀ x ∈ S, (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1})
    (hbound : ∀ y : ι → ZMod q,
      (S.filter fun x => (fun t => (x t : ZMod q)) = y).card ≤ M) :
    S.card ≤ q * M := by
  classical
  let L : Set (ι → ZMod q) :=
    ↑(Submodule.span (ZMod q)
      {(Pi.single i (1 : ZMod q) - Pi.single j 1 : ι → ZMod q)})
  have hcard : L.toFinset.card = q := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact card_difference_line hij
  by_contra hn
  have hlt : L.toFinset.card * M < S.card := by
    rw [hcard]
    exact lt_of_not_ge hn
  obtain ⟨y, hy, hlarge⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := S) (t := L.toFinset) (f := fun x => fun t => (x t : ZMod q))
      (fun x hx => Set.mem_toFinset.mpr (hS x hx)) hlt
  exact (not_lt_of_ge (hbound y)) hlarge

theorem card_exceptional_normals_mul_sq_le
    (S : Finset (Fin 3 → ℤ)) (R q : ℕ) (hq : 0 < q)
    (i j k : Fin 3) (hki : k ≠ i) (hkj : k ≠ j)
    (hbox : ∀ x ∈ S, ∀ t, -(R : ℤ) ≤ x t ∧ x t ≤ (R : ℤ))
    (hnonzero : ∀ x ∈ S, x k ≠ 0)
    (hline : ∀ x ∈ S, (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1}) :
    S.card * q ^ 2 ≤ (4 * R) ^ 3 := by
  classical
  rcases S.eq_empty_or_nonempty with hS | ⟨x, hx⟩
  · simp [hS]
  have hheight : (x k).natAbs ≤ R := by
    have h := abs_le.mpr (hbox x hx k)
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  have hqR : q ≤ R :=
    (modulus_le_outside_natAbs q x i j k hki hkj (hnonzero x hx) (hline x hx)).trans hheight
  apply LatticeResidues.card_modular_line_mul_sq_le S R q hq hqR
    (Pi.single i 1 - Pi.single j 1) hbox
  intro y hy
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hline y hy)
  refine ⟨a, fun t => ?_⟩
  simpa only [Pi.smul_apply, smul_eq_mul] using (congrFun ha t).symm

theorem card_exceptional_normals_le
    (S : Finset (Fin 3 → ℤ)) (R q : ℕ) (hq : 0 < q)
    (i j k : Fin 3) (hki : k ≠ i) (hkj : k ≠ j)
    (hbox : ∀ x ∈ S, ∀ t, -(R : ℤ) ≤ x t ∧ x t ≤ (R : ℤ))
    (hnonzero : ∀ x ∈ S, x k ≠ 0)
    (hline : ∀ x ∈ S, (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1}) :
    (S.card : ℝ) ≤ 64 * (R : ℝ) ^ 3 / (q : ℝ) ^ 2 := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  apply (le_div_iff₀ (sq_pos_of_pos hqpos)).mpr
  have h := card_exceptional_normals_mul_sq_le S R q hq i j k hki hkj hbox hnonzero hline
  have hreal : (S.card : ℝ) * (q : ℝ) ^ 2 ≤ (4 * (R : ℝ)) ^ 3 := by
    exact_mod_cast h
  nlinarith

end Problem355.SpecialNormals

end OAI

-- OAI.Geometry.HeilbronnTriangle.SpecialRankTwo
namespace OAI


namespace Problem355.SpecialRankTwo

open scoped BigOperators

theorem sum_weights_le {α : Type*} (A : Finset α) (W : α → ℝ)
    (M C : ℝ) (hM : 0 ≤ M) (hW : ∀ a ∈ A, W a ≤ M)
    (hc : (A.card : ℝ) ≤ C) : ∑ a ∈ A, W a ≤ M * C := by
  calc
    ∑ a ∈ A, W a ≤ ∑ _a ∈ A, M := Finset.sum_le_sum hW
    _ = M * (A.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_comm _ _
    _ ≤ M * C := mul_le_mul_of_nonneg_left hc hM

theorem weighted_bound_of_covol_cube {T N R I h M J : ℝ}
    (_hN : 0 ≤ N) (hR : 0 < R) (hI : 0 < I) (hM : 0 ≤ M)
    (hJ : 0 < J) (hcov : I ^ 2 * R ^ 3 ≤ h ^ 2 * J ^ 3)
    (hcount : T ≤ M * (9 * Real.pi * (4 * N) ^ 2 / J) ^ 3) :
    T ≤ (144 * Real.pi) ^ 3 * M * N ^ 6 * h ^ 2 / (I ^ 2 * R ^ 3) := by
  have hden : 0 < I ^ 2 * R ^ 3 := by positivity
  have hinv : 1 / J ^ 3 ≤ h ^ 2 / (I ^ 2 * R ^ 3) := by
    apply (div_le_div_iff₀ (by positivity) hden).mpr
    simpa using hcov
  calc
    T ≤ M * (9 * Real.pi * (4 * N) ^ 2 / J) ^ 3 := hcount
    _ = ((144 * Real.pi) ^ 3 * M * N ^ 6) * (1 / J ^ 3) := by ring
    _ ≤ ((144 * Real.pi) ^ 3 * M * N ^ 6) *
        (h ^ 2 / (I ^ 2 * R ^ 3)) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = _ := by ring

section OnePlane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem weighted_spanning_triples_le
    (hdim : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (A : Finset (Fin 3 → L)) (W : (Fin 3 → L) → ℝ)
    (R M : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hA : ∀ a ∈ A, ∀ i, ‖(a i : E)‖ ≤ R)
    (hpair : ∀ a ∈ A, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : E), (a j : E)])
    (hW : ∀ a ∈ A, W a ≤ M) :
    ∑ a ∈ A, W a ≤ M * (9 * Real.pi * R ^ 2 / ZLattice.covolume L) ^ 3 := by
  have hc : (A.card : ℝ) ≤ (9 * Real.pi * R ^ 2 / ZLattice.covolume L) ^ 3 :=
    LatticePacking.plane_spanning_triples_card_le (E := E) hdim L A R hR hA hpair
  exact sum_weights_le A W M _ hM hW hc

theorem weighted_spanning_triples_le_shell
    (hdim : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (A : Finset (Fin 3 → L)) (W : (Fin 3 → L) → ℝ)
    (N R I h M : ℝ) (hN : 0 ≤ N) (hR : 0 < R) (hI : 0 < I)
    (hM : 0 ≤ M)
    (hA : ∀ a ∈ A, ∀ i, ‖(a i : E)‖ ≤ 4 * N)
    (hpair : ∀ a ∈ A, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : E), (a j : E)])
    (hW : ∀ a ∈ A, W a ≤ M)
    (hcov : I ^ 2 * R ^ 3 ≤ h ^ 2 * ZLattice.covolume L ^ 3) :
    ∑ a ∈ A, W a ≤ (144 * Real.pi) ^ 3 * M * N ^ 6 * h ^ 2 /
      (I ^ 2 * R ^ 3) := by
  exact weighted_bound_of_covol_cube hN hR hI hM
    (ZLattice.covolume_pos L MeasureTheory.volume) hcov
    (weighted_spanning_triples_le hdim L A W (4 * N) M
      (by positivity) hM hA hpair hW)

end OnePlane

theorem covolume_cube_lower {I R r g h J : ℝ}
    (hI : 0 < I) (hR : 0 ≤ R) (hr : R ≤ r) (hg : 0 < g)
    (hJ : J = I * r / g) (hg3 : g ^ 3 ≤ I * h ^ 2) :
    I ^ 2 * R ^ 3 ≤ h ^ 2 * J ^ 3 := by
  have hr0 : 0 ≤ r := hR.trans hr
  have hpow : R ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hR hr 3
  have hmul : I ^ 2 * R ^ 3 * g ^ 3 ≤ I ^ 3 * r ^ 3 * h ^ 2 := by
    calc
      I ^ 2 * R ^ 3 * g ^ 3 ≤ I ^ 2 * r ^ 3 * g ^ 3 := by gcongr
      _ ≤ I ^ 2 * r ^ 3 * (I * h ^ 2) :=
        mul_le_mul_of_nonneg_left hg3 (by positivity)
      _ = _ := by ring
  rw [hJ, div_pow, ← mul_div_assoc]
  apply (le_div_iff₀ (by positivity : 0 < g ^ 3)).mpr
  nlinarith only [hmul]

theorem special_rank_two_shell
    (E : (Fin 3 → ℤ) → Type*)
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [∀ x, FiniteDimensional ℝ (E x)]
    [∀ x, MeasurableSpace (E x)] [∀ x, BorelSpace (E x)]
    (L : ∀ x, Submodule ℤ (E x))
    [∀ x, DiscreteTopology (L x)] [∀ x, IsZLattice ℝ (L x)]
    (S : Finset (Fin 3 → ℤ))
    (A : ∀ x, Finset (Fin 3 → L x))
    (W : ∀ x, (Fin 3 → L x) → ℝ)
    (R q : ℕ) (hR : 0 < R) (hq : 0 < q)
    (i j k : Fin 3) (hki : k ≠ i) (hkj : k ≠ j)
    (hbox : ∀ x ∈ S, ∀ t,
      -((2 * R : ℕ) : ℤ) ≤ x t ∧ x t ≤ ((2 * R : ℕ) : ℤ))
    (hnonzero : ∀ x ∈ S, x k ≠ 0)
    (hline : ∀ x ∈ S, (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1})
    (N I h Cw : ℝ) (hN : 0 ≤ N) (hI : 0 < I) (hCw : 0 ≤ Cw)
    (hparam : h ^ 14 ≤ (q : ℝ))
    (hdim : ∀ x ∈ S, Module.finrank ℝ (E x) = 2)
    (hA : ∀ x ∈ S, ∀ a ∈ A x, ∀ t, ‖(a t : E x)‖ ≤ 4 * N)
    (hpair : ∀ x ∈ S, ∀ a ∈ A x, ∃ s t : Fin 3,
      LinearIndependent ℝ ![(a s : E x), (a t : E x)])
    (hW : ∀ x ∈ S, ∀ a ∈ A x, W x a ≤ Cw * (q : ℝ) * h ^ 12)
    (hcov : ∀ x ∈ S,
      I ^ 2 * (R : ℝ) ^ 3 ≤ h ^ 2 * ZLattice.covolume (L x) ^ 3) :
    ∑ x ∈ S, ∑ a ∈ A x, W x a ≤
      512 * (144 * Real.pi) ^ 3 * Cw * N ^ 6 / I ^ 2 := by
  have hRreal : (0 : ℝ) < R := by exact_mod_cast hR
  have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
  let F : ℝ := (144 * Real.pi) ^ 3 * (Cw * (q : ℝ) * h ^ 12) *
    N ^ 6 * h ^ 2 / (I ^ 2 * (R : ℝ) ^ 3)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hfiber : ∀ x ∈ S, ∑ a ∈ A x, W x a ≤ F := by
    intro x hx
    exact weighted_spanning_triples_le_shell (hdim x hx) (L x) (A x) (W x)
      N R I h (Cw * (q : ℝ) * h ^ 12) hN hRreal hI (by positivity)
      (hA x hx) (hpair x hx) (hW x hx) (hcov x hx)
  have hcard : (S.card : ℝ) ≤ 512 * (R : ℝ) ^ 3 / (q : ℝ) ^ 2 := by
    calc
      (S.card : ℝ) ≤ 64 * ((2 * R : ℕ) : ℝ) ^ 3 / (q : ℝ) ^ 2 :=
        SpecialNormals.card_exceptional_normals_le S (2 * R) q hq
          i j k hki hkj hbox hnonzero hline
      _ = _ := by push_cast; ring
  have hratio : h ^ 14 / (q : ℝ) ≤ 1 :=
    (div_le_one hqreal).mpr hparam
  calc
    ∑ x ∈ S, ∑ a ∈ A x, W x a ≤ ∑ _x ∈ S, F :=
      Finset.sum_le_sum hfiber
    _ = (S.card : ℝ) * F := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (512 * (R : ℝ) ^ 3 / (q : ℝ) ^ 2) * F :=
      mul_le_mul_of_nonneg_right hcard hF
    _ = (512 * (144 * Real.pi) ^ 3 * Cw * N ^ 6 / I ^ 2) *
        (h ^ 14 / (q : ℝ)) := by
      dsimp [F]
      field_simp
    _ ≤ (512 * (144 * Real.pi) ^ 3 * Cw * N ^ 6 / I ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := mul_one _

theorem special_rank_two_shell_subtype
    (S : Finset (Fin 3 → ℤ)) (E : S → Type*)
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [∀ x, FiniteDimensional ℝ (E x)]
    [∀ x, MeasurableSpace (E x)] [∀ x, BorelSpace (E x)]
    (L : ∀ x, Submodule ℤ (E x))
    [∀ x, DiscreteTopology (L x)] [∀ x, IsZLattice ℝ (L x)]
    (A : ∀ x, Finset (Fin 3 → L x))
    (W : ∀ x, (Fin 3 → L x) → ℝ)
    (R q : ℕ) (hR : 0 < R) (hq : 0 < q)
    (i j k : Fin 3) (hki : k ≠ i) (hkj : k ≠ j)
    (hbox : ∀ x ∈ S, ∀ t,
      -((2 * R : ℕ) : ℤ) ≤ x t ∧ x t ≤ ((2 * R : ℕ) : ℤ))
    (hnonzero : ∀ x ∈ S, x k ≠ 0)
    (hline : ∀ x ∈ S, (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1})
    (N I h Cw : ℝ) (hN : 0 ≤ N) (hI : 0 < I) (hCw : 0 ≤ Cw)
    (hparam : h ^ 14 ≤ (q : ℝ))
    (hdim : ∀ x, Module.finrank ℝ (E x) = 2)
    (hA : ∀ x, ∀ a ∈ A x, ∀ t, ‖(a t : E x)‖ ≤ 4 * N)
    (hpair : ∀ x, ∀ a ∈ A x, ∃ s t : Fin 3,
      LinearIndependent ℝ ![(a s : E x), (a t : E x)])
    (hW : ∀ x, ∀ a ∈ A x, W x a ≤ Cw * (q : ℝ) * h ^ 12)
    (hcov : ∀ x,
      I ^ 2 * (R : ℝ) ^ 3 ≤ h ^ 2 * ZLattice.covolume (L x) ^ 3) :
    ∑ x : S, ∑ a ∈ A x, W x a ≤
      512 * (144 * Real.pi) ^ 3 * Cw * N ^ 6 / I ^ 2 := by
  have hRreal : (0 : ℝ) < R := by exact_mod_cast hR
  have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
  let F : ℝ := (144 * Real.pi) ^ 3 * (Cw * (q : ℝ) * h ^ 12) *
    N ^ 6 * h ^ 2 / (I ^ 2 * (R : ℝ) ^ 3)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hfiber : ∀ x : S, ∑ a ∈ A x, W x a ≤ F := by
    intro x
    exact weighted_spanning_triples_le_shell (hdim x) (L x) (A x) (W x)
      N R I h (Cw * (q : ℝ) * h ^ 12) hN hRreal hI (by positivity)
      (hA x) (hpair x) (hW x) (hcov x)
  have hcard : (S.card : ℝ) ≤ 512 * (R : ℝ) ^ 3 / (q : ℝ) ^ 2 := by
    calc
      (S.card : ℝ) ≤ 64 * ((2 * R : ℕ) : ℝ) ^ 3 / (q : ℝ) ^ 2 :=
        SpecialNormals.card_exceptional_normals_le S (2 * R) q hq
          i j k hki hkj hbox hnonzero hline
      _ = _ := by push_cast; ring
  have hratio : h ^ 14 / (q : ℝ) ≤ 1 :=
    (div_le_one hqreal).mpr hparam
  calc
    ∑ x : S, ∑ a ∈ A x, W x a ≤ ∑ _x : S, F :=
      Finset.sum_le_sum (fun x _ => hfiber x)
    _ = (S.card : ℝ) * F := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ (512 * (R : ℝ) ^ 3 / (q : ℝ) ^ 2) * F :=
      mul_le_mul_of_nonneg_right hcard hF
    _ = (512 * (144 * Real.pi) ^ 3 * Cw * N ^ 6 / I ^ 2) *
        (h ^ 14 / (q : ℝ)) := by
      dsimp [F]
      field_simp
    _ ≤ (512 * (144 * Real.pi) ^ 3 * Cw * N ^ 6 / I ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := mul_one _

end Problem355.SpecialRankTwo

end OAI

-- OAI.Geometry.HeilbronnTriangle.MatrixSpecialRankTwo
namespace OAI


noncomputable section

namespace Problem355.MatrixSpecialRankTwo

open scoped BigOperators Matrix
open Matrix RowLatticeMatrices PrimitiveNormal IntegralPlaneLattice PairingDivisor

theorem canonical_covolume_cube_lower
    (x : Fin 3 → ℤ) (hx : IsPrimitive x)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E I : ℕ)
    (hE : 0 < E) (hI : 0 < I)
    (hcontain : ∀ v : Fin 3 → ℤ, E • v ∈ L)
    (hindex : L.toAddSubgroup.index = I)
    (R h : ℝ) (hR : 0 ≤ R) (hnorm : R ≤ ‖toEuclidean x‖)
    (hcube : (E : ℝ) ^ 3 ≤ (I : ℝ) * h ^ 2) :
    (I : ℝ) ^ 2 * R ^ 3 ≤ h ^ 2 * ZLattice.covolume (latticeIn x L) ^ 3 := by
  obtain ⟨z, hz⟩ := (isPrimitive_iff_exists_dot_eq_one x).mp hx
  obtain ⟨hgpos, hgdvd⟩ := pairingDivisor_pos_and_dvd L.toAddSubgroup x z hz
    E hE hcontain
  have hgE : (pairingDivisor L.toAddSubgroup x : ℝ) ≤ E := by
    exact_mod_cast Nat.le_of_dvd hE hgdvd
  have hg3 : (pairingDivisor L.toAddSubgroup x : ℝ) ^ 3 ≤ (I : ℝ) * h ^ 2 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hgE 3).trans hcube
  apply SpecialRankTwo.covolume_cube_lower (by exact_mod_cast hI) hR hnorm
    (by exact_mod_cast hgpos) _ hg3
  rw [ZeroAffineShell.canonical_pairing_covolume x hx L E hE hcontain, hindex]

theorem canonical_covolume_cube_lower_of_bounds
    (x : Fin 3 → ℤ) (hx : IsPrimitive x)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E h : ℕ) (hE : 0 < E)
    (hcontain : ∀ v : Fin 3 → ℤ, E • v ∈ L)
    (hEindex : E ≤ L.toAddSubgroup.index) (hEh : E ≤ h)
    (R : ℝ) (hR : 0 ≤ R) (hr : R ≤ ‖toEuclidean x‖) :
    (L.toAddSubgroup.index : ℝ) ^ 2 * R ^ 3 ≤
      (h : ℝ) ^ 2 * ZLattice.covolume (latticeIn x L) ^ 3 := by
  apply canonical_covolume_cube_lower x hx L E L.toAddSubgroup.index hE
    (hE.trans_le hEindex) hcontain rfl R h hR hr
  have hEI : (E : ℝ) ≤ L.toAddSubgroup.index := by exact_mod_cast hEindex
  have hEhR : (E : ℝ) ≤ h := by exact_mod_cast hEh
  calc
    (E : ℝ) ^ 3 = (E : ℝ) * (E : ℝ) ^ 2 := by ring
    _ ≤ (L.toAddSubgroup.index : ℝ) * (h : ℝ) ^ 2 := by gcongr

theorem prime_power_cube_bound (B b e k : ℕ) (hB : 1 ≤ B) (hek : e ≤ k) :
    ((B ^ e : ℕ) : ℝ) ^ 3 ≤ ((B ^ (b + e) : ℕ) : ℝ) *
      (((B ^ k : ℕ) : ℝ)) ^ 2 := by
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hexp : e * 3 ≤ b + e + k * 2 := by omega
  have hp := pow_le_pow_right₀ hBR hexp
  push_cast
  simpa only [← pow_mul, ← pow_add] using hp

theorem canonical_covolume_cube_lower_prime_power
    (x : Fin 3 → ℤ) (hx : IsPrimitive x)
    (L : Submodule ℤ (Fin 3 → ℤ)) (B b e k : ℕ)
    (hB : 0 < B) (hek : e ≤ k)
    (hcontain : ∀ v : Fin 3 → ℤ, (B ^ e) • v ∈ L)
    (hindex : L.toAddSubgroup.index = B ^ (b + e))
    (R : ℝ) (hR : 0 ≤ R) (hnorm : R ≤ ‖toEuclidean x‖) :
    ((B : ℝ) ^ (b + e)) ^ 2 * R ^ 3 ≤
      ((B : ℝ) ^ k) ^ 2 * ZLattice.covolume (latticeIn x L) ^ 3 := by
  have h := canonical_covolume_cube_lower x hx L (B ^ e) (B ^ (b + e))
    (pow_pos hB _) (pow_pos hB _) hcontain hindex R (B ^ k : ℕ) hR hnorm
    (prime_power_cube_bound B b e k hB hek)
  simpa only [Nat.cast_pow] using h

theorem weighted_matrix_shell_le
    (S : Finset (Fin 3 → ℤ)) (L : Submodule ℤ (Fin 3 → ℤ))
    (E I R q : ℕ) (hE : 0 < E) (hI : 0 < I) (hR : 0 < R) (hq : 0 < q)
    (hprimitive : ∀ x ∈ S, IsPrimitive x)
    (hcontain : ∀ v : Fin 3 → ℤ, E • v ∈ L)
    (hindex : L.toAddSubgroup.index = I)
    (hnorm : ∀ x ∈ S, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (i j k : Fin 3) (hki : k ≠ i) (hkj : k ≠ j)
    (hnonzero : ∀ x ∈ S, x k ≠ 0)
    (hline : ∀ x ∈ S, (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1})
    (F : (Fin 3 → ℤ) → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ a, A a ∈ L)
    (W : (Fin 3 → ℤ) → IntMatrix → ℝ)
    (N h Cw : ℝ) (hN : 0 ≤ N) (hCw : 0 ≤ Cw)
    (hparam : h ^ 14 ≤ (q : ℝ))
    (hcube : (E : ℝ) ^ 3 ≤ (I : ℝ) * h ^ 2)
    (hW : ∀ x ∈ S, ∀ A ∈ F x, W x A ≤ Cw * (q : ℝ) * h ^ 12)
    (hcoord : ∀ x ∈ S, ∀ A ∈ F x, ∀ a b, |(A a b : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ S, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t) :
    (∑ x ∈ S, ∑ A ∈ F x, W x A) ≤
      512 * (144 * Real.pi) ^ 3 * Cw * N ^ 6 / (I : ℝ) ^ 2 := by
  classical
  have hz : ∀ x : S, ∃ z : Fin 3 → ℤ, dotProduct (x : Fin 3 → ℤ) z = 1 :=
    fun x => (isPrimitive_iff_exists_dot_eq_one x.val).mp (hprimitive x.val x.property)
  choose z hz using hz
  let : ∀ x : S, IsZLattice ℝ (latticeIn x.val L) := fun x =>
    latticeIn_isZLattice x.val (z x) (hz x) L (E : ℤ)
      (by exact_mod_cast Nat.ne_of_gt hE)
      (by simpa only [Nat.cast_smul_eq_nsmul] using hcontain)
  let T := fun x : S => rowFamily x.val L (F x.val) (hF x.val)
  let V := fun (x : S) u => W x.val ((rowsEquiv x.val L).symm u).val
  have hbox : ∀ x ∈ S, ∀ t,
      -((2 * R : ℕ) : ℤ) ≤ x t ∧ x t ≤ ((2 * R : ℕ) : ℤ) := by
    intro x hx t
    have hc : |(x t : ℝ)| ≤ ‖toEuclidean x‖ := by
      change ‖(toEuclidean x).ofLp t‖ ≤ ‖toEuclidean x‖
      exact PiLp.norm_apply_le _ _
    have hb : |(x t : ℝ)| ≤ (2 * R : ℕ) := by
      push_cast
      exact hc.trans (hnorm x hx).2.le
    exact abs_le.mp (show |x t| ≤ ((2 * R : ℕ) : ℤ) by exact_mod_cast hb)
  have hbound := SpecialRankTwo.special_rank_two_shell_subtype S
    (fun x => plane x.val) (fun x => latticeIn x.val L) T V
    R q hR hq i j k hki hkj hbox hnonzero hline N I h Cw hN
    (by exact_mod_cast hI) hCw hparam
    (fun x => plane_finrank x.val (z x) (hz x))
    (fun x => rowFamily_norm_le_four_mul x.val L (F x.val) (hF x.val)
      hN (hcoord x.val x.property))
    (fun x => rowFamily_independent_of_projections x.val L (F x.val) (hF x.val)
      (hproj x.val x.property))
    (fun x u hu => hW x.val x.property _
      ((mem_rowFamily x.val L (F x.val) (hF x.val) u).mp hu))
    (fun x => canonical_covolume_cube_lower x.val (hprimitive x.val x.property)
      L E I hE hI hcontain hindex R h (Nat.cast_nonneg R)
      (hnorm x.val x.property).1 hcube)
  have heq : (∑ x : S, ∑ u ∈ T x, V x u) = ∑ x ∈ S, ∑ A ∈ F x, W x A := by
    calc
      (∑ x : S, ∑ u ∈ T x, V x u) = ∑ x : S, ∑ A ∈ F x.val, W x.val A := by
        apply Finset.sum_congr rfl
        intro x hx
        exact sum_rowFamily x.val L (F x.val) (hF x.val) (W x.val)
      _ = _ := Finset.sum_attach S (fun x => ∑ A ∈ F x, W x A)
  rw [heq] at hbound
  exact hbound

end Problem355.MatrixSpecialRankTwo

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.ZeroThreeCasePartition
namespace OAI


noncomputable section
namespace Problem355.ZeroThreeCasePartition

open scoped BigOperators
open PlaneFunctional

variable {K V : Type*} [Field K]

theorem eq_zero_of_parallel_differences (x : Fin 3 → K)
    (h01 : ∃ a : K, x = a • coordinateDifference (0 : Fin 3) 1)
    (h02 : ∃ a : K, x = a • coordinateDifference (0 : Fin 3) 2) : x = 0 := by
  obtain ⟨a, ha⟩ := h01
  obtain ⟨b, hb⟩ := h02
  have h1 := congrFun (ha.symm.trans hb) 1
  have ha0 : a = 0 := by
    simpa [coordinateDifference, Pi.smul_apply] using h1
  simpa [ha0] using ha

theorem exists_nonspecial_pair (x : Fin 3 → K) (hx : x ≠ 0) :
    ∃ i j : Fin 3, i < j ∧ ¬ ∃ a : K, x = a • coordinateDifference i j := by
  classical
  by_cases h01 : ∃ a : K, x = a • coordinateDifference (0 : Fin 3) 1
  · refine ⟨0, 2, by decide, ?_⟩
    intro h02
    exact hx (eq_zero_of_parallel_differences x h01 h02)
  · exact ⟨0, 1, by decide, h01⟩

def Additional (x : Fin 3 → K) (p : Fin 3 → V) (i j : Fin 3) : Prop :=
  i < j ∧ p i = p j ∧ ¬ ∃ a : K, x = a • coordinateDifference i j

def SpecialDistinct (x : Fin 3 → K) (p : Fin 3 → V) (i j : Fin 3) : Prop :=
  i < j ∧ p i = p j ∧ (∃ a : K, x = a • coordinateDifference i j) ∧
    ∃ u v : Fin 3, p u ≠ p v

theorem additional_of_all_equal (x : Fin 3 → K) (hx : x ≠ 0)
    (p : Fin 3 → V) (hp : ∀ i j, p i = p j) :
    ∃ i j : Fin 3, Additional x p i j := by
  obtain ⟨i, j, hij, hn⟩ := exists_nonspecial_pair x hx
  exact ⟨i, j, hij, hp i j, hn⟩

theorem repeated_pair_cover (x : Fin 3 → K) (hx : x ≠ 0) (p : Fin 3 → V)
    (hp : ∃ i j : Fin 3, i ≠ j ∧ p i = p j) :
    (∃ i j : Fin 3, Additional x p i j) ∨
      ∃ i j : Fin 3, SpecialDistinct x p i j := by
  classical
  by_cases hadd : ∃ i j : Fin 3, Additional x p i j
  · exact Or.inl hadd
  right
  obtain ⟨i, j, hij, heq⟩ := hp
  have hordered : ∃ i j : Fin 3, i < j ∧ p i = p j := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hlt, heq⟩
    · exact ⟨j, i, hgt, heq.symm⟩
  obtain ⟨i, j, hij, heq⟩ := hordered
  have hspecial : ∃ a : K, x = a • coordinateDifference i j := by
    by_contra hn
    exact hadd ⟨i, j, hij, heq, hn⟩
  refine ⟨i, j, hij, heq, hspecial, ?_⟩
  by_contra hn
  have hall : ∀ u v : Fin 3, p u = p v := by
    intro u v
    by_contra huv
    exact hn ⟨u, v, huv⟩
  exact hadd (additional_of_all_equal x hx p hall)

theorem support_cover [AddCommGroup V] [Module K V]
    (x : Fin 3 → K) (hx : x ≠ 0) (p : Fin 3 → V)
    (hp : AffineIndependent K p ∨ ∃ i j : Fin 3, i ≠ j ∧ p i = p j) :
    AffineIndependent K p ∨ (∃ i j : Fin 3, Additional x p i j) ∨
      ∃ i j : Fin 3, SpecialDistinct x p i j := by
  rcases hp with hp | hp
  · exact Or.inl hp
  · exact Or.inr (repeated_pair_cover x hx p hp)

end Problem355.ZeroThreeCasePartition

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.ZeroDeterminantCount
namespace OAI


noncomputable section

namespace Problem355.ZeroDeterminantCount

open Matrix PrimitiveNormal
open scoped Matrix BigOperators
attribute [local instance] Classical.propDecidable

abbrev IntMatrix := Matrix (Fin 3) (Fin 3) ℤ
abbrev IntVector := Fin 3 → ℤ

structure RowData where
  B : ℕ
  b : ℕ
  e : ℕ
  k : ℕ
  prime : B.Prime
  e_le_k : e ≤ k
  L : Submodule ℤ IntVector
  C : IntMatrix
  P : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))ˣ
  Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))ˣ
  diagonal : C.map (Int.castRingHom (ZMod (B ^ k))) =
    (P : Matrix _ _ _) * Matrix.diagonal
      ![1, (B : ZMod (B ^ k)) ^ b, (B : ZMod (B ^ k)) ^ e] *
      (Q : Matrix _ _ _)
  contains : ∀ v : IntVector, (B ^ e) • v ∈ L
  rows : ∀ i, C i ∈ L
  index_eq : L.toAddSubgroup.index = B ^ (b + e)

def RowData.h (D : RowData) : ℝ := (D.B : ℝ) ^ D.k
def RowData.I (D : RowData) : ℕ := D.B ^ (D.b + D.e)
def RowData.E (D : RowData) : ℕ := D.B ^ D.e

lemma RowData.h_one (D : RowData) : 1 ≤ D.h := one_le_pow₀ (by exact_mod_cast D.prime.one_le)
lemma RowData.I_pos (D : RowData) : 0 < D.I := pow_pos D.prime.pos _
lemma RowData.E_pos (D : RowData) : 0 < D.E := pow_pos D.prime.pos _
lemma RowData.cube (D : RowData) : (D.E : ℝ) ^ 3 ≤ (D.I : ℝ) * D.h ^ 2 := by
  simpa only [RowData.E, RowData.I, RowData.h, Nat.cast_pow] using
    MatrixSpecialRankTwo.prime_power_cube_bound D.B D.b D.e D.k D.prime.one_le D.e_le_k

def planeConstant : ℝ := (144 * Real.pi) ^ 3
lemma planeConstant_nonneg : 0 ≤ planeConstant := by unfold planeConstant; positivity

theorem affine_shell_le (D : RowData) (q R : ℕ)
    (T : Finset IntVector) (hR : 0 < R)
    (hprimitive : ∀ x ∈ T, IsPrimitive x)
    (hnorm : ∀ x ∈ T, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (F : IntVector → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ D.L)
    (W : IntMatrix → ℝ) (N Ca : ℝ) (hN : 0 ≤ N) (hCa : 0 ≤ Ca)
    (hcoord : ∀ x ∈ T, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ T, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (hweight : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col → W A ≤ Ca)
    (hexclude : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col →
      0 < W A → D.h ^ 2 < ‖toEuclidean x‖) :
    (∑ x ∈ T, ∑ A ∈ (F x).filter (fun A =>
      AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col), W A) ≤
      1024 * planeConstant * Ca * N ^ 6 / (D.I : ℝ) ^ 2 := by
  classical
  let F' := fun x => (F x).filter (fun A =>
    AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col)
  have hb := MatrixAffineShell.weighted_matrix_shell_le_of_short_exclusion
    T D.L D.C D.B R D.b D.e D.k D.prime hR D.e_le_k D.P D.Q D.diagonal
    hnorm hprimitive D.contains D.rows F'
    (fun x A hA => hF x A (Finset.mem_filter.mp hA).1)
    (fun _ A => W A) N Ca hN hCa
    (fun x hx A hA => hweight x hx A (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2)
    (fun x hx A hA => hcoord x hx A (Finset.mem_filter.mp hA).1)
    (fun x hx A hA => hproj x hx A (Finset.mem_filter.mp hA).1)
    (fun x hx A hA hw => hexclude x hx A (Finset.mem_filter.mp hA).1
      (Finset.mem_filter.mp hA).2 hw) D.index_eq
  convert hb using 1 ; simp only [RowData.I, Nat.cast_pow, planeConstant] ; ring

theorem additional_shell_le (D : RowData) (q : ℕ) [Fact q.Prime]
    (hEq : IsUnit (D.E : ZMod q)) (hparam : D.h ^ 26 ≤ (q : ℝ))
    (i j : Fin 3) (hij : i ≠ j) (T : Finset IntVector)
    (hprimitive : ∀ x ∈ T, IsPrimitive x)
    (hspan : ∀ x ∈ T, ¬ ∃ a : ZMod q, (fun s => (x s : ZMod q)) =
      a • PlaneFunctional.coordinateDifference i j)
    (F : IntVector → Finset IntMatrix)
    (hF : ∀ x ∈ T, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ D.L)
    (W : IntMatrix → ℝ) (R N Cg : ℝ) (hR : 1 ≤ R)
    (hN : 0 ≤ N) (hCg : 0 ≤ Cg)
    (hnorm : ∀ x ∈ T, R ≤ ‖toEuclidean x‖ ∧ ‖toEuclidean x‖ ≤ 2 * R)
    (hequal : ∀ x ∈ T, ∀ A ∈ F x, ∀ s, (A s i : ZMod q) = (A s j : ZMod q))
    (hcoord : ∀ x ∈ T, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ T, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (hweight : ∀ x ∈ T, ∀ A ∈ F x, W A ≤ Cg * (q : ℝ) ^ 2 * D.h ^ 24) :
    (∑ x ∈ T, ∑ A ∈ F x, W A) ≤
      125 * planeConstant * Cg * N ^ 6 / (D.I : ℝ) ^ 2 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hI : (0 : ℝ) < D.I := by exact_mod_cast D.I_pos
  have hb := RowLatticeEqualShell.weighted_matrix_shell_bound q D.L D.E D.E_pos
    hEq D.contains i j hij T hprimitive hspan F hF W R N D.I D.h
    (Cg * (q : ℝ) ^ 2 * D.h ^ 24) hR hN hI (by positivity)
    (by rw [D.index_eq]; rfl) D.cube hnorm hequal hcoord hproj hweight
  have hratio : D.h ^ 26 / (q : ℝ) ≤ 1 := (div_le_one hq).mpr hparam
  calc
    _ ≤ 125 * (144 * Real.pi) ^ 3 * (Cg * (q : ℝ) ^ 2 * D.h ^ 24) *
        N ^ 6 * D.h ^ 2 / ((q : ℝ) ^ 3 * (D.I : ℝ) ^ 2) := hb
    _ = (125 * planeConstant * Cg * N ^ 6 / (D.I : ℝ) ^ 2) *
        (D.h ^ 26 / (q : ℝ)) := by
      unfold planeConstant
      field_simp
    _ ≤ (125 * planeConstant * Cg * N ^ 6 / (D.I : ℝ) ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left hratio (by unfold planeConstant; positivity)
    _ = _ := mul_one _

theorem special_shell_le (D : RowData) (q R : ℕ) (hq : 0 < q) (hR : 0 < R)
    (T : Finset IntVector) (hprimitive : ∀ x ∈ T, IsPrimitive x)
    (hnorm : ∀ x ∈ T, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (i j k : Fin 3) (hki : k ≠ i) (hkj : k ≠ j)
    (hnonzero : ∀ x ∈ T, x k ≠ 0)
    (hline : ∀ x ∈ T, (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1})
    (F : IntVector → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ D.L)
    (W : IntMatrix → ℝ) (N Cd : ℝ) (hN : 0 ≤ N) (hCd : 0 ≤ Cd)
    (hparam : D.h ^ 14 ≤ (q : ℝ))
    (hcoord : ∀ x ∈ T, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ T, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (hweight : ∀ x ∈ T, ∀ A ∈ F x, W A ≤ Cd * (q : ℝ) * D.h ^ 12) :
    (∑ x ∈ T, ∑ A ∈ F x, W A) ≤
      512 * planeConstant * Cd * N ^ 6 / (D.I : ℝ) ^ 2 := by
  exact MatrixSpecialRankTwo.weighted_matrix_shell_le T D.L D.E D.I R q
    D.E_pos D.I_pos hR hq hprimitive D.contains D.index_eq hnorm
    i j k hki hkj hnonzero hline F hF (fun _ A => W A) N D.h Cd hN hCd
    hparam D.cube hweight hcoord hproj

end Problem355.ZeroDeterminantCount

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.ZeroRowData
namespace OAI


noncomputable section

namespace Problem355.PrimePowerData

open ZeroDeterminantCount

variable {B k : ℕ} {C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))}

def toZeroRowData (d : PrimePowerData B k C) (hB : B.Prime) : RowData where
  B := B
  b := d.b
  e := d.e
  k := k
  prime := hB
  e_le_k := d.e_le_k
  L := PrimePowerRowData.rowModule C
  C := PrimePowerRowData.integerLift C
  P := d.left
  Q := d.right
  diagonal := PrimePowerRowData.integerLift_diagonalization d hB
  contains := PrimePowerRowData.larger_divisor_nsmul_mem d
  rows := PrimePowerRowData.integerLift_row_mem hB
  index_eq := PrimePowerRowData.rowModule_index d hB

@[simp] theorem toZeroRowData_L (d : PrimePowerData B k C) (hB : B.Prime) :
    (d.toZeroRowData hB).L =
      (RowLattice.integerRowLattice (B ^ k) C).toIntSubmodule := rfl

@[simp] theorem toZeroRowData_h (d : PrimePowerData B k C) (hB : B.Prime) :
    (d.toZeroRowData hB).h = (B : ℝ) ^ k := rfl

@[simp] theorem toZeroRowData_I (d : PrimePowerData B k C) (hB : B.Prime) :
    (d.toZeroRowData hB).I = B ^ (d.b + d.e) := rfl

@[simp] theorem toZeroRowData_E (d : PrimePowerData B k C) (hB : B.Prime) :
    (d.toZeroRowData hB).E = B ^ d.e := rfl

theorem toZeroRowData_index_real (d : PrimePowerData B k C) (hB : B.Prime) :
    ((d.toZeroRowData hB).I : ℝ) = (B : ℝ) ^ d.b * (B : ℝ) ^ d.e := by
  simp only [toZeroRowData_I, pow_add, Nat.cast_mul, Nat.cast_pow]

theorem orbit_rows_mem_toZeroRowData (d : PrimePowerData B k C) (hB : B.Prime)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : A.map (Int.castRingHom (ZMod (B ^ k))) ∈ Section04Orbit.slOrbit C)
    (i : Fin 3) : A i ∈ (d.toZeroRowData hB).L :=
  PrimePowerRowData.orbit_rows_mem A hA i

theorem toZeroRowData_E_isUnit (d : PrimePowerData B k C) (hB : B.Prime)
    {q : ℕ} (hcop : (B ^ k).Coprime q) :
    IsUnit ((d.toZeroRowData hB).E : ZMod q) := by
  simpa only [toZeroRowData_E, Int.cast_natCast] using
    PrimePowerRowData.larger_divisor_isUnit d hcop

end Problem355.PrimePowerData

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.WeightedZeroPartition
namespace OAI


noncomputable section

namespace Problem355.WeightedZeroPartition

open scoped BigOperators
attribute [local instance] Classical.propDecidable

def columnPair : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]

def EqualPair {F : Type*} (v : Fin 3 → (Fin 3 → F)) (p : Fin 3) : Prop :=
  v (columnPair p).1 = v (columnPair p).2

theorem affine_or_equalPair_of_cap {F : Type*} [Field F]
    (v : Fin 3 → (Fin 3 → F)) (T : Set (Fin 3 → F))
    (hT : AuxiliaryCap.IsCap T) (hv : ∀ i, v i ∈ T) :
    AffineIndependent F v ∨ ∃ p : Fin 3, EqualPair v p := by
  by_cases h01 : v 0 = v 1
  · exact Or.inr ⟨0, h01⟩
  by_cases h02 : v 0 = v 2
  · exact Or.inr ⟨1, h02⟩
  by_cases h12 : v 1 = v 2
  · exact Or.inr ⟨2, h12⟩
  left
  have h := (affineIndependent_iff_not_collinear_set).mpr
    (hT (v 0) (hv 0) (v 1) (hv 1) (v 2) (hv 2) h01 h02 h12)
  convert h using 1
  funext i
  fin_cases i <;> rfl

theorem sum_le_four_case_sums {α : Type*}
    (S : Finset α) (W : α → ℝ)
    (affine : α → Prop) (equalPair : Fin 3 → α → Prop)
    (exceptional : Fin 3 → Prop) (lowRank : α → Prop)
    (hW : ∀ a ∈ S, 0 ≤ W a)
    (hsupport : ∀ a ∈ S, 0 < W a → affine a ∨ ∃ p, equalPair p a) :
    (∑ a ∈ S, W a) ≤
      (∑ a ∈ S.filter affine, W a) +
      ∑ p : Fin 3,
        ((∑ a ∈ S.filter (fun a => equalPair p a ∧ ¬ exceptional p), W a) +
         (∑ a ∈ S.filter (fun a => equalPair p a ∧ exceptional p ∧ ¬ lowRank a), W a) +
         (∑ a ∈ S.filter (fun a => equalPair p a ∧ exceptional p ∧ lowRank a), W a)) := by
  classical
  have hpoint (a : α) (ha : a ∈ S) :
      W a ≤ (if affine a then W a else 0) +
        ∑ p : Fin 3, if equalPair p a then W a else 0 := by
    have hnonneg (p : Fin 3) : 0 ≤ if equalPair p a then W a else 0 := by
      split_ifs <;> first | exact hW a ha | rfl
    by_cases hw : 0 < W a
    · rcases hsupport a ha hw with haf | ⟨p, hp⟩
      · simp only [ite_eq_left haf]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => hnonneg p)
      · have hs := Finset.single_le_sum
          (s := Finset.univ) (f := fun p => if equalPair p a then W a else 0)
          (fun p _ => hnonneg p) (Finset.mem_univ p)
        have hs' : W a ≤ ∑ p : Fin 3, if equalPair p a then W a else 0 := by
          simpa only [ite_eq_left hp] using hs
        exact hs'.trans (le_add_of_nonneg_left (by split_ifs <;> positivity))
    · have hz : W a = 0 := le_antisymm (not_lt.mp hw) (hW a ha)
      simp [hz]
  have hsplit (p : Fin 3) (a : α) :
      (if equalPair p a then W a else 0) =
        (if equalPair p a ∧ ¬ exceptional p then W a else 0) +
        (if equalPair p a ∧ exceptional p ∧ ¬ lowRank a then W a else 0) +
        (if equalPair p a ∧ exceptional p ∧ lowRank a then W a else 0) := by
    by_cases he : equalPair p a <;> by_cases hx : exceptional p <;>
      by_cases hl : lowRank a <;> simp [he, hx, hl]
  calc
    (∑ a ∈ S, W a) ≤ ∑ a ∈ S,
        ((if affine a then W a else 0) +
          ∑ p : Fin 3, if equalPair p a then W a else 0) :=
      Finset.sum_le_sum hpoint
    _ = _ := by
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter]

theorem shell_sum_le_of_four_case_bounds {α β : Type*}
    (X : Finset β) (S : β → Finset α) (W : α → ℝ)
    (affine : α → Prop) (equalPair : Fin 3 → α → Prop)
    (exceptional : β → Fin 3 → Prop) (lowRank : α → Prop)
    (hW : ∀ x ∈ X, ∀ a ∈ S x, 0 ≤ W a)
    (hsupport : ∀ x ∈ X, ∀ a ∈ S x, 0 < W a →
      affine a ∨ ∃ p, equalPair p a)
    (Caff Cadd Chigh Clow : ℝ)
    (haff : (∑ x ∈ X, ∑ a ∈ (S x).filter affine, W a) ≤ Caff)
    (hadd : ∀ p : Fin 3,
      (∑ x ∈ X, ∑ a ∈ (S x).filter
        (fun a => equalPair p a ∧ ¬ exceptional x p), W a) ≤ Cadd)
    (hhigh : ∀ p : Fin 3,
      (∑ x ∈ X, ∑ a ∈ (S x).filter
        (fun a => equalPair p a ∧ exceptional x p ∧ ¬ lowRank a), W a) ≤ Chigh)
    (hlow : ∀ p : Fin 3,
      (∑ x ∈ X, ∑ a ∈ (S x).filter
        (fun a => equalPair p a ∧ exceptional x p ∧ lowRank a), W a) ≤ Clow) :
    (∑ x ∈ X, ∑ a ∈ S x, W a) ≤ Caff + 3 * (Cadd + Chigh + Clow) := by
  classical
  calc
    (∑ x ∈ X, ∑ a ∈ S x, W a) ≤
        ∑ x ∈ X, ((∑ a ∈ (S x).filter affine, W a) +
          ∑ p : Fin 3,
            ((∑ a ∈ (S x).filter (fun a => equalPair p a ∧ ¬ exceptional x p), W a) +
             (∑ a ∈ (S x).filter (fun a => equalPair p a ∧ exceptional x p ∧ ¬ lowRank a), W a) +
             (∑ a ∈ (S x).filter (fun a => equalPair p a ∧ exceptional x p ∧ lowRank a), W a))) := by
      exact Finset.sum_le_sum fun x hx =>
        sum_le_four_case_sums (S x) W affine equalPair (exceptional x) lowRank
          (hW x hx) (hsupport x hx)
    _ = (∑ x ∈ X, ∑ a ∈ (S x).filter affine, W a) +
        ∑ p : Fin 3,
          ((∑ x ∈ X, ∑ a ∈ (S x).filter (fun a => equalPair p a ∧ ¬ exceptional x p), W a) +
           (∑ x ∈ X, ∑ a ∈ (S x).filter (fun a => equalPair p a ∧ exceptional x p ∧ ¬ lowRank a), W a) +
           (∑ x ∈ X, ∑ a ∈ (S x).filter (fun a => equalPair p a ∧ exceptional x p ∧ lowRank a), W a)) := by
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.sum_add_distrib]
    _ ≤ Caff + ∑ _p : Fin 3, (Cadd + Chigh + Clow) := by
      apply add_le_add haff
      exact Finset.sum_le_sum fun p _ => add_le_add (add_le_add (hadd p) (hhigh p)) (hlow p)
    _ = Caff + 3 * (Cadd + Chigh + Clow) := by simp; ring

abbrev IntMatrix := Matrix (Fin 3) (Fin 3) ℤ

def residueColumns (q : ℕ) (A : IntMatrix) : Fin 3 → (Fin 3 → ZMod q) :=
  fun j i => (A i j : ZMod q)

def Exceptional (q : ℕ) (x : Fin 3 → ℤ) (p : Fin 3) : Prop :=
  (fun i => (x i : ZMod q)) ∈ Submodule.span (ZMod q)
    {Pi.single (columnPair p).1 (1 : ZMod q) - Pi.single (columnPair p).2 1}

def LowRowRank (q : ℕ) [Fact q.Prime] (A : IntMatrix) : Prop :=
  Module.finrank (ZMod q)
    (Submodule.span (ZMod q) (Set.range (A.map fun z : ℤ => (z : ZMod q)))) ≤ 1

theorem matrix_sum_le_four_case_sums
    (q : ℕ) [Fact q.Prime] (x : Fin 3 → ℤ)
    (S : Finset IntMatrix) (W : IntMatrix → ℝ)
    (hW : ∀ A ∈ S, 0 ≤ W A)
    (hcap : ∀ A ∈ S, 0 < W A → ∃ T : Set (Fin 3 → ZMod q),
      AuxiliaryCap.IsCap T ∧ ∀ i, residueColumns q A i ∈ T) :
    (∑ A ∈ S, W A) ≤
      (∑ A ∈ S.filter (fun A => AffineIndependent (ZMod q) (residueColumns q A)), W A) +
      ∑ p : Fin 3,
        ((∑ A ∈ S.filter (fun A => EqualPair (residueColumns q A) p ∧ ¬ Exceptional q x p), W A) +
         (∑ A ∈ S.filter (fun A => EqualPair (residueColumns q A) p ∧ Exceptional q x p ∧ ¬ LowRowRank q A), W A) +
         (∑ A ∈ S.filter (fun A => EqualPair (residueColumns q A) p ∧ Exceptional q x p ∧ LowRowRank q A), W A)) := by
  apply sum_le_four_case_sums S W
    (fun A => AffineIndependent (ZMod q) (residueColumns q A))
    (fun p A => EqualPair (residueColumns q A) p)
    (Exceptional q x) (LowRowRank q) hW
  intro A hA hpos
  obtain ⟨T, hT, hcols⟩ := hcap A hA hpos
  exact affine_or_equalPair_of_cap (residueColumns q A) T hT hcols

end Problem355.WeightedZeroPartition

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.AuxiliaryThreeCase
namespace OAI


noncomputable section

namespace Problem355.AuxiliaryThreeCase

open WeightedZeroPartition
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def ExceptionalVector {F : Type*} [Field F] (x : Fin 3 → F) (p : Fin 3) : Prop :=
  x ∈ Submodule.span F
    {Pi.single (columnPair p).1 (1 : F) - Pi.single (columnPair p).2 1}

theorem not_exceptional_zero_one {F : Type*} [Field F]
    (x : Fin 3 → F) (hx : x ≠ 0) :
    ¬ (ExceptionalVector x 0 ∧ ExceptionalVector x 1) := by
  rintro ⟨h0, h1⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h0
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp h1
  have ha2 := congrFun ha 2
  have hb2 := congrFun hb 2
  simp [columnPair] at ha2 hb2
  have hb0 : b = 0 := by simpa [← ha2] using hb2
  apply hx
  rw [← hb, hb0, zero_smul]

theorem exists_nonexceptional {F : Type*} [Field F]
    (x : Fin 3 → F) (hx : x ≠ 0) :
    ∃ p : Fin 3, ¬ ExceptionalVector x p := by
  by_cases h0 : ExceptionalVector x 0
  · exact ⟨1, fun h1 => not_exceptional_zero_one x hx ⟨h0, h1⟩⟩
  · exact ⟨0, h0⟩

theorem three_case_cover {F : Type*} [Field F]
    (x : Fin 3 → F) (hx : x ≠ 0) (v : Fin 3 → (Fin 3 → F))
    (hsupport : AffineIndependent F v ∨ ∃ p : Fin 3, EqualPair v p) :
    AffineIndependent F v ∨
      (∃ p : Fin 3, EqualPair v p ∧ ¬ ExceptionalVector x p) ∨
      (∃ p : Fin 3, EqualPair v p ∧ ExceptionalVector x p ∧
        ∃ i j : Fin 3, v i ≠ v j) := by
  rcases hsupport with ha | ⟨p, hp⟩
  · exact Or.inl ha
  right
  by_cases he : ExceptionalVector x p
  · by_cases hn : ∃ i j : Fin 3, v i ≠ v j
    · exact Or.inr ⟨p, hp, he, hn⟩
    · obtain ⟨p', hp'⟩ := exists_nonexceptional x hx
      left
      refine ⟨p', ?_, hp'⟩
      exact not_not.mp (fun h => hn ⟨(columnPair p').1, (columnPair p').2, h⟩)
  · exact Or.inl ⟨p, hp, he⟩

theorem three_case_cover_of_cap {F : Type*} [Field F]
    (x : Fin 3 → F) (hx : x ≠ 0) (v : Fin 3 → (Fin 3 → F))
    (T : Set (Fin 3 → F)) (hT : AuxiliaryCap.IsCap T) (hv : ∀ i, v i ∈ T) :
    AffineIndependent F v ∨
      (∃ p : Fin 3, EqualPair v p ∧ ¬ ExceptionalVector x p) ∨
      (∃ p : Fin 3, EqualPair v p ∧ ExceptionalVector x p ∧
        ∃ i j : Fin 3, v i ≠ v j) :=
  three_case_cover x hx v (affine_or_equalPair_of_cap v T hT hv)

theorem sum_le_three_case_sums {F α : Type*} [Field F]
    (x : Fin 3 → F) (hx : x ≠ 0) (S : Finset α) (W : α → ℝ)
    (v : α → Fin 3 → (Fin 3 → F))
    (hW : ∀ a ∈ S, 0 ≤ W a)
    (hsupport : ∀ a ∈ S, 0 < W a →
      AffineIndependent F (v a) ∨ ∃ p : Fin 3, EqualPair (v a) p) :
    (∑ a ∈ S, W a) ≤
      (∑ a ∈ S.filter (fun a => AffineIndependent F (v a)), W a) +
      ∑ p : Fin 3,
        ((∑ a ∈ S.filter (fun a => EqualPair (v a) p ∧
          ¬ ExceptionalVector x p), W a) +
         (∑ a ∈ S.filter (fun a => EqualPair (v a) p ∧
          ExceptionalVector x p ∧ ∃ i j : Fin 3, v a i ≠ v a j), W a)) := by
  classical
  let eq' := fun p a => EqualPair (v a) p ∧
    (¬ ExceptionalVector x p ∨ ∃ i j : Fin 3, v a i ≠ v a j)
  have hcover : ∀ a ∈ S, 0 < W a →
      AffineIndependent F (v a) ∨ ∃ p : Fin 3, eq' p a := by
    intro a ha hw
    rcases three_case_cover x hx (v a) (hsupport a ha hw) with
      h | ⟨p, he, hp⟩ | ⟨p, he, hp, hn⟩
    · exact Or.inl h
    · exact Or.inr ⟨p, he, Or.inl hp⟩
    · exact Or.inr ⟨p, he, Or.inr hn⟩
  have H := sum_le_four_case_sums S W
    (fun a => AffineIndependent F (v a)) eq' (ExceptionalVector x)
    (fun _ => False) hW hcover
  have heq (p : Fin 3) (a : α) :
      (eq' p a ∧ ¬ ExceptionalVector x p) ↔
        (EqualPair (v a) p ∧ ¬ ExceptionalVector x p) := by
    simp only [eq']
    tauto
  have hne (p : Fin 3) (a : α) :
      (eq' p a ∧ ExceptionalVector x p ∧ ¬ False) ↔
        (EqualPair (v a) p ∧ ExceptionalVector x p ∧
          ∃ i j : Fin 3, v a i ≠ v a j) := by
    simp only [eq']
    tauto
  simp_rw [heq, hne] at H
  simpa only [and_false, Finset.filter_false, Finset.sum_empty, add_zero] using H

theorem special_weight_le_four {F : Type*} [Field F] [Fintype F]
    [Fintype ((Fin 3 → F) ≃ᵃ[F] (Fin 3 → F))]
    (S : Finset (Fin 3 → F)) (hS : S.Nonempty)
    (T : Finset ((Fin 3 → F) ≃ᵃ[F] (Fin 3 → F))) (hT : T.Nonempty)
    (hsize : Fintype.card ((Fin 3 → F) ≃ᵃ[F] (Fin 3 → F)) ≤ 2 * T.card)
    (v : Fin 3 → (Fin 3 → F)) (hne : ∃ i j : Fin 3, v i ≠ v j) :
    AuxiliaryWeights.affineInclusionWeight S T v ≤
      4 * ((Fintype.card F : ℝ) ^ 3 / S.card) := by
  obtain ⟨i, j, hij⟩ := hne
  exact AuxiliaryWeights.affineInclusionWeight_le_four_of_ne S hS T hT hsize v i j hij

theorem shell_sum_le_of_three_case_bounds {F α β : Type*} [Field F]
    (X : Finset β) (normal : β → Fin 3 → F)
    (hnormal : ∀ x ∈ X, normal x ≠ 0)
    (S : β → Finset α) (W : α → ℝ) (v : α → Fin 3 → (Fin 3 → F))
    (hW : ∀ x ∈ X, ∀ a ∈ S x, 0 ≤ W a)
    (hsupport : ∀ x ∈ X, ∀ a ∈ S x, 0 < W a →
      AffineIndependent F (v a) ∨ ∃ p : Fin 3, EqualPair (v a) p)
    (Caff Cadd Cspecial : ℝ)
    (haff : (∑ x ∈ X, ∑ a ∈ (S x).filter
      (fun a => AffineIndependent F (v a)), W a) ≤ Caff)
    (hadd : ∀ p : Fin 3, (∑ x ∈ X, ∑ a ∈ (S x).filter
      (fun a => EqualPair (v a) p ∧ ¬ ExceptionalVector (normal x) p), W a) ≤ Cadd)
    (hspecial : ∀ p : Fin 3, (∑ x ∈ X, ∑ a ∈ (S x).filter
      (fun a => EqualPair (v a) p ∧ ExceptionalVector (normal x) p ∧
        ∃ i j : Fin 3, v a i ≠ v a j), W a) ≤ Cspecial) :
    (∑ x ∈ X, ∑ a ∈ S x, W a) ≤ Caff + 3 * (Cadd + Cspecial) := by
  classical
  calc
    (∑ x ∈ X, ∑ a ∈ S x, W a) ≤
        ∑ x ∈ X, ((∑ a ∈ (S x).filter
          (fun a => AffineIndependent F (v a)), W a) +
        ∑ p : Fin 3,
          ((∑ a ∈ (S x).filter (fun a => EqualPair (v a) p ∧
            ¬ ExceptionalVector (normal x) p), W a) +
           (∑ a ∈ (S x).filter (fun a => EqualPair (v a) p ∧
            ExceptionalVector (normal x) p ∧ ∃ i j : Fin 3, v a i ≠ v a j), W a))) := by
      exact Finset.sum_le_sum fun x hx =>
        sum_le_three_case_sums (normal x) (hnormal x hx) (S x) W v
          (hW x hx) (hsupport x hx)
    _ = (∑ x ∈ X, ∑ a ∈ (S x).filter
          (fun a => AffineIndependent F (v a)), W a) +
        ∑ p : Fin 3,
          ((∑ x ∈ X, ∑ a ∈ (S x).filter (fun a => EqualPair (v a) p ∧
            ¬ ExceptionalVector (normal x) p), W a) +
           (∑ x ∈ X, ∑ a ∈ (S x).filter (fun a => EqualPair (v a) p ∧
            ExceptionalVector (normal x) p ∧ ∃ i j : Fin 3, v a i ≠ v a j), W a)) := by
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.sum_add_distrib]
    _ ≤ Caff + ∑ _p : Fin 3, (Cadd + Cspecial) := by
      apply add_le_add haff
      exact Finset.sum_le_sum fun p _ => add_le_add (hadd p) (hspecial p)
    _ = Caff + 3 * (Cadd + Cspecial) := by simp; ring

@[simp] theorem exceptionalVector_reduction (q : ℕ) [Fact q.Prime]
    (x : Fin 3 → ℤ) (p : Fin 3) :
    ExceptionalVector (fun i => (x i : ZMod q)) p ↔ Exceptional q x p := Iff.rfl

theorem matrix_sum_le_three_case_sums
    (q : ℕ) [Fact q.Prime] (x : Fin 3 → ℤ) (hx : PrimitiveNormal.IsPrimitive x)
    (S : Finset IntMatrix) (W : IntMatrix → ℝ)
    (hW : ∀ A ∈ S, 0 ≤ W A)
    (hcap : ∀ A ∈ S, 0 < W A → ∃ T : Set (Fin 3 → ZMod q),
      AuxiliaryCap.IsCap T ∧ ∀ i, residueColumns q A i ∈ T) :
    (∑ A ∈ S, W A) ≤
      (∑ A ∈ S.filter (fun A => AffineIndependent (ZMod q) (residueColumns q A)), W A) +
      ∑ p : Fin 3,
        ((∑ A ∈ S.filter (fun A => EqualPair (residueColumns q A) p ∧
          ¬ Exceptional q x p), W A) +
         (∑ A ∈ S.filter (fun A => EqualPair (residueColumns q A) p ∧
          Exceptional q x p ∧ ∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j), W A)) := by
  obtain ⟨z, hz⟩ := (PrimitiveNormal.isPrimitive_iff_exists_dot_eq_one x).mp hx
  have hnormal := PlaneReduction.normal_reduction_ne_zero q x z hz
  have hs : ∀ A ∈ S, 0 < W A → AffineIndependent (ZMod q) (residueColumns q A) ∨
      ∃ p : Fin 3, EqualPair (residueColumns q A) p := by
    intro A hA hp
    obtain ⟨T, hT, hcols⟩ := hcap A hA hp
    exact affine_or_equalPair_of_cap (residueColumns q A) T hT hcols
  have H := sum_le_three_case_sums (fun i => (x i : ZMod q)) hnormal S W
    (residueColumns q) hW hs
  simpa only [exceptionalVector_reduction] using H

end Problem355.AuxiliaryThreeCase

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.ZeroCombinedShell
namespace OAI


noncomputable section

namespace Problem355.ZeroDeterminantCount

open Matrix PrimitiveNormal WeightedZeroPartition AuxiliaryThreeCase
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

private lemma sum_filter_normal {α β : Type*} (T : Finset β)
    (F : β → Finset α) (W : α → ℝ) (P : β → Prop) (Q : β → α → Prop) :
    (∑ x ∈ T, ∑ a ∈ (F x).filter (fun a => Q x a ∧ P x), W a) =
      ∑ x ∈ T.filter P, ∑ a ∈ (F x).filter (Q x), W a := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hp : P x <;> simp [hp]

private theorem additional_case_bound (D : RowData) (q R : ℕ) [Fact q.Prime]
    (hEq : IsUnit (D.E : ZMod q)) (hparam : D.h ^ 26 ≤ (q : ℝ))
    (T : Finset IntVector) (hR : 0 < R)
    (hprimitive : ∀ x ∈ T, IsPrimitive x)
    (_ : ∀ x ∈ T, ∀ i, x i ≠ 0)
    (hnorm : ∀ x ∈ T, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (F : IntVector → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ D.L)
    (W : IntMatrix → ℝ) (N Ca Cg Cd : ℝ)
    (hN : 0 ≤ N) (_ : 0 ≤ Ca) (hCg : 0 ≤ Cg) (_ : 0 ≤ Cd)
    (hcoord : ∀ x ∈ T, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ T, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (_ : ∀ x ∈ T, ∀ A ∈ F x, 0 ≤ W A)
    (_ : ∀ x ∈ T, ∀ A ∈ F x, 0 < W A →
      ∃ C : Set (Fin 3 → ZMod q), AuxiliaryCap.IsCap C ∧
        ∀ i, residueColumns q A i ∈ C)
    (_ : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (residueColumns q A) → W A ≤ Ca)
    (_ : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (residueColumns q A) →
      0 < W A → D.h ^ 2 < ‖toEuclidean x‖)
    (hwall : ∀ x ∈ T, ∀ A ∈ F x, W A ≤ Cg * (q : ℝ) ^ 2 * D.h ^ 24)
    (_ : ∀ x ∈ T, ∀ A ∈ F x,
      (∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j) →
      W A ≤ Cd * (q : ℝ) * D.h ^ 12) (p : Fin 3) :
    (∑ x ∈ T, ∑ A ∈ (F x).filter (fun A =>
      EqualPair (residueColumns q A) p ∧
        ¬ ExceptionalVector (fun i => (x i : ZMod q)) p), W A) ≤
    125 * planeConstant * Cg * N ^ 6 / (D.I : ℝ) ^ 2 := by
  let T' := T.filter (fun x => ¬ ExceptionalVector (fun i => (x i : ZMod q)) p)
  let F' := fun x => (F x).filter (fun A => EqualPair (residueColumns q A) p)
  have hij : (columnPair p).1 ≠ (columnPair p).2 := by
    fin_cases p <;> decide
  have hspan : ∀ x ∈ T', ¬ ∃ a : ZMod q,
      (fun s => (x s : ZMod q)) =
        a • PlaneFunctional.coordinateDifference (columnPair p).1 (columnPair p).2 := by
    intro x hx he
    apply (Finset.mem_filter.mp hx).2
    obtain ⟨a, ha⟩ := he
    apply Submodule.mem_span_singleton.mpr
    refine ⟨a, ?_⟩
    rw [ha]
    congr 1
    ext t
    simp only [PlaneFunctional.coordinateDifference, Pi.single_apply, Pi.sub_apply]
    split_ifs <;> rfl
  have hb := additional_shell_le D q hEq hparam (columnPair p).1 (columnPair p).2
    hij T' (fun x hx => hprimitive x (Finset.mem_filter.mp hx).1) hspan F'
    (fun x hx A hA => hF x A (Finset.mem_filter.mp hA).1) W (R : ℝ) N Cg
    (by exact_mod_cast hR) hN hCg
    (fun x hx => ⟨(hnorm x (Finset.mem_filter.mp hx).1).1,
      (hnorm x (Finset.mem_filter.mp hx).1).2.le⟩)
    (fun x hx A hA s => congrFun (Finset.mem_filter.mp hA).2 s)
    (fun x hx A hA => hcoord x (Finset.mem_filter.mp hx).1 A (Finset.mem_filter.mp hA).1)
    (fun x hx A hA => hproj x (Finset.mem_filter.mp hx).1 A (Finset.mem_filter.mp hA).1)
    (fun x hx A hA => hwall x (Finset.mem_filter.mp hx).1 A (Finset.mem_filter.mp hA).1)
  calc
    _ = ∑ x ∈ T', ∑ A ∈ F' x, W A := by
      simp only [T', F', Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hp : ExceptionalVector (fun i => (x i : ZMod q)) p
      · simp [hp]
      · simp [hp]
    _ ≤ _ := hb

private theorem special_case_bound (D : RowData) (q R : ℕ) [Fact q.Prime]
    (_ : IsUnit (D.E : ZMod q)) (hparam : D.h ^ 26 ≤ (q : ℝ))
    (T : Finset IntVector) (hR : 0 < R)
    (hprimitive : ∀ x ∈ T, IsPrimitive x)
    (hnonzero : ∀ x ∈ T, ∀ i, x i ≠ 0)
    (hnorm : ∀ x ∈ T, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (F : IntVector → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ D.L)
    (W : IntMatrix → ℝ) (N Ca Cg Cd : ℝ)
    (hN : 0 ≤ N) (_ : 0 ≤ Ca) (_ : 0 ≤ Cg) (hCd : 0 ≤ Cd)
    (hcoord : ∀ x ∈ T, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ T, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (_ : ∀ x ∈ T, ∀ A ∈ F x, 0 ≤ W A)
    (_ : ∀ x ∈ T, ∀ A ∈ F x, 0 < W A →
      ∃ C : Set (Fin 3 → ZMod q), AuxiliaryCap.IsCap C ∧
        ∀ i, residueColumns q A i ∈ C)
    (_ : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (residueColumns q A) → W A ≤ Ca)
    (_ : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (residueColumns q A) →
      0 < W A → D.h ^ 2 < ‖toEuclidean x‖)
    (_ : ∀ x ∈ T, ∀ A ∈ F x, W A ≤ Cg * (q : ℝ) ^ 2 * D.h ^ 24)
    (hwdist : ∀ x ∈ T, ∀ A ∈ F x,
      (∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j) →
      W A ≤ Cd * (q : ℝ) * D.h ^ 12) (p : Fin 3) :
    (∑ x ∈ T, ∑ A ∈ (F x).filter (fun A =>
      EqualPair (residueColumns q A) p ∧
        ExceptionalVector (fun i => (x i : ZMod q)) p ∧
        ∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j), W A) ≤
    512 * planeConstant * Cd * N ^ 6 / (D.I : ℝ) ^ 2 := by
  let T' := T.filter (fun x => ExceptionalVector (fun i => (x i : ZMod q)) p)
  let F' := fun x => (F x).filter (fun A => EqualPair (residueColumns q A) p ∧
    ∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j)
  let l : Fin 3 := ![2, 1, 0] p
  have hli : l ≠ (columnPair p).1 := by fin_cases p <;> decide
  have hlj : l ≠ (columnPair p).2 := by fin_cases p <;> decide
  have h14 : D.h ^ 14 ≤ (q : ℝ) :=
    (pow_le_pow_right₀ D.h_one (by norm_num : 14 ≤ 26)).trans hparam
  have hb := special_shell_le D q R (Fact.out : q.Prime).pos hR T'
    (fun x hx => hprimitive x (Finset.mem_filter.mp hx).1)
    (fun x hx => hnorm x (Finset.mem_filter.mp hx).1)
    (columnPair p).1 (columnPair p).2 l hli hlj
    (fun x hx => hnonzero x (Finset.mem_filter.mp hx).1 l)
    (fun x hx => (Finset.mem_filter.mp hx).2) F'
    (fun x A hA => hF x A (Finset.mem_filter.mp hA).1) W N Cd hN hCd h14
    (fun x hx A hA => hcoord x (Finset.mem_filter.mp hx).1 A (Finset.mem_filter.mp hA).1)
    (fun x hx A hA => hproj x (Finset.mem_filter.mp hx).1 A (Finset.mem_filter.mp hA).1)
    (fun x hx A hA => hwdist x (Finset.mem_filter.mp hx).1 A
      (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2.2)
  have heq : (∑ x ∈ T, ∑ A ∈ (F x).filter (fun A =>
      EqualPair (residueColumns q A) p ∧
        ExceptionalVector (fun i => (x i : ZMod q)) p ∧
        ∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j), W A) =
      ∑ x ∈ T', ∑ A ∈ F' x, W A := by
    simp only [T', F', Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hp : ExceptionalVector (fun i => (x i : ZMod q)) p
    · simp [hp]
    · simp [hp]
  rw [heq]
  exact hb

private theorem combine_case_bounds (D : RowData) (q : ℕ) [Fact q.Prime]
    (T : Finset IntVector) (hprimitive : ∀ x ∈ T, IsPrimitive x)
    (F : IntVector → Finset IntMatrix) (W : IntMatrix → ℝ) (N Ca Cg Cd : ℝ)
    (hW : ∀ x ∈ T, ∀ A ∈ F x, 0 ≤ W A)
    (hcap : ∀ x ∈ T, ∀ A ∈ F x, 0 < W A →
      ∃ C : Set (Fin 3 → ZMod q), AuxiliaryCap.IsCap C ∧
        ∀ i, residueColumns q A i ∈ C)
    (haff : (∑ x ∈ T, ∑ A ∈ (F x).filter (fun A => AffineIndependent (ZMod q)
      (A.map (Int.castRingHom (ZMod q))).col), W A) ≤
      1024 * planeConstant * Ca * N ^ 6 / (D.I : ℝ) ^ 2)
    (hadd : ∀ p : Fin 3,
      (∑ x ∈ T, ∑ A ∈ (F x).filter (fun A => EqualPair (residueColumns q A) p ∧
        ¬ ExceptionalVector (fun i => (x i : ZMod q)) p), W A) ≤
      125 * planeConstant * Cg * N ^ 6 / (D.I : ℝ) ^ 2)
    (hspecial : ∀ p : Fin 3,
      (∑ x ∈ T, ∑ A ∈ (F x).filter (fun A => EqualPair (residueColumns q A) p ∧
        ExceptionalVector (fun i => (x i : ZMod q)) p ∧
        ∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j), W A) ≤
      512 * planeConstant * Cd * N ^ 6 / (D.I : ℝ) ^ 2) :
    (∑ x ∈ T, ∑ A ∈ F x, W A) ≤
      (1024 * Ca + 3 * (125 * Cg + 512 * Cd)) * planeConstant * N ^ 6 /
        (D.I : ℝ) ^ 2 := by
  let faff := fun x => ∑ A ∈ (F x).filter
    (fun A => AffineIndependent (ZMod q) (residueColumns q A)), W A
  let fadd := fun p x => ∑ A ∈ (F x).filter (fun A =>
    EqualPair (residueColumns q A) p ∧
      ¬ ExceptionalVector (fun i => (x i : ZMod q)) p), W A
  let fspecial := fun p x => ∑ A ∈ (F x).filter (fun A =>
    EqualPair (residueColumns q A) p ∧
      ExceptionalVector (fun i => (x i : ZMod q)) p ∧
      ∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j), W A
  have hpoint (x : IntVector) (hx : x ∈ T) :
      (∑ A ∈ F x, W A) ≤ faff x + ∑ p : Fin 3, (fadd p x + fspecial p x) := by
    have hh := matrix_sum_le_three_case_sums q x (hprimitive x hx) (F x) W
      (hW x hx) (hcap x hx)
    simpa only [faff, fadd, fspecial, exceptionalVector_reduction] using hh
  have haff' : (∑ x ∈ T, faff x) ≤
      1024 * planeConstant * Ca * N ^ 6 / (D.I : ℝ) ^ 2 := by
    calc
      _ = ∑ x ∈ T, ∑ A ∈ (F x).filter (fun A => AffineIndependent (ZMod q)
          (A.map (Int.castRingHom (ZMod q))).col), W A := by
        apply Finset.sum_congr rfl
        intro x hx
        apply Finset.sum_congr
        · apply Finset.filter_congr
          intro A hA
          rfl
        · intro A hA
          rfl
      _ ≤ _ := haff
  calc
    (∑ x ∈ T, ∑ A ∈ F x, W A) ≤
        ∑ x ∈ T, (faff x + ∑ p : Fin 3, (fadd p x + fspecial p x)) :=
      Finset.sum_le_sum hpoint
    _ = (∑ x ∈ T, faff x) + ∑ p : Fin 3,
        ((∑ x ∈ T, fadd p x) + (∑ x ∈ T, fspecial p x)) := by
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.sum_add_distrib]
    _ ≤ (1024 * planeConstant * Ca * N ^ 6 / (D.I : ℝ) ^ 2) +
        ∑ _p : Fin 3, ((125 * planeConstant * Cg * N ^ 6 / (D.I : ℝ) ^ 2) +
          (512 * planeConstant * Cd * N ^ 6 / (D.I : ℝ) ^ 2)) := by
      apply add_le_add haff'
      exact Finset.sum_le_sum fun p _ => add_le_add (hadd p) (hspecial p)
    _ = _ := by simp; ring

theorem combined_shell_le (D : RowData) (q R : ℕ) [Fact q.Prime]
    (hEq : IsUnit (D.E : ZMod q)) (hparam : D.h ^ 26 ≤ (q : ℝ))
    (T : Finset IntVector) (hR : 0 < R)
    (hprimitive : ∀ x ∈ T, IsPrimitive x)
    (hnonzero : ∀ x ∈ T, ∀ i, x i ≠ 0)
    (hnorm : ∀ x ∈ T, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (F : IntVector → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ D.L)
    (W : IntMatrix → ℝ) (N Ca Cg Cd : ℝ)
    (hN : 0 ≤ N) (hCa : 0 ≤ Ca) (hCg : 0 ≤ Cg) (hCd : 0 ≤ Cd)
    (hcoord : ∀ x ∈ T, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ T, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (hW : ∀ x ∈ T, ∀ A ∈ F x, 0 ≤ W A)
    (hcap : ∀ x ∈ T, ∀ A ∈ F x, 0 < W A →
      ∃ C : Set (Fin 3 → ZMod q), AuxiliaryCap.IsCap C ∧
        ∀ i, residueColumns q A i ∈ C)
    (hwaff : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (residueColumns q A) → W A ≤ Ca)
    (hexclude : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (residueColumns q A) →
      0 < W A → D.h ^ 2 < ‖toEuclidean x‖)
    (hwall : ∀ x ∈ T, ∀ A ∈ F x, W A ≤ Cg * (q : ℝ) ^ 2 * D.h ^ 24)
    (hwdist : ∀ x ∈ T, ∀ A ∈ F x,
      (∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j) →
      W A ≤ Cd * (q : ℝ) * D.h ^ 12) :
    (∑ x ∈ T, ∑ A ∈ F x, W A) ≤
      (1024 * Ca + 3 * (125 * Cg + 512 * Cd)) * planeConstant * N ^ 6 /
        (D.I : ℝ) ^ 2 := by
  have haff := affine_shell_le D q R T hR hprimitive hnorm F hF W N Ca hN hCa
    hcoord hproj hwaff hexclude
  have hadd := additional_case_bound D q R hEq hparam T hR hprimitive hnonzero hnorm F hF W N Ca Cg Cd hN hCa hCg hCd hcoord hproj hW hcap hwaff hexclude hwall hwdist
  have hspecial := special_case_bound D q R hEq hparam T hR hprimitive hnonzero hnorm F hF W N Ca Cg Cd hN hCa hCg hCd hcoord hproj hW hcap hwaff hexclude hwall hwdist
  exact combine_case_bounds D q T hprimitive F W N Ca Cg Cd hW hcap haff hadd hspecial

end Problem355.ZeroDeterminantCount

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.ZeroGlobalCount
namespace OAI


noncomputable section
namespace Problem355.ZeroGlobalCount

open Matrix PrimitiveNormal ZeroDeterminantCount
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def countConstant (Ca Cg Cd : ℝ) : ℝ :=
  4 * (1024 * Ca + 3 * (125 * Cg + 512 * Cd)) * planeConstant

lemma countConstant_nonneg {Ca Cg Cd : ℝ}
    (ha : 0 ≤ Ca) (hg : 0 ≤ Cg) (hd : 0 ≤ Cd) :
    0 ≤ countConstant Ca Cg Cd := by
  unfold countConstant planeConstant
  positivity

theorem weighted_count_le_log
    (D : RowData) (q N : ℕ) [Fact q.Prime]
    (hN : 1 ≤ N) (hEq : IsUnit (D.E : ZMod q))
    (hparam : D.h ^ 26 ≤ (q : ℝ))
    (S : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (W : Matrix (Fin 3) (Fin 3) ℤ → ℝ)
    (Ca Cg Cd : ℝ) (hCa : 0 ≤ Ca) (hCg : 0 ≤ Cg) (hCd : 0 ≤ Cd)
    (hW : ∀ A ∈ S, 0 ≤ W A)
    (hdet : ∀ A ∈ S, A.det = 0)
    (hrows : ∀ A ∈ S, ∀ i, A i ∈ D.L)
    (hheight : ∀ A ∈ S, ∀ i, A 2 i ≠ 0)
    (hproj : ∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (hbound : ∀ A ∈ S, ∀ i j, |A i j| ≤ (2 * N : ℕ))
    (hcap : ∀ A ∈ S, 0 < W A → ∃ T : Set (Fin 3 → ZMod q),
      AuxiliaryCap.IsCap T ∧ ∀ i, (A.map (Int.castRingHom (ZMod q))).col i ∈ T)
    (haffine : ∀ A ∈ S,
      AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col → W A ≤ Ca)
    (hwide : ∀ A ∈ S, W A ≤ Cg * (q : ℝ) ^ 2 * D.h ^ 24)
    (hdistinct : ∀ A ∈ S,
      (∃ i j : Fin 3, (A.map (Int.castRingHom (ZMod q))).col i ≠
        (A.map (Int.castRingHom (ZMod q))).col j) →
      W A ≤ Cd * (q : ℝ) * D.h ^ 12)
    (hexclude : ∀ A ∈ S, ∀ x : Fin 3 → ℤ, IsPrimitive x → A *ᵥ x = 0 →
      AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col →
      0 < W A → D.h ^ 2 < ‖toEuclidean x‖) :
    (∑ A ∈ S, W A) ≤ countConstant Ca Cg Cd * (N : ℝ) ^ 6 /
      (D.I : ℝ) ^ 2 * (Real.log (4 * (N : ℝ)) / Real.log 2) := by
  classical
  let K : ℝ := (1024 * Ca + 3 * (125 * Cg + 512 * Cd)) *
    planeConstant * (N : ℝ) ^ 6 / (D.I : ℝ) ^ 2
  have hK : 0 ≤ K := by dsimp [K, planeConstant]; positivity
  have htotal := PrimitiveNormal.weighted_count_le_log_of_normal_shell_bound
    S W hW hdet hheight hproj (2 * N) (by omega)
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hbound) hK
  have hshell : ∀ i : ℕ,
      ∑ x ∈ (normalBox (2 * N)).filter (fun x =>
        (2 : ℝ) ^ i ≤ ‖toEuclidean x‖ ∧ ‖toEuclidean x‖ < 2 ^ (i + 1)),
        ∑ A ∈ S.filter (fun A => A *ᵥ x = 0), W A ≤ K := by
    intro i
    let T := (normalBox (2 * N)).filter (fun x =>
      (2 : ℝ) ^ i ≤ ‖toEuclidean x‖ ∧ ‖toEuclidean x‖ < 2 ^ (i + 1))
    let F := fun x => S.filter (fun A => A *ᵥ x = 0)
    have hp : ∀ x ∈ T, IsPrimitive x := by
      intro x hx
      exact ((mem_normalBox _ x).mp (Finset.mem_filter.mp hx).1).1
    have hxne : ∀ x ∈ T, ∀ j, x j ≠ 0 := by
      intro x hx
      exact ((mem_normalBox _ x).mp (Finset.mem_filter.mp hx).1).2.1
    have hn : ∀ x ∈ T, ((2 ^ i : ℕ) : ℝ) ≤ ‖toEuclidean x‖ ∧
        ‖toEuclidean x‖ < 2 * ((2 ^ i : ℕ) : ℝ) := by
      intro x hx
      have hh := (Finset.mem_filter.mp hx).2
      simpa only [Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_comm] using hh
    have hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ j, A j ∈ D.L := by
      intro x A hA
      exact ⟨(Finset.mem_filter.mp hA).2, hrows A (Finset.mem_filter.mp hA).1⟩
    have hc : ∀ x ∈ T, ∀ A ∈ F x, ∀ j k, |(A j k : ℝ)| ≤ 2 * (N : ℝ) := by
      intro x hx A hA j k
      exact_mod_cast hbound A (Finset.mem_filter.mp hA).1 j k
    have hpr : ∀ x ∈ T, ∀ A ∈ F x, ∃ s t : Fin 3,
        A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
        PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t := by
      intro x hx A hA
      have ha := (Finset.mem_filter.mp hA).1
      exact ⟨0, 1, hheight A ha 0, hheight A ha 1, hproj A ha 0 1 (by decide)⟩
    exact ZeroDeterminantCount.combined_shell_le D q (2 ^ i) hEq hparam T
      (pow_pos (by decide) _) hp hxne hn F hF W (N : ℝ) Ca Cg Cd
      (Nat.cast_nonneg _) hCa hCg hCd
      hc hpr
      (fun x hx A hA => hW A (Finset.mem_filter.mp hA).1)
      (fun x hx A hA hw => hcap A (Finset.mem_filter.mp hA).1 hw)
      (fun x hx A hA ha => haffine A (Finset.mem_filter.mp hA).1 ha)
      (fun x hx A hA ha hw => hexclude A (Finset.mem_filter.mp hA).1 x
        (hp x hx) (Finset.mem_filter.mp hA).2 ha hw)
      (fun x hx A hA => hwide A (Finset.mem_filter.mp hA).1)
      (fun x hx A hA hne => hdistinct A (Finset.mem_filter.mp hA).1 hne)
  have hb := htotal hshell
  convert hb using 1 ; dsimp [K, countConstant] ; push_cast ; ring_nf

end Problem355.ZeroGlobalCount

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.AuxiliarySupport
namespace OAI


namespace Problem355.AuxiliarySet

open scoped BigOperators

theorem exists_outcome_of_inclusion_sum_pos
    {Θ : Type*} (T : Finset Θ) (μ : Θ → ℝ) (P : Θ → Prop)
    [DecidablePred P] (hpositive : 0 < ∑ θ ∈ T, if P θ then μ θ else 0) :
    ∃ θ ∈ T, P θ := by
  classical
  by_contra hnone
  push Not at hnone
  have hzero : (∑ θ ∈ T, if P θ then μ θ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro θ hθ
    simp [hnone θ hθ]
  rw [hzero] at hpositive
  exact lt_irrefl 0 hpositive

theorem matrix_support_of_inclusion_sum_pos
    {q H w : ℕ} [Fact q.Prime] (hH : 1 ≤ H) (hHq : H < q)
    {S : Finset (Fin 3 → ZMod q)}
    (hS : AuxiliaryCap.IsCap (S : Set (Fin 3 → ZMod q)))
    (hbox : ∀ v ∈ S, (v 0).val < w)
    {Θ : Type*} (T : Finset Θ) (μ : Θ → ℝ)
    (a : Θ → Fin 3 → ZMod q)
    (G : Θ → ((Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q)))
    (ha : ∀ θ ∈ T, ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a θ 0 ∉ Auxiliary.integerWindow q (3 * H * w))
    (A : Matrix (Fin 3) (Fin 3) (ZMod q))
    [DecidablePred (fun θ => ∀ j, (fun i => A i j) ∈ transformed S (a θ) (G θ))]
    (hpositive : 0 < ∑ θ ∈ T,
      if ∀ j, (fun i => A i j) ∈ transformed S (a θ) (G θ) then μ θ else 0) :
    (∀ j, (fun i => A i j) ≠ 0) ∧
      (AffineIndependent (ZMod q) (fun j => fun i => A i j) ∨
        ∃ j k, j ≠ k ∧ (fun i => A i j) = (fun i => A i k)) ∧
      (AffineIndependent (ZMod q) (fun j => fun i => A i j) →
        ∀ x : Fin 3 → ℤ, (∀ i, |x i| ≤ (H : ℤ)) → x ≠ 0 →
          A.mulVec (fun i => (x i : ZMod q)) ≠ 0) := by
  classical
  obtain ⟨θ, hθ, hcols⟩ := exists_outcome_of_inclusion_sum_pos T μ _ hpositive
  have hcap := isCap_transformed hS (a θ) (G θ)
  have hzero := zero_not_mem_of_allowed hH hbox (a θ) (ha θ hθ) (G θ)
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    exact hzero (hj ▸ hcols j)
  · by_cases hinj : Function.Injective (fun j => fun i => A i j)
    · exact Or.inl (affineIndependent_of_mem_cap hcap hcols hinj)
    · right
      simp only [Function.Injective] at hinj
      push Not at hinj
      obtain ⟨j, k, heq, hne⟩ := hinj
      exact ⟨j, k, hne, heq⟩
  · intro hAI x hx hne hrel
    have hsum := short_relation_excluded hS hbox (a θ) (ha θ hθ) (G θ)
      hcols hAI.injective hx hHq hne
    apply hsum
    funext i
    have hi := congrFun hrel i
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hi

end Problem355.AuxiliarySet

end OAI

-- OAI.Geometry.HeilbronnTriangle.AuxiliaryIntegralSupport
namespace OAI


namespace Problem355.AuxiliarySet

open scoped BigOperators

theorem coordinate_abs_le_of_euclidean_norm_le
    {x : PrimitiveNormal.Vector} {H : ℕ}
    (hx : ‖PrimitiveNormal.toEuclidean x‖ ≤ (H : ℝ)) :
    ∀ i, |x i| ≤ (H : ℤ) := by
  intro i
  have hi := (PiLp.norm_apply_le (PrimitiveNormal.toEuclidean x) i).trans hx
  have hi' : |(x i : ℝ)| ≤ (H : ℝ) := by
    simpa [PrimitiveNormal.toEuclidean, Real.norm_eq_abs] using hi
  exact_mod_cast hi'

theorem cast_mulVec_eq_zero {q : ℕ}
    {A : Matrix (Fin 3) (Fin 3) ℤ} {x : Fin 3 → ℤ}
    (hx : A.mulVec x = 0) :
    (A.map (Int.castRingHom (ZMod q))).mulVec (fun i => (x i : ZMod q)) = 0 := by
  funext i
  have hi := congrArg (fun z : ℤ => (z : ZMod q)) (congrFun hx i)
  simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using hi

theorem kernel_norm_gt_of_positive_auxiliary_inclusion
    {q H w : ℕ} [Fact q.Prime] (hH : 1 ≤ H) (hHq : H < q)
    {S : Finset (Fin 3 → ZMod q)}
    (hS : AuxiliaryCap.IsCap (S : Set (Fin 3 → ZMod q)))
    (hbox : ∀ v ∈ S, (v 0).val < w)
    {Θ : Type*} (T : Finset Θ) (μ : Θ → ℝ)
    (a : Θ → Fin 3 → ZMod q)
    (G : Θ → ((Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q)))
    (ha : ∀ θ ∈ T, ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a θ 0 ∉ Auxiliary.integerWindow q (3 * H * w))
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    [DecidablePred (fun θ =>
      ∀ j, (fun i => (A i j : ZMod q)) ∈ transformed S (a θ) (G θ))]
    (hpositive : 0 < ∑ θ ∈ T,
      if ∀ j, (fun i => (A i j : ZMod q)) ∈ transformed S (a θ) (G θ)
        then μ θ else 0)
    (hAI : AffineIndependent (ZMod q) (fun j => fun i => (A i j : ZMod q)))
    {x : PrimitiveNormal.Vector} (hne : x ≠ 0) (hkernel : A.mulVec x = 0) :
    (H : ℝ) < ‖PrimitiveNormal.toEuclidean x‖ := by
  classical
  by_contra hnot
  have hnorm : ‖PrimitiveNormal.toEuclidean x‖ ≤ (H : ℝ) := le_of_not_gt hnot
  have hsupport := matrix_support_of_inclusion_sum_pos hH hHq hS hbox T μ a G ha
    (fun i j => (A i j : ZMod q)) hpositive
  have hno := hsupport.2.2 hAI x (coordinate_abs_le_of_euclidean_norm_le hnorm) hne
  exact hno (cast_mulVec_eq_zero hkernel)

end Problem355.AuxiliarySet

end OAI

-- OAI.Geometry.HeilbronnTriangle.AuxiliarySamplingSupport
namespace OAI


noncomputable section

namespace Problem355.AuxiliarySampling

open scoped BigOperators
open LiftingProbability

namespace Law

variable {q H : ℕ} [Fact q.Prime]

theorem exists_outcome_of_weight_pos (L : Law q H) (p : Fin 3 → Fin 3 → ZMod q)
    (hpositive : 0 < auxiliaryWeight q L.size L.weight L.sets p) :
    ∃ ω : L.Outcome, ∀ i, p i ∈ L.sets ω := by
  classical
  have hinc : 0 < inclusionMass L.weight L.sets p := by
    by_contra hn
    have hn' : inclusionMass L.weight L.sets p ≤ 0 := le_of_not_gt hn
    have hbad : auxiliaryWeight q L.size L.weight L.sets p ≤ 0 := by
      unfold auxiliaryWeight
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hn'
    exact (not_le_of_gt hpositive) hbad
  by_contra hn
  have hnone : ∀ ω : L.Outcome, ¬ (∀ i, p i ∈ L.sets ω) := by
    intro ω hω
    exact hn ⟨ω, hω⟩
  have hz : inclusionMass L.weight L.sets p = 0 := by
    unfold inclusionMass
    apply Finset.sum_eq_zero
    intro ω hω
    exact ite_eq_right (hnone ω)
  exact (ne_of_gt hinc) hz

theorem support_of_weight_pos (L : Law q H) (p : Fin 3 → Fin 3 → ZMod q)
    (hpositive : 0 < auxiliaryWeight q L.size L.weight L.sets p) :
    (∀ i, p i ≠ 0) ∧
      (AffineIndependent (ZMod q) p ∨ ∃ i j, i ≠ j ∧ p i = p j) ∧
      (AffineIndependent (ZMod q) p → ∀ x : Fin 3 → ℤ,
        (∀ i, |x i| ≤ (H : ℤ)) → x ≠ 0 →
          (∑ i, (x i : ZMod q) • p i) ≠ 0) := by
  classical
  obtain ⟨ω, hω⟩ := L.exists_outcome_of_weight_pos p hpositive
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact L.zero_not_mem ω (hi ▸ hω i)
  · by_cases hinj : Function.Injective p
    · exact Or.inl (AuxiliarySet.affineIndependent_of_mem_cap (L.isCap ω) hω hinj)
    · right
      simp only [Function.Injective] at hinj
      push Not at hinj
      obtain ⟨i, j, heq, hne⟩ := hinj
      exact ⟨i, j, hne, heq⟩
  · intro hAI x hx hne
    exact L.short_relation ω p hω hAI.injective x hx hne

theorem matrix_short_kernel_excluded (L : Law q H)
    (A : Matrix (Fin 3) (Fin 3) (ZMod q))
    (hpositive : 0 < auxiliaryWeight q L.size L.weight L.sets A.col)
    (hAI : AffineIndependent (ZMod q) A.col)
    (x : Fin 3 → ℤ) (hx : ∀ i, |x i| ≤ (H : ℤ)) (hne : x ≠ 0) :
    A.mulVec (fun i => (x i : ZMod q)) ≠ 0 := by
  intro hrel
  have hno := (L.support_of_weight_pos A.col hpositive).2.2 hAI x hx hne
  apply hno
  funext i
  have hi := congrFun hrel i
  simpa [Matrix.mulVec, Matrix.col, dotProduct, Finset.sum_apply, mul_comm] using hi

theorem kernel_norm_gt_of_weight_pos (L : Law q H)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hpositive : 0 < auxiliaryWeight q L.size L.weight L.sets
      (A.map (Int.castRingHom (ZMod q))).col)
    (hAI : AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col)
    {x : PrimitiveNormal.Vector} (hne : x ≠ 0) (hkernel : A.mulVec x = 0) :
    (H : ℝ) < ‖PrimitiveNormal.toEuclidean x‖ := by
  by_contra hn
  have hx := AuxiliarySet.coordinate_abs_le_of_euclidean_norm_le (le_of_not_gt hn)
  have hno := L.matrix_short_kernel_excluded (A.map (Int.castRingHom (ZMod q)))
    hpositive hAI x hx hne
  exact hno (AuxiliarySet.cast_mulVec_eq_zero hkernel)

theorem kernel_norm_gt_main_square {h : ℕ} (L : Law q (h ^ 2))
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hpositive : 0 < auxiliaryWeight q L.size L.weight L.sets
      (A.map (Int.castRingHom (ZMod q))).col)
    (hAI : AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col)
    {x : PrimitiveNormal.Vector} (hne : x ≠ 0) (hkernel : A.mulVec x = 0) :
    (h : ℝ) ^ 2 < ‖PrimitiveNormal.toEuclidean x‖ := by
  simpa only [Nat.cast_pow] using L.kernel_norm_gt_of_weight_pos A hpositive hAI hne hkernel

end Law
end Problem355.AuxiliarySampling

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.AuxiliaryZeroWeights
namespace OAI


noncomputable section

namespace Problem355.AuxiliarySampling.Law

open scoped BigOperators
open LiftingProbability

variable {q h : ℕ} [Fact q.Prime]

theorem density_ratio_le_main_square (L : Law q (h ^ 2)) :
    (q : ℝ) ^ 3 / L.size ≤ 2000 ^ 3 * (q : ℝ) * (h : ℝ) ^ 12 := by
  have hs : (q : ℝ) ^ 2 ≤ 2000 ^ 3 * ((h : ℝ) ^ 2) ^ 6 * L.size := by
    exact_mod_cast L.size_lower
  have hsize : (0 : ℝ) < L.size := by exact_mod_cast L.size_pos
  apply (div_le_iff₀ hsize).mpr
  calc
    (q : ℝ) ^ 3 = (q : ℝ) * (q : ℝ) ^ 2 := by ring
    _ ≤ (q : ℝ) * (2000 ^ 3 * ((h : ℝ) ^ 2) ^ 6 * L.size) :=
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg q)
    _ = _ := by ring

theorem weight_le_two_main_square (L : Law q (h ^ 2))
    (p : Fin 3 → Fin 3 → ZMod q) :
    auxiliaryWeight q L.size L.weight L.sets p ≤
      (2 * 2000 ^ 6) * (q : ℝ) ^ 2 * (h : ℝ) ^ 24 := by
  calc
    _ ≤ 2 * ((q : ℝ) ^ 3 / L.size) ^ 2 := L.weight_le_two p
    _ ≤ 2 * (2000 ^ 3 * (q : ℝ) * (h : ℝ) ^ 12) ^ 2 := by
      gcongr
      exact L.density_ratio_le_main_square
    _ = _ := by ring

theorem weight_le_four_main_square (L : Law q (h ^ 2))
    (p : Fin 3 → Fin 3 → ZMod q) (hne : ∃ i j, p i ≠ p j) :
    auxiliaryWeight q L.size L.weight L.sets p ≤
      (4 * 2000 ^ 3) * (q : ℝ) * (h : ℝ) ^ 12 := by
  obtain ⟨i, j, hij⟩ := hne
  calc
    _ ≤ 4 * ((q : ℝ) ^ 3 / L.size) := L.weight_le_four p i j hij
    _ ≤ 4 * (2000 ^ 3 * (q : ℝ) * (h : ℝ) ^ 12) :=
      mul_le_mul_of_nonneg_left L.density_ratio_le_main_square (by norm_num)
    _ = _ := by ring

theorem affine_or_equalPair_of_weight_pos {H : ℕ} (L : Law q H)
    (p : Fin 3 → Fin 3 → ZMod q)
    (hpositive : 0 < auxiliaryWeight q L.size L.weight L.sets p) :
    AffineIndependent (ZMod q) p ∨
      ∃ i : Fin 3, WeightedZeroPartition.EqualPair p i := by
  obtain ⟨ω, hω⟩ := L.exists_outcome_of_weight_pos p hpositive
  exact WeightedZeroPartition.affine_or_equalPair_of_cap p (L.sets ω)
    (L.isCap ω) hω

end Problem355.AuxiliarySampling.Law

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.AuxiliaryZeroCount
namespace OAI


noncomputable section

namespace Problem355.AuxiliaryZeroCount

open Matrix PrimitiveNormal ZeroDeterminantCount LiftingProbability
open scoped BigOperators

def countConstant : ℝ :=
  ZeroGlobalCount.countConstant 8 (2 * 2000 ^ 6) (4 * 2000 ^ 3)

lemma countConstant_nonneg : 0 ≤ countConstant :=
  ZeroGlobalCount.countConstant_nonneg (by norm_num) (by positivity) (by positivity)

theorem weighted_count_le_log
    (D : RowData) (q N : ℕ) [Fact q.Prime]
    (hN : 1 ≤ N) (hEq : IsUnit (D.E : ZMod q))
    (hparam : D.h ^ 26 ≤ (q : ℝ))
    (L : AuxiliarySampling.Law q ((D.B ^ D.k) ^ 2))
    (S : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (hdet : ∀ A ∈ S, A.det = 0)
    (hrows : ∀ A ∈ S, ∀ i, A i ∈ D.L)
    (hheight : ∀ A ∈ S, ∀ i, A 2 i ≠ 0)
    (hproj : ∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (hbound : ∀ A ∈ S, ∀ i j, |A i j| ≤ (2 * N : ℕ)) :
    (∑ A ∈ S, auxiliaryWeight q L.size L.weight L.sets
      (A.map (Int.castRingHom (ZMod q))).col) ≤
      countConstant * (N : ℝ) ^ 6 / (D.I : ℝ) ^ 2 *
        (Real.log (4 * (N : ℝ)) / Real.log 2) := by
  apply ZeroGlobalCount.weighted_count_le_log D q N hN hEq hparam S
    (fun A => auxiliaryWeight q L.size L.weight L.sets
      (A.map (Int.castRingHom (ZMod q))).col)
    8 (2 * 2000 ^ 6) (4 * 2000 ^ 3)
    (by norm_num) (by positivity) (by positivity)
    (fun A _ => auxiliaryWeight_nonneg q L.size L.weight L.sets L.weight_nonneg _)
    hdet hrows hheight hproj hbound
  · intro A hA hpositive
    obtain ⟨ω, hω⟩ := L.exists_outcome_of_weight_pos
      (A.map (Int.castRingHom (ZMod q))).col hpositive
    exact ⟨L.sets ω, L.isCap ω, hω⟩
  · intro A hA hAI
    exact L.weight_le_eight _ hAI
  · intro A hA
    simpa only [RowData.h, Nat.cast_pow] using
      L.weight_le_two_main_square (A.map (Int.castRingHom (ZMod q))).col
  · intro A hA hne
    simpa only [RowData.h, Nat.cast_pow] using
      L.weight_le_four_main_square (A.map (Int.castRingHom (ZMod q))).col hne
  · intro A hA x hx hkernel hAI hpositive
    simpa only [RowData.h, Nat.cast_pow] using
      L.kernel_norm_gt_main_square A hpositive hAI hx.ne_zero hkernel

end Problem355.AuxiliaryZeroCount

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.UniformFixedFiberCount
namespace OAI


noncomputable section

namespace Problem355.UniformFixedFiberCount

open Finset

lemma log_four_mul_le {N : ℝ} (hN : 1 ≤ N) :
    Real.log (4 * N) ≤ 2 * Real.log (2 * N) :=
  ZeroCountNormalization.log_four_mul_le_two_log_two_mul hN

lemma normal_log_le_log_square {N : ℝ} (hN : 1 ≤ N) :
    Real.log (4 * N) / Real.log 2 ≤
      (2 / (Real.log 2) ^ 2) * (Real.log (2 * N)) ^ 2 :=
  ZeroCountNormalization.normal_log_le_squared_log hN

def commonConstant (Czero Cnonzero : ℝ) : ℝ :=
  Cnonzero + 2 * Czero / (Real.log 2) ^ 2

lemma commonConstant_nonneg {Czero Cnonzero : ℝ}
    (hzero : 0 ≤ Czero) (hnonzero : 0 ≤ Cnonzero) :
    0 ≤ commonConstant Czero Cnonzero := by
  unfold commonConstant
  positivity

theorem sum_fiber_le {α : Type*} (S : Finset α) (d : α → ℤ) (W : α → ℝ)
    {N U Czero Cnonzero : ℝ} (hN : 1 ≤ N) (hU : 0 ≤ U)
    (hCzero : 0 ≤ Czero) (hCnonzero : 0 ≤ Cnonzero)
    (hzero : (∑ x ∈ S.filter (fun x => d x = 0), W x) ≤
      Czero * (Real.log (4 * N) / Real.log 2) * U)
    (t : ℤ) (hnonzero : t ≠ 0 →
      (∑ x ∈ S.filter (fun x => d x = t), W x) ≤
        Cnonzero * (Real.log (2 * N)) ^ 2 * U) :
    (∑ x ∈ S.filter (fun x => d x = t), W x) ≤
      commonConstant Czero Cnonzero * (Real.log (2 * N)) ^ 2 * U := by
  classical
  by_cases ht : t = 0
  · subst t
    apply hzero.trans
    have habs := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (normal_log_le_log_square hN) hCzero) hU
    have hextra : 0 ≤ Cnonzero * (Real.log (2 * N)) ^ 2 * U := by positivity
    unfold commonConstant
    simp only [div_eq_mul_inv] at habs ⊢
    nlinarith only [habs, hextra]
  · apply (hnonzero ht).trans
    have hextra : 0 ≤ (2 * Czero / (Real.log 2) ^ 2) *
        (Real.log (2 * N)) ^ 2 * U := by positivity
    unfold commonConstant
    simp only [div_eq_mul_inv] at hextra ⊢
    nlinarith only [hextra]

theorem lifted_small_event_le_of_cases
    {X A Ω B : Type*} [DecidableEq X] [DecidableEq A] [Fintype Ω]
    (f : X → A) (g : X → (Fin 3 → B)) (d : X → ℤ)
    (O : Finset A) (hO : O.Nonempty) (w : Ω → ℝ) (V : Ω → Finset B)
    (s h q L : ℕ) (hs : 0 < s) (hh : 0 < h) (hq : 0 < q) (hL : 0 < L)
    (hw : ∀ ω, 0 ≤ w ω) (S : Finset X)
    {τ : ℤ} (hwidth : 2 * τ < h) (c : ZMod h)
    (hres : ∀ x ∈ S, f x ∈ O → (d x : ZMod h) = c)
    {D E c₀ Czero Cnonzero : ℝ}
    (hD : 0 < D) (hE : 0 < E) (hc₀ : 0 < c₀)
    (hCzero : 0 ≤ Czero) (hCnonzero : 0 ≤ Cnonzero)
    (horbit : c₀ * (h : ℝ) ^ 8 / (D ^ 3 * E ^ 2) ≤ (O.card : ℝ))
    (hzero :
      (∑ x ∈ (S.filter (fun x => f x ∈ O)).filter (fun x => d x = 0),
        LiftingProbability.auxiliaryWeight q s w V (g x)) ≤
          Czero * (Real.log (4 * ((L * (h * q) : ℕ) : ℝ)) / Real.log 2) *
            ((L * (h * q) : ℕ) : ℝ) ^ 6 / (D ^ 2 * E ^ 2))
    (hnonzero : ∀ t : ℤ, |t| ≤ τ → t ≠ 0 →
      (∑ x ∈ (S.filter (fun x => f x ∈ O)).filter (fun x => d x = t),
        LiftingProbability.auxiliaryWeight q s w V (g x)) ≤
          Cnonzero * (Real.log (2 * ((L * (h * q) : ℕ) : ℝ))) ^ 2 *
            ((L * (h * q) : ℕ) : ℝ) ^ 6 / (D ^ 2 * E ^ 2)) :
    (∑ x ∈ S.filter (fun x => |d x| ≤ τ),
      LiftingProbability.liftedMass f g O w V s (L ^ 9) x) ≤
        (commonConstant Czero Cnonzero / c₀) *
          (Real.log (2 * ((L * (h * q) : ℕ) : ℝ))) ^ 2 * (h : ℝ) * D /
            ((L * (h * q) : ℕ) : ℝ) ^ 3 := by
  classical
  apply LiftingProbability.lifted_small_event_le f g d O hO w V s h q L
    hs hh hq hL hw S hwidth c hres hD hE hc₀
    (commonConstant_nonneg hCzero hCnonzero) horbit
  intro t ht
  have hN : (1 : ℝ) ≤ ((L * (h * q) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hL (Nat.mul_pos hh hq)
  have hz :
      (∑ x ∈ (S.filter (fun x => f x ∈ O)).filter (fun x => d x = 0),
        LiftingProbability.auxiliaryWeight q s w V (g x)) ≤
          Czero * (Real.log (4 * ((L * (h * q) : ℕ) : ℝ)) / Real.log 2) *
            (((L * (h * q) : ℕ) : ℝ) ^ 6 / (D ^ 2 * E ^ 2)) := by
    simpa only [mul_div_assoc] using hzero
  have hb := sum_fiber_le (S.filter (fun x => f x ∈ O)) d
    (fun x => LiftingProbability.auxiliaryWeight q s w V (g x))
    hN (show 0 ≤ ((L * (h * q) : ℕ) : ℝ) ^ 6 / (D ^ 2 * E ^ 2) by positivity)
    hCzero hCnonzero hz t (fun hne => by
      simpa only [mul_div_assoc] using hnonzero t ht hne)
  simpa only [mul_div_assoc] using hb

theorem matrix_fiber_le_of_zero_count
    {B k q : ℕ} (hB : 0 < B) [Fact q.Prime]
    (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))) (d : PrimePowerData B k C)
    (N : ℝ) (hN : 1 ≤ N) (S : Finset NonzeroWeightedCount.IntMatrix)
    (horbit : ∀ A ∈ S, A.map (Int.castRingHom (ZMod (B ^ k))) ∈
      Section04Orbit.slOrbit C)
    (hbox : ∀ A ∈ S, ∀ j, Homogeneous.InBox N (fun i => (A i j : ℝ)))
    (W : NonzeroWeightedCount.IntMatrix → ℝ) (w Czero : ℝ)
    (hw : 0 ≤ w) (hCzero : 0 ≤ Czero)
    (hW : ∀ A ∈ S,
      AffineIndependent (ZMod q) (fun j i => (A i j : ZMod q)) → W A ≤ w)
    (hzero : (∑ A ∈ S.filter (fun A => A.det = 0), W A) ≤
      Czero * (Real.log (4 * N) / Real.log 2) * N ^ 6 /
        ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2)
    (t : ℤ) (htq : |t| < (q : ℤ)) :
    (∑ A ∈ S.filter (fun A => A.det = t), W A) ≤
      commonConstant Czero (w * NonzeroWeightedCount.boxConstant) *
        Real.log (2 * N) ^ 2 * N ^ 6 /
          ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2 := by
  classical
  have hz : (∑ A ∈ S.filter (fun A => A.det = 0), W A) ≤
      Czero * (Real.log (4 * N) / Real.log 2) *
        (N ^ 6 / ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2) := by
    simpa only [mul_div_assoc] using hzero
  have hdiag : C = (d.left : Matrix _ _ _) *
      DiagonalStabilizer.diagonal3 (R := ZMod (B ^ k)) (B ^ d.b) (B ^ d.e) *
        (d.right : Matrix _ _ _) := by
    simpa only [DiagonalStabilizer.diagonal3, Nat.cast_pow] using d.diagonalization
  have hb := sum_fiber_le S Matrix.det W hN
    (show 0 ≤ N ^ 6 / ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2 by positivity)
    hCzero (mul_nonneg hw NonzeroWeightedCount.boxConstant_pos.le) hz t (by
      intro ht
      have hc := NonzeroWeightedCount.weighted_orbit_count B k d.b d.e hB
        d.b_le_k d.e_le_k d.b_le_e C d.left d.right hdiag N hN
        (S.filter (fun A => A.det = t))
        (fun A hA => horbit A (Finset.mem_filter.mp hA).1)
        (fun A hA => hbox A (Finset.mem_filter.mp hA).1)
        t ht (fun A hA => (Finset.mem_filter.mp hA).2) W w hw (by
          intro A hA
          obtain ⟨hAS, hAt⟩ := Finset.mem_filter.mp hA
          exact hW A hAS (SmallDeterminantWeight.affineIndependent_columns A
            (by simpa only [hAt] using ht) (by simpa only [hAt] using htq)))
      simpa only [mul_div_assoc] using hc)
  simpa only [mul_div_assoc] using hb

lemma box_height_ne_zero {N : ℕ} (hN : 1 ≤ N)
    (A : NonzeroWeightedCount.IntMatrix)
    (hbox : ∀ j, Homogeneous.InBox (N : ℝ) (fun i => (A i j : ℝ)))
    (j : Fin 3) : A 2 j ≠ 0 := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hp : (0 : ℝ) < A 2 j := hNp.trans_le (hbox j).2.2.2.2.1
  intro hz
  simp only [hz, Int.cast_zero, lt_self_iff_false] at hp

lemma box_abs_le_two_mul {N : ℕ} (A : NonzeroWeightedCount.IntMatrix)
    (hbox : ∀ j, Homogeneous.InBox (N : ℝ) (fun i => (A i j : ℝ)))
    (i j : Fin 3) : |A i j| ≤ (2 * N : ℕ) := by
  have hr : |(A i j : ℝ)| ≤ 2 * (N : ℝ) := by
    have hj := hbox j
    fin_cases i
    · change |(A 0 j : ℝ)| ≤ 2 * (N : ℝ)
      rw [abs_of_nonneg hj.1]
      linarith [hj.2.1, Nat.cast_nonneg (α := ℝ) N]
    · change |(A 1 j : ℝ)| ≤ 2 * (N : ℝ)
      rw [abs_of_nonneg hj.2.2.1]
      linarith [hj.2.2.2.1, Nat.cast_nonneg (α := ℝ) N]
    · change |(A 2 j : ℝ)| ≤ 2 * (N : ℝ)
      rw [abs_of_nonneg ((Nat.cast_nonneg N).trans hj.2.2.2.2.1)]
      exact hj.2.2.2.2.2.le
  exact_mod_cast hr

def countConstant : ℝ :=
  commonConstant AuxiliaryZeroCount.countConstant (8 * NonzeroWeightedCount.boxConstant)

lemma countConstant_nonneg : 0 ≤ countConstant :=
  commonConstant_nonneg AuxiliaryZeroCount.countConstant_nonneg
    (mul_nonneg (by norm_num) NonzeroWeightedCount.boxConstant_pos.le)

lemma countConstant_pos : 0 < countConstant := by
  unfold countConstant commonConstant
  exact add_pos_of_pos_of_nonneg
    (mul_pos (by norm_num) NonzeroWeightedCount.boxConstant_pos)
    (by have := AuxiliaryZeroCount.countConstant_nonneg; positivity)

theorem matrix_fiber_le
    {B k q : ℕ} (hB : B.Prime) [Fact q.Prime]
    (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))) (d : PrimePowerData B k C)
    (L : AuxiliarySampling.Law q ((B ^ k) ^ 2))
    (hcop : (B ^ k).Coprime q) (hparam : ((B : ℝ) ^ k) ^ 26 ≤ (q : ℝ))
    (N : ℕ) (hN : 1 ≤ N) (S : Finset NonzeroWeightedCount.IntMatrix)
    (horbit : ∀ A ∈ S, A.map (Int.castRingHom (ZMod (B ^ k))) ∈
      Section04Orbit.slOrbit C)
    (hbox : ∀ A ∈ S, ∀ j, Homogeneous.InBox (N : ℝ) (fun i => (A i j : ℝ)))
    (hproj : ∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
      PlaneRowTransport.projectedColumn A i ≠ PlaneRowTransport.projectedColumn A j)
    (t : ℤ) (htq : |t| < (q : ℤ)) :
    (∑ A ∈ S.filter (fun A => A.det = t),
      LiftingProbability.auxiliaryWeight q L.size L.weight L.sets
        (A.map (Int.castRingHom (ZMod q))).col) ≤
      countConstant * Real.log (2 * (N : ℝ)) ^ 2 * (N : ℝ) ^ 6 /
        ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2 := by
  classical
  have hz := AuxiliaryZeroCount.weighted_count_le_log (d.toZeroRowData hB) q N hN
    (d.toZeroRowData_E_isUnit hB hcop)
    (by simpa only [PrimePowerData.toZeroRowData_h] using hparam) L
    (S.filter (fun A => A.det = 0))
    (fun A hA => (Finset.mem_filter.mp hA).2)
    (fun A hA i => d.orbit_rows_mem_toZeroRowData hB A
      (horbit A (Finset.mem_filter.mp hA).1) i)
    (fun A hA => box_height_ne_zero hN A (hbox A (Finset.mem_filter.mp hA).1))
    (fun A hA => hproj A (Finset.mem_filter.mp hA).1)
    (fun A hA => box_abs_le_two_mul A (hbox A (Finset.mem_filter.mp hA).1))
  have hzero : (∑ A ∈ S.filter (fun A => A.det = 0),
      LiftingProbability.auxiliaryWeight q L.size L.weight L.sets
        (A.map (Int.castRingHom (ZMod q))).col) ≤
      AuxiliaryZeroCount.countConstant * (Real.log (4 * (N : ℝ)) / Real.log 2) *
        (N : ℝ) ^ 6 / ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2 := by
    rw [d.toZeroRowData_index_real hB] at hz
    convert hz using 1
    ring
  exact matrix_fiber_le_of_zero_count hB.pos C d (N : ℝ)
    (by exact_mod_cast hN) S horbit hbox
    (fun A => LiftingProbability.auxiliaryWeight q L.size L.weight L.sets
      (A.map (Int.castRingHom (ZMod q))).col)
    8 AuxiliaryZeroCount.countConstant (by norm_num)
    AuxiliaryZeroCount.countConstant_nonneg
    (fun A _ hAI => L.weight_le_eight _ hAI) hzero t htq

end Problem355.UniformFixedFiberCount

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.TypedFixedFiberCount
namespace OAI


noncomputable section
namespace Problem355.TypedFixedFiberCount

open Matrix IntegerSampling OrbitSampling IntegerMatrixEvents
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def orbitEvent (N h : ℕ) [NeZero h]
    (C : Fin 3 → Fin 3 → ZMod h) : Finset IntMatrix :=
  (matrices N (samplingShift N)).filter (fun A =>
    Homogeneous.projectedDistinct (Homogeneous.integerColumn A 0)
      (Homogeneous.integerColumn A 1) (Homogeneous.integerColumn A 2) ∧
    (fun j i => (A i j : ZMod h)) ∈ orbitFinset (MainGroup h) C)

theorem orbitEvent_filter_det (N h : ℕ) [NeZero h]
    (C : Fin 3 → Fin 3 → ZMod h) (t : ℤ) :
    (orbitEvent N h C).filter (fun A => A.det = t) = fixedDetEvent N h C t := by
  ext A
  simp only [orbitEvent, fixedDetEvent, fixedDetProperty, Finset.mem_filter]
  tauto

theorem orbitEvent_reduction {N h : ℕ} [NeZero h]
    {C : Fin 3 → Fin 3 → ZMod h} {A : IntMatrix}
    (hA : A ∈ orbitEvent N h C) :
    A.map (Int.castRingHom (ZMod h)) ∈ Section04Orbit.slOrbit (transpose C) := by
  exact fixedDetProperty_reduction
    (show fixedDetProperty h C A.det A from ⟨(Finset.mem_filter.mp hA).2.1,
      (Finset.mem_filter.mp hA).2.2, rfl⟩)

theorem orbitEvent_box {N h : ℕ} [NeZero h]
    {C : Fin 3 → Fin 3 → ZMod h} {A : IntMatrix}
    (hA : A ∈ orbitEvent N h C) (j : Fin 3) :
    Homogeneous.InBox (N : ℝ) (fun i => (A i j : ℝ)) := by
  have hAm := (Finset.mem_filter.mp hA).1
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hAm
  exact IntegerPointLaw.column_inBox (x j)

theorem orbitEvent_projections {N h : ℕ} [NeZero h]
    {C : Fin 3 → Fin 3 → ZMod h} {A : IntMatrix}
    (hA : A ∈ orbitEvent N h C) (i j : Fin 3) (hij : i ≠ j) :
    Homogeneous.project (Homogeneous.integerColumn A i) ≠
      Homogeneous.project (Homogeneous.integerColumn A j) := by
  apply fixedDetEvent_projections (t := A.det) (h := h) (C := C) (N := N) _ i j hij
  rw [← orbitEvent_filter_det]
  exact Finset.mem_filter.mpr ⟨hA, rfl⟩

theorem raw_fiber_le_of_zero_count
    {B k q H N : ℕ} (hB : 0 < B) [NeZero B] [Fact q.Prime]
    (C : Fin 3 → Fin 3 → ZMod (B ^ k))
    (d : PrimePowerData B k (transpose C)) (aux : AuxiliarySampling.Law q H)
    (hN : 0 < N) (Czero : ℝ) (hCzero : 0 ≤ Czero)
    (hzero : (∑ A ∈ fixedDetEvent N (B ^ k) C 0,
      matrixWeight q aux.size aux.weight aux.sets A) ≤
        Czero * (Real.log (4 * (N : ℝ)) / Real.log 2) * (N : ℝ) ^ 6 /
          ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2)
    (t : ℤ) (htq : |t| < (q : ℤ)) :
    (∑ A ∈ fixedDetEvent N (B ^ k) C t,
      matrixWeight q aux.size aux.weight aux.sets A) ≤
        UniformFixedFiberCount.commonConstant Czero NonzeroAuxiliaryCount.countConstant *
          Real.log (2 * (N : ℝ)) ^ 2 * (N : ℝ) ^ 6 /
            ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2 := by
  have hz : (∑ A ∈ (orbitEvent N (B ^ k) C).filter (fun A => A.det = 0),
      matrixWeight q aux.size aux.weight aux.sets A) ≤
        Czero * (Real.log (4 * (N : ℝ)) / Real.log 2) * (N : ℝ) ^ 6 /
          ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2 := by
    simpa only [orbitEvent_filter_det] using hzero
  have hb := UniformFixedFiberCount.matrix_fiber_le_of_zero_count hB
    (transpose C) d (N : ℝ) (by exact_mod_cast hN) (orbitEvent N (B ^ k) C)
    (fun A hA => orbitEvent_reduction hA) (fun A hA j => orbitEvent_box hA j)
    (matrixWeight q aux.size aux.weight aux.sets) 8 Czero (by norm_num) hCzero
    (fun A _ hAI => aux.weight_le_eight _ hAI) hz t htq
  simpa only [orbitEvent_filter_det, NonzeroAuxiliaryCount.countConstant] using hb

theorem typed_fiber_le_of_zero_count
    {B k q H N : ℕ} (hB : 0 < B) [NeZero B] [Fact q.Prime]
    (C : Fin 3 → Fin 3 → ZMod (B ^ k))
    (d : PrimePowerData B k (transpose C)) (aux : AuxiliarySampling.Law q H)
    (hN : 0 < N) (Czero : ℝ) (hCzero : 0 ≤ Czero)
    (hzero : (∑ A ∈ fixedDetEvent N (B ^ k) C 0,
      matrixWeight q aux.size aux.weight aux.sets A) ≤
        Czero * (Real.log (4 * (N : ℝ)) / Real.log 2) * (N : ℝ) ^ 6 /
          ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2)
    (t : ℤ) (htq : |t| < (q : ℤ)) :
    (∑ x ∈ (((Finset.univ : Finset (Fin 3 → Box N 3 (samplingShift N))).filter
      (fun x => project (x 0) ≠ project (x 1) ∧ project (x 0) ≠ project (x 2) ∧
        project (x 1) ≠ project (x 2))).filter
      (fun x => (fun j => residue (B ^ k) (x j)) ∈ orbitFinset (MainGroup (B ^ k)) C)).filter
      (fun x => (integralMatrix x).det = t),
      LiftingProbability.auxiliaryWeight q aux.size aux.weight aux.sets
        (fun j => residue q (x j))) ≤
      UniformFixedFiberCount.commonConstant Czero NonzeroAuxiliaryCount.countConstant *
        Real.log (2 * (N : ℝ)) ^ 2 * (N : ℝ) ^ 6 /
          (((B : ℝ) ^ d.b) ^ 2 * ((B : ℝ) ^ d.e) ^ 2) := by
  rw [sum_fixedDet_nested_event]
  simpa only [mul_pow] using raw_fiber_le_of_zero_count hB C d aux hN Czero hCzero
    hzero t htq

end Problem355.TypedFixedFiberCount

end

end OAI

set_option backward.isDefEq.respectTransparency true
-- OAI.Geometry.HeilbronnTriangle.NormFoundation
namespace OAI


noncomputable section

namespace Problem355.NormFoundation

open Matrix

def momentColumn {K : Type*} [CommRing K] (x : K) : Fin 3 → K :=
  ![1, x, x ^ 2]

def momentMatrix {K : Type*} [CommRing K] (x y z : K) : Matrix (Fin 3) (Fin 3) K :=
  !![1, 1, 1; x, y, z; x ^ 2, y ^ 2, z ^ 2]

theorem det_momentMatrix {K : Type*} [CommRing K] (x y z : K) :
    (momentMatrix x y z).det = (y - x) * (z - x) * (z - y) := by
  rw [Matrix.det_fin_three]
  simp [momentMatrix]
  ring

theorem det_momentMatrix_ne_zero {K : Type*} [CommRing K] [IsDomain K]
    {x y z : K} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (momentMatrix x y z).det ≠ 0 := by
  rw [det_momentMatrix]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy.symm)
    (sub_ne_zero.mpr hxz.symm)) (sub_ne_zero.mpr hyz.symm)

theorem norm_det_momentMatrix_ne_zero {F K : Type*} [Field F] [Field K]
    [Algebra F K] [Module.Finite F K]
    {x y z : K} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Algebra.norm F (momentMatrix x y z).det ≠ 0 := by
  exact Algebra.norm_ne_zero_iff.mpr (det_momentMatrix_ne_zero hxy hxz hyz)

theorem norm_det_momentMatrix_eq_prod {F K : Type*} [Field F] [Field K]
    [Finite K] [Algebra F K] (x y z : K) :
    algebraMap F K (Algebra.norm F (momentMatrix x y z).det) =
      ∏ j ∈ Finset.range (Module.finrank F K),
        ((y - x) * (z - x) * (z - y)) ^ (Nat.card F ^ j) := by
  rw [FiniteField.algebraMap_norm_eq_prod_pow, det_momentMatrix]

end Problem355.NormFoundation

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.NormPolynomial
namespace OAI


noncomputable section

namespace Problem355.NormPolynomial

open scoped BigOperators

variable {F K V : Type*} [Field F] [Field K] [Algebra F K]
  [FiniteDimensional F K]

def galoisProduct (P : MvPolynomial V K) : MvPolynomial V K :=
  ∏ σ : K ≃ₐ[F] K, MvPolynomial.map σ.toRingHom P

omit [FiniteDimensional F K] in

theorem eval_conjugate (P : MvPolynomial V K) (x : V → F) (σ : K ≃ₐ[F] K) :
    MvPolynomial.eval (algebraMap F K ∘ x) (MvPolynomial.map σ.toRingHom P) =
      σ (MvPolynomial.eval (algebraMap F K ∘ x) P) := by
  simpa [Function.comp_def] using
    (MvPolynomial.map_eval σ.toRingHom (algebraMap F K ∘ x) P).symm

theorem eval_galoisProduct [IsGalois F K] (P : MvPolynomial V K) (x : V → F) :
    MvPolynomial.eval (algebraMap F K ∘ x) (galoisProduct (F := F) P) =
      algebraMap F K (Algebra.norm F (MvPolynomial.eval (algebraMap F K ∘ x) P)) := by
  rw [galoisProduct, map_prod, Algebra.norm_eq_prod_automorphisms]
  exact Finset.prod_congr rfl (fun σ _ => eval_conjugate P x σ)

theorem map_galoisProduct (P : MvPolynomial V K) (τ : K ≃ₐ[F] K) :
    MvPolynomial.map τ.toRingHom (galoisProduct (F := F) P) =
      galoisProduct (F := F) P := by
  classical
  rw [galoisProduct, map_prod]
  change (∏ σ : K ≃ₐ[F] K, MvPolynomial.map τ.toRingHom
    (MvPolynomial.map σ.toRingHom P)) = _
  simp_rw [MvPolynomial.map_map]
  exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ (fun _ => rfl)

theorem coeff_galoisProduct_mem_range [IsGalois F K]
    (P : MvPolynomial V K) (m : V →₀ ℕ) :
    (galoisProduct (F := F) P).coeff m ∈ Set.range (algebraMap F K) := by
  rw [IsGalois.mem_range_algebraMap_iff_fixed]
  intro τ
  have h := congrArg (fun polynomial : MvPolynomial V K => polynomial.coeff m) (map_galoisProduct P τ)
  simpa [MvPolynomial.coeff_map] using h

theorem exists_map_of_coeff_mem_range {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (P : MvPolynomial V S)
    (h : ∀ m, P.coeff m ∈ Set.range f) :
    ∃ Q : MvPolynomial V R, MvPolynomial.map f Q = P := by
  classical
  choose c hc using h
  refine ⟨∑ m ∈ P.support, MvPolynomial.monomial m (c m), ?_⟩
  simp only [map_sum, MvPolynomial.map_monomial, hc]
  exact MvPolynomial.support_sum_monomial_coeff P

theorem exists_normPolynomial [IsGalois F K] (P : MvPolynomial V K) :
    ∃ Q : MvPolynomial V F,
      MvPolynomial.map (algebraMap F K) Q = galoisProduct (F := F) P :=
  exists_map_of_coeff_mem_range _ _ (coeff_galoisProduct_mem_range P)

def normPolynomial [IsGalois F K] (P : MvPolynomial V K) : MvPolynomial V F :=
  Classical.choose (exists_normPolynomial P)

@[simp] theorem map_normPolynomial [IsGalois F K] (P : MvPolynomial V K) :
    MvPolynomial.map (algebraMap F K) (normPolynomial (F := F) P) =
      galoisProduct (F := F) P :=
  Classical.choose_spec (exists_normPolynomial P)

theorem eval_normPolynomial [IsGalois F K] (P : MvPolynomial V K) (x : V → F) :
    MvPolynomial.eval x (normPolynomial (F := F) P) =
      Algebra.norm F (MvPolynomial.eval (algebraMap F K ∘ x) P) := by
  apply (algebraMap F K).injective
  rw [MvPolynomial.eval₂_comp, ← MvPolynomial.eval_map, map_normPolynomial,
    eval_galoisProduct]

theorem rename_galoisProduct_of_odd [IsGalois F K]
    (hodd : Odd (Module.finrank F K)) (P : MvPolynomial V K) (f : V → V)
    (hP : MvPolynomial.rename f P = -P) :
    MvPolynomial.rename f (galoisProduct (F := F) P) =
      -galoisProduct (F := F) P := by
  classical
  rw [galoisProduct, map_prod]
  simp_rw [← MvPolynomial.map_rename, hP, map_neg]
  rw [Finset.prod_neg]
  have hcard : Fintype.card (K ≃ₐ[F] K) = Module.finrank F K := by
    simpa only [Nat.card_eq_fintype_card] using IsGalois.card_aut_eq_finrank F K
  simp only [Finset.card_univ, hcard, hodd.neg_one_pow, neg_one_mul]

theorem rename_normPolynomial_of_odd [IsGalois F K]
    (hodd : Odd (Module.finrank F K)) (P : MvPolynomial V K) (f : V → V)
    (hP : MvPolynomial.rename f P = -P) :
    MvPolynomial.rename f (normPolynomial (F := F) P) =
      -normPolynomial (F := F) P := by
  apply MvPolynomial.map_injective (algebraMap F K) (algebraMap F K).injective
  rw [MvPolynomial.map_rename, map_normPolynomial, map_neg, map_normPolynomial]
  exact rename_galoisProduct_of_odd hodd P f hP

end Problem355.NormPolynomial

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.NormDeterminant
namespace OAI

noncomputable section

namespace Problem355.NormDeterminant

open Matrix
open scoped BigOperators

abbrev Variables (ι : Type*) := Fin 3 × Fin 3 × ι

variable {ι K : Type*} [Fintype ι] [Field K]

def coordinateForm (β : ι → K) (j i : Fin 3) : MvPolynomial (Variables ι) K :=
  ∑ ν, MvPolynomial.C (β ν) * MvPolynomial.X (j, i, ν)

def determinantPolynomial (β : ι → K) : MvPolynomial (Variables ι) K :=
  Matrix.det (Matrix.of (fun i j => coordinateForm β j i))

def groupRename (e : Equiv.Perm (Fin 3)) (v : Variables ι) : Variables ι :=
  (e v.1, v.2)

@[simp] theorem rename_coordinateForm (β : ι → K) (e : Equiv.Perm (Fin 3))
    (j i : Fin 3) :
    MvPolynomial.rename (groupRename (ι := ι) e) (coordinateForm β j i) =
      coordinateForm β (e j) i := by
  simp [coordinateForm, groupRename]

theorem rename_determinantPolynomial (β : ι → K) (e : Equiv.Perm (Fin 3)) :
    MvPolynomial.rename (groupRename (ι := ι) e) (determinantPolynomial β) =
      Equiv.Perm.sign e * determinantPolynomial β := by
  rw [determinantPolynomial, AlgHom.map_det]
  change Matrix.det (Matrix.of (fun i j =>
    MvPolynomial.rename (groupRename (ι := ι) e) (coordinateForm β j i))) = _
  simp_rw [rename_coordinateForm]
  exact Matrix.det_permute' e (Matrix.of (fun i j => coordinateForm β j i))

theorem swap_determinantPolynomial (β : ι → K) {a b : Fin 3} (hab : a ≠ b) :
    MvPolynomial.rename (groupRename (ι := ι) (Equiv.swap a b))
      (determinantPolynomial β) = -determinantPolynomial β := by
  rw [rename_determinantPolynomial, Equiv.Perm.sign_swap hab]
  simp

theorem eval_determinantPolynomial (β : ι → K) (x : Variables ι → K) :
    MvPolynomial.eval x (determinantPolynomial β) =
      Matrix.det (Matrix.of (fun i j => ∑ ν, β ν * x (j, i, ν))) := by
  rw [determinantPolynomial, RingHom.map_det]
  congr 1
  ext i j
  simp [coordinateForm, RingHom.mapMatrix_apply]

variable {F : Type*} [Field F] [Algebra F K] [FiniteDimensional F K] [IsGalois F K]

def normDeterminantPolynomial (β : ι → K) : MvPolynomial (Variables ι) F :=
  NormPolynomial.normPolynomial (F := F) (determinantPolynomial β)

theorem swap_normDeterminantPolynomial (β : ι → K)
    (hodd : Odd (Module.finrank F K)) {a b : Fin 3} (hab : a ≠ b) :
    MvPolynomial.rename (groupRename (ι := ι) (Equiv.swap a b))
      (normDeterminantPolynomial (F := F) β) =
        -normDeterminantPolynomial (F := F) β :=
  NormPolynomial.rename_normPolynomial_of_odd hodd _ _
    (swap_determinantPolynomial β hab)

def matrixCoordinates (b : Module.Basis ι F K) (A : Matrix (Fin 3) (Fin 3) K)
    (v : Variables ι) : F :=
  b.repr (A v.2.1 v.1) v.2.2

omit [FiniteDimensional F K] [IsGalois F K] in

theorem eval_determinantPolynomial_matrixCoordinates (b : Module.Basis ι F K)
    (A : Matrix (Fin 3) (Fin 3) K) :
    MvPolynomial.eval (algebraMap F K ∘ matrixCoordinates b A)
      (determinantPolynomial b) = A.det := by
  rw [eval_determinantPolynomial]
  congr 1
  ext i j
  simpa [matrixCoordinates, Function.comp_def, Algebra.smul_def, mul_comm] using
    b.sum_repr (A i j)

theorem eval_normDeterminantPolynomial_matrixCoordinates (b : Module.Basis ι F K)
    (A : Matrix (Fin 3) (Fin 3) K) :
    MvPolynomial.eval (matrixCoordinates b A)
      (normDeterminantPolynomial (F := F) b) = Algebra.norm F A.det := by
  rw [normDeterminantPolynomial, NormPolynomial.eval_normPolynomial,
    eval_determinantPolynomial_matrixCoordinates]

theorem eval_normDeterminantPolynomial_ne_zero (b : Module.Basis ι F K)
    {x y z : K} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    MvPolynomial.eval (matrixCoordinates b (NormFoundation.momentMatrix x y z))
      (normDeterminantPolynomial (F := F) b) ≠ 0 := by
  rw [eval_normDeterminantPolynomial_matrixCoordinates]
  exact NormFoundation.norm_det_momentMatrix_ne_zero hxy hxz hyz

def labelCoordinates (b : Module.Basis ι F K) (x : K) (v : Fin 3 × ι) : F :=
  b.repr (NormFoundation.momentColumn x v.1) v.2

def labelTriple (b : Module.Basis ι F K) (x y z : K) (v : Variables ι) : F :=
  labelCoordinates b (![x, y, z] v.1) v.2

omit [Fintype ι] [FiniteDimensional F K] [IsGalois F K] in
theorem labelTriple_eq_matrixCoordinates (b : Module.Basis ι F K) (x y z : K) :
    labelTriple b x y z = matrixCoordinates b (NormFoundation.momentMatrix x y z) := by
  funext v
  rcases v with ⟨j, i, ν⟩
  fin_cases j <;> fin_cases i <;>
    simp [labelTriple, labelCoordinates, matrixCoordinates,
      NormFoundation.momentColumn, NormFoundation.momentMatrix]

theorem eval_normDeterminantPolynomial_labels_ne_zero (b : Module.Basis ι F K)
    {x y z : K} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    MvPolynomial.eval (labelTriple b x y z)
      (normDeterminantPolynomial (F := F) b) ≠ 0 := by
  rw [labelTriple_eq_matrixCoordinates]
  exact eval_normDeterminantPolynomial_ne_zero b hxy hxz hyz

end Problem355.NormDeterminant

end

end OAI

