import Frame
import Assembly

namespace Erdos213
open Erdos213.Frame
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

section
variable {V : Type} [AddCommGroup V] [Module ℝ V]
  {ev : Plane → V →ₗ[ℝ] ℝ} {T : Finset Plane}

/-- A divided-difference determinant supported at a single point vanishes. -/
theorem no_isolated (common : Common ev T)
    (separate : ∀ x y, x ≠ y → ∃ f, ev x f = 0 ∧ ev y f ≠ 0)
    (two : 1 < T.card) {x : Plane} (hx : x ∈ T) (g : V)
    (support : ∀ y ∈ T, y ≠ x → ev y g = 0) : ev x g = 0 := by
  obtain ⟨y,hy,ne⟩ := Finset.exists_mem_ne two x
  obtain ⟨f,hf,hfy⟩ := separate x y ne.symm
  by_contra h
  obtain ⟨z,hz,hzf,hzg⟩ := common f g ⟨y,hy,hfy⟩ ⟨x,hx,h⟩
  exact hzg (support z hz (fun e => hzf (e.symm ▸ hf)))

/-- Data supplied by the vanishing polynomials and the first nonzero derivative on a grid. -/
structure Jet (ev : Plane → V →ₗ[ℝ] ℝ) (T : Finset Plane) where
  index : Type
  normal : Plane → index → Normal ℝ
  gradient : (Fin 6 → Plane) → Fin 6 → Normal ℝ
  separate : ∀ x y, x ≠ y → ∃ f, ev x f = 0 ∧ ev y f ≠ 0
  determinant : ∀ t, (∀ i, t i ∈ T) → ∀ i a v w, ∃ g : V,
    (∀ y ∈ T, y ≠ t i → ev y g = 0) ∧
    ev (t i) g = normal (t i) a v * gradient t i w - normal (t i) a w * gradient t i v
  span : ∀ v, v ≠ 0 → ∃ x ∈ T, ∃ a, normal x a v ≠ 0
  detect : ∀ a v, ∃ g, ∀ x, ev x g = normal x a v
  total : ∀ t, (∀ i, t i ∈ T) → ∀ v, ∑ i, gradient t i v = 0
  first : ∃ j v t, (∀ i, t i ∈ T) ∧ gradient t j v ≠ 0
  slices : ∀ j v t i, ∃ f, ∀ x, ev x f = gradient (Function.update t i x) j v

theorem no_jet (common : Common ev T) (two : 1 < T.card) (J : Jet ev T) : False := by
  obtain ⟨j,v,t₀,ht₀,h₀⟩ := J.first
  obtain ⟨t,n,e,ht,hp,hd,h⟩ := Frame.select ev common J.normal
    (fun s => J.gradient s j v) (J.slices j v) J.detect J.span ⟨t₀,ht₀,h₀⟩
  apply hp
  refine Frame.cancel hd (J.gradient t) ?_ (J.total t ht) j v
  intro i u w
  obtain ⟨a,ha⟩ := h i
  obtain ⟨g,hg,hdet⟩ := J.determinant t ht i a u w
  rw [ha, ← sub_eq_zero, ← hdet]
  exact no_isolated common J.separate two (ht i) g hg

/-- Direct finite alternative to the plane-curve step. -/
theorem from_jets [FiniteDimensional ℝ V] (eval : Plane → V →ₗ[ℝ] ℝ)
    (P : Equation) (zero : ∀ u, OnCover u → value P u = 0)
    (B : ℕ) (make : ∀ S, Admissible S → ∀ T : Finset Plane, (↑T : Set Plane) ⊆ S →
      Common eval T → B + 1 < T.card →
      (∀ t, (∀ i, t i ∈ T) → Function.Injective t → value P (shape t) = 0) →
      Nonempty (Jet eval T)) :
    ¬ (∀ n : ℕ, n ≥ 4 → Erdos213For n) := by
  classical
  intro allSizes
  obtain ⟨S,hS,hcard,hl,hc,hp⟩ :=
    allSizes ((B + 1) * 2 ^ Module.finrank ℝ V + 4) (by omega)
  have adm : Admissible S := ⟨hS,hl,fun Q hq h4 => hc Q ⟨hq,h4⟩,hp⟩
  obtain ⟨T,hT,bound,common⟩ := thin eval hS.toFinset
  have sub : (↑T : Set Plane) ⊆ S := fun _ hx => hS.mem_toFinset.mp (hT hx)
  have big : B + 1 < T.card := by
    rw [← Set.ncard_eq_toFinset_card S hS, hcard] at bound
    by_contra! h
    have := Nat.mul_le_mul_right (2 ^ Module.finrank ℝ V) h
    omega
  obtain ⟨J⟩ := make S adm T sub common big fun t ht hi =>
    zero _ (lift_shape adm t (fun i => sub (ht i)) hi)
  exact no_jet common (by omega) J
end

#print axioms no_jet
#print axioms from_jets
end Erdos213
