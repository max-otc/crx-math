import Assembly
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Topology.Separation.Basic

noncomputable section
open scoped ComplexConjugate
open MvPolynomial
namespace Erdos213

abbrev Idx := Fin 3 ⊕ Fin 3

def blend (x : Idx → ℝ) (i : Fin 3) : ℂ :=
  x (.inl i) + Complex.I * (x (.inr i) : ℂ)

private theorem complex_box (P : MvPolynomial Idx ℂ)
    {U : Set (Fin 3 → ℂ)} (ho : IsOpen U) (hn : U.Nonempty)
    (hz : ∀ u ∈ U, eval (Sum.elim u (fun j => conj (u j))) P = 0) : P = 0 := by
  let L : Idx → MvPolynomial Idx ℂ := Sum.elim
    (fun i => X (.inl i) + C Complex.I * X (.inr i))
    (fun i => X (.inl i) - C Complex.I * X (.inr i))
  let pair (w : Idx → ℂ) : Idx → ℂ := Sum.elim
    (fun i => w (.inl i) + Complex.I * w (.inr i))
    (fun i => w (.inl i) - Complex.I * w (.inr i))
  have calcL (w : Idx → ℂ) : eval w (bind₁ L P) = eval (pair w) P := by
    rw [← aeval_eq_eval, aeval_bind₁]
    have e : (fun i => aeval w (L i)) = pair w := by
      funext i
      cases i <;> simp [L, pair]
    rw [e, aeval_eq_eval]
  obtain ⟨u, hu⟩ := hn
  let v : Idx → ℝ := Sum.elim (fun i => (u i).re) (fun i => (u i).im)
  have hv : blend v = u := by
    funext i
    simp only [blend, v, Sum.elim_inl, Sum.elim_inr]
    rw [mul_comm Complex.I, Complex.re_add_im]
  have cont : Continuous blend := by unfold blend; fun_prop
  obtain ⟨B, hb, sub⟩ := isOpen_pi_iff'.mp (ho.preimage cont) v (by
    change blend v ∈ U
    rwa [hv])
  have zero : bind₁ L P = 0 := by
    apply MvPolynomial.funext_set (fun i => Complex.ofReal '' B i) (fun i =>
      (infinite_of_mem_nhds (v i) ((hb i).1.mem_nhds (hb i).2)).image
        Complex.ofReal_injective.injOn)
    intro w hw
    choose r hr he using fun i => hw i (Set.mem_univ i)
    have hu' : blend r ∈ U := sub (show r ∈ Set.pi Set.univ B from fun i _ => hr i)
    have eq : pair w = Sum.elim (blend r) (fun j => conj (blend r j)) := by
      funext i
      cases i <;> simp [pair, blend, ← he, sub_eq_add_neg]
    rw [calcL, eq, hz _ hu', map_zero]
  apply MvPolynomial.funext
  intro w
  let r : Idx → ℂ := Sum.elim (fun i => (w (.inl i) + w (.inr i))/2)
    (fun i => (w (.inl i) - w (.inr i))/(2 * Complex.I))
  have hi (i : Fin 3) : Complex.I * ((w (.inl i) - w (.inr i))/(2 * Complex.I)) =
      (w (.inl i) - w (.inr i))/2 := by field_simp [Complex.I_ne_zero]
  have he : pair r = w := by
    funext i
    cases i <;> simp only [pair, r, Sum.elim_inl, Sum.elim_inr, hi] <;> ring
  have eq := calcL r
  rw [zero, map_zero, he] at eq
  exact eq.symm.trans (map_zero _).symm

/-- An open family of normalized shapes avoids every prescribed nonzero equation. -/
theorem avoids_equation (P : Equation) (hp : P ≠ 0)
    {U : Set (Fin 3 → ℂ)} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ u ∈ U, value P u ≠ 0 := by
  by_contra! hz
  apply hp
  apply MvPolynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  rw [map_zero]
  apply complex_box _ ho hn
  intro u hu
  rw [eval_map]
  exact hz u hu

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def OpenShapes (A : Set Plane) : Prop :=
  ∃ U : Set (Fin 3 → ℂ), IsOpen U ∧ U.Nonempty ∧
    ∀ u ∈ U, ∃ t : Fin 6 → Plane, (∀ i, t i ∈ A) ∧ Function.Injective t ∧ shape t = u

theorem nonzero_on_curve {A : Set Plane} (hA : OpenShapes A) (P : Equation) (hp : P ≠ 0)
    (F : Relation) (clear : ∀ t, Function.Injective t → F t = 0 → value P (shape t) = 0) :
    NonzeroOn F A := by
  obtain ⟨U, ho, hn, lift⟩ := hA
  obtain ⟨u, hu, hne⟩ := avoids_equation P hp ho hn
  obtain ⟨t, ht, hi, rfl⟩ := lift u hu
  exact ⟨t, ht, fun hz => hne (clear t hi hz)⟩

#print axioms nonzero_on_curve
end Erdos213
