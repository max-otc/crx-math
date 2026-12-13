import Thin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Erdos213
namespace Frame
variable {K X V A : Type} [Field K] [AddCommGroup V] [Module K V]
abbrev Motion (K : Type) := Fin 6 → K
abbrev Normal (K : Type) [Field K] := Motion K →ₗ[K] K

def Dual (n : Fin 6 → Normal K) (e : Fin 6 → Motion K) :=
  ∀ i j, n i (e j) = if i = j then 1 else 0

theorem replace_one {n : Fin 6 → Normal K} {e : Fin 6 → Motion K}
    (h : Dual n e) (i : Fin 6) (b : Normal K) (hb : b (e i) ≠ 0) :
    ∃ e', Dual (Function.update n i b) e' := by
  let u := (b (e i))⁻¹ • e i
  have hu : b u = 1 := by simp [u, hb]
  have hzero (k) (hk : k ≠ i) : n k u = 0 := by simp [u, h k i, hk]
  refine ⟨fun j => if j = i then u else e j - b (e j) • u, ?_⟩
  intro k j
  by_cases hk : k = i
  · subst k
    by_cases hj : j = i
    · subst j
      simp [hu]
    · simp [hj, Ne.symm hj, hu]
  · by_cases hj : j = i
    · subst j
      simp [hk, hzero k hk]
    · simp [hk, hj, hzero k hk, h k j]

/-- Move each slot without losing a nonzero witness or the dual basis. -/
theorem select (ev : X → V →ₗ[K] K) {T : Finset X} (hT : Common ev T)
    (N : X → A → Normal K) (p : (Fin 6 → X) → K)
    (slices : ∀ t i, ∃ f, ∀ x, ev x f = p (Function.update t i x))
    (detect : ∀ a v, ∃ g, ∀ x, ev x g = N x a v)
    (span : ∀ v, v ≠ 0 → ∃ x ∈ T, ∃ a, N x a v ≠ 0)
    (start : ∃ t, (∀ j, t j ∈ T) ∧ p t ≠ 0) :
    ∃ t n e, (∀ j, t j ∈ T) ∧ p t ≠ 0 ∧ Dual n e ∧ ∀ j, ∃ a, n j = N (t j) a := by
  have step (s : Finset (Fin 6)) :
      ∃ t n e, (∀ j, t j ∈ T) ∧ p t ≠ 0 ∧ Dual n e ∧ ∀ j ∈ s, ∃ a, n j = N (t j) a := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨t,ht,hp⟩ := start
      exact ⟨t, fun i => LinearMap.proj i, fun j i => if i = j then 1 else 0,
        ht, hp, fun _ _ => rfl, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨t, n, e, ht, hp, hn, he⟩ := ih
      have hne : e i ≠ 0 := by
        intro h
        have := hn i i
        simp [h] at this
      obtain ⟨x,hx,a,ha⟩ := span _ hne
      obtain ⟨f,hf⟩ := slices t i
      obtain ⟨g,hg⟩ := detect a (e i)
      obtain ⟨y,hy,hyf,hyg⟩ := hT f g ⟨t i,ht i,by simpa [hf] using hp⟩
        ⟨x,hx,by simpa [hg] using ha⟩
      rw [hf] at hyf
      rw [hg] at hyg
      obtain ⟨e',hd⟩ := replace_one hn i _ hyg
      refine ⟨Function.update t i y, _, e', ?_, hyf, hd, ?_⟩
      · intro j
        by_cases h : j = i
        · simpa [h] using hy
        · simpa [h] using ht j
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ⟨a, by simp⟩
        · have h : j ≠ i := fun eq => hi (eq ▸ hj)
          simpa [h] using he j hj
  obtain ⟨t,n,e,ht,hp,hd,h⟩ := step Finset.univ
  exact ⟨t,n,e,ht,hp,hd,fun j => h j (Finset.mem_univ _)⟩

theorem cancel {n : Fin 6 → Normal K} {e : Fin 6 → Motion K}
    (h : Dual n e) (g : Fin 6 → Normal K)
    (parallel : ∀ i v w, n i v * g i w = n i w * g i v)
    (total : ∀ v, ∑ i, g i v = 0) (j : Fin 6) (v : Motion K) : g j v = 0 := by
  have hz (i : Fin 6) (hi : i ≠ j) : g i (e j) = 0 := by
    simpa [h i i, h i j, hi] using parallel i (e i) (e j)
  have a := total (e j)
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun i _ hi => hz i hi)] at a
  simpa [h j j, a] using parallel j (e j) v

#print axioms select
#print axioms cancel
end Frame
end Erdos213
