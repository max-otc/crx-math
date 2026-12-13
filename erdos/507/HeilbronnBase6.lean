module

public import HeilbronnBase5

/- OpenAI Math 0a7d702, Apache 2.0. -/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 120000
-- OAI.Geometry.HeilbronnTriangle.MainDigitOrbitObstruction
namespace OAI


noncomputable section

attribute [local irreducible] Problem355.heilbronnT Problem355.heilbronnM

namespace Problem355.MainDigitOrbitObstruction

open Parameters FiniteFieldLabels MainDigitLaw OrbitSampling

attribute [local instance] Classical.propDecidable

variable {r : ℕ} [Fact r.Prime]
variable (D : PrimeParameterData heilbronnK r)

def columns (h : ℕ) (labels : Fin 3 → Label r) (f : MainDigitLaw.Array r) :
    Fin 3 → Fin 3 → ZMod h :=
  fun j i => ((∑ v : Fin heilbronnK,
    (digit D (labels j) i v (f i j v)).val * D.B ^ v.val : ℕ) : ZMod h)

lemma columns_eq_matrix (labels : Fin 3 → Label r) (f : MainDigitLaw.Array r) :
    columns D (D.B ^ heilbronnK) labels f =
      Matrix.transpose (MainDigitLaw.matrix D labels f) := rfl

lemma columns_eq_latent (z : Fin 3 → MainDigitLaw.Latent r) :
    columns D (D.B ^ heilbronnK) (DigitColumnLaw.tripleEquiv z).1
      (DigitColumnLaw.tripleEquiv z).2 = (fun j => MainDigitLaw.column D (z j)) := rfl

theorem small_det_forces_repeated_labels (hr : 2 < r)
    (h : ℕ) [NeZero h] (hh : h = D.h)
    (labels : Fin 3 → Label r) (f : MainDigitLaw.Array r)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : MainOrbitObstruction.columnResidue h A ∈
      orbitFinset (MainGroup h) (columns D h labels f))
    (hsmall : |A.det| ≤ (D.tau : ℤ)) :
    ∃ i j : Fin 3, i ≠ j ∧ labels i = labels j := by
  obtain ⟨G, hG⟩ := MainOrbitObstruction.reduction_of_mem_orbit h
    (columns D h labels f) A hA
  exact MainDigitObstruction.finite_small_det_forces_repeated_labels hr D h hh labels
    (fun i j v => (digit D (labels j) i v (f i j v)).val)
    (fun i j v => digit_le D (labels j) i v (f i j v))
    (fun i j v => digit_residue D (labels j) i v (f i j v)) A G hG hsmall

theorem det_abs_gt_of_injective_labels (hr : 2 < r)
    (h : ℕ) [NeZero h] (hh : h = D.h)
    (labels : Fin 3 → Label r) (hinj : Function.Injective labels)
    (f : MainDigitLaw.Array r) (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : MainOrbitObstruction.columnResidue h A ∈
      orbitFinset (MainGroup h) (columns D h labels f)) :
    (D.tau : ℤ) < |A.det| := by
  by_contra hn
  obtain ⟨i, j, hij, heq⟩ := small_det_forces_repeated_labels D hr h hh labels f A hA
    (le_of_not_gt hn)
  exact hij (hinj heq)

theorem lifted_small_event_eq_zero
    {X Ω Y : Type*} [DecidableEq X] [Fintype Ω]
    (hr : 2 < r) (h : ℕ) [NeZero h] (hh : h = D.h)
    (labels : Fin 3 → Label r) (hinj : Function.Injective labels)
    (f : MainDigitLaw.Array r)
    (A : X → Matrix (Fin 3) (Fin 3) ℤ) (g : X → Fin 3 → Y)
    (w : Ω → ℝ) (V : Ω → Finset Y) (s M : ℕ) (S : Finset X) :
    (∑ x ∈ S.filter (fun x => |(A x).det| ≤ (D.tau : ℤ)),
      LiftingProbability.liftedMass
        (fun x => MainOrbitObstruction.columnResidue h (A x)) g
        (orbitFinset (MainGroup h) (columns D h labels f)) w V s M x) = 0 := by
  apply LiftingProbability.lifted_small_event_eq_zero
  intro x _ hx
  exact det_abs_gt_of_injective_labels D hr h hh labels hinj f (A x) hx

theorem badDeterminant_mass_eq_zero {Ω : Type*} [Fintype Ω]
    (hr : 2 < r) (h : ℕ) [NeZero h] (hh : h = D.h)
    (labels : Fin 3 → Label r) (hinj : Function.Injective labels)
    (f : MainDigitLaw.Array r) (N q s M : ℕ)
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q)) :
    (∑ x ∈ (Finset.univ : Finset (Fin 3 → IntegerSampling.Box N 3
        (IntegerSampling.samplingShift N))).filter
          (IntegerPointLaw.badDeterminantEvent (D.tau : ℤ)),
      LiftingProbability.liftedMass
        (fun x i => IntegerSampling.residue h (x i))
        (fun x i => IntegerSampling.residue q (x i))
        (orbitFinset (MainGroup h) (columns D h labels f)) w V s M x) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro x hx
  have hsmall : |(integralMatrix x).det| ≤ (D.tau : ℤ) :=
    (Finset.mem_filter.mp hx).2.2.2.2
  have hnot : (fun i => IntegerSampling.residue h (x i)) ∉
      orbitFinset (MainGroup h) (columns D h labels f) := by
    intro hOrbit
    exact (not_lt_of_ge hsmall)
      (det_abs_gt_of_injective_labels D hr h hh labels hinj f (integralMatrix x) hOrbit)
  simp only [LiftingProbability.liftedMass, LiftingProbability.residueMass,
    LiftingProbability.mainMass, hnot, ite_false, zero_mul, zero_div]

end Problem355.MainDigitOrbitObstruction

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.DigitBadTripleAverage
namespace OAI


noncomputable section

namespace Problem355.DigitBadTripleAverage

open scoped BigOperators
open DigitColumnLaw

def labelTripleEquiv (Λ : Type*) : (Fin 3 → Λ) ≃ Λ × Λ × Λ where
  toFun l := (l 0, l 1, l 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv l := by funext i; fin_cases i <;> rfl
  right_inv t := rfl

theorem uniform_label_average {Λ : Type*} [Fintype Λ]
    (F : (Fin 3 → Λ) → ℝ) :
    (∑ l : Fin 3 → Λ, uniformWeight (Fin 3 → Λ) l * F l) =
      (∑ a : Λ, ∑ b : Λ, ∑ c : Λ, F ![a, b, c]) /
        (Fintype.card Λ : ℝ) ^ 3 := by
  classical
  calc
    _ = ∑ t : Λ × Λ × Λ,
        F ![t.1, t.2.1, t.2.2] / (Fintype.card Λ : ℝ) ^ 3 := by
      apply Fintype.sum_equiv (labelTripleEquiv Λ)
      intro l
      change uniformWeight (Fin 3 → Λ) l * F l =
        F ![l 0, l 1, l 2] / (Fintype.card Λ : ℝ) ^ 3
      have hl : (![l 0, l 1, l 2] : Fin 3 → Λ) = l := by
        funext i; fin_cases i <;> rfl
      simp [uniformWeight, hl, div_eq_mul_inv, mul_comm]
    _ = _ := by simp only [Fintype.sum_prod_type, Finset.sum_div]

lemma injective_labels {Λ : Type*} {a b c : Λ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (![a, b, c] : Fin 3 → Λ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem expectation_le_six {Λ X : Type*}
    [Fintype Λ] [Nonempty Λ] [Fintype X] {k : ℕ}
    (D probability : (Fin 3 → Λ) → Array X k → ℝ)
    (A : ℝ) (hA : 0 ≤ A)
    (hmoment : ∀ labels,
      (∑ f : Array X k, uniformWeight (Array X k) f * D labels f) ≤ 2)
    (hzero : ∀ labels f, Function.Injective labels → probability labels f = 0)
    (hbad : ∀ labels f, ¬ Function.Injective labels →
      probability labels f ≤ A * D labels f) :
    (∑ s : Fin 3 → Latent Λ X k,
      ConditionalSamples.productWeight (uniformWeight (Latent Λ X k)) s *
        probability (tripleEquiv s).1 (tripleEquiv s).2) ≤
      6 * A / (Fintype.card Λ : ℝ) := by
  classical
  rw [expectation_triple, uniform_label_average]
  apply Sampling.bad_triple_average_le_six
    (fun _ _ _ f => uniformWeight (Array X k) f)
    (fun a b c f => D ![a, b, c] f)
    (fun a b c f => probability ![a, b, c] f) A hA
  · intro a b c f
    exact uniformWeight_nonneg _ f
  · intro a b c
    exact hmoment ![a, b, c]
  · intro a b c f hab hac hbc
    exact hzero _ f (injective_labels hab hac hbc)
  · intro a b c f hrep
    apply hbad
    intro hinj
    rcases hrep with hab | hac | hbc
    · have h := hinj (show (![a, b, c] : Fin 3 → Λ) 0 = ![a, b, c] 1 from hab)
      exact (by decide : (0 : Fin 3) ≠ 1) h
    · have h := hinj (show (![a, b, c] : Fin 3 → Λ) 0 = ![a, b, c] 2 from hac)
      exact (by decide : (0 : Fin 3) ≠ 2) h
    · have h := hinj (show (![a, b, c] : Fin 3 → Λ) 1 = ![a, b, c] 2 from hbc)
      exact (by decide : (1 : Fin 3) ≠ 2) h

theorem latent_expectation_le_six {Λ X : Type*}
    [Fintype Λ] [Nonempty Λ] [Fintype X] {k : ℕ}
    (D probability : (Fin 3 → Latent Λ X k) → ℝ)
    (A : ℝ) (hA : 0 ≤ A)
    (hmoment : ∀ labels,
      (∑ f : Array X k, uniformWeight (Array X k) f *
        D (tripleEquiv.symm (labels, f))) ≤ 2)
    (hzero : ∀ s, Function.Injective (fun i => (s i).1) → probability s = 0)
    (hbad : ∀ s, ¬ Function.Injective (fun i => (s i).1) →
      probability s ≤ A * D s) :
    (∑ s : Fin 3 → Latent Λ X k,
      ConditionalSamples.productWeight (uniformWeight (Latent Λ X k)) s *
        probability s) ≤ 6 * A / (Fintype.card Λ : ℝ) := by
  have h := expectation_le_six
    (fun labels f => D (tripleEquiv.symm (labels, f)))
    (fun labels f => probability (tripleEquiv.symm (labels, f))) A hA hmoment
    (fun labels f hi => hzero _ hi) (fun labels f hi => hbad _ hi)
  simpa only [Prod.mk.eta, Equiv.symm_apply_apply] using h

theorem expectation_le_six_prime_labels {r : ℕ} [Fact r.Prime]
    [Fintype (FiniteFieldLabels.Label r)] {X : Type*} [Fintype X] {k : ℕ}
    (D probability : (Fin 3 → FiniteFieldLabels.Label r) → Array X k → ℝ)
    (A : ℝ) (hA : 0 ≤ A)
    (hmoment : ∀ labels,
      (∑ f : Array X k, uniformWeight (Array X k) f * D labels f) ≤ 2)
    (hzero : ∀ labels f, Function.Injective labels → probability labels f = 0)
    (hbad : ∀ labels f, ¬ Function.Injective labels →
      probability labels f ≤ A * D labels f) :
    (∑ s : Fin 3 → Latent (FiniteFieldLabels.Label r) X k,
      ConditionalSamples.productWeight
        (uniformWeight (Latent (FiniteFieldLabels.Label r) X k)) s *
        probability (tripleEquiv s).1 (tripleEquiv s).2) ≤
      6 * A / (r : ℝ) ^ 41 := by
  have hc : Fintype.card (FiniteFieldLabels.Label r) = r ^ 41 := by
    rw [← Nat.card_eq_fintype_card, FiniteFieldLabels.card_label]
    rfl
  simpa only [hc, Nat.cast_pow] using
    expectation_le_six D probability A hA hmoment hzero hbad

theorem expectation_le_of_lifting_bound {r : ℕ} [Fact r.Prime]
    [Fintype (FiniteFieldLabels.Label r)] {X : Type*} [Fintype X] {k : ℕ}
    (D probability : (Fin 3 → FiniteFieldLabels.Label r) → Array X k → ℝ)
    (C R h N : ℝ) (hC : 0 ≤ C) (hh : 0 ≤ h) (hN : 0 < N)
    (hmoment : ∀ labels,
      (∑ f : Array X k, uniformWeight (Array X k) f * D labels f) ≤ 2)
    (hzero : ∀ labels f, Function.Injective labels → probability labels f = 0)
    (hbad : ∀ labels f, ¬ Function.Injective labels →
      probability labels f ≤ (64 / 21 : ℝ) * C * R ^ 2 * h * D labels f / N ^ 3) :
    (∑ s : Fin 3 → Latent (FiniteFieldLabels.Label r) X k,
      ConditionalSamples.productWeight
        (uniformWeight (Latent (FiniteFieldLabels.Label r) X k)) s *
        probability (tripleEquiv s).1 (tripleEquiv s).2) ≤
      (128 / 7 : ℝ) * C * R ^ 2 * h / (N ^ 3 * (r : ℝ) ^ 41) := by
  have hbound := expectation_le_six_prime_labels D probability
    ((64 / 21 : ℝ) * C * R ^ 2 * h / N ^ 3) (by positivity)
    hmoment hzero (by
      intro labels f hi
      convert hbad labels f hi using 1; ring)
  convert hbound using 1; ring

end Problem355.DigitBadTripleAverage

namespace Problem355.DigitColumnLaw

open scoped BigOperators

def labelsEquiv (Λ : Type*) : (Fin 3 → Λ) ≃ Λ × Λ × Λ where
  toFun l := (l 0, l 1, l 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv l := by funext i; fin_cases i <;> rfl
  right_inv t := rfl

theorem expectation_labels_le_of_repeated
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
    (F : (Fin 3 → Λ) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ l, F l ≤ M)
    (hzero : ∀ l, l 0 ≠ l 1 → l 0 ≠ l 2 → l 1 ≠ l 2 → F l = 0) :
    (∑ l : Fin 3 → Λ, uniformWeight (Fin 3 → Λ) l * F l) ≤
      3 * M / (Fintype.card Λ : ℝ) := by
  have h := Sampling.average_repeated_labels_le
    (fun a b c => F ![a, b, c]) M hM
    (fun a b c => hbound _) (fun a b c hab hac hbc => hzero _ hab hac hbc)
  have hs : (∑ l : Fin 3 → Λ, F l) = ∑ a, ∑ b, ∑ c, F ![a, b, c] := by
    calc
      _ = ∑ t : Λ × Λ × Λ, F ((labelsEquiv Λ).symm t) :=
        (labelsEquiv Λ).symm.sum_comp F |>.symm
      _ = _ := by simp only [Fintype.sum_prod_type]; rfl
  have he : (∑ l : Fin 3 → Λ, uniformWeight (Fin 3 → Λ) l * F l) =
      (∑ l : Fin 3 → Λ, F l) / (Fintype.card Λ : ℝ) ^ 3 := by
    unfold uniformWeight
    rw [← Finset.mul_sum]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    ring
  rw [he, hs]
  exact h

theorem expectation_triple_le_of_repeated
    {Λ X : Type*} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] [Fintype X] {k : ℕ}
    (F : (Fin 3 → Λ) → Array X k → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ l, (∑ f : Array X k, uniformWeight (Array X k) f * F l f) ≤ M)
    (hzero : ∀ l f, l 0 ≠ l 1 → l 0 ≠ l 2 → l 1 ≠ l 2 → F l f = 0) :
    (∑ s : Fin 3 → Latent Λ X k,
      ConditionalSamples.productWeight (uniformWeight (Latent Λ X k)) s *
        F (tripleEquiv s).1 (tripleEquiv s).2) ≤
      3 * M / (Fintype.card Λ : ℝ) := by
  rw [expectation_triple]
  apply expectation_labels_le_of_repeated _ M hM hbound
  intro l hab hac hbc
  simp only [hzero l _ hab hac hbc, mul_zero, Finset.sum_const_zero]

theorem bad_triple_expectation_le
    {Λ X : Type*} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] [Fintype X] {k : ℕ}
    (D : (Fin 3 → Λ) → Array X k → ℝ)
    (p : (Fin 3 → Latent Λ X k) → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hmoment : ∀ l, (∑ f : Array X k, uniformWeight (Array X k) f * D l f) ≤ 2)
    (hbound : ∀ l f, p (tripleEquiv.symm (l, f)) ≤ A * D l f)
    (hzero : ∀ s, (s 0).1 ≠ (s 1).1 → (s 0).1 ≠ (s 2).1 →
      (s 1).1 ≠ (s 2).1 → p s = 0) :
    (∑ s : Fin 3 → Latent Λ X k,
      ConditionalSamples.productWeight (uniformWeight (Latent Λ X k)) s * p s) ≤
      6 * A / (Fintype.card Λ : ℝ) := by
  have h := expectation_triple_le_of_repeated
    (fun l f => p (tripleEquiv.symm (l, f))) (A * 2) (by positivity)
    (by
      intro l
      calc
        _ ≤ ∑ f : Array X k, uniformWeight (Array X k) f * (A * D l f) :=
          Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left
            (hbound l f) (uniformWeight_nonneg _ f)
        _ = A * ∑ f : Array X k, uniformWeight (Array X k) f * D l f := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro f _
          ring
        _ ≤ A * 2 := mul_le_mul_of_nonneg_left (hmoment l) hA)
    (by intro l f hab hac hbc; exact hzero _ hab hac hbc)
  simpa only [Prod.mk.eta, Equiv.symm_apply_apply,
    show 3 * (A * 2) = 6 * A by ring] using h

end Problem355.DigitColumnLaw

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.ConditionalBadTripleBound
namespace OAI


noncomputable section

namespace Problem355.ConditionalBadTripleBound

open OrbitSampling IntegerSampling LiftingProbability

def orbitTransposeEquiv (h : ℕ) (C : Fin 3 → Fin 3 → ZMod h) :
    MulAction.orbit (MainGroup h) C ≃ Section04Orbit.slOrbit (Matrix.transpose C) where
  toFun A := ⟨Matrix.transpose A.val, by
    obtain ⟨G, hG⟩ := A.property
    exact ⟨G, by rw [← hG, sl_action_transpose]⟩⟩
  invFun A := ⟨Matrix.transpose A.val, by
    obtain ⟨G, hG⟩ := A.property
    refine ⟨G, ?_⟩
    have ht := (sl_action_transpose h G C).trans hG
    exact funext fun i => funext fun j => congrFun (congrFun ht j) i⟩
  left_inv A := by apply Subtype.ext; exact Matrix.transpose_transpose _
  right_inv A := by apply Subtype.ext; exact Matrix.transpose_transpose _

theorem card_sampling_orbit (h : ℕ) [NeZero h]
    (C : Fin 3 → Fin 3 → ZMod h) :
    (orbitFinset (MainGroup h) C).card =
      Nat.card (Section04Orbit.slOrbit (Matrix.transpose C)) := by
  rw [card_orbitFinset]
  exact Nat.card_congr (orbitTransposeEquiv h C)

theorem sampling_orbit_lower_bound {p k : ℕ} [NeZero (p ^ k)]
    (hp : p.Prime) (hk : 0 < k)
    (C : Fin 3 → Fin 3 → ZMod (p ^ k))
    (d : PrimePowerData p k (Matrix.transpose C)) :
    (21 / 64 : ℝ) * ((p ^ k : ℕ) : ℝ) ^ 8 /
      (((p ^ d.b : ℕ) : ℝ) ^ 3 * ((p ^ d.e : ℕ) : ℝ) ^ 2) ≤
        ((orbitFinset (MainGroup (p ^ k)) C).card : ℝ) := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [card_sampling_orbit]
  exact d.orbit_lower_bound hp hk

theorem integral_det_residue (h q L : ℕ) [NeZero h]
    (shift : Fin 3 → ℤ) (C : Fin 3 → Fin 3 → ZMod h)
    (x : Fin 3 → Box (L * (h * q)) 3 shift)
    (hx : (fun i => residue h (x i)) ∈ orbitFinset (MainGroup h) C) :
    ((integralMatrix x).det : ZMod h) = (Matrix.transpose C).det := by
  obtain ⟨G, hG⟩ := integralMatrix_reduction_of_mem_orbit h q L shift C x hx
  apply OrbitRowLattice.det_cast_eq_of_reduction_mem_slOrbit h (Matrix.transpose C)
    (integralMatrix x)
  exact ⟨G, hG.symm⟩

theorem conditional_small_mass_le {Ω : Type*} [Fintype Ω]
    {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hk : 0 < k)
    (q L s : ℕ) (hq : 0 < q) (hL : 0 < L) (hs : 0 < s)
    (shift : Fin 3 → ℤ) (C : Fin 3 → Fin 3 → ZMod (p ^ k))
    (d : PrimePowerData p k (Matrix.transpose C))
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q))
    (hw : ∀ ω, 0 ≤ w ω)
    (S : Finset (Fin 3 → Box (L * (p ^ k * q)) 3 shift))
    {τ : ℤ} (hwidth : 2 * τ < (p ^ k : ℕ))
    {K R : ℝ} (hK : 0 ≤ K)
    (hcount : ∀ t : ℤ, |t| ≤ τ →
      (∑ x ∈ (S.filter (fun x =>
        (fun i => residue (p ^ k) (x i)) ∈ orbitFinset (MainGroup (p ^ k)) C)).filter
          (fun x => (integralMatrix x).det = t),
        auxiliaryWeight q s w V (fun i => residue q (x i))) ≤
          K * R ^ 2 * ((L * (p ^ k * q) : ℕ) : ℝ) ^ 6 /
            (((p ^ d.b : ℕ) : ℝ) ^ 2 * ((p ^ d.e : ℕ) : ℝ) ^ 2)) :
    (∑ x ∈ S.filter (fun x => |(integralMatrix x).det| ≤ τ),
      liftedMass (fun x i => residue (p ^ k) (x i))
        (fun x i => residue q (x i)) (orbitFinset (MainGroup (p ^ k)) C)
        w V s (L ^ 9) x) ≤
      (K / (21 / 64)) * R ^ 2 * ((p ^ k : ℕ) : ℝ) * ((p ^ d.b : ℕ) : ℝ) /
        ((L * (p ^ k * q) : ℕ) : ℝ) ^ 3 := by
  classical
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  exact lifted_small_event_le (D := ((p ^ d.b : ℕ) : ℝ))
    (E := ((p ^ d.e : ℕ) : ℝ))
    (fun x i => residue (p ^ k) (x i)) (fun x i => residue q (x i))
    (fun x => (integralMatrix x).det)
    (orbitFinset (MainGroup (p ^ k)) C) (orbitFinset_nonempty C) w V
    s (p ^ k) q L hs (pow_pos hp.pos _) hq hL hw S hwidth
    (Matrix.transpose C).det
    (fun x _ hxo => integral_det_residue (p ^ k) q L shift C x hxo)
    (by exact_mod_cast pow_pos hp.pos d.b)
    (by exact_mod_cast pow_pos hp.pos d.e)
    (by norm_num) hK (sampling_orbit_lower_bound hp hk C d) hcount

end Problem355.ConditionalBadTripleBound

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.AveragedBadTripleBound
namespace OAI


noncomputable section

namespace Problem355.ConditionalBadTripleBound

open OrbitSampling IntegerSampling LiftingProbability DigitColumnLaw

def smallMass {Ω : Type*} [Fintype Ω]
    (h q L s : ℕ) [NeZero h] (shift : Fin 3 → ℤ)
    (C : Fin 3 → Fin 3 → ZMod h)
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q))
    (S : Finset (Fin 3 → Box (L * (h * q)) 3 shift)) (τ : ℤ) : ℝ := by
  classical
  exact ∑ x ∈ S.filter (fun x => |(integralMatrix x).det| ≤ τ),
    liftedMass (fun x i => residue h (x i)) (fun x i => residue q (x i))
      (orbitFinset (MainGroup h) C) w V s (L ^ 9) x

theorem averaged_small_mass_le
    {Λ X Ω : Type*} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
    [Fintype X] [Fintype Ω]
    {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hk : 0 < k)
    (q L s : ℕ) (hq : 0 < q) (hL : 0 < L) (hs : 0 < s)
    (shift : Fin 3 → ℤ)
    (c : Latent Λ X k → Fin 3 → ZMod (p ^ k))
    (d : (z : Fin 3 → Latent Λ X k) →
      PrimePowerData p k (Matrix.transpose (fun j => c (z j))))
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q))
    (hw : ∀ ω, 0 ≤ w ω)
    (S : Finset (Fin 3 → Box (L * (p ^ k * q)) 3 shift))
    {τ : ℤ} (hwidth : 2 * τ < (p ^ k : ℕ))
    {K R : ℝ} (hK : 0 ≤ K)
    (hmoment : ∀ labels : Fin 3 → Λ,
      (∑ f : Array X k, uniformWeight (Array X k) f *
        ((p ^ (d (tripleEquiv.symm (labels, f))).b : ℕ) : ℝ)) ≤ 2)
    (hseparate : ∀ z : Fin 3 → Latent Λ X k,
      (z 0).1 ≠ (z 1).1 → (z 0).1 ≠ (z 2).1 → (z 1).1 ≠ (z 2).1 →
      ∀ x ∈ S, (fun i => residue (p ^ k) (x i)) ∈
        orbitFinset (MainGroup (p ^ k)) (fun j => c (z j)) →
          τ < |(integralMatrix x).det|)
    (hcount : ∀ z : Fin 3 → Latent Λ X k, ∀ t : ℤ, |t| ≤ τ →
      (∑ x ∈ (S.filter (fun x => (fun i => residue (p ^ k) (x i)) ∈
        orbitFinset (MainGroup (p ^ k)) (fun j => c (z j)))).filter
          (fun x => (integralMatrix x).det = t),
        auxiliaryWeight q s w V (fun i => residue q (x i))) ≤
          K * R ^ 2 * ((L * (p ^ k * q) : ℕ) : ℝ) ^ 6 /
            (((p ^ (d z).b : ℕ) : ℝ) ^ 2 * ((p ^ (d z).e : ℕ) : ℝ) ^ 2)) :
    (∑ z : Fin 3 → Latent Λ X k,
      ConditionalSamples.productWeight (uniformWeight (Latent Λ X k)) z *
        smallMass (p ^ k) q L s shift (fun j => c (z j)) w V S τ) ≤
      6 * (K / (21 / 64)) * R ^ 2 * ((p ^ k : ℕ) : ℝ) /
        (((L * (p ^ k * q) : ℕ) : ℝ) ^ 3 * (Fintype.card Λ : ℝ)) := by
  classical
  let A : ℝ := (K / (21 / 64)) * R ^ 2 * ((p ^ k : ℕ) : ℝ) /
    ((L * (p ^ k * q) : ℕ) : ℝ) ^ 3
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have h := bad_triple_expectation_le
    (fun labels f => ((p ^ (d (tripleEquiv.symm (labels, f))).b : ℕ) : ℝ))
    (fun z => smallMass (p ^ k) q L s shift (fun j => c (z j)) w V S τ)
    A hA hmoment (by
      intro labels f
      have hb := conditional_small_mass_le hp hk q L s hq hL hs shift
        (fun j => c ((tripleEquiv.symm (labels, f)) j))
        (d (tripleEquiv.symm (labels, f))) w V hw S hwidth hK
        (hcount (tripleEquiv.symm (labels, f)))
      unfold smallMass
      convert hb using 1; dsimp [A]; ring)
    (by
      intro z h01 h02 h12
      unfold smallMass
      exact lifted_small_event_eq_zero
        (fun x i => residue (p ^ k) (x i)) (fun x i => residue q (x i))
        (fun x => (integralMatrix x).det)
        (orbitFinset (MainGroup (p ^ k)) (fun j => c (z j)))
        w V s (L ^ 9) S τ (hseparate z h01 h02 h12))
  convert h using 1; dsimp [A]; ring

end Problem355.ConditionalBadTripleBound

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.PointLawBadTripleBound
namespace OAI


noncomputable section

namespace Problem355.IntegerPointLaw

open IntegerSampling ConditionalSamples ParameterSampling
open ConditionalBadTripleBound DigitColumnLaw OrbitSampling LiftingProbability
attribute [local instance] Classical.propDecidable

def projectedDistinctTriples (N : ℕ) :
    Finset (Fin 3 → Box N 3 (samplingShift N)) := by
  classical
  exact Finset.univ.filter fun x =>
    project (x 0) ≠ project (x 1) ∧ project (x 0) ≠ project (x 2) ∧
      project (x 1) ≠ project (x 2)

theorem badDeterminantEvent_filter (N : ℕ) (τ : ℤ) :
    Finset.univ.filter (badDeterminantEvent (N := N) τ) =
      (projectedDistinctTriples N).filter
        (fun x => |(OrbitSampling.integralMatrix x).det| ≤ τ) := by
  classical
  ext x
  simp only [projectedDistinctTriples, Finset.mem_filter, Finset.mem_univ,
    true_and, badDeterminantEvent, and_assoc]

theorem ofSpecialLinear_tripleProbability_le_smallMass {Ω D : Type}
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
      ∑ z : Fin 3 → D, productWeight p z *
        smallMass h q L s (samplingShift (L * (h * q))) (fun j => c (z j))
          w V (projectedDistinctTriples (L * (h * q))) τ := by
  classical
  have hbound := ofSpecialLinear_tripleProbability_le_badDeterminant
    h q L s hc hL hs w p c V hw hwsum hp hpsum hV hτ
  simpa only [badDeterminantEvent_filter, smallMass] using hbound

theorem ofSpecialLinear_tripleProbability_le
    {Λ X Ω : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
    [Fintype X] [Nonempty X] [Fintype Ω]
    {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hk : 0 < k)
    (q L s : ℕ) [NeZero q] (hc : (p ^ k).Coprime q) (hq : 0 < q) (hL : 0 < L) (hs : 0 < s)
    (c : Latent Λ X k → Fin 3 → ZMod (p ^ k))
    (d : (z : Fin 3 → Latent Λ X k) →
      PrimePowerData p k (Matrix.transpose (fun j => c (z j))))
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q))
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hV : ∀ ω, (V ω).card = s)
    {τ : ℤ} (hτ : 0 ≤ τ) (hwidth : 2 * τ < (p ^ k : ℕ))
    {K R : ℝ} (hK : 0 ≤ K)
    (hmoment : ∀ labels : Fin 3 → Λ,
      (∑ f : Array X k, uniformWeight (Array X k) f *
        ((p ^ (d (tripleEquiv.symm (labels, f))).b : ℕ) : ℝ)) ≤ 2)
    (hseparate : ∀ z : Fin 3 → Latent Λ X k,
      (z 0).1 ≠ (z 1).1 → (z 0).1 ≠ (z 2).1 → (z 1).1 ≠ (z 2).1 →
      ∀ x ∈ projectedDistinctTriples (L * (p ^ k * q)), (fun i => residue (p ^ k) (x i)) ∈
        orbitFinset (MainGroup (p ^ k)) (fun j => c (z j)) →
          τ < |(integralMatrix x).det|)
    (hcount : ∀ z : Fin 3 → Latent Λ X k, ∀ t : ℤ, |t| ≤ τ →
      (∑ x ∈ ((projectedDistinctTriples (L * (p ^ k * q))).filter (fun x => (fun i => residue (p ^ k) (x i)) ∈
        orbitFinset (MainGroup (p ^ k)) (fun j => c (z j)))).filter
          (fun x => (integralMatrix x).det = t),
        auxiliaryWeight q s w V (fun i => residue q (x i))) ≤
          K * R ^ 2 * ((L * (p ^ k * q) : ℕ) : ℝ) ^ 6 /
            (((p ^ (d z).b : ℕ) : ℝ) ^ 2 * ((p ^ (d z).e : ℕ) : ℝ) ^ 2)) :
    (ofSpecialLinear (p ^ k) q L s hc hL hs w
      (uniformWeight (Latent Λ X k)) c V hw hwsum
      (uniformWeight_nonneg _) (sum_uniformWeight _) hV).tripleProbability
      ((τ : ℝ) / (16 * ((L * (p ^ k * q) : ℕ) : ℝ) ^ 3)) ≤
      6 * (K / (21 / 64)) * R ^ 2 * ((p ^ k : ℕ) : ℝ) /
        (((L * (p ^ k * q) : ℕ) : ℝ) ^ 3 * (Fintype.card Λ : ℝ)) := by
  classical
  apply le_trans (ofSpecialLinear_tripleProbability_le_smallMass
    (p ^ k) q L s hc hL hs w (uniformWeight (Latent Λ X k)) c V
    hw hwsum (uniformWeight_nonneg _) (sum_uniformWeight _) hV hτ)
  exact averaged_small_mass_le hp hk q L s hq hL hs
    (samplingShift (L * (p ^ k * q))) c d w V hw
    (projectedDistinctTriples (L * (p ^ k * q))) hwidth hK
    hmoment hseparate hcount

end Problem355.IntegerPointLaw

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.ActualPointLawTriples
namespace OAI


noncomputable section

attribute [local irreducible] Problem355.heilbronnT
  Problem355.heilbronnM

namespace Problem355.ActualPointLaw

open Parameters FiniteFieldLabels DigitColumnLaw OrbitSampling IntegerSampling
open scoped BigOperators

variable {r : ℕ} [Fact r.Prime]

def latentSmith (D : PrimeParameterData heilbronnK r)
    (z : Fin 3 → MainDigitLaw.Latent r) :
    PrimePowerData D.B heilbronnK
      (Matrix.transpose (fun j => MainDigitLaw.column D (z j))) :=
  MainDigitLaw.smith D (tripleEquiv z).1 (tripleEquiv z).2

theorem latentSmith_moment (D : PrimeParameterData heilbronnK r)
    (labels : Fin 3 → Label r) :
    (∑ f : MainDigitLaw.Array r,
      uniformWeight (MainDigitLaw.Array r) f *
        ((D.B ^ (latentSmith D (tripleEquiv.symm (labels, f))).b : ℕ) : ℝ)) ≤ 2 := by
  change (∑ f : MainDigitLaw.Array r,
    uniformWeight (MainDigitLaw.Array r) f *
      ((D.B ^ (MainDigitLaw.smith D labels f).b : ℕ) : ℝ)) ≤ 2
  simpa only [Nat.cast_pow] using
    MainDigitLaw.conditional_moment D labels

theorem two_lt_label_prime {r : ℕ} [Fact r.Prime]
    (D : PrimeParameterData heilbronnK r) : 2 < r := by
  have hk := D.two_le_k
  have hr := D.large_r
  have hk2 : 4 ≤ heilbronnK ^ 2 := by nlinarith
  omega

theorem latent_separation (D : PrimeParameterData heilbronnK r)
    [NeZero (D.B ^ heilbronnK)] (z : Fin 3 → MainDigitLaw.Latent r)
    (h01 : (z 0).1 ≠ (z 1).1) (h02 : (z 0).1 ≠ (z 2).1)
    (h12 : (z 1).1 ≠ (z 2).1)
    {N : ℕ} {shift : Fin 3 → ℤ} (x : Fin 3 → Box N 3 shift)
    (hx : (fun i => residue (D.B ^ heilbronnK) (x i)) ∈
      orbitFinset (MainGroup (D.B ^ heilbronnK)) (fun j => MainDigitLaw.column D (z j))) :
    (D.tau : ℤ) < |(integralMatrix x).det| := by
  have hinj : Function.Injective (fun i => (z i).1) := by
    have hz : (![ (z 0).1, (z 1).1, (z 2).1 ] : Fin 3 → Label r) =
        (fun i => (z i).1) := by
      funext i
      fin_cases i <;> rfl
    rw [← hz]
    exact DigitBadTripleAverage.injective_labels h01 h02 h12
  exact MainDigitOrbitObstruction.det_abs_gt_of_injective_labels D
    (two_lt_label_prime D) (D.B ^ heilbronnK) rfl (tripleEquiv z).1 hinj
    (tripleEquiv z).2 (integralMatrix x) hx

def WeightedFiberBound (D : PrimeParameterData heilbronnK r)
    [Fact D.q.Prime] (A : AuxiliarySampling.Law D.q (D.h ^ 2)) (K : ℝ) : Prop := by
  classical
  letI : NeZero (D.B ^ heilbronnK) := ⟨pow_ne_zero _ D.base_prime.ne_zero⟩
  exact ∀ z : Fin 3 → MainDigitLaw.Latent r, ∀ t : ℤ, |t| ≤ (D.tau : ℤ) →
    (∑ x ∈ ((IntegerPointLaw.projectedDistinctTriples D.N).filter
      (fun x => (fun i => residue (D.B ^ heilbronnK) (x i)) ∈
        orbitFinset (MainGroup (D.B ^ heilbronnK))
          (fun j => MainDigitLaw.column D (z j)))).filter
      (fun x => (integralMatrix x).det = t),
      LiftingProbability.auxiliaryWeight D.q A.size A.weight A.sets
        (fun i => residue D.q (x i))) ≤
      K * (Real.log (2 * (D.N : ℝ))) ^ 2 * (D.N : ℝ) ^ 6 /
        (((D.B ^ (latentSmith D z).b : ℕ) : ℝ) ^ 2 *
          ((D.B ^ (latentSmith D z).e : ℕ) : ℝ) ^ 2)

theorem withAuxiliary_tripleProbability_le_of_count
    [Fintype (Label r)] (D : PrimeParameterData heilbronnK r)
    [Fact D.q.Prime] (A : AuxiliarySampling.Law D.q (D.h ^ 2))
    {K : ℝ} (hK : 0 ≤ K) (hcount : WeightedFiberBound D A K) :
    (withAuxiliary D A).tripleProbability
      (D.tau / (16 * (D.N : ℝ) ^ 3)) ≤
      ((128 / 7 : ℝ) * K) * (Real.log (2 * (D.N : ℝ))) ^ 2 * D.h /
        ((D.N : ℝ) ^ 3 * (r : ℝ) ^ 41) := by
  classical
  let : NeZero (D.B ^ heilbronnK) := ⟨pow_ne_zero _ D.base_prime.ne_zero⟩
  let : NeZero (r ^ 9) := ⟨pow_ne_zero _ D.r_pos.ne'⟩
  let : NeZero D.q := ⟨D.auxiliary_prime.ne_zero⟩
  have hN : D.liftMultiplicity * (D.B ^ heilbronnK * D.q) = D.N :=
    D.liftMultiplicity_mul_moduli
  have hwidth : 2 * (D.tau : ℤ) < (D.B ^ heilbronnK : ℕ) := by
    exact_mod_cast D.twice_tau_lt_h
  have hcard : Fintype.card (Label r) = r ^ 41 := by
    rw [← Nat.card_eq_fintype_card, FiniteFieldLabels.card_label]
    rfl
  have hb := IntegerPointLaw.ofSpecialLinear_tripleProbability_le
    (R := Real.log (2 * (D.N : ℝ)))
    D.base_prime heilbronnK_pos D.q D.liftMultiplicity A.size
    D.coprime D.auxiliary_prime.pos D.liftMultiplicity_pos A.size_pos
    (MainDigitLaw.column D) (latentSmith D) A.weight A.sets
    A.weight_nonneg A.weight_sum A.sets_card
    (show (0 : ℤ) ≤ D.tau by positivity) hwidth hK
    (latentSmith_moment D)
    (fun z h01 h02 h12 x _ hx => latent_separation D z h01 h02 h12 x hx)
    (by
      unfold WeightedFiberBound at hcount
      rw [hN]
      exact hcount)
  have hcardreal : (Fintype.card (Label r) : ℝ) = (r : ℝ) ^ 41 := by
    rw [hcard, Nat.cast_pow]
  rw [hN, hcardreal, Int.cast_natCast] at hb
  change (withAuxiliary D A).tripleProbability
    (D.tau / (16 * (D.N : ℝ) ^ 3)) ≤
    6 * (K / (21 / 64)) * (Real.log (2 * (D.N : ℝ))) ^ 2 * D.h /
      ((D.N : ℝ) ^ 3 * (r : ℝ) ^ 41) at hb
  convert hb using 1; ring

theorem tripleProbability_le_of_count
    (D : PrimeParameterData heilbronnK r) {K : ℝ} (hK : 0 ≤ K)
    (hcount : ∀ A : @AuxiliarySampling.Law D.q (D.h ^ 2) ⟨D.auxiliary_prime⟩,
      @WeightedFiberBound r _ D ⟨D.auxiliary_prime⟩ A K) :
    (pointLaw D).tripleProbability (D.tau / (16 * (D.N : ℝ) ^ 3)) ≤
      ((128 / 7 : ℝ) * K) * (Real.log (2 * (D.N : ℝ))) ^ 2 * D.h /
        ((D.N : ℝ) ^ 3 * (r : ℝ) ^ 41) := by
  let : Fintype (Label r) := Fintype.ofFinite (Label r)
  let : Fact D.q.Prime := ⟨D.auxiliary_prime⟩
  unfold pointLaw
  exact withAuxiliary_tripleProbability_le_of_count D _ hK (hcount _)

end Problem355.ActualPointLaw

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.ActualWeightedFiberCount
namespace OAI


noncomputable section
attribute [local irreducible] Problem355.heilbronnT
  Problem355.heilbronnM

namespace Problem355.ActualPointLaw

open Matrix Parameters IntegerSampling OrbitSampling IntegerMatrixEvents
open TypedFixedFiberCount
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem weightedFiberBound_of_matrix_count (K : ℝ)
    (hraw : ∀ {B k q : ℕ} (_ : B.Prime) [Fact q.Prime],
      ∀ (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))
        (d : PrimePowerData B k C)
        (L : AuxiliarySampling.Law q ((B ^ k) ^ 2)),
      (B ^ k).Coprime q → ((B : ℝ) ^ k) ^ 26 ≤ (q : ℝ) →
      ∀ (N : ℕ), 1 ≤ N → ∀ (S : Finset IntMatrix),
      (∀ A ∈ S, A.map (Int.castRingHom (ZMod (B ^ k))) ∈
        Section04Orbit.slOrbit C) →
      (∀ A ∈ S, ∀ j, Homogeneous.InBox (N : ℝ) (fun i => (A i j : ℝ))) →
      (∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
        PlaneRowTransport.projectedColumn A i ≠ PlaneRowTransport.projectedColumn A j) →
      ∀ t : ℤ, |t| < (q : ℤ) →
      (∑ A ∈ S.filter (fun A => A.det = t),
        LiftingProbability.auxiliaryWeight q L.size L.weight L.sets
          (A.map (Int.castRingHom (ZMod q))).col) ≤
        K * Real.log (2 * (N : ℝ)) ^ 2 * (N : ℝ) ^ 6 /
          ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2)
    {r : ℕ} [Fact r.Prime] (D : PrimeParameterData heilbronnK r)
    [Fact D.q.Prime] (aux : AuxiliarySampling.Law D.q (D.h ^ 2)) :
    WeightedFiberBound D aux K := by
  classical
  let : NeZero D.B := ⟨D.base_prime.ne_zero⟩
  let : NeZero (D.B ^ heilbronnK) := ⟨pow_ne_zero _ D.base_prime.ne_zero⟩
  unfold WeightedFiberBound
  intro z t ht
  have hparam : ((D.B : ℝ) ^ heilbronnK) ^ 26 ≤ (D.q : ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_right (pow_pos D.base_prime.pos heilbronnK)
      (by norm_num : 26 ≤ 100)).trans D.auxiliary_lower.le
  have htq : |t| < (D.q : ℤ) :=
    ht.trans_lt (by exact_mod_cast D.tau_lt_q)
  have hb := hraw D.base_prime
    (transpose (fun j => MainDigitLaw.column D (z j))) (latentSmith D z) aux
    D.coprime hparam D.N D.N_pos
    (orbitEvent D.N (D.B ^ heilbronnK) (fun j => MainDigitLaw.column D (z j)))
    (fun A hA => orbitEvent_reduction hA)
    (fun A hA j => orbitEvent_box hA j)
    (fun A hA i j hij => orbitEvent_projections hA i j hij) t htq
  change (∑ A ∈ (orbitEvent D.N (D.B ^ heilbronnK)
      (fun j => MainDigitLaw.column D (z j))).filter (fun A => A.det = t),
      matrixWeight D.q aux.size aux.weight aux.sets A) ≤ _ at hb
  rw [orbitEvent_filter_det, ← sum_fixedDet_nested_event] at hb
  have hden : ((D.B : ℝ) ^ (latentSmith D z).b *
      (D.B : ℝ) ^ (latentSmith D z).e) ^ 2 =
      (((D.B ^ (latentSmith D z).b : ℕ) : ℝ) ^ 2 *
        ((D.B ^ (latentSmith D z).e : ℕ) : ℝ) ^ 2) := by
    rw [Nat.cast_pow, Nat.cast_pow, mul_pow]
  rw [hden] at hb
  exact hb

theorem weightedFiberBound {r : ℕ} [Fact r.Prime]
    (D : PrimeParameterData heilbronnK r) [Fact D.q.Prime]
    (aux : AuxiliarySampling.Law D.q (D.h ^ 2)) :
    WeightedFiberBound D aux UniformFixedFiberCount.countConstant :=
  weightedFiberBound_of_matrix_count _ UniformFixedFiberCount.matrix_fiber_le D aux

end Problem355.ActualPointLaw

end

end OAI

