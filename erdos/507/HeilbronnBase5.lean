module

public import HeilbronnBase4

/- OpenAI Math 0a7d702, Apache 2.0. -/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 120000
-- OAI.Geometry.HeilbronnTriangle.FiniteFieldLabels
namespace OAI


noncomputable section

namespace Problem355.FiniteFieldLabels

variable (p : ℕ) [Fact p.Prime]

abbrev Label := GaloisField p heilbronnD

def labelBasis : Module.Basis (Fin heilbronnD) (ZMod p) (Label p) :=
  (Module.finBasis (ZMod p) (Label p)).reindex
    (finCongr (GaloisField.finrank p (by norm_num [heilbronnD])))

theorem card_label : Nat.card (Label p) = p ^ heilbronnD :=
  GaloisField.card p heilbronnD (by norm_num [heilbronnD])

theorem finrank_label : Module.finrank (ZMod p) (Label p) = heilbronnD :=
  GaloisField.finrank p (by norm_num [heilbronnD])

def labelNormPolynomial :
    MvPolynomial (NormDeterminant.Variables (Fin heilbronnD)) (ZMod p) :=
  NormDeterminant.normDeterminantPolynomial (F := ZMod p) (labelBasis p)

def labelVector (x : Label p) : Fin 3 × Fin heilbronnD → ZMod p :=
  NormDeterminant.labelCoordinates (labelBasis p) x

theorem swap_labelNormPolynomial {a b : Fin 3} (hab : a ≠ b) :
    MvPolynomial.rename (NormDeterminant.groupRename (Equiv.swap a b))
      (labelNormPolynomial p) = -labelNormPolynomial p := by
  apply NormDeterminant.swap_normDeterminantPolynomial _ _ hab
  rw [finrank_label]
  norm_num [heilbronnD]

theorem eval_labelNormPolynomial_ne_zero {x y z : Label p}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    MvPolynomial.eval (fun v => labelVector p (![x, y, z] v.1) v.2)
      (labelNormPolynomial p) ≠ 0 :=
  NormDeterminant.eval_normDeterminantPolynomial_labels_ne_zero (labelBasis p)
    hxy hxz hyz

end Problem355.FiniteFieldLabels

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.NormHomogeneity
namespace OAI

noncomputable section
namespace Problem355.NormHomogeneity
open scoped BigOperators
open MvPolynomial

lemma isWeightedHomogeneous_map {R S V M : Type*} [CommSemiring R] [CommSemiring S]
    [AddCommMonoid M] (f : R →+* S) {w : V → M} {P : MvPolynomial V R} {d : M}
    (hP : P.IsWeightedHomogeneous w d) : (P.map f).IsWeightedHomogeneous w d := by
  intro m hm
  apply hP
  intro hz
  apply hm
  simp [MvPolynomial.coeff_map, hz]

lemma isWeightedHomogeneous_of_map {R S V M : Type*} [CommSemiring R] [CommSemiring S]
    [AddCommMonoid M] (f : R →+* S) (hf : Function.Injective f)
    {w : V → M} {P : MvPolynomial V R} {d : M}
    (hP : (P.map f).IsWeightedHomogeneous w d) : P.IsWeightedHomogeneous w d := by
  intro m hm
  apply hP
  intro hz
  apply hm
  apply hf
  simpa only [MvPolynomial.coeff_map, map_zero] using hz

open NormDeterminant
variable {ι K : Type*} [Fintype ι] [Field K]

def groupWeight (g : Fin 3) (v : Variables ι) : ℕ := if v.1 = g then 1 else 0

lemma groupWeight_eq_sum (g : Fin 3) (m : Variables ι →₀ ℕ) :
    Finsupp.weight (groupWeight g) m = ∑ i : Fin 3, ∑ ν : ι, m (g, i, ν) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [groupWeight, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single g]
  · simp
  · intro j hj hjg
    simp [hjg]
  · simp

lemma coordinateForm_isWeightedHomogeneous (β : ι → K) (g j i : Fin 3) :
    (coordinateForm β j i).IsWeightedHomogeneous (groupWeight g)
      (if j = g then 1 else 0) := by
  classical
  apply IsWeightedHomogeneous.sum
  intro ν hν
  simpa only [groupWeight] using
    (isWeightedHomogeneous_X (R := K) (groupWeight g) (j, i, ν)).C_mul (β ν)

theorem determinantPolynomial_isWeightedHomogeneous (β : ι → K) (g : Fin 3) :
    (determinantPolynomial β).IsWeightedHomogeneous (groupWeight g) 1 := by
  classical
  rw [determinantPolynomial, Matrix.det_apply']
  apply IsWeightedHomogeneous.sum
  intro σ hσ
  have hp : (∏ j : Fin 3, coordinateForm β j (σ j)).IsWeightedHomogeneous
      (groupWeight g) 1 := by
    simpa using IsWeightedHomogeneous.prod Finset.univ
      (fun j : Fin 3 => coordinateForm β j (σ j))
      (fun j : Fin 3 => if j = g then 1 else 0)
      (fun j _ => coordinateForm_isWeightedHomogeneous β g j (σ j))
  simpa using hp.C_mul ((Equiv.Perm.sign σ : ℤ) : K)

variable {F : Type*} [Field F] [Algebra F K] [FiniteDimensional F K] [IsGalois F K]

theorem galoisProduct_isWeightedHomogeneous {V M : Type*} [AddCommMonoid M]
    {w : V → M} {P : MvPolynomial V K} {d : M}
    (hP : P.IsWeightedHomogeneous w d) :
    (NormPolynomial.galoisProduct (F := F) P).IsWeightedHomogeneous w
      (Module.finrank F K • d) := by
  classical
  have hcard : Fintype.card (K ≃ₐ[F] K) = Module.finrank F K := by
    simpa only [Nat.card_eq_fintype_card] using IsGalois.card_aut_eq_finrank F K
  unfold NormPolynomial.galoisProduct
  simpa only [Finset.sum_const, Finset.card_univ, hcard] using
    IsWeightedHomogeneous.prod Finset.univ
      (fun σ : K ≃ₐ[F] K => MvPolynomial.map σ.toRingHom P)
      (fun _ => d) (fun σ _ => isWeightedHomogeneous_map σ.toRingHom hP)

theorem normPolynomial_isWeightedHomogeneous {V M : Type*} [AddCommMonoid M]
    {w : V → M} {P : MvPolynomial V K} {d : M}
    (hP : P.IsWeightedHomogeneous w d) :
    (NormPolynomial.normPolynomial (F := F) P).IsWeightedHomogeneous w
      (Module.finrank F K • d) := by
  apply isWeightedHomogeneous_of_map (algebraMap F K) (algebraMap F K).injective
  rw [NormPolynomial.map_normPolynomial]
  exact galoisProduct_isWeightedHomogeneous hP

theorem normDeterminantPolynomial_isWeightedHomogeneous (β : ι → K) (g : Fin 3) :
    (normDeterminantPolynomial (F := F) β).IsWeightedHomogeneous
      (groupWeight g) (Module.finrank F K) := by
  simpa [normDeterminantPolynomial] using
    normPolynomial_isWeightedHomogeneous (F := F)
      (determinantPolynomial_isWeightedHomogeneous β g)

theorem normDeterminantPolynomial_support_degree (β : ι → K)
    (m : Variables ι →₀ ℕ)
    (hm : (normDeterminantPolynomial (F := F) β).coeff m ≠ 0) (g : Fin 3) :
    (∑ i : Fin 3, ∑ ν : ι, m (g, i, ν)) = Module.finrank F K := by
  rw [← groupWeight_eq_sum]
  exact normDeterminantPolynomial_isWeightedHomogeneous β g hm

end Problem355.NormHomogeneity

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.MonomialCount
namespace OAI


noncomputable section

namespace Problem355.Monomials

abbrev DegreeIndex (α : Type*) (d : ℕ) :=
  {m : α →₀ ℕ // m.degree = d}

instance degreeIndexFintype (α : Type*) [Fintype α] [DecidableEq α] (d : ℕ) :
    Fintype (DegreeIndex α d) :=
  Fintype.ofEquiv (Sym α d) (Sym.equivNatSum α d)

theorem card_degreeIndex (α : Type*) [Fintype α] [DecidableEq α] (d : ℕ) :
    Fintype.card (DegreeIndex α d) = Nat.choose (Fintype.card α + d - 1) d := by
  let e : Sym α d ≃ DegreeIndex α d := Sym.equivNatSum α d
  rw [← Fintype.card_congr e, Sym.card_sym_eq_choose]

theorem card_three_groups (d : ℕ) :
    Fintype.card (DegreeIndex (Fin (3 * d)) d) = Nat.choose (4 * d - 1) d := by
  rw [card_degreeIndex, Fintype.card_fin]
  congr 2
  omega

def degreeEquivFin (d : ℕ) :
    DegreeIndex (Fin (3 * d)) d ≃ Fin (Nat.choose (4 * d - 1) d) :=
  Fintype.equivFinOfCardEq (card_three_groups d)

def coordinateDegreeEquivFin (d : ℕ) :
    DegreeIndex (Fin 3 × Fin d) d ≃ Fin (Nat.choose (4 * d - 1) d) :=
  Fintype.equivFinOfCardEq (by
    rw [card_degreeIndex, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    congr 2
    omega)

def heilbronnMonomialEquiv :
    DegreeIndex (Fin (3 * heilbronnD)) heilbronnD ≃ Fin heilbronnM :=
  degreeEquivFin heilbronnD

def heilbronnCoordinateMonomialEquiv :
    DegreeIndex (Fin 3 × Fin heilbronnD) heilbronnD ≃ Fin heilbronnM :=
  coordinateDegreeEquivFin heilbronnD

theorem card_heilbronn_triples :
    Fintype.card {s : Finset (DegreeIndex (Fin (3 * heilbronnD)) heilbronnD) //
      s.card = 3} = heilbronnT := by
  rw [Fintype.card_finset_len, card_three_groups]
  rfl

def heilbronnTripleEquiv :
    {s : Finset (DegreeIndex (Fin (3 * heilbronnD)) heilbronnD) // s.card = 3} ≃
      Fin heilbronnT :=
  Fintype.equivFinOfCardEq card_heilbronn_triples

theorem card_increasing_triples (M : ℕ) :
    Fintype.card (Fin 3 ↪o Fin M) = Nat.choose M 3 := by
  let e : (Fin 3 ↪o Fin M) ≃ {s : Finset (Fin M) // s.card = 3} :=
    Set.powersetCard.ofFinEmbEquiv
  rw [Fintype.card_congr e, Fintype.card_finset_len, Fintype.card_fin]

def heilbronnIncreasingTripleEquiv : (Fin 3 ↪o Fin heilbronnM) ≃ Fin heilbronnT :=
  Fintype.equivFinOfCardEq (card_increasing_triples heilbronnM)

abbrev IncreasingTriple (α : Type*) [LT α] :=
  {t : α × α × α // t.1 < t.2.1 ∧ t.2.1 < t.2.2}

def increasingTripleEquivEmbedding (α : Type*) [LinearOrder α] :
    IncreasingTriple α ≃ (Fin 3 ↪o α) where
  toFun t := OrderEmbedding.ofStrictMono ![t.val.1, t.val.2.1, t.val.2.2] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij
    · exact t.property.1
    · exact lt_trans t.property.1 t.property.2
    · exact t.property.2)
  invFun f := ⟨(f 0, f 1, f 2), f.strictMono (by decide), f.strictMono (by decide)⟩
  left_inv t := by cases t; rfl
  right_inv f := by ext i; fin_cases i <;> rfl

def heilbronnIncreasingTupleEquiv : IncreasingTriple (Fin heilbronnM) ≃ Fin heilbronnT :=
  (increasingTripleEquivEmbedding _).trans heilbronnIncreasingTripleEquiv

theorem homogeneous_expansion {α R : Type*} [Fintype α] [DecidableEq α]
    [CommSemiring R] {d : ℕ} (p : MvPolynomial α R) (hp : p.IsHomogeneous d) :
    p = ∑ m : DegreeIndex α d, MvPolynomial.monomial m.val (p.coeff m.val) := by
  classical
  ext m
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m.degree = d
  · let x : DegreeIndex α d := ⟨m, hm⟩
    rw [Finset.sum_eq_single x]
    · simp [x]
    · intro b _ hbx
      rw [MvPolynomial.coeff_monomial]
      split_ifs with h
      · exact False.elim (hbx (Subtype.ext h))
      · rfl
    · simp
  · rw [hp.coeff_eq_zero hm]
    symm
    apply Finset.sum_eq_zero
    intro b _
    rw [MvPolynomial.coeff_monomial]
    split_ifs with h
    · exact False.elim (hm (h ▸ b.property))
    · rfl

theorem homogeneous_expansion_fin {R : Type*} [CommSemiring R] (d : ℕ)
    (p : MvPolynomial (Fin (3 * d)) R) (hp : p.IsHomogeneous d) :
    p = ∑ i : Fin (Nat.choose (4 * d - 1) d),
      MvPolynomial.monomial ((degreeEquivFin d).symm i).val
        (p.coeff ((degreeEquivFin d).symm i).val) := by
  calc
    p = ∑ m : DegreeIndex (Fin (3 * d)) d,
        MvPolynomial.monomial m.val (p.coeff m.val) :=
      homogeneous_expansion p hp
    _ = _ := (Equiv.sum_comp (degreeEquivFin d).symm
      (fun m : DegreeIndex (Fin (3 * d)) d =>
        MvPolynomial.monomial m.val (p.coeff m.val))).symm

theorem homogeneous_eval_expansion {α R : Type*} [Fintype α] [DecidableEq α]
    [CommSemiring R] {d : ℕ} (p : MvPolynomial α R) (hp : p.IsHomogeneous d)
    (x : α → R) :
    MvPolynomial.eval x p = ∑ m : DegreeIndex α d,
      p.coeff m.val * m.val.prod (fun a n => x a ^ n) := by
  conv_lhs => rw [homogeneous_expansion p hp]
  simp only [map_sum, MvPolynomial.eval_monomial]

end Problem355.Monomials

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.PolynomialCoefficients
namespace OAI

noncomputable section

namespace Problem355.PolynomialCoefficients

open MvPolynomial

variable {σ R : Type*}

def combine (a b c : σ →₀ ℕ) : (Fin 3 × σ) →₀ ℕ :=
  (Finsupp.equivFunOnFinite.symm ![a, b, c]).uncurry

@[simp] lemma combine_apply_zero (a b c : σ →₀ ℕ) (i : σ) :
    combine a b c (0, i) = a i := rfl

@[simp] lemma combine_apply_one (a b c : σ →₀ ℕ) (i : σ) :
    combine a b c (1, i) = b i := rfl

@[simp] lemma combine_apply_two (a b c : σ →₀ ℕ) (i : σ) :
    combine a b c (2, i) = c i := rfl

lemma combine_injective : Function.Injective
    (fun t : (σ →₀ ℕ) × (σ →₀ ℕ) × (σ →₀ ℕ) => combine t.1 t.2.1 t.2.2) := by
  intro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  have ha : a = a' := by
    ext i
    exact congrArg (fun d => d (0, i)) h
  have hb : b = b' := by
    ext i
    exact congrArg (fun d => d (1, i)) h
  have hc : c = c' := by
    ext i
    exact congrArg (fun d => d (2, i)) h
  simp only [Prod.mk.injEq]
  exact ⟨ha, hb, hc⟩

def groupSwap (i j : Fin 3) : Equiv.Perm (Fin 3 × σ) :=
  Equiv.prodCongr (Equiv.swap i j) (Equiv.refl σ)

@[simp] lemma combine_map_swap01 (a b c : σ →₀ ℕ) :
    (combine a b c).mapDomain (groupSwap (σ := σ) 0 1) = combine b a c := by
  ext ⟨i, s⟩
  rw [Finsupp.mapDomain_equiv_apply]
  fin_cases i <;> simp [groupSwap, combine, Finsupp.uncurry_apply, Equiv.swap_apply_def]

@[simp] lemma combine_map_swap12 (a b c : σ →₀ ℕ) :
    (combine a b c).mapDomain (groupSwap (σ := σ) 1 2) = combine a c b := by
  ext ⟨i, s⟩
  rw [Finsupp.mapDomain_equiv_apply]
  fin_cases i <;> simp [groupSwap, combine, Finsupp.uncurry_apply, Equiv.swap_apply_def]

lemma combine_curry (d : (Fin 3 × σ) →₀ ℕ) :
    combine (d.curry 0) (d.curry 1) (d.curry 2) = d := by
  ext ⟨i, s⟩
  fin_cases i <;> rfl

lemma combine_index_injective {ι : Type*} (e : ι → σ →₀ ℕ)
    (he : Function.Injective e) : Function.Injective
      (fun t : ι × ι × ι => combine (e t.1) (e t.2.1) (e t.2.2)) := by
  intro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  have h' : (e a, e b, e c) = (e a', e b', e c') :=
    @combine_injective σ (e a, e b, e c) (e a', e b', e c') h
  simp only [Prod.mk.injEq] at h' ⊢
  exact ⟨he h'.1, he h'.2.1, he h'.2.2⟩

lemma curry_degree_eq_weight [Fintype σ] (d : (Fin 3 × σ) →₀ ℕ) (j : Fin 3) :
    (d.curry j).degree =
      Finsupp.weight (fun v : Fin 3 × σ => if v.1 = j then (1 : ℕ) else 0) d := by
  classical
  rw [Finsupp.degree_eq_sum, Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ (by intro i; simp), Fintype.sum_prod_type]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp

section Expansion

variable [CommSemiring R]

lemma expansion_of_support {ι : Type*} [Fintype ι]
    (P : MvPolynomial σ R) (e : ι → σ →₀ ℕ) (he : Function.Injective e)
    (hP : ∀ d ∈ P.support, d ∈ Set.range e) :
    P = ∑ i, monomial (e i) (P.coeff (e i)) := by
  classical
  calc
    P = ∑ d ∈ P.support, monomial d (P.coeff d) := P.as_sum
    _ = ∑ d ∈ Finset.univ.image e, monomial d (P.coeff d) := by
      apply Finset.sum_subset
      · intro d hd
        obtain ⟨i, rfl⟩ := hP d hd
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      · intro d _ hd
        simp [MvPolynomial.notMem_support_iff.mp hd]
    _ = _ := Finset.sum_image (fun i _ j _ hij => he hij)

lemma three_group_expansion {ι : Type*} [Fintype ι]
    (P : MvPolynomial (Fin 3 × σ) R) (e : ι → σ →₀ ℕ)
    (he : Function.Injective e)
    (hP : ∀ d ∈ P.support, ∀ j : Fin 3, d.curry j ∈ Set.range e) :
    P = ∑ a, ∑ b, ∑ c,
      monomial (combine (e a) (e b) (e c))
        (P.coeff (combine (e a) (e b) (e c))) := by
  classical
  have hsupport : ∀ d ∈ P.support, d ∈ Set.range
      (fun t : ι × ι × ι => combine (e t.1) (e t.2.1) (e t.2.2)) := by
    intro d hd
    obtain ⟨a, ha⟩ := hP d hd 0
    obtain ⟨b, hb⟩ := hP d hd 1
    obtain ⟨c, hc⟩ := hP d hd 2
    refine ⟨(a, b, c), ?_⟩
    simp only [ha, hb, hc]
    exact combine_curry d
  simpa only [Fintype.sum_prod_type] using
    expansion_of_support P _ (combine_index_injective e he) hsupport

lemma three_group_expansion_of_degree {ι : Type*} [Fintype ι] (d : ℕ)
    (P : MvPolynomial (Fin 3 × σ) R)
    (e : ι ≃ {a : σ →₀ ℕ // a.degree = d})
    (hP : ∀ a ∈ P.support, ∀ j : Fin 3, (a.curry j).degree = d) :
    P = ∑ a, ∑ b, ∑ c,
      monomial (combine (e a).val (e b).val (e c).val)
        (P.coeff (combine (e a).val (e b).val (e c).val)) := by
  apply three_group_expansion P (fun i => (e i).val)
    (Subtype.val_injective.comp e.injective)
  intro a ha j
  obtain ⟨i, hi⟩ := e.surjective ⟨a.curry j, hP a ha j⟩
  exact ⟨i, congrArg Subtype.val hi⟩

def inGroup (j : Fin 3) (a : σ →₀ ℕ) : (Fin 3 × σ) →₀ ℕ :=
  a.mapDomain (fun s => (j, s))

@[simp] lemma inGroup_apply_same (j : Fin 3) (a : σ →₀ ℕ) (s : σ) :
    inGroup j a (j, s) = a s :=
  Finsupp.mapDomain_apply_of_injective (fun _ _ h => (Prod.mk.inj h).2) _ _

lemma inGroup_apply_ne (i j : Fin 3) (hij : i ≠ j) (a : σ →₀ ℕ) (s : σ) :
    inGroup i a (j, s) = 0 := by
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨t, ht⟩
  exact hij (Prod.mk.inj ht).1

lemma combine_eq_add (a b c : σ →₀ ℕ) :
    combine a b c = inGroup 0 a + inGroup 1 b + inGroup 2 c := by
  ext ⟨i, s⟩
  fin_cases i <;>
    simp [inGroup_apply_ne, show (0 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
      show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide]

def groupMonomial (j : Fin 3) (a : σ →₀ ℕ) : MvPolynomial (Fin 3 × σ) R :=
  rename (fun s => (j, s)) (monomial a 1)

lemma groupMonomial_eq (j : Fin 3) (a : σ →₀ ℕ) :
    groupMonomial (R := R) j a = monomial (inGroup j a) 1 := by
  rw [groupMonomial, rename_monomial, inGroup]

lemma monomial_combine (a b c : σ →₀ ℕ) (r : R) :
    monomial (combine a b c) r =
      C r * groupMonomial 0 a * groupMonomial 1 b * groupMonomial 2 c := by
  rw [combine_eq_add]
  simp only [groupMonomial_eq, C_mul_monomial, monomial_mul_monomial, mul_one]

lemma eval_monomial_combine (a b c : σ →₀ ℕ) (r : R)
    (x : Fin 3 × σ → R) :
    eval x (monomial (combine a b c) r) =
      r * eval (fun s => x (0, s)) (monomial a 1) *
        eval (fun s => x (1, s)) (monomial b 1) *
        eval (fun s => x (2, s)) (monomial c 1) := by
  rw [monomial_combine]
  simp [groupMonomial, eval_rename, Function.comp_def]

lemma eval_three_group_expansion {ι : Type*} [Fintype ι]
    (P : MvPolynomial (Fin 3 × σ) R) (e : ι → σ →₀ ℕ)
    (he : Function.Injective e)
    (hP : ∀ d ∈ P.support, ∀ j : Fin 3, d.curry j ∈ Set.range e)
    (x : Fin 3 × σ → R) :
    eval x P = ∑ a, ∑ b, ∑ c,
      P.coeff (combine (e a) (e b) (e c)) *
        eval (fun s => x (0, s)) (monomial (e a) 1) *
        eval (fun s => x (1, s)) (monomial (e b) 1) *
        eval (fun s => x (2, s)) (monomial (e c) 1) := by
  conv_lhs => rw [three_group_expansion P e he hP]
  simp only [map_sum, eval_monomial_combine]

end Expansion

variable [CommRing R]

lemma coeff_mapDomain_eq_neg (e : Equiv.Perm σ) (P : MvPolynomial σ R)
    (hP : rename e P = -P) (d : σ →₀ ℕ) :
    P.coeff (d.mapDomain e) = -P.coeff d := by
  have h := coeff_rename_mapDomain e e.injective P d
  rw [hP, coeff_neg] at h
  exact neg_eq_iff_eq_neg.mp h

def tensorCoeff (P : MvPolynomial (Fin 3 × σ) R) (a b c : σ →₀ ℕ) : R :=
  P.coeff (combine a b c)

lemma tensorCoeff_swap01 (P : MvPolynomial (Fin 3 × σ) R)
    (hP : rename (groupSwap (σ := σ) 0 1) P = -P) (a b c : σ →₀ ℕ) :
    tensorCoeff P b a c = -tensorCoeff P a b c := by
  simpa [tensorCoeff] using
    coeff_mapDomain_eq_neg (groupSwap 0 1) P hP (combine a b c)

lemma tensorCoeff_swap12 (P : MvPolynomial (Fin 3 × σ) R)
    (hP : rename (groupSwap (σ := σ) 1 2) P = -P) (a b c : σ →₀ ℕ) :
    tensorCoeff P a c b = -tensorCoeff P a b c := by
  simpa [tensorCoeff] using
    coeff_mapDomain_eq_neg (groupSwap 1 2) P hP (combine a b c)

end Problem355.PolynomialCoefficients

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.NormDecomposition
namespace OAI


namespace Problem355.NormDecomposition

open scoped BigOperators

variable {ι R : Type*} [Fintype ι] [CommRing R]

private theorem sum_swap_first (f : ι → ι → ι → R) :
    (∑ i, ∑ j, ∑ k, f j i k) = ∑ i, ∑ j, ∑ k, f i j k := by
  rw [Finset.sum_comm]

private theorem sum_swap_last (f : ι → ι → ι → R) :
    (∑ i, ∑ j, ∑ k, f i k j) = ∑ i, ∑ j, ∑ k, f i j k := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

private theorem sum_rotate (f : ι → ι → ι → R) :
    (∑ i, ∑ j, ∑ k, f k i j) = ∑ i, ∑ j, ∑ k, f i j k := by
  calc
    (∑ i, ∑ j, ∑ k, f k i j) = ∑ i, ∑ j, ∑ k, f j i k :=
      sum_swap_last (fun i j k => f j i k)
    _ = ∑ i, ∑ j, ∑ k, f i j k := sum_swap_first f

private theorem sum_rotate' (f : ι → ι → ι → R) :
    (∑ i, ∑ j, ∑ k, f j k i) = ∑ i, ∑ j, ∑ k, f i j k := by
  calc
    (∑ i, ∑ j, ∑ k, f j k i) = ∑ i, ∑ j, ∑ k, f i k j :=
      sum_swap_first (fun i j k => f i k j)
    _ = ∑ i, ∑ j, ∑ k, f i j k := sum_swap_last f

private theorem sum_reverse (f : ι → ι → ι → R) :
    (∑ i, ∑ j, ∑ k, f k j i) = ∑ i, ∑ j, ∑ k, f i j k := by
  calc
    (∑ i, ∑ j, ∑ k, f k j i) = ∑ i, ∑ j, ∑ k, f j k i :=
      sum_swap_last (fun i j k => f j k i)
    _ = ∑ i, ∑ j, ∑ k, f i j k := sum_rotate' f

variable [LinearOrder ι]

def increasingSum (f : ι → ι → ι → R) : R :=
  ∑ i, ∑ j, ∑ k, if i < j ∧ j < k then f i j k else 0

omit [Fintype ι] in
private theorem partition_pointwise (f : ι → ι → ι → R)
    (h12 : ∀ i k, f i i k = 0) (h13 : ∀ i j, f i j i = 0)
    (h23 : ∀ i j, f i j j = 0) (i j k : ι) :
    f i j k =
      (if i < j ∧ j < k then f i j k else 0) +
      (if i < k ∧ k < j then f i j k else 0) +
      (if j < i ∧ i < k then f i j k else 0) +
      (if j < k ∧ k < i then f i j k else 0) +
      (if k < i ∧ i < j then f i j k else 0) +
      (if k < j ∧ j < i then f i j k else 0) := by
  rcases lt_trichotomy i j with hij | hij | hij
  · rcases lt_trichotomy j k with hjk | hjk | hjk
    · simp only [hij, hjk, lt_trans hij hjk, and_self, ite_true,
        not_lt_of_gt hij, not_lt_of_gt hjk, not_lt_of_gt (lt_trans hij hjk),
        false_and, and_false, ite_false, add_zero]
    · subst k
      simp [h23]
    · rcases lt_trichotomy i k with hik | hik | hik
      · simp [hij, hjk, hik, not_lt_of_gt hij, not_lt_of_gt hjk, not_lt_of_gt hik]
      · subst k
        simp [h13]
      · simp [hij, hjk, hik, not_lt_of_gt hij, not_lt_of_gt hjk, not_lt_of_gt hik]
  · subst j
    simp [h12]
  · rcases lt_trichotomy i k with hik | hik | hik
    · simp [hij, hik, lt_trans hij hik, not_lt_of_gt hij, not_lt_of_gt hik,
        not_lt_of_gt (lt_trans hij hik)]
    · subst k
      simp [h13]
    · rcases lt_trichotomy j k with hjk | hjk | hjk
      · simp [hij, hik, hjk, not_lt_of_gt hij, not_lt_of_gt hik, not_lt_of_gt hjk]
      · subst k
        simp [h23]
      · simp [hij, hik, hjk, not_lt_of_gt hij, not_lt_of_gt hik, not_lt_of_gt hjk]

theorem sum_eq_six_increasing (f : ι → ι → ι → R)
    (h12 : ∀ i k, f i i k = 0) (h13 : ∀ i j, f i j i = 0)
    (h23 : ∀ i j, f i j j = 0) :
    (∑ i, ∑ j, ∑ k, f i j k) =
      increasingSum f + increasingSum (fun i j k => f i k j) +
      increasingSum (fun i j k => f j i k) +
      increasingSum (fun i j k => f k i j) +
      increasingSum (fun i j k => f j k i) +
      increasingSum (fun i j k => f k j i) := by
  have h132 : increasingSum (fun i j k => f i k j) =
      ∑ i, ∑ j, ∑ k, if i < k ∧ k < j then f i j k else 0 :=
    sum_swap_last (fun i j k => if i < k ∧ k < j then f i j k else 0)
  have h213 : increasingSum (fun i j k => f j i k) =
      ∑ i, ∑ j, ∑ k, if j < i ∧ i < k then f i j k else 0 :=
    sum_swap_first (fun i j k => if j < i ∧ i < k then f i j k else 0)
  have h312 : increasingSum (fun i j k => f k i j) =
      ∑ i, ∑ j, ∑ k, if j < k ∧ k < i then f i j k else 0 :=
    sum_rotate (fun i j k => if j < k ∧ k < i then f i j k else 0)
  have h231 : increasingSum (fun i j k => f j k i) =
      ∑ i, ∑ j, ∑ k, if k < i ∧ i < j then f i j k else 0 :=
    sum_rotate' (fun i j k => if k < i ∧ i < j then f i j k else 0)
  have h321 : increasingSum (fun i j k => f k j i) =
      ∑ i, ∑ j, ∑ k, if k < j ∧ j < i then f i j k else 0 :=
    sum_reverse (fun i j k => if k < j ∧ j < i then f i j k else 0)
  rw [h132, h213, h312, h231, h321]
  unfold increasingSum
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  exact partition_pointwise f h12 h13 h23 i j k

theorem alternating_triple_sum (c : ι → ι → ι → R)
    (h12 : ∀ i k, c i i k = 0) (h13 : ∀ i j, c i j i = 0)
    (h23 : ∀ i j, c i j j = 0)
    (hs12 : ∀ i j k, c j i k = -c i j k)
    (hs23 : ∀ i j k, c i k j = -c i j k)
    (x y z : ι → R) :
    (∑ i, ∑ j, ∑ k, c i j k * x i * y j * z k) =
      increasingSum (fun i j k => c i j k *
        Matrix.det !![x i, y i, z i; x j, y j, z j; x k, y k, z k]) := by
  rw [sum_eq_six_increasing
    (fun i j k => c i j k * x i * y j * z k)
    (by intro i k; simp [h12])
    (by intro i j; simp [h13])
    (by intro i j; simp [h23])]
  unfold increasingSum
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : i < j ∧ j < k
  · simp [h, Matrix.det_fin_three]
    have h132 := hs23 i j k
    have h213 := hs12 i j k
    have h312 : c k i j = c i j k := by rw [hs12, h132, neg_neg]
    have h231 : c j k i = c i j k := by rw [hs23, h213, neg_neg]
    have h321 : c k j i = -c i j k := by rw [hs12, h231]
    rw [h132, h213, h312, h231, h321]
    ring
  · simp [h]

theorem alternating_triple_sum_of_two_ne_zero [NoZeroDivisors R]
    (h2 : (2 : R) ≠ 0) (c : ι → ι → ι → R)
    (hs12 : ∀ i j k, c j i k = -c i j k)
    (hs23 : ∀ i j k, c i k j = -c i j k)
    (x y z : ι → R) :
    (∑ i, ∑ j, ∑ k, c i j k * x i * y j * z k) =
      increasingSum (fun i j k => c i j k *
        Matrix.det !![x i, y i, z i; x j, y j, z j; x k, y k, z k]) := by
  have hz (a : R) (ha : a = -a) : a = 0 := by
    have hh : (2 : R) * a = 0 := by linear_combination ha
    exact (mul_eq_zero.mp hh).resolve_left h2
  have h12 : ∀ i k, c i i k = 0 := fun i k => hz _ (hs12 i i k)
  have h23 : ∀ i j, c i j j = 0 := fun i j => hz _ (hs23 i j j)
  have h13 : ∀ i j, c i j i = 0 := by
    intro i j
    rw [hs12, h23, neg_zero]
  exact alternating_triple_sum c h12 h13 h23 hs12 hs23 x y z

end Problem355.NormDecomposition

end OAI

-- OAI.Geometry.HeilbronnTriangle.TripleEnumeration
namespace OAI


noncomputable section

namespace Problem355.NormDecomposition

open scoped BigOperators

variable {ι : Type*} [LinearOrder ι]

abbrev IncreasingTriple (ι : Type*) [LinearOrder ι] :=
  {t : ι × ι × ι // t.1 < t.2.1 ∧ t.2.1 < t.2.2}

def tripleToSet (t : IncreasingTriple ι) : {s : Finset ι // s.card = 3} :=
  ⟨{t.val.1, t.val.2.1, t.val.2.2},
    Finset.card_eq_three.mpr ⟨_, _, _, ne_of_lt t.property.1,
      ne_of_lt (lt_trans t.property.1 t.property.2), ne_of_lt t.property.2, rfl⟩⟩

def tripleFromSet (s : {s : Finset ι // s.card = 3}) : IncreasingTriple ι :=
  ⟨(s.val.orderEmbOfFin s.property 0, s.val.orderEmbOfFin s.property 1,
      s.val.orderEmbOfFin s.property 2),
    (s.val.orderEmbOfFin s.property).strictMono (by decide),
    (s.val.orderEmbOfFin s.property).strictMono (by decide)⟩

private theorem triple_vector_strictMono (t : IncreasingTriple ι) :
    StrictMono (![t.val.1, t.val.2.1, t.val.2.2] : Fin 3 → ι) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · exact t.property.1
  · exact t.property.2

@[simp] theorem tripleFromSet_tripleToSet (t : IncreasingTriple ι) :
    tripleFromSet (tripleToSet t) = t := by
  have h : (![t.val.1, t.val.2.1, t.val.2.2] : Fin 3 → ι) =
      (tripleToSet t).val.orderEmbOfFin (tripleToSet t).property := by
    apply Finset.orderEmbOfFin_unique
    · intro i
      fin_cases i <;> simp [tripleToSet]
    · exact triple_vector_strictMono t
  apply Subtype.ext
  apply Prod.ext
  · exact (congrFun h 0).symm
  · apply Prod.ext
    · exact (congrFun h 1).symm
    · exact (congrFun h 2).symm

@[simp] theorem tripleToSet_tripleFromSet (s : {s : Finset ι // s.card = 3}) :
    tripleToSet (tripleFromSet s) = s := by
  apply Subtype.ext
  have h := Finset.image_orderEmbOfFin_univ s.val s.property
  simpa [tripleToSet, tripleFromSet, Fin.univ_succ] using h

def tripleSetEquiv : IncreasingTriple ι ≃ {s : Finset ι // s.card = 3} where
  toFun := tripleToSet
  invFun := tripleFromSet
  left_inv := tripleFromSet_tripleToSet
  right_inv := tripleToSet_tripleFromSet

variable [Fintype ι]

theorem card_increasingTriple :
    Fintype.card (IncreasingTriple ι) = Nat.choose (Fintype.card ι) 3 := by
  rw [Fintype.card_congr tripleSetEquiv, Fintype.card_finset_len]

def increasingTripleEquivFin :
    IncreasingTriple ι ≃ Fin (Nat.choose (Fintype.card ι) 3) :=
  Fintype.equivFinOfCardEq card_increasingTriple

variable {R : Type*} [CommRing R]

theorem increasingSum_eq_sum_triples (f : ι → ι → ι → R) :
    increasingSum f = ∑ t : IncreasingTriple ι, f t.val.1 t.val.2.1 t.val.2.2 := by
  unfold increasingSum
  simpa only [Finset.sum_filter, Fintype.sum_prod_type] using
    (Finset.sum_subtype
      (Finset.univ.filter (fun t : ι × ι × ι => t.1 < t.2.1 ∧ t.2.1 < t.2.2))
      (fun _ => by simp)
      (fun t : ι × ι × ι => f t.1 t.2.1 t.2.2))

theorem increasingSum_eq_sum_fin (f : ι → ι → ι → R) :
    increasingSum f = ∑ a : Fin (Nat.choose (Fintype.card ι) 3),
      let t := (increasingTripleEquivFin (ι := ι)).symm a
      f t.val.1 t.val.2.1 t.val.2.2 := by
  rw [increasingSum_eq_sum_triples]
  exact ((increasingTripleEquivFin (ι := ι)).symm.sum_comp
    (fun t : IncreasingTriple ι => f t.val.1 t.val.2.1 t.val.2.2)).symm

def decompositionRows {X : Type*} (c : ι → ι → ι → R) (m : ι → X → R)
    (a : Fin (Nat.choose (Fintype.card ι) 3)) : Fin 3 → X → R :=
  let t := (increasingTripleEquivFin (ι := ι)).symm a
  ![fun x => c t.val.1 t.val.2.1 t.val.2.2 * m t.val.1 x,
    m t.val.2.1, m t.val.2.2]

theorem alternating_sum_eq_sum_determinants {X : Type*}
    (c : ι → ι → ι → R) (m : ι → X → R)
    (h12 : ∀ i k, c i i k = 0) (h13 : ∀ i j, c i j i = 0)
    (h23 : ∀ i j, c i j j = 0)
    (hs12 : ∀ i j k, c j i k = -c i j k)
    (hs23 : ∀ i j k, c i k j = -c i j k) (x y z : X) :
    (∑ i, ∑ j, ∑ k, c i j k * m i x * m j y * m k z) =
      ∑ a : Fin (Nat.choose (Fintype.card ι) 3),
        Matrix.det !![
          decompositionRows c m a 0 x, decompositionRows c m a 0 y,
            decompositionRows c m a 0 z;
          decompositionRows c m a 1 x, decompositionRows c m a 1 y,
            decompositionRows c m a 1 z;
          decompositionRows c m a 2 x, decompositionRows c m a 2 y,
            decompositionRows c m a 2 z] := by
  rw [alternating_triple_sum c h12 h13 h23 hs12 hs23
    (fun i => m i x) (fun i => m i y) (fun i => m i z),
    increasingSum_eq_sum_fin]
  apply Finset.sum_congr rfl
  intro a _
  simp [decompositionRows, Matrix.det_fin_three]
  ring

end Problem355.NormDecomposition

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.NormEncoding
namespace OAI


noncomputable section

namespace Problem355.NormEncoding

open scoped BigOperators
open MvPolynomial

abbrev Coordinate := Fin 3 × Fin heilbronnD

def monomialExponent (i : Fin heilbronnM) : Coordinate →₀ ℕ :=
  (Monomials.heilbronnCoordinateMonomialEquiv.symm i).val

theorem monomialExponent_injective : Function.Injective monomialExponent :=
  Subtype.val_injective.comp Monomials.heilbronnCoordinateMonomialEquiv.symm.injective

variable (p : ℕ) [Fact p.Prime]

theorem monomialExponent_covers (d : (Fin 3 × Coordinate) →₀ ℕ)
    (hd : d ∈ (FiniteFieldLabels.labelNormPolynomial p).support) (j : Fin 3) :
    d.curry j ∈ Set.range monomialExponent := by
  have hdegree : (d.curry j).degree = heilbronnD := by
    rw [PolynomialCoefficients.curry_degree_eq_weight]
    change Finsupp.weight (NormHomogeneity.groupWeight j) d = heilbronnD
    have h := NormHomogeneity.normDeterminantPolynomial_isWeightedHomogeneous
      (FiniteFieldLabels.labelBasis p) j
      (MvPolynomial.mem_support_iff.mp hd)
    simpa only [FiniteFieldLabels.finrank_label] using h
  let m : Monomials.DegreeIndex Coordinate heilbronnD := ⟨d.curry j, hdegree⟩
  refine ⟨Monomials.heilbronnCoordinateMonomialEquiv m, ?_⟩
  simp [monomialExponent, m]

def normCoefficient (i j k : Fin heilbronnM) : ZMod p :=
  PolynomialCoefficients.tensorCoeff (FiniteFieldLabels.labelNormPolynomial p)
    (monomialExponent i) (monomialExponent j) (monomialExponent k)

def monomialValue (i : Fin heilbronnM) (x : FiniteFieldLabels.Label p) : ZMod p :=
  MvPolynomial.eval (FiniteFieldLabels.labelVector p x) (monomial (monomialExponent i) 1)

theorem normCoefficient_swap01 (i j k : Fin heilbronnM) :
    normCoefficient p j i k = -normCoefficient p i j k := by
  apply PolynomialCoefficients.tensorCoeff_swap01
  exact FiniteFieldLabels.swap_labelNormPolynomial p (by decide : (0 : Fin 3) ≠ 1)

theorem normCoefficient_swap12 (i j k : Fin heilbronnM) :
    normCoefficient p i k j = -normCoefficient p i j k := by
  apply PolynomialCoefficients.tensorCoeff_swap12
  exact FiniteFieldLabels.swap_labelNormPolynomial p (by decide : (1 : Fin 3) ≠ 2)

theorem eval_labelNormPolynomial_eq_sum (x y z : FiniteFieldLabels.Label p) :
    MvPolynomial.eval (fun v => FiniteFieldLabels.labelVector p (![x, y, z] v.1) v.2)
      (FiniteFieldLabels.labelNormPolynomial p) =
      ∑ i, ∑ j, ∑ k, normCoefficient p i j k * monomialValue p i x *
        monomialValue p j y * monomialValue p k z := by
  simpa [normCoefficient, PolynomialCoefficients.tensorCoeff, monomialValue] using
    PolynomialCoefficients.eval_three_group_expansion
      (FiniteFieldLabels.labelNormPolynomial p) monomialExponent monomialExponent_injective
      (monomialExponent_covers p)
      (fun v => FiniteFieldLabels.labelVector p (![x, y, z] v.1) v.2)

theorem two_ne_zero (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  change ((2 : ℕ) : ZMod p) ≠ 0
  intro h
  exact Nat.not_dvd_of_pos_of_lt (by decide) hp
    ((ZMod.natCast_eq_zero_iff 2 p).mp h)

private theorem eq_zero_of_eq_neg {R : Type*} [CommRing R] [NoZeroDivisors R]
    (h2 : (2 : R) ≠ 0) (a : R) (ha : a = -a) : a = 0 := by
  have h : (2 : R) * a = 0 := by linear_combination ha
  exact (mul_eq_zero.mp h).resolve_left h2

theorem normCoefficient_diag01 (hp : 2 < p) (i k : Fin heilbronnM) :
    normCoefficient p i i k = 0 :=
  eq_zero_of_eq_neg (two_ne_zero p hp) _ (normCoefficient_swap01 p i i k)

theorem normCoefficient_diag12 (hp : 2 < p) (i j : Fin heilbronnM) :
    normCoefficient p i j j = 0 :=
  eq_zero_of_eq_neg (two_ne_zero p hp) _ (normCoefficient_swap12 p i j j)

theorem normCoefficient_diag02 (hp : 2 < p) (i j : Fin heilbronnM) :
    normCoefficient p i j i = 0 := by
  rw [normCoefficient_swap01, normCoefficient_diag12 p hp]
  exact neg_zero

def determinantIndexEquiv :
    Fin (Nat.choose (Fintype.card (Fin heilbronnM)) 3) ≃ Fin heilbronnT :=
  finCongr (by rw [Fintype.card_fin]; rfl)

def normRowFunctions (i : Fin 3) (a : Fin heilbronnT)
    (x : FiniteFieldLabels.Label p) : ZMod p :=
  NormDecomposition.decompositionRows (normCoefficient p) (monomialValue p)
    (determinantIndexEquiv.symm a) i x

private theorem matrix_of_label_values {R X : Type*} (f : Fin 3 → X → R) (x y z : X) :
    (fun i j => f i (![x, y, z] j)) =
      !![f 0 x, f 0 y, f 0 z; f 1 x, f 1 y, f 1 z; f 2 x, f 2 y, f 2 z] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem sum_normRowFunctions_eq_eval (hp : 2 < p) (x y z : FiniteFieldLabels.Label p) :
    (∑ a : Fin heilbronnT,
      Matrix.det (fun i j => normRowFunctions p i a (![x, y, z] j))) =
      MvPolynomial.eval (fun v => FiniteFieldLabels.labelVector p (![x, y, z] v.1) v.2)
        (FiniteFieldLabels.labelNormPolynomial p) := by
  have h := NormDecomposition.alternating_sum_eq_sum_determinants
    (normCoefficient p) (monomialValue p)
    (normCoefficient_diag01 p hp) (normCoefficient_diag02 p hp)
    (normCoefficient_diag12 p hp) (normCoefficient_swap01 p)
    (normCoefficient_swap12 p) x y z
  rw [← eval_labelNormPolynomial_eq_sum p x y z] at h
  rw [h]
  simp_rw [normRowFunctions, matrix_of_label_values]
  apply Fintype.sum_equiv determinantIndexEquiv.symm
  intro a
  rfl

theorem sum_normRowFunctions_ne_zero (hp : 2 < p)
    {x y z : FiniteFieldLabels.Label p} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (∑ a : Fin heilbronnT,
      Matrix.det (fun i j => normRowFunctions p i a (![x, y, z] j))) ≠ 0 := by
  rw [sum_normRowFunctions_eq_eval p hp]
  exact FiniteFieldLabels.eval_labelNormPolynomial_ne_zero p hxy hxz hyz

theorem exists_norm_summands (hp : 2 < p) :
    ∃ f : Fin 3 → Fin heilbronnT → FiniteFieldLabels.Label p → ZMod p,
      ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
        (∑ a : Fin heilbronnT, Matrix.det (fun i j => f i a (![x, y, z] j))) ≠ 0 := by
  exact ⟨normRowFunctions p, fun _ _ _ hxy hxz hyz =>
    sum_normRowFunctions_ne_zero p hp hxy hxz hyz⟩

end Problem355.NormEncoding

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.DigitEncoding
namespace OAI


namespace Problem355.DigitEncoding

theorem matched_indices {T a b c : ℕ} (ha : a < T) (hc : c < T)
    (h : a + T * b = (T + 1) * c) : a = c ∧ b = c := by
  have h' : a + T * b = c + T * c := by nlinarith
  have hmod := congrArg (fun x : ℕ => x % T) h'
  have hac : a = c := by
    simpa [Nat.add_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] using hmod
  subst a
  constructor
  · rfl
  · have hT : 0 < T := Nat.zero_lt_of_lt hc
    nlinarith

theorem no_small_congruent {h τ s t : ℤ} (hs : τ < |s|)
    (hcenter : 2 * |s| < h) (hcong : t ≡ s [ZMOD h]) : τ < |t| := by
  by_contra ht
  have ht' : |t| ≤ τ := le_of_not_gt ht
  obtain ⟨m, hm⟩ := Int.modEq_iff_add_fac.mp hcong
  by_cases hm0 : m = 0
  · simp only [hm0, mul_zero, add_zero] at hm
    subst s
    omega
  · have hmabs : 1 ≤ |m| := by
      have := abs_pos.mpr hm0
      omega
    have hh : 0 < h := lt_of_le_of_lt (by positivity : 0 ≤ 2 * |s|) hcenter
    have hprod : h ≤ |h * m| := by
      rw [abs_mul, abs_of_pos hh]
      nlinarith
    have htri : |s - t| ≤ |s| + |t| := abs_sub s t
    have heq : s - t = h * m := by omega
    rw [heq] at htri
    omega

end Problem355.DigitEncoding

end OAI

-- OAI.Geometry.HeilbronnTriangle.DesignatedCoefficient
namespace OAI


noncomputable section

namespace Problem355.DesignatedCoefficient

open Polynomial

def position (T : ℕ) (i : Fin 3) (a : Fin T) : ℕ :=
  ![a.val, T * a.val, T ^ 2 - (T + 1) * a.val] i

theorem position_sum_matching (T : ℕ) (v : Fin 3 → Fin T) :
    position T 0 (v 0) + position T 1 (v 1) + position T 2 (v 2) = T ^ 2 ↔
      v 0 = v 1 ∧ v 1 = v 2 := by
  have hle : (T + 1) * (v 2).val ≤ T ^ 2 := by
    have hv : (v 2).val + 1 ≤ T := (v 2).isLt
    have hh := Nat.mul_le_mul_left (T + 1) hv
    nlinarith
  have hsub := Nat.sub_add_cancel hle
  change (v 0).val + T * (v 1).val + (T ^ 2 - (T + 1) * (v 2).val) = T ^ 2 ↔
    v 0 = v 1 ∧ v 1 = v 2
  constructor
  · intro h
    have hm := DigitEncoding.matched_indices (v 0).isLt (v 2).isLt
      (show (v 0).val + T * (v 1).val = (T + 1) * (v 2).val by omega)
    exact ⟨Fin.ext (hm.1.trans hm.2.symm), Fin.ext hm.2⟩
  · rintro ⟨h01, h12⟩
    have hv0 : (v 0).val = (v 2).val := congrArg Fin.val (h01.trans h12)
    have hv1 : (v 1).val = (v 2).val := congrArg Fin.val h12
    rw [hv0, hv1]
    nlinarith

theorem sum_diagonal {R : Type*} [AddCommMonoid R] (T : ℕ)
    (F : (Fin 3 → Fin T) → R) :
    (∑ v : Fin 3 → Fin T, if v 0 = v 1 ∧ v 1 = v 2 then F v else 0) =
      ∑ a : Fin T, F (fun _ => a) := by
  classical
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun a _ => fun _ : Fin 3 => a)
  · intro a ha
    simp
  · intro a ha b hb hab
    exact congrFun hab 0
  · intro v hv
    rcases Finset.mem_filter.mp hv with ⟨_, h01, h12⟩
    refine ⟨v 0, Finset.mem_univ _, ?_⟩
    funext i
    fin_cases i <;> simp_all
  · intro a ha
    rfl

theorem det_monomial_rows {R : Type*} [CommRing R]
    (v : Fin 3 → ℕ) (A : Matrix (Fin 3) (Fin 3) R) :
    Matrix.det (Matrix.of (fun i j => monomial (v i) (A i j))) =
      monomial (v 0 + v 1 + v 2) A.det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Polynomial.monomial_mul_monomial, map_add, map_sub]

def polynomialMatrix {R : Type*} [CommRing R] (T : ℕ)
    (f : Fin 3 → Fin T → Fin 3 → R) : Matrix (Fin 3) (Fin 3) R[X] :=
  fun i j => ∑ a : Fin T, monomial (position T i a) (f i a j)

theorem designated_coefficient {R : Type*} [CommRing R] (T : ℕ)
    (f : Fin 3 → Fin T → Fin 3 → R) :
    (Matrix.det (polynomialMatrix T f)).coeff (T ^ 2) =
      ∑ a : Fin T, Matrix.det (Matrix.of (fun i j => f i a j)) := by
  classical
  have hm := (Matrix.detRowAlternating (n := Fin 3) (R := R[X])).toMultilinearMap.map_sum_finset
    (fun i (a : Fin T) j => monomial (position T i a) (f i a j))
    (fun _ => Finset.univ)
  change Matrix.det (Matrix.of (fun i => ∑ a : Fin T, fun j =>
    monomial (position T i a) (f i a j))) = _ at hm
  have hrows : (fun i => ∑ a : Fin T, fun j =>
      monomial (position T i a) (f i a j)) = polynomialMatrix T f := by
    funext i j
    simp only [Finset.sum_apply, polynomialMatrix]
  rw [hrows, Fintype.piFinset_univ] at hm
  change (polynomialMatrix T f).det = _ at hm
  rw [hm, Polynomial.finsetSum_coeff]
  change (∑ v : Fin 3 → Fin T,
    (Matrix.det (Matrix.of (fun i j => monomial (position T i (v i)) (f i (v i) j)))).coeff
      (T ^ 2)) = _
  calc
    _ = ∑ v : Fin 3 → Fin T,
        if v 0 = v 1 ∧ v 1 = v 2 then Matrix.det (Matrix.of (fun i j => f i (v i) j)) else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      have hdet := det_monomial_rows (fun i => position T i (v i))
        (Matrix.of (fun i j => f i (v i) j))
      simp only [Matrix.of_apply] at hdet
      rw [hdet, Polynomial.coeff_monomial]
      by_cases h : v 0 = v 1 ∧ v 1 = v 2
      · have hp := (position_sum_matching T v).mpr h
        rw [ite_eq_left hp, ite_eq_left h]
      · have hp : ¬ (position T 0 (v 0) + position T 1 (v 1) +
            position T 2 (v 2) = T ^ 2) := fun hp => h ((position_sum_matching T v).mp hp)
        rw [ite_eq_right hp, ite_eq_right h]
    _ = _ := sum_diagonal T (fun v => Matrix.det (Matrix.of (fun i j => f i (v i) j)))

theorem map_designated_coefficient {R : Type*} [CommRing R] (φ : ℤ →+* R)
    (T : ℕ) (P : Matrix (Fin 3) (Fin 3) ℤ[X])
    (f : Fin 3 → Fin T → Fin 3 → R)
    (hmap : ∀ i j, (P i j).map φ = polynomialMatrix T f i j) :
    φ (P.det.coeff (T ^ 2)) = ∑ a : Fin T, Matrix.det (Matrix.of (fun i j => f i a j)) := by
  have hm : P.det.map φ = Matrix.det (Matrix.of (fun i j => (P i j).map φ)) :=
    (Polynomial.mapRingHom φ).map_det P
  have hmatrix : (fun i j => (P i j).map φ) = polynomialMatrix T f := by
    funext i j
    exact hmap i j
  rw [hmatrix] at hm
  rw [← Polynomial.coeff_map, hm]
  exact designated_coefficient T f

theorem designated_coefficient_ne_zero {R : Type*} [CommRing R] (φ : ℤ →+* R)
    (T : ℕ) (P : Matrix (Fin 3) (Fin 3) ℤ[X])
    (f : Fin 3 → Fin T → Fin 3 → R)
    (hmap : ∀ i j, (P i j).map φ = polynomialMatrix T f i j)
    (hne : (∑ a : Fin T, Matrix.det (Matrix.of (fun i j => f i a j))) ≠ 0) :
    P.det.coeff (T ^ 2) ≠ 0 := by
  intro hz
  apply hne
  rw [← map_designated_coefficient φ T P f hmap, hz, map_zero]

end Problem355.DesignatedCoefficient

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.DeterminantCoefficients
namespace OAI


namespace Problem355.DigitCoefficients
noncomputable section
open scoped BigOperators
open Polynomial

def digitPolynomial (k : ℕ) (a : ℕ → ℤ) : ℤ[X] :=
  ∑ i ∈ Finset.range k, monomial i (a i)

lemma coeff_digitPolynomial (k u : ℕ) (a : ℕ → ℤ) :
    (digitPolynomial k a).coeff u = if u < k then a u else 0 := by
  classical
  simp [digitPolynomial, Polynomial.coeff_monomial]

lemma abs_coeff_digitPolynomial_le (k : ℕ) (a : ℕ → ℤ) (L : ℤ)
    (hL : 0 ≤ L) (ha : ∀ i < k, |a i| ≤ L) (u : ℕ) :
    |(digitPolynomial k a).coeff u| ≤ L := by
  rw [coeff_digitPolynomial]
  split_ifs with h
  · exact ha u h
  · simpa using hL

lemma abs_coeff_digitPolynomial_mul_le (k : ℕ) (a : ℕ → ℤ)
    (q : ℤ[X]) (L M : ℤ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (ha : ∀ i < k, |a i| ≤ L) (hq : ∀ i, |q.coeff i| ≤ M) (u : ℕ) :
    |(digitPolynomial k a * q).coeff u| ≤ (k : ℤ) * L * M := by
  classical
  unfold digitPolynomial
  rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
  calc
    |∑ i ∈ Finset.range k, ((monomial i (a i)) * q).coeff u| ≤
        ∑ i ∈ Finset.range k, |((monomial i (a i)) * q).coeff u| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range k, L * M := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      split_ifs with h
      · rw [abs_mul]
        exact mul_le_mul (ha i (Finset.mem_range.mp hi)) (hq (u-i))
          (abs_nonneg _) hL
      · simp only [mul_zero, abs_zero]
        exact mul_nonneg hL hM
    _ = (k : ℤ) * L * M := by simp; ring

lemma abs_coeff_triple_digitPolynomial_le (k : ℕ) (a b c : ℕ → ℤ)
    (L : ℤ) (hL : 0 ≤ L)
    (ha : ∀ i < k, |a i| ≤ L) (hb : ∀ i < k, |b i| ≤ L)
    (hc : ∀ i < k, |c i| ≤ L) (u : ℕ) :
    |(digitPolynomial k a * digitPolynomial k b * digitPolynomial k c).coeff u|
      ≤ (k : ℤ)^2 * L^3 := by
  rw [mul_assoc]
  have hbc : ∀ i, |(digitPolynomial k b * digitPolynomial k c).coeff i|
      ≤ (k : ℤ) * L * L :=
    abs_coeff_digitPolynomial_mul_le k b (digitPolynomial k c) L L hL hL hb
      (abs_coeff_digitPolynomial_le k c L hL hc)
  have h := abs_coeff_digitPolynomial_mul_le k a
    (digitPolynomial k b * digitPolynomial k c) L ((k : ℤ) * L * L)
    hL (by positivity) ha hbc u
  convert h using 1; ring

def determinantPolynomial (k : ℕ) (d : Fin 3 → Fin 3 → ℕ → ℤ) : ℤ[X] :=
  Matrix.det (Matrix.of (fun i j => digitPolynomial k (d i j)))

theorem abs_coeff_determinantPolynomial_le (k : ℕ)
    (d : Fin 3 → Fin 3 → ℕ → ℤ) (L : ℤ) (hL : 0 ≤ L)
    (hd : ∀ i j v, v < k → |d i j v| ≤ L) (u : ℕ) :
    |(determinantPolynomial k d).coeff u| ≤ 6 * (k : ℤ)^2 * L^3 := by
  have ht (i j m n s t : Fin 3) := abs_le.mp
    (abs_coeff_triple_digitPolynomial_le k (d i j) (d m n) (d s t)
      L hL (hd i j) (hd m n) (hd s t) u)
  have h₁ := ht 0 0 1 1 2 2
  have h₂ := ht 0 0 1 2 2 1
  have h₃ := ht 0 1 1 0 2 2
  have h₄ := ht 0 1 1 2 2 0
  have h₅ := ht 0 2 1 0 2 1
  have h₆ := ht 0 2 1 1 2 0
  unfold determinantPolynomial
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub]
  apply abs_le.mpr
  constructor <;> nlinarith

lemma eval_digitPolynomial (k : ℕ) (a : ℕ → ℤ) (B : ℤ) :
    (digitPolynomial k a).eval B = ∑ i ∈ Finset.range k, a i * B^i := by
  simp [digitPolynomial, Polynomial.eval_finsetSum]

lemma eval_determinantPolynomial (k : ℕ) (d : Fin 3 → Fin 3 → ℕ → ℤ) (B : ℤ) :
    (determinantPolynomial k d).eval B =
      Matrix.det (Matrix.of (fun i j => ∑ v ∈ Finset.range k, d i j v * B^v)) := by
  simp only [determinantPolynomial, Matrix.det_fin_three, Matrix.of_apply, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_mul, eval_digitPolynomial]

lemma det_monomial_rows {R : Type*} [CommRing R]
    (v : Fin 3 → ℕ) (A : Matrix (Fin 3) (Fin 3) R) :
    Matrix.det (Matrix.of (fun i j => monomial (v i) (A i j))) =
      monomial (v 0 + v 1 + v 2) A.det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Polynomial.monomial_mul_monomial, map_add, map_sub]

lemma determinantPolynomial_eq_sum (k : ℕ) (d : Fin 3 → Fin 3 → ℕ → ℤ) :
    determinantPolynomial k d =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin 3 => Finset.range k),
        monomial (v 0 + v 1 + v 2) (Matrix.det (Matrix.of (fun i j => d i j (v i)))) := by
  classical
  have h := (Matrix.detRowAlternating (n := Fin 3) (R := ℤ[X])).toMultilinearMap.map_sum_finset
    (fun i v j => monomial v (d i j v)) (fun _ => Finset.range k)
  change Matrix.det (Matrix.of (fun i => ∑ v ∈ Finset.range k, fun j => monomial v (d i j v))) = _ at h
  have hrows : (fun i => ∑ v ∈ Finset.range k, fun j => monomial v (d i j v)) =
      (fun i j => digitPolynomial k (d i j)) := by
    funext i j
    simp only [Finset.sum_apply, digitPolynomial]
  rw [hrows] at h
  change determinantPolynomial k d = _ at h
  rw [h]
  apply Finset.sum_congr rfl
  intro v hv
  exact det_monomial_rows v (fun i j => d i j (v i))

lemma coeff_determinantPolynomial_eq_sum (k u : ℕ)
    (d : Fin 3 → Fin 3 → ℕ → ℤ) :
    (determinantPolynomial k d).coeff u =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin 3 => Finset.range k),
        if v 0 + v 1 + v 2 = u then Matrix.det (Matrix.of (fun i j => d i j (v i))) else 0 := by
  rw [determinantPolynomial_eq_sum, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]

lemma coeff_det_sum_monomial {R : Type*} [CommRing R] {α : Type*}
    (s : Finset α) (pos : Fin 3 → α → ℕ) (d : Fin 3 → Fin 3 → α → R) (u : ℕ) :
    (Matrix.det (Matrix.of (fun i j => ∑ a ∈ s, monomial (pos i a) (d i j a)))).coeff u =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin 3 => s),
        if pos 0 (v 0) + pos 1 (v 1) + pos 2 (v 2) = u
        then Matrix.det (Matrix.of (fun i j => d i j (v i))) else 0 := by
  classical
  have h := (Matrix.detRowAlternating (n := Fin 3) (R := R[X])).toMultilinearMap.map_sum_finset
    (fun i a j => monomial (pos i a) (d i j a)) (fun _ => s)
  change Matrix.det (Matrix.of (fun i => ∑ a ∈ s, fun j => monomial (pos i a) (d i j a))) = _ at h
  have hrows : (fun i => ∑ a ∈ s, fun j => monomial (pos i a) (d i j a)) =
      (fun i j => ∑ a ∈ s, monomial (pos i a) (d i j a)) := by
    funext i j
    simp only [Finset.sum_apply]
  rw [hrows] at h
  rw [h, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro v hv
  change (Matrix.det (Matrix.of (fun i j => monomial (pos i (v i)) (d i j (v i))))).coeff u = _
  have hdet := det_monomial_rows (fun i => pos i (v i))
    (Matrix.of (fun i j => d i j (v i)))
  simp only [Matrix.of_apply] at hdet
  rw [hdet]
  simp only [Polynomial.coeff_monomial]

end
end Problem355.DigitCoefficients

end OAI

-- OAI.Geometry.HeilbronnTriangle.PrescribedDigits
namespace OAI


noncomputable section
namespace Problem355.DesignatedCoefficient
open Polynomial

lemma last_position_product_le (T : ℕ) (a : Fin T) :
    (T + 1) * a.val ≤ T ^ 2 := by
  have ha : a.val + 1 ≤ T := a.isLt
  have h := Nat.mul_le_mul_left (T + 1) ha
  nlinarith

lemma position_injective (T : ℕ) (i : Fin 3) :
    Function.Injective (position T i) := by
  intro a b hab
  apply Fin.ext
  have hT : 0 < T := Nat.zero_lt_of_lt a.isLt
  fin_cases i
  · exact hab
  · change T * a.val = T * b.val at hab
    nlinarith
  · change T ^ 2 - (T + 1) * a.val = T ^ 2 - (T + 1) * b.val at hab
    have ha := Nat.sub_add_cancel (last_position_product_le T a)
    have hb := Nat.sub_add_cancel (last_position_product_le T b)
    nlinarith

lemma position_lt (T : ℕ) (i : Fin 3) (a : Fin T) :
    position T i a < T ^ 2 + 1 := by
  have hT : 0 < T := Nat.zero_lt_of_lt a.isLt
  fin_cases i
  · change a.val < T ^ 2 + 1
    have ha := a.isLt
    nlinarith
  · change T * a.val < T ^ 2 + 1
    have ha := Nat.mul_lt_mul_of_pos_left a.isLt hT
    nlinarith
  · change T ^ 2 - (T + 1) * a.val < T ^ 2 + 1
    exact Nat.lt_succ_of_le (Nat.sub_le _ _)

theorem map_eq_polynomialMatrix_of_coefficients {R : Type*} [CommRing R]
    (φ : ℤ →+* R) (T : ℕ) (P : Matrix (Fin 3) (Fin 3) ℤ[X])
    (f : Fin 3 → Fin T → Fin 3 → R)
    (hdesignated : ∀ i j a, φ ((P i j).coeff (position T i a)) = f i a j)
    (hzero : ∀ i j n, (∀ a : Fin T, position T i a ≠ n) →
      φ ((P i j).coeff n) = 0) :
    ∀ i j, (P i j).map φ = polynomialMatrix T f i j := by
  classical
  intro i j
  ext n
  rw [Polynomial.coeff_map]
  change φ ((P i j).coeff n) =
    (∑ a : Fin T, monomial (position T i a) (f i a j)).coeff n
  rw [Polynomial.finsetSum_coeff]
  by_cases hn : ∃ a : Fin T, position T i a = n
  · obtain ⟨a, rfl⟩ := hn
    rw [hdesignated]
    symm
    rw [Finset.sum_eq_single a]
    · simp
    · intro b hb hba
      rw [Polynomial.coeff_monomial, ite_eq_right]
      exact fun h => hba (position_injective T i h)
    · simp
  · have hn' : ∀ a : Fin T, position T i a ≠ n := by simpa using hn
    rw [hzero i j n hn']
    symm
    apply Finset.sum_eq_zero
    intro a ha
    rw [Polynomial.coeff_monomial, ite_eq_right (hn' a)]

theorem digitPolynomial_map_eq {R : Type*} [CommRing R] (φ : ℤ →+* R)
    (T : ℕ) (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (f : Fin 3 → Fin T → Fin 3 → R)
    (hdesignated : ∀ i j a, φ (d i j (position T i a)) = f i a j)
    (hzero : ∀ i j n, n < T ^ 2 + 1 →
      (∀ a : Fin T, position T i a ≠ n) → φ (d i j n) = 0) :
    ∀ i j, (DigitCoefficients.digitPolynomial (T ^ 2 + 1) (d i j)).map φ =
      polynomialMatrix T f i j := by
  apply map_eq_polynomialMatrix_of_coefficients φ T
    (fun i j => DigitCoefficients.digitPolynomial (T ^ 2 + 1) (d i j)) f
  · intro i j a
    rw [DigitCoefficients.coeff_digitPolynomial, ite_eq_left (position_lt T i a)]
    exact hdesignated i j a
  · intro i j n hn
    rw [DigitCoefficients.coeff_digitPolynomial]
    split_ifs with hnk
    · exact hzero i j n hnk hn
    · exact map_zero φ

theorem digit_det_designated_coefficient_ne_zero {R : Type*} [CommRing R]
    (φ : ℤ →+* R) (T : ℕ) (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (f : Fin 3 → Fin T → Fin 3 → R)
    (hdesignated : ∀ i j a, φ (d i j (position T i a)) = f i a j)
    (hzero : ∀ i j n, n < T ^ 2 + 1 →
      (∀ a : Fin T, position T i a ≠ n) → φ (d i j n) = 0)
    (hne : (∑ a : Fin T, Matrix.det (fun i j => f i a j)) ≠ 0) :
    (DigitCoefficients.determinantPolynomial (T ^ 2 + 1) d).coeff (T ^ 2) ≠ 0 := by
  exact designated_coefficient_ne_zero φ T
    (fun i j => DigitCoefficients.digitPolynomial (T ^ 2 + 1) (d i j)) f
    (digitPolynomial_map_eq φ T d f hdesignated hzero) hne

end Problem355.DesignatedCoefficient

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.EncodedDeterminant
namespace OAI


noncomputable section
namespace Problem355.EncodedDeterminant

open Polynomial DigitCoefficients DesignatedCoefficient DigitEncoding

theorem encoded_polynomial_obstruction {R : Type*} [CommRing R]
    (φ : ℤ →+* R) (T : ℕ) (B L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * ((T ^ 2 + 1 : ℕ) : ℤ) ^ 2 * L ^ 3 < B)
    (d : Fin 3 → Fin 3 → ℕ → ℤ) (f : Fin 3 → Fin T → Fin 3 → R)
    (hd : ∀ i j v, v < T ^ 2 + 1 → |d i j v| ≤ L)
    (hdesignated : ∀ i j a, φ (d i j (position T i a)) = f i a j)
    (hzero : ∀ i j n, n < T ^ 2 + 1 →
      (∀ a : Fin T, position T i a ≠ n) → φ (d i j n) = 0)
    (hne : (∑ a : Fin T, Matrix.det (fun i j => f i a j)) ≠ 0)
    {x : ℤ}
    (hx : x ≡ (determinantPolynomial (T ^ 2 + 1) d).eval B
      [ZMOD B ^ (T ^ 2 + 1)]) :
    B ^ (T ^ 2) / 2 < |x| := by
  apply polynomial_obstruction (determinantPolynomial (T ^ 2 + 1) d)
    B hB (T ^ 2) _ _ hx
  · intro n hn
    exact coefficient_bound_normalized hbase
      (abs_coeff_determinantPolynomial_le (T ^ 2 + 1) d L hL hd n)
  · exact digit_det_designated_coefficient_ne_zero φ T d f hdesignated hzero hne

theorem encoded_integer_determinant_obstruction {R : Type*} [CommRing R]
    (φ : ℤ →+* R) (T : ℕ) (B L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * ((T ^ 2 + 1 : ℕ) : ℤ) ^ 2 * L ^ 3 < B)
    (d : Fin 3 → Fin 3 → ℕ → ℤ) (f : Fin 3 → Fin T → Fin 3 → R)
    (hd : ∀ i j v, v < T ^ 2 + 1 → |d i j v| ≤ L)
    (hdesignated : ∀ i j a, φ (d i j (position T i a)) = f i a j)
    (hzero : ∀ i j n, n < T ^ 2 + 1 →
      (∀ a : Fin T, position T i a ≠ n) → φ (d i j n) = 0)
    (hne : (∑ a : Fin T, Matrix.det (fun i j => f i a j)) ≠ 0)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hAC : ∀ i j, A i j ≡ ∑ v ∈ Finset.range (T ^ 2 + 1), d i j v * B ^ v
      [ZMOD B ^ (T ^ 2 + 1)]) :
    B ^ (T ^ 2) / 2 < |A.det| := by
  apply encoded_polynomial_obstruction φ T B L hB hL hbase d f hd hdesignated hzero hne
  rw [eval_determinantPolynomial]
  exact determinant_modEq hAC

theorem encoded_mixed_determinant_obstruction {R : Type*} [CommRing R]
    (φ : ℤ →+* R) (T B : ℕ) (L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * ((T ^ 2 + 1 : ℕ) : ℤ) ^ 2 * L ^ 3 < B)
    (d : Fin 3 → Fin 3 → ℕ → ℤ) (f : Fin 3 → Fin T → Fin 3 → R)
    (hd : ∀ i j v, v < T ^ 2 + 1 → |d i j v| ≤ L)
    (hdesignated : ∀ i j a, φ (d i j (position T i a)) = f i a j)
    (hzero : ∀ i j n, n < T ^ 2 + 1 →
      (∀ a : Fin T, position T i a ≠ n) → φ (d i j n) = 0)
    (hne : (∑ a : Fin T, Matrix.det (fun i j => f i a j)) ≠ 0)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (G : Matrix.SpecialLinearGroup (Fin 3) (ZMod (B ^ (T ^ 2 + 1))))
    (hAC : A.map (Int.castRingHom (ZMod (B ^ (T ^ 2 + 1)))) =
      (G : Matrix (Fin 3) (Fin 3) (ZMod (B ^ (T ^ 2 + 1)))) *
        (Matrix.map (fun i j => ∑ v ∈ Finset.range (T ^ 2 + 1), d i j v * (B : ℤ) ^ v)
          (Int.castRingHom (ZMod (B ^ (T ^ 2 + 1)))))) :
    (B : ℤ) ^ (T ^ 2) / 2 < |A.det| := by
  apply encoded_polynomial_obstruction φ T (B : ℤ) L (by exact_mod_cast hB)
    hL hbase d f hd hdesignated hzero hne
  rw [eval_determinantPolynomial]
  have hm := determinant_modEq_of_specialLinear (B ^ (T ^ 2 + 1)) G A
    (Matrix.of fun i j => ∑ v ∈ Finset.range (T ^ 2 + 1), d i j v * (B : ℤ) ^ v) hAC
  simpa only [Nat.cast_pow] using hm

end Problem355.EncodedDeterminant

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.LabelResidues
namespace OAI


noncomputable section
namespace Problem355.LabelResidues

open DesignatedCoefficient EncodedDeterminant

def residue {R Λ : Type*} [AddCommMonoid R] (T : ℕ)
    (f : Fin 3 → Fin T → Λ → R) (i : Fin 3) (v : ℕ) (x : Λ) : R :=
  ∑ a : Fin T, if position T i a = v then f i a x else 0

@[simp]
theorem residue_at_position {R Λ : Type*} [AddCommMonoid R] (T : ℕ)
    (f : Fin 3 → Fin T → Λ → R) (i : Fin 3) (a : Fin T) (x : Λ) :
    residue T f i (position T i a) x = f i a x := by
  classical
  unfold residue
  rw [Finset.sum_eq_single a]
  · simp
  · intro b hb hba
    exact ite_eq_right (fun h => hba (position_injective T i h))
  · simp

theorem residue_eq_zero {R Λ : Type*} [AddCommMonoid R] (T : ℕ)
    (f : Fin 3 → Fin T → Λ → R) (i : Fin 3) (v : ℕ) (x : Λ)
    (hv : ∀ a : Fin T, position T i a ≠ v) : residue T f i v x = 0 := by
  simp [residue, hv]

theorem labeled_polynomial_obstruction {R Λ : Type*} [CommRing R]
    (φ : ℤ →+* R) (T : ℕ) (B L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * ((T ^ 2 + 1 : ℕ) : ℤ) ^ 2 * L ^ 3 < B)
    (f : Fin 3 → Fin T → Λ → R) (labels : Fin 3 → Λ)
    (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (hd : ∀ i j v, v < T ^ 2 + 1 → |d i j v| ≤ L)
    (hresidue : ∀ i j v, v < T ^ 2 + 1 → φ (d i j v) = residue T f i v (labels j))
    (hne : (∑ a : Fin T, Matrix.det (fun i j => f i a (labels j))) ≠ 0)
    {x : ℤ} (hx : x ≡ (DigitCoefficients.determinantPolynomial (T ^ 2 + 1) d).eval B
      [ZMOD B ^ (T ^ 2 + 1)]) : B ^ (T ^ 2) / 2 < |x| := by
  apply encoded_polynomial_obstruction φ T B L hB hL hbase d
    (fun i a j => f i a (labels j)) hd _ _ hne hx
  · intro i j a
    rw [hresidue i j (position T i a) (position_lt T i a), residue_at_position]
  · intro i j v hv hn
    rw [hresidue i j v hv, residue_eq_zero T f i v (labels j) hn]

theorem labeled_polynomial_obstruction_of_length {R Λ : Type*} [CommRing R]
    (φ : ℤ →+* R) (T K : ℕ) (hK : K = T ^ 2 + 1)
    (B L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * (K : ℤ) ^ 2 * L ^ 3 < B)
    (f : Fin 3 → Fin T → Λ → R) (labels : Fin 3 → Λ)
    (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (hd : ∀ i j v, v < K → |d i j v| ≤ L)
    (hresidue : ∀ i j v, v < K → φ (d i j v) = residue T f i v (labels j))
    (hne : (∑ a : Fin T, Matrix.det (fun i j => f i a (labels j))) ≠ 0)
    {x : ℤ} (hx : x ≡ (DigitCoefficients.determinantPolynomial K d).eval B
      [ZMOD B ^ K]) : B ^ (K - 1) / 2 < |x| := by
  subst K
  simpa only [Nat.add_sub_cancel] using
    labeled_polynomial_obstruction φ T B L hB hL hbase f labels d hd hresidue hne hx

theorem labeled_mixed_determinant_obstruction {R Λ : Type*} [CommRing R]
    (φ : ℤ →+* R) (T B : ℕ) (L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * ((T ^ 2 + 1 : ℕ) : ℤ) ^ 2 * L ^ 3 < B)
    (f : Fin 3 → Fin T → Λ → R) (labels : Fin 3 → Λ)
    (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (hd : ∀ i j v, v < T ^ 2 + 1 → |d i j v| ≤ L)
    (hresidue : ∀ i j v, v < T ^ 2 + 1 →
      φ (d i j v) = residue T f i v (labels j))
    (hne : (∑ a : Fin T, Matrix.det (fun i j => f i a (labels j))) ≠ 0)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (G : Matrix.SpecialLinearGroup (Fin 3) (ZMod (B ^ (T ^ 2 + 1))))
    (hAC : A.map (Int.castRingHom (ZMod (B ^ (T ^ 2 + 1)))) =
      (G : Matrix (Fin 3) (Fin 3) (ZMod (B ^ (T ^ 2 + 1)))) *
        (Matrix.map (fun i j => ∑ v ∈ Finset.range (T ^ 2 + 1), d i j v * (B : ℤ) ^ v)
          (Int.castRingHom (ZMod (B ^ (T ^ 2 + 1)))))) :
    (B : ℤ) ^ (T ^ 2) / 2 < |A.det| := by
  apply encoded_mixed_determinant_obstruction φ T B L hB hL hbase d
    (fun i a j => f i a (labels j)) hd _ _ hne A G hAC
  · intro i j a
    rw [hresidue i j (position T i a) (position_lt T i a), residue_at_position]
  · intro i j v hv hn
    rw [hresidue i j v hv, residue_eq_zero T f i v (labels j) hn]

theorem small_determinant_forces_repeated_labels {R Λ : Type*} [CommRing R]
    (φ : ℤ →+* R) (T B : ℕ) (L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * ((T ^ 2 + 1 : ℕ) : ℤ) ^ 2 * L ^ 3 < B)
    (f : Fin 3 → Fin T → Λ → R)
    (hseparates : ∀ labels : Fin 3 → Λ, Function.Injective labels →
      (∑ a : Fin T, Matrix.det (fun i j => f i a (labels j))) ≠ 0)
    (labels : Fin 3 → Λ) (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (hd : ∀ i j v, v < T ^ 2 + 1 → |d i j v| ≤ L)
    (hresidue : ∀ i j v, v < T ^ 2 + 1 →
      φ (d i j v) = residue T f i v (labels j))
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (G : Matrix.SpecialLinearGroup (Fin 3) (ZMod (B ^ (T ^ 2 + 1))))
    (hAC : A.map (Int.castRingHom (ZMod (B ^ (T ^ 2 + 1)))) =
      (G : Matrix (Fin 3) (Fin 3) (ZMod (B ^ (T ^ 2 + 1)))) *
        (Matrix.map (fun i j => ∑ v ∈ Finset.range (T ^ 2 + 1), d i j v * (B : ℤ) ^ v)
          (Int.castRingHom (ZMod (B ^ (T ^ 2 + 1))))))
    (hsmall : |A.det| ≤ (B : ℤ) ^ (T ^ 2) / 2) :
    ∃ i j : Fin 3, i ≠ j ∧ labels i = labels j := by
  classical
  by_contra h
  have hinj : Function.Injective labels := by
    intro i j hij
    by_contra hne
    exact h ⟨i, j, hne, hij⟩
  exact (not_lt_of_ge hsmall)
    (labeled_mixed_determinant_obstruction φ T B L hB hL hbase f labels d hd hresidue
      (hseparates labels hinj) A G hAC)

end Problem355.LabelResidues

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.MainResidueSystem
namespace OAI


noncomputable section
namespace Problem355.MainResidueSystem

open FiniteFieldLabels

variable (p : ℕ) [Fact p.Prime]

def prescribedResidue (i : Fin 3) (v : ℕ) (x : Label p) : ZMod p :=
  LabelResidues.residue heilbronnT (NormEncoding.normRowFunctions p) i v x

theorem norm_rows_separate (hp : 2 < p) (labels : Fin 3 → Label p)
    (hinj : Function.Injective labels) :
    (∑ a : Fin heilbronnT,
      Matrix.det (fun i j => NormEncoding.normRowFunctions p i a (labels j))) ≠ 0 := by
  have h01 : labels 0 ≠ labels 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (hinj h)
  have h02 : labels 0 ≠ labels 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (hinj h)
  have h12 : labels 1 ≠ labels 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (hinj h)
  have hlabels : (![labels 0, labels 1, labels 2] : Fin 3 → Label p) = labels := by
    funext i
    fin_cases i <;> rfl
  simpa only [hlabels] using NormEncoding.sum_normRowFunctions_ne_zero p hp h01 h02 h12

theorem small_det_forces_repeated_labels (hp : 2 < p)
    (B : ℕ) (L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * (heilbronnK : ℤ) ^ 2 * L ^ 3 < B)
    (labels : Fin 3 → Label p) (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (hd : ∀ i j v, v < heilbronnK → |d i j v| ≤ L)
    (hresidue : ∀ i j v, v < heilbronnK →
      (Int.castRingHom (ZMod p)) (d i j v) = prescribedResidue p i v (labels j))
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (h : ℕ) (hh : h = B ^ heilbronnK)
    (G : Matrix.SpecialLinearGroup (Fin 3) (ZMod h))
    (hAC : A.map (Int.castRingHom (ZMod h)) =
      (G : Matrix (Fin 3) (Fin 3) (ZMod h)) *
        (Matrix.map (fun i j => ∑ v ∈ Finset.range heilbronnK, d i j v * (B : ℤ) ^ v)
          (Int.castRingHom (ZMod h))))
    (hsmall : |A.det| ≤ (B : ℤ) ^ (heilbronnK - 1) / 2) :
    ∃ i j : Fin 3, i ≠ j ∧ labels i = labels j := by
  classical
  by_contra hn
  have hinj : Function.Injective labels := by
    intro i j hij
    by_contra hne
    exact hn ⟨i, j, hne, hij⟩
  have hmod := DigitEncoding.determinant_modEq_of_specialLinear h G A
    (fun i j => ∑ v ∈ Finset.range heilbronnK, d i j v * (B : ℤ) ^ v) hAC
  have hpoly : A.det ≡ (DigitCoefficients.determinantPolynomial heilbronnK d).eval
      (B : ℤ) [ZMOD (B : ℤ) ^ heilbronnK] := by
    suffices ∀ (length modulus : ℕ), modulus = B ^ length →
        A.det ≡ Matrix.det (fun i j => ∑ v ∈ Finset.range length,
          d i j v * (B : ℤ) ^ v) [ZMOD modulus] →
        A.det ≡ (DigitCoefficients.determinantPolynomial length d).eval
          (B : ℤ) [ZMOD (B : ℤ) ^ length] from this heilbronnK h hh hmod
    intro length modulus hmodulus hdet
    rw [DigitCoefficients.eval_determinantPolynomial]
    change A.det ≡ Matrix.det (fun i j => ∑ v ∈ Finset.range length,
      d i j v * (B : ℤ) ^ v) [ZMOD (B : ℤ) ^ length]
    simpa only [hmodulus, Nat.cast_pow] using hdet
  have hout := LabelResidues.labeled_polynomial_obstruction_of_length
    (Int.castRingHom (ZMod p)) heilbronnT heilbronnK heilbronnK_eq (B : ℤ) L (by exact_mod_cast hB) hL hbase
    (NormEncoding.normRowFunctions p) labels d hd hresidue
    (norm_rows_separate p hp labels hinj) hpoly
  apply (not_lt_of_ge hsmall)
  exact hout

def finiteResidue (i : Fin 3) (v : Fin heilbronnK) (x : Label p) : ZMod p :=
  prescribedResidue p i v.val x

end Problem355.MainResidueSystem

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.DigitUniqueness
namespace OAI


namespace Problem355.Digits

theorem take_eq_of_ofDigits_mod_eq {b j : ℕ} (hb : 1 < b)
    {A B : List ℕ} (hlen : A.length = B.length)
    (hA : ∀ a ∈ A, a < b) (hB : ∀ a ∈ B, a < b)
    (hmod : Nat.ofDigits b A % b ^ j = Nat.ofDigits b B % b ^ j) :
    A.take j = B.take j := by
  apply Nat.ofDigits_inj_of_len_eq hb
  · simp [hlen]
  · exact fun a ha => hA a (List.mem_of_mem_take ha)
  · exact fun a ha => hB a (List.mem_of_mem_take ha)
  · simpa only [Nat.ofDigits_mod_pow_eq_ofDigits_take j (by omega) A hA,
      Nat.ofDigits_mod_pow_eq_ofDigits_take j (by omega) B hB] using hmod

theorem ofDigits_ofFn_eq_sum (b : ℕ) {k : ℕ} (d : Fin k → ℕ) :
    Nat.ofDigits b (List.ofFn d) = ∑ i : Fin k, d i * b ^ i.val := by
  simp [Nat.ofDigits_eq_sum_mapIdx, List.mapIdx_eq_ofFn,
    List.length_ofFn, Fin.val_cast, List.sum_ofFn]

theorem initial_digits_eq_of_sum_mod_eq {b k j : ℕ} (hb : 1 < b)
    {d e : Fin k → ℕ} (hd : ∀ i, d i < b) (he : ∀ i, e i < b)
    (hmod : (∑ i : Fin k, d i * b ^ i.val) % b ^ j =
      (∑ i : Fin k, e i * b ^ i.val) % b ^ j) :
    ∀ i : Fin k, i.val < j → d i = e i := by
  have htake : (List.ofFn d).take j = (List.ofFn e).take j := by
    apply take_eq_of_ofDigits_mod_eq hb (by simp)
    · intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact hd i
    · intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact he i
    · simpa only [ofDigits_ofFn_eq_sum] using hmod
  intro i hi
  have hget := congrArg (fun l : List ℕ => l[i.val]?) htake
  simpa [List.getElem?_take, hi] using hget

theorem card_residue_fiber_le {X : Type*} [Fintype X]
    {b j k : ℕ} (hb : 1 < b)
    (digit : Fin (j + k) → X → Fin b)
    (hinj : ∀ i, Function.Injective (digit i)) (r : ℕ) :
    (Finset.univ.filter (fun x : Fin (j + k) → X =>
      (∑ i : Fin (j + k), (digit i (x i)).val * b ^ i.val) % b ^ j = r)).card
      ≤ Fintype.card X ^ k := by
  classical
  let tail : (Fin (j + k) → X) → (Fin k → X) :=
    fun x i => x (Fin.natAdd j i)
  have hcard := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter (fun x : Fin (j + k) → X =>
      (∑ i : Fin (j + k), (digit i (x i)).val * b ^ i.val) % b ^ j = r))
    (t := Finset.univ) tail (by intro x hx; exact Finset.mem_univ _)
  have htail : Set.InjOn tail
      ↑(Finset.univ.filter (fun x : Fin (j + k) → X =>
        (∑ i : Fin (j + k), (digit i (x i)).val * b ^ i.val) % b ^ j = r)) := by
    intro x hx y hy hxy
    have hmod :
        (∑ i : Fin (j + k), (digit i (x i)).val * b ^ i.val) % b ^ j =
        (∑ i : Fin (j + k), (digit i (y i)).val * b ^ i.val) % b ^ j :=
      (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    have hfirst := initial_digits_eq_of_sum_mod_eq hb
      (fun i => (digit i (x i)).isLt) (fun i => (digit i (y i)).isLt) hmod
    funext i
    refine Fin.addCases (fun u => ?_) (fun v => ?_) i
    · apply hinj (Fin.castAdd k u)
      apply Fin.ext
      exact hfirst (Fin.castAdd k u) u.isLt
    · exact congrFun hxy v
  simpa using hcard htail

theorem card_residue_fiber_mul_le {X : Type*} [Fintype X]
    {b j k : ℕ} (hb : 1 < b)
    (digit : Fin (j + k) → X → Fin b)
    (hinj : ∀ i, Function.Injective (digit i)) (r : ℕ) :
    (Finset.univ.filter (fun x : Fin (j + k) → X =>
      (∑ i : Fin (j + k), (digit i (x i)).val * b ^ i.val) % b ^ j = r)).card *
        Fintype.card X ^ j ≤ Fintype.card X ^ (j + k) := by
  classical
  calc
    _ ≤ Fintype.card X ^ k * Fintype.card X ^ j :=
      Nat.mul_le_mul_right _ (card_residue_fiber_le hb digit hinj r)
    _ = _ := by rw [← pow_add, Nat.add_comm k j]

theorem residue_fiber_fraction_le {X : Type*} [Fintype X]
    {b j k : ℕ} (hb : 1 < b) (hX : 0 < Fintype.card X)
    (digit : Fin (j + k) → X → Fin b)
    (hinj : ∀ i, Function.Injective (digit i)) (r : ℕ) :
    ((Finset.univ.filter (fun x : Fin (j + k) → X =>
      (∑ i : Fin (j + k), (digit i (x i)).val * b ^ i.val) % b ^ j = r)).card : ℝ) /
        (Fintype.card X : ℝ) ^ (j + k) ≤ 1 / (Fintype.card X : ℝ) ^ j := by
  classical
  have hX' : (0 : ℝ) < Fintype.card X := by exact_mod_cast hX
  apply (div_le_div_iff₀ (pow_pos hX' _) (pow_pos hX' _)).2
  simp only [one_mul]
  exact_mod_cast card_residue_fiber_mul_le hb digit hinj r

end Problem355.Digits

end OAI

-- OAI.Geometry.HeilbronnTriangle.DivisorMoment
namespace OAI


open scoped BigOperators

namespace Problem355.DivisorMoment

theorem weighted_power_moment_le_geom_sum
    {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (b : Ω → ℕ)
    (B ρ : ℝ) (k : ℕ)
    (hp : ∀ ω, 0 ≤ p ω) (hB : 0 ≤ B)
    (hb : ∀ ω, b ω ≤ k)
    (htail : ∀ j, j ≤ k →
      (∑ ω, if j ≤ b ω then p ω else 0) ≤ ρ ^ j) :
    (∑ ω, p ω * B ^ b ω) ≤
      ∑ j ∈ Finset.range (k + 1), (B * ρ) ^ j := by
  classical
  calc
    (∑ ω, p ω * B ^ b ω) ≤
        ∑ ω, p ω * (∑ j ∈ Finset.range (k + 1),
          if j ≤ b ω then B ^ j else 0) := by
      apply Finset.sum_le_sum
      intro ω _
      apply mul_le_mul_of_nonneg_left _ (hp ω)
      have hsingle := Finset.single_le_sum
        (s := Finset.range (k + 1))
        (f := fun j => if j ≤ b ω then B ^ j else 0)
        (fun j _ => by split_ifs <;> positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hb ω)))
      simpa using hsingle
    _ = ∑ j ∈ Finset.range (k + 1),
        B ^ j * (∑ ω, if j ≤ b ω then p ω else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro ω _
      split_ifs <;> simp [mul_comm]
    _ ≤ ∑ j ∈ Finset.range (k + 1), B ^ j * ρ ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left
        (htail j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
        (pow_nonneg hB j)
    _ = ∑ j ∈ Finset.range (k + 1), (B * ρ) ^ j := by
      simp_rw [mul_pow]

theorem weighted_power_moment_le_inv
    {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (b : Ω → ℕ)
    (B ρ : ℝ) (k : ℕ)
    (hp : ∀ ω, 0 ≤ p ω) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hb : ∀ ω, b ω ≤ k)
    (htail : ∀ j, j ≤ k →
      (∑ ω, if j ≤ b ω then p ω else 0) ≤ ρ ^ j)
    (hsmall : B * ρ < 1) :
    (∑ ω, p ω * B ^ b ω) ≤ 1 / (1 - B * ρ) := by
  apply (weighted_power_moment_le_geom_sum p b B ρ k hp hB hb htail).trans
  simpa using
    (geom_sum_Ico_le_of_lt_one (m := 0) (n := k + 1)
      (mul_nonneg hB hρ) hsmall)

theorem normalized_power_moment_le_inv
    {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (b : Ω → ℕ)
    (B ρ : ℝ) (k : ℕ)
    (hp : ∀ ω, 0 ≤ p ω) (hmass : ∑ ω, p ω = 1)
    (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hb : ∀ ω, b ω ≤ k)
    (htail : ∀ j, 1 ≤ j → j ≤ k →
      (∑ ω, if j ≤ b ω then p ω else 0) ≤ ρ ^ j)
    (hsmall : B * ρ < 1) :
    (∑ ω, p ω * B ^ b ω) ≤ 1 / (1 - B * ρ) := by
  apply weighted_power_moment_le_inv p b B ρ k hp hB hρ hb _ hsmall
  intro j hj
  rcases j with _ | j
  · simp [hmass]
  · exact htail (j + 1) (Nat.succ_le_succ (Nat.zero_le j)) hj

theorem normalized_power_moment_le_two
    {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (b : Ω → ℕ)
    (B ρ : ℝ) (k : ℕ)
    (hp : ∀ ω, 0 ≤ p ω) (hmass : ∑ ω, p ω = 1)
    (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hb : ∀ ω, b ω ≤ k)
    (htail : ∀ j, 1 ≤ j → j ≤ k →
      (∑ ω, if j ≤ b ω then p ω else 0) ≤ ρ ^ j)
    (hsmall : B * ρ ≤ 1 / 2) :
    (∑ ω, p ω * B ^ b ω) ≤ 2 := by
  have heta : B * ρ < 1 := lt_of_le_of_lt hsmall (by norm_num)
  apply (normalized_power_moment_le_inv p b B ρ k hp hmass hB hρ hb
    htail heta).trans
  apply (div_le_iff₀ (sub_pos.mpr heta)).mpr
  nlinarith

theorem exceptional_weighted_moment_le
    {Λ : Type*} [Fintype Λ] (q M : Λ → ℝ) (E : Λ → Prop)
    [DecidablePred E] (C δ : ℝ)
    (hq : ∀ ℓ, 0 ≤ q ℓ) (hC : 0 ≤ C) (hM : ∀ ℓ, M ℓ ≤ C)
    (hE : (∑ ℓ, if E ℓ then q ℓ else 0) ≤ δ) :
    (∑ ℓ, if E ℓ then q ℓ * M ℓ else 0) ≤ C * δ := by
  calc
    (∑ ℓ, if E ℓ then q ℓ * M ℓ else 0) ≤
        ∑ ℓ, if E ℓ then q ℓ * C else 0 := by
      apply Finset.sum_le_sum
      intro ℓ _
      split_ifs
      · exact mul_le_mul_of_nonneg_left (hM ℓ) (hq ℓ)
      · exact le_rfl
    _ = C * (∑ ℓ, if E ℓ then q ℓ else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ℓ _
      split_ifs <;> simp [mul_comm]
    _ ≤ C * δ := mul_le_mul_of_nonneg_left hE hC

theorem exceptional_divisor_moment_le
    {Λ Ω : Type*} [Fintype Λ] [Fintype Ω]
    (q : Λ → ℝ) (p : Λ → Ω → ℝ) (b : Λ → Ω → ℕ)
    (E : Λ → Prop) [DecidablePred E] (B ρ δ : ℝ) (k : ℕ)
    (hq : ∀ ℓ, 0 ≤ q ℓ) (hp : ∀ ℓ ω, 0 ≤ p ℓ ω)
    (hmass : ∀ ℓ, ∑ ω, p ℓ ω = 1)
    (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hb : ∀ ℓ ω, b ℓ ω ≤ k)
    (htail : ∀ ℓ j, 1 ≤ j → j ≤ k →
      (∑ ω, if j ≤ b ℓ ω then p ℓ ω else 0) ≤ ρ ^ j)
    (hsmall : B * ρ ≤ 1 / 2)
    (hE : (∑ ℓ, if E ℓ then q ℓ else 0) ≤ δ) :
    (∑ ℓ, if E ℓ then q ℓ * (∑ ω, p ℓ ω * B ^ b ℓ ω) else 0)
      ≤ 2 * δ := by
  apply exceptional_weighted_moment_le q
    (fun ℓ => ∑ ω, p ℓ ω * B ^ b ℓ ω) E 2 δ hq (by norm_num) _ hE
  intro ℓ
  exact normalized_power_moment_le_two (p ℓ) (b ℓ) B ρ k
    (hp ℓ) (hmass ℓ) hB hρ (hb ℓ) (htail ℓ) hsmall

end Problem355.DivisorMoment

end OAI

-- OAI.Geometry.HeilbronnTriangle.ConditionalDigits
namespace OAI


namespace Problem355.ConditionalDigits

open scoped BigOperators

theorem encoded_digits_injective {B j m : ℕ} (hB : 1 < B)
    (digit : Fin j → Fin m → ℕ)
    (hdigit : ∀ u a, digit u a < B)
    (hinj : ∀ u, Function.Injective (digit u)) :
    Function.Injective (fun a : Fin j → Fin m =>
      Nat.ofDigits B (List.ofFn (fun u => digit u (a u))) % B ^ j) := by
  intro a c hac
  have hlist := Digits.take_eq_of_ofDigits_mod_eq hB
    (A := List.ofFn (fun u => digit u (a u)))
    (B := List.ofFn (fun u => digit u (c u)))
    (by simp)
    (by simpa only [List.mem_ofFn] using fun x ⟨u, hu⟩ => hu ▸ hdigit u (a u))
    (by simpa only [List.mem_ofFn] using fun x ⟨u, hu⟩ => hu ▸ hdigit u (c u))
    hac
  have hfun : (fun u => digit u (a u)) = (fun u => digit u (c u)) :=
    by
      rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)] at hlist
      exact List.ofFn_injective hlist
  funext u
  exact hinj u (congrFun hfun u)

theorem card_prefix_event_le {α ι : Type*} [Fintype α] [Fintype ι]
    {B j m : ℕ} (hB : 1 < B)
    (digit : ι → Fin j → Fin m → ℕ)
    (hdigit : ∀ i u a, digit i u a < B)
    (hinj : ∀ i u, Function.Injective (digit i u))
    (target : α → ι → ℕ)
    (bad : Finset (α × (ι → Fin j → Fin m)))
    (hbad : ∀ z ∈ bad, ∀ i,
      Nat.ofDigits B (List.ofFn (fun u => digit i u (z.2 i u))) % B ^ j =
        target z.1 i) :
    bad.card ≤ Fintype.card α := by
  classical
  calc
    bad.card ≤ (Finset.univ : Finset α).card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro z hz
        exact Finset.mem_univ z.1
      · intro z hz z' hz' hzz'
        apply Prod.ext hzz'
        funext i
        apply encoded_digits_injective hB (digit i) (hdigit i) (hinj i)
        dsimp only
        rw [hbad z hz i, hbad z' hz' i, hzz']
    _ = Fintype.card α := Finset.card_univ

theorem prefix_probability_le {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι] [DecidableEq ι]
    {B j m : ℕ} (hB : 1 < B) (hm : 0 < m)
    (digit : ι → Fin j → Fin m → ℕ)
    (hdigit : ∀ i u a, digit i u a < B)
    (hinj : ∀ i u, Function.Injective (digit i u))
    (target : α → ι → ℕ)
    (bad : Finset (α × (ι → Fin j → Fin m)))
    (hbad : ∀ z ∈ bad, ∀ i,
      Nat.ofDigits B (List.ofFn (fun u => digit i u (z.2 i u))) % B ^ j =
        target z.1 i) :
    (bad.card : ℝ) / Fintype.card (α × (ι → Fin j → Fin m)) ≤
      (1 / (m : ℝ)) ^ (Fintype.card ι * j) := by
  have hcard := card_prefix_event_le hB digit hdigit hinj target bad hbad
  have hα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hden : (Fintype.card (α × (ι → Fin j → Fin m)) : ℝ) =
      (Fintype.card α : ℝ) * (m : ℝ) ^ (Fintype.card ι * j) := by
    simp [← pow_mul, Nat.mul_comm]
  rw [hden]
  calc
    (bad.card : ℝ) / ((Fintype.card α : ℝ) * (m : ℝ) ^ (Fintype.card ι * j)) ≤
        (Fintype.card α : ℝ) /
          ((Fintype.card α : ℝ) * (m : ℝ) ^ (Fintype.card ι * j)) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = (1 / (m : ℝ)) ^ (Fintype.card ι * j) := by
      rw [one_div_pow]
      field_simp

theorem card_residue_event_le {α ι X : Type*} [Fintype α] [Fintype ι] [Fintype X]
    {B j k : ℕ} (hB : 1 < B) (hj : j ≤ k)
    (digit : ι → Fin k → X → Fin B)
    (hinj : ∀ i u, Function.Injective (digit i u))
    (target : α → ι → ℕ)
    (bad : Finset (α × (ι → Fin k → X)))
    (hbad : ∀ z ∈ bad, ∀ i,
      (∑ u : Fin k, (digit i u (z.2 i u)).val * B ^ u.val) % B ^ j =
        target z.1 i) :
    bad.card ≤ Fintype.card α * Fintype.card X ^ (Fintype.card ι * (k - j)) := by
  classical
  let lift : Fin (k - j) → Fin k := fun u => ⟨j + u.val, by omega⟩
  let tail : (α × (ι → Fin k → X)) → (α × (ι → Fin (k - j) → X)) :=
    fun z => (z.1, fun i u => z.2 i (lift u))
  have hcard := Finset.card_le_card_of_injOn
    (s := bad) (t := Finset.univ) tail
    (by intro z hz; exact Finset.mem_univ _)
  have htail : Set.InjOn tail (bad : Set (α × (ι → Fin k → X))) := by
    intro z hz z' hz' hzz'
    have hfst : z.1 = z'.1 :=
      congrArg (fun y : α × (ι → Fin (k - j) → X) => y.1) hzz'
    have hsnd := congrArg (fun y : α × (ι → Fin (k - j) → X) => y.2) hzz'
    apply Prod.ext hfst
    funext i
    have hmod :
        (∑ u : Fin k, (digit i u (z.2 i u)).val * B ^ u.val) % B ^ j =
        (∑ u : Fin k, (digit i u (z'.2 i u)).val * B ^ u.val) % B ^ j := by
      rw [hbad z hz i, hbad z' hz' i, hfst]
    have hfirst := Digits.initial_digits_eq_of_sum_mod_eq hB
      (fun u => (digit i u (z.2 i u)).isLt)
      (fun u => (digit i u (z'.2 i u)).isLt) hmod
    funext u
    by_cases hu : u.val < j
    · apply hinj i u
      apply Fin.ext
      exact hfirst u hu
    · let v : Fin (k - j) := ⟨u.val - j, by omega⟩
      have hlift : lift v = u := by
        apply Fin.ext
        dsimp [lift, v]
        omega
      have hv := congrFun (congrFun hsnd i) v
      change z.2 i (lift v) = z'.2 i (lift v) at hv
      simpa only [hlift] using hv
  simpa [← pow_mul, Nat.mul_comm] using hcard htail

theorem residue_event_probability_le {α ι X : Type*}
    [Fintype α] [Nonempty α] [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
    {B j k : ℕ} (hB : 1 < B) (hj : j ≤ k)
    (digit : ι → Fin k → X → Fin B)
    (hinj : ∀ i u, Function.Injective (digit i u))
    (target : α → ι → ℕ)
    (bad : Finset (α × (ι → Fin k → X)))
    (hbad : ∀ z ∈ bad, ∀ i,
      (∑ u : Fin k, (digit i u (z.2 i u)).val * B ^ u.val) % B ^ j =
        target z.1 i) :
    (bad.card : ℝ) / Fintype.card (α × (ι → Fin k → X)) ≤
      1 / (Fintype.card X : ℝ) ^ (Fintype.card ι * j) := by
  have hcard := card_residue_event_le hB hj digit hinj target bad hbad
  have hα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hden : (Fintype.card (α × (ι → Fin k → X)) : ℝ) =
      (Fintype.card α : ℝ) * (Fintype.card X : ℝ) ^ (Fintype.card ι * k) := by
    simp [← pow_mul, Nat.mul_comm]
  rw [hden]
  apply (div_le_div_iff₀ (by positivity) (pow_pos hX _)).mpr
  simp only [one_mul]
  calc
    (bad.card : ℝ) * (Fintype.card X : ℝ) ^ (Fintype.card ι * j) ≤
        ((Fintype.card α : ℝ) *
          (Fintype.card X : ℝ) ^ (Fintype.card ι * (k - j))) *
            (Fintype.card X : ℝ) ^ (Fintype.card ι * j) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = (Fintype.card α : ℝ) * (Fintype.card X : ℝ) ^ (Fintype.card ι * k) := by
      rw [mul_assoc, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hj]

theorem unit_equation_event_probability_le {α ι X : Type*}
    [Fintype α] [Nonempty α] [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
    {B j k : ℕ} (hB : 1 < B) (hj : j ≤ k)
    (digit : ι → Fin k → X → Fin B)
    (hinj : ∀ i v, Function.Injective (digit i v))
    (pivot : α → (ZMod (B ^ j))ˣ) (rhs : α → ι → ZMod (B ^ j))
    (bad : Finset (α × (ι → Fin k → X)))
    (hbad : ∀ z ∈ bad, ∀ i,
      (pivot z.1 : ZMod (B ^ j)) *
        ((∑ v : Fin k, (digit i v (z.2 i v)).val * B ^ v.val : ℕ) : ZMod (B ^ j)) =
          rhs z.1 i) :
    (bad.card : ℝ) / Fintype.card (α × (ι → Fin k → X)) ≤
      1 / (Fintype.card X : ℝ) ^ (Fintype.card ι * j) := by
  apply residue_event_probability_le hB hj digit hinj
    (fun a i => ((↑((pivot a)⁻¹) : ZMod (B ^ j)) * rhs a i).val) bad
  intro z hz i
  have heq :
      ((∑ v : Fin k, (digit i v (z.2 i v)).val * B ^ v.val : ℕ) : ZMod (B ^ j)) =
        (↑((pivot z.1)⁻¹) : ZMod (B ^ j)) * rhs z.1 i := by
    calc
      _ = (↑((pivot z.1)⁻¹) : ZMod (B ^ j)) *
          ((pivot z.1 : ZMod (B ^ j)) *
            ((∑ v : Fin k, (digit i v (z.2 i v)).val * B ^ v.val : ℕ) : ZMod (B ^ j))) := by
        simp
      _ = _ := by rw [hbad z hz i]
  simpa only [ZMod.val_natCast] using congrArg ZMod.val heq

theorem conditional_divisor_moment_le_two {α ι X : Type*}
    [Fintype α] [Nonempty α] [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
    {B k : ℕ} (hB : 1 < B)
    (digit : ι → Fin k → X → Fin B)
    (hinj : ∀ i v, Function.Injective (digit i v))
    (b : (α × (ι → Fin k → X)) → ℕ) (hb : ∀ z, b z ≤ k)
    (hconstraints : ∀ j, 1 ≤ j → j ≤ k →
      ∃ pivot : α → (ZMod (B ^ j))ˣ, ∃ rhs : α → ι → ZMod (B ^ j),
        ∀ z, j ≤ b z → ∀ i,
          (pivot z.1 : ZMod (B ^ j)) *
            ((∑ v : Fin k, (digit i v (z.2 i v)).val * B ^ v.val : ℕ) : ZMod (B ^ j)) =
              rhs z.1 i)
    (hsmall : (B : ℝ) * (1 / (Fintype.card X : ℝ)) ^ Fintype.card ι ≤ 1 / 2) :
    (∑ z : α × (ι → Fin k → X),
      (1 / (Fintype.card (α × (ι → Fin k → X)) : ℝ)) * (B : ℝ) ^ b z) ≤ 2 := by
  classical
  have hcard : (0 : ℝ) < Fintype.card (α × (ι → Fin k → X)) := by
    exact_mod_cast Fintype.card_pos
  apply DivisorMoment.normalized_power_moment_le_two
    (fun _ : α × (ι → Fin k → X) => 1 / (Fintype.card (α × (ι → Fin k → X)) : ℝ))
    b (B : ℝ) ((1 / (Fintype.card X : ℝ)) ^ Fintype.card ι) k
  · intro z
    positivity
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel hcard.ne'
  · positivity
  · positivity
  · exact hb
  · intro j hjpos hj
    obtain ⟨pivot, rhs, hequations⟩ := hconstraints j hjpos hj
    let bad : Finset (α × (ι → Fin k → X)) := Finset.univ.filter (fun z => j ≤ b z)
    have hprob := unit_equation_event_probability_le hB hj digit hinj pivot rhs bad
      (by intro z hz; exact hequations z (Finset.mem_filter.mp hz).2)
    have hsum :
        (∑ z : α × (ι → Fin k → X),
          if j ≤ b z then 1 / (Fintype.card (α × (ι → Fin k → X)) : ℝ) else 0) =
        (bad.card : ℝ) / Fintype.card (α × (ι → Fin k → X)) := by
      rw [← Finset.sum_filter]
      simp [bad, div_eq_mul_inv]
    rw [hsum]
    simpa only [← pow_mul, one_div_pow] using hprob
  · exact hsmall

end Problem355.ConditionalDigits

end OAI

-- OAI.Geometry.HeilbronnTriangle.DigitUnits
namespace OAI


namespace Problem355.DigitUnits

open scoped BigOperators

def baseValue (B k : ℕ) (digit : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, digit i * B ^ i

lemma baseValue_succ (B k : ℕ) (digit : ℕ → ℕ) :
    baseValue B (k + 1) digit =
      digit 0 + B * baseValue B k (fun i => digit (i + 1)) := by
  unfold baseValue
  rw [Finset.sum_range_succ']
  simp only [pow_zero, mul_one, pow_succ, Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma baseValue_mod (B k : ℕ) (digit : ℕ → ℕ) (hk : 0 < k) :
    baseValue B k digit % B = digit 0 % B := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [baseValue_succ]
  simp

theorem baseValue_isUnit {B k : ℕ} (hB : B.Prime) (hk : 0 < k)
    (digit : ℕ → ℕ) (hzero : 0 < digit 0) (hsmall : digit 0 < B) :
    IsUnit (baseValue B k digit : ZMod (B ^ k)) := by
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow hB hk).2
  intro hdiv
  have hm := Nat.mod_eq_zero_of_dvd hdiv
  rw [baseValue_mod B k digit hk, Nat.mod_eq_of_lt hsmall] at hm
  omega

theorem baseValue_isUnit_of_digit_bounds {B k L : ℕ} (hB : B.Prime)
    (hk : 0 < k) (hLB : L < B) (digit : ℕ → ℕ)
    (hdigit : ∀ i < k, 1 ≤ digit i ∧ digit i ≤ L) :
    IsUnit (baseValue B k digit : ZMod (B ^ k)) := by
  exact baseValue_isUnit hB hk digit (hdigit 0 hk).1
    (lt_of_le_of_lt (hdigit 0 hk).2 hLB)

lemma count_mod_period {r a : ℕ} (ha : a < r) :
    Nat.count (fun n => n % r = a) r = 1 := by
  rw [Nat.count_eq_card_filter_range]
  have hset : (Finset.range r).filter (fun n => n % r = a) = {a} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hn, he⟩
      simpa [Nat.mod_eq_of_lt hn] using he
    · rintro rfl
      exact ⟨ha, Nat.mod_eq_of_lt ha⟩
  rw [hset]
  simp

lemma count_mod_mul {r a : ℕ} (ha : a < r) (m : ℕ) :
    Nat.count (fun n => n % r = a) (r * m) = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Nat.count_add, ih]
    simp only [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
    rw [count_mod_period ha]

theorem card_positive_residue_fiber {r a : ℕ} (ha : a < r) (m : ℕ) :
    ((Finset.Icc 1 (r * m)).filter (fun n => n % r = a)).card = m := by
  have hperiod : Function.Periodic (fun n : ℕ => n % r = a) (r * m) := by
    intro n
    simp [Nat.add_mod]
  have hinterval : Finset.Icc 1 (r * m) = Finset.Ico 1 (1 + r * m) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hinterval, Nat.filter_Ico_card_eq_of_periodic 1 (r * m)
    (fun n => n % r = a) hperiod, count_mod_mul ha]

theorem card_positive_residue_fiber_pow {r a : ℕ} (ha : a < r) :
    ((Finset.Icc 1 (r ^ 10)).filter (fun n => n % r = a)).card = r ^ 9 := by
  rw [show r ^ 10 = r * r ^ 9 by ring]
  exact card_positive_residue_fiber ha (r ^ 9)

theorem card_positive_zmod_fiber {r : ℕ} [NeZero r] (a : ZMod r) (m : ℕ) :
    ((Finset.Icc 1 (r * m)).filter (fun n : ℕ => (n : ZMod r) = a)).card = m := by
  have heq (n : ℕ) : (n : ZMod r) = a ↔ n % r = a.val := by
    constructor
    · intro h
      simpa using congrArg ZMod.val h
    · intro h
      apply ZMod.val_injective r
      simpa using h
  simp_rw [heq]
  exact card_positive_residue_fiber a.val_lt m

def digitFiber (r m : ℕ) (a : ZMod r) : Finset ℕ :=
  (Finset.Icc 1 (r * m)).filter (fun n : ℕ => (n : ZMod r) = a)

noncomputable def digitFiberEquiv {r : ℕ} [NeZero r] (a : ZMod r) (m : ℕ) :
    Fin m ≃ ↥(digitFiber r m a) :=
  (Fintype.equivFinOfCardEq (by
    exact (Fintype.card_coe (digitFiber r m a)).trans (card_positive_zmod_fiber a m))).symm

lemma digitFiberEquiv_bounds {r : ℕ} [NeZero r] (a : ZMod r) (m : ℕ) (i : Fin m) :
    1 ≤ (digitFiberEquiv a m i).val ∧ (digitFiberEquiv a m i).val ≤ r * m ∧
      ((digitFiberEquiv a m i).val : ZMod r) = a := by
  have h := (digitFiberEquiv a m i).property
  simpa only [digitFiber, Finset.mem_filter, Finset.mem_Icc, and_assoc] using h

end Problem355.DigitUnits

end OAI

-- OAI.Geometry.HeilbronnTriangle.ConditionalMatrix
namespace OAI


namespace Problem355.ConditionalMatrix

open scoped BigOperators

abbrev Header (X : Type*) (k : ℕ) :=
  (Fin 3 → Fin k → X) × (Fin 2 → Fin k → X)

abbrev Draw (X : Type*) (k : ℕ) :=
  Header X k × ((Fin 2 × Fin 2) → Fin k → X)

def picked {X : Type*} {k : ℕ} (z : Draw X k) (a c : Fin 3) (v : Fin k) : X :=
  Fin.cases (z.1.1 c v)
    (fun i => Fin.cases (z.1.2 i v) (fun l => z.2 (i, l) v) c) a

def drawEquiv {X : Type*} {k : ℕ} : Draw X k ≃ (Fin 3 → Fin 3 → Fin k → X) where
  toFun z := picked z
  invFun f := ((fun c v => f 0 c v, fun i v => f i.succ 0 v),
    fun i v => f i.1.succ i.2.succ v)
  left_inv z := by
    apply Prod.ext
    · apply Prod.ext <;> rfl
    · funext i v
      rfl
  right_inv f := by
    funext a c v
    refine Fin.cases ?_ (fun i => ?_) a
    · rfl
    · refine Fin.cases ?_ (fun l => ?_) c <;> rfl

def entryValue {X : Type*} {B k : ℕ}
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (z : Draw X k) (a c : Fin 3) : ℕ :=
  ∑ v : Fin k, (digit a c v (picked z a c v)).val * B ^ v.val

def residueMatrix {X : Type*} {B k : ℕ}
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (z : Draw X k) (j : ℕ) : Matrix (Fin 3) (Fin 3) (ZMod (B ^ j)) :=
  fun a c => (entryValue digit z a c : ZMod (B ^ j))

def arrayMatrix {X : Type*} {B k : ℕ}
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (f : Fin 3 → Fin 3 → Fin k → X) (j : ℕ) :
    Matrix (Fin 3) (Fin 3) (ZMod (B ^ j)) :=
  fun a c => ((∑ v : Fin k, (digit a c v (f a c v)).val * B ^ v.val : ℕ) : ZMod (B ^ j))

lemma residueMatrix_eq_arrayMatrix {X : Type*} {B k : ℕ}
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B) (z : Draw X k) (j : ℕ) :
    residueMatrix digit z j = arrayMatrix digit (drawEquiv z) j := rfl

theorem encoded_isUnit {B k j : ℕ} (hB : B.Prime) (hk : 0 < k) (hj : 0 < j)
    (d : Fin k → Fin B) (hpos : ∀ v, 0 < (d v).val) :
    IsUnit (((∑ v : Fin k, (d v).val * B ^ v.val : ℕ)) : ZMod (B ^ j)) := by
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow hB hj).mpr
  intro hdiv
  have hm := Nat.mod_eq_zero_of_dvd hdiv
  cases k with
  | zero => omega
  | succ k =>
    rw [← Digits.ofDigits_ofFn_eq_sum, Nat.ofDigits_mod_eq_head!, List.ofFn_succ] at hm
    have heq : (d 0).val % B = 0 := by simpa using hm
    rw [Nat.mod_eq_of_lt (d 0).isLt] at heq
    exact (Nat.ne_of_gt (hpos 0)) heq

theorem moment_le_two {X : Type*} [Fintype X] [Nonempty X]
    {B k : ℕ} (hB : B.Prime) (hk : 0 < k)
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (hinj : ∀ a c v, Function.Injective (digit a c v))
    (hpos : ∀ a c v x, 0 < (digit a c v x).val)
    (b : Draw X k → ℕ) (hb : ∀ z, b z ≤ k)
    (hminor : ∀ j, 1 ≤ j → j ≤ k → ∀ z, j ≤ b z →
      UnitPivot.MinorsVanish (residueMatrix digit z j))
    (hsmall : (B : ℝ) * (1 / (Fintype.card X : ℝ)) ^ 4 ≤ 1 / 2) :
    (∑ z : Draw X k, (1 / (Fintype.card (Draw X k) : ℝ)) * (B : ℝ) ^ b z) ≤ 2 := by
  classical
  apply ConditionalDigits.conditional_divisor_moment_le_two hB.one_lt
    (fun i v x => digit i.1.succ i.2.succ v x)
    (fun i v => hinj i.1.succ i.2.succ v) b hb
  · intro j hjpos hj
    let row : Header X k → Fin 3 → ℕ :=
      fun a c => ∑ v : Fin k, (digit 0 c v (a.1 c v)).val * B ^ v.val
    let col : Header X k → Fin 2 → ℕ :=
      fun a i => ∑ v : Fin k, (digit i.succ 0 v (a.2 i v)).val * B ^ v.val
    have hunit (a : Header X k) : IsUnit ((row a 0 : ℕ) : ZMod (B ^ j)) :=
      encoded_isUnit hB hk hjpos (fun v => digit 0 0 v (a.1 0 v))
        (fun v => hpos 0 0 v (a.1 0 v))
    let pivot : Header X k → (ZMod (B ^ j))ˣ := fun a => (hunit a).unit
    refine ⟨pivot, fun a i =>
      (col a i.1 : ZMod (B ^ j)) * (row a i.2.succ : ZMod (B ^ j)), ?_⟩
    intro z hz i
    have hpivot : (pivot z.1 : ZMod (B ^ j)) = (row z.1 0 : ZMod (B ^ j)) :=
      (hunit z.1).unit_spec
    rw [hpivot]
    have h := hminor j hjpos hj z hz 0 i.1.succ 0 i.2.succ
    change (row z.1 0 : ZMod (B ^ j)) *
        ((∑ v : Fin k, (digit i.1.succ i.2.succ v (z.2 i v)).val * B ^ v.val : ℕ) : ZMod (B ^ j)) =
      (row z.1 i.2.succ : ZMod (B ^ j)) * (col z.1 i.1 : ZMod (B ^ j)) at h
    exact h.trans (mul_comm _ _)
  · simpa using hsmall

theorem array_moment_le_two {X : Type*} [Fintype X] [Nonempty X]
    {B k : ℕ} (hB : B.Prime) (hk : 0 < k)
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (hinj : ∀ a c v, Function.Injective (digit a c v))
    (hpos : ∀ a c v x, 0 < (digit a c v x).val)
    (b : (Fin 3 → Fin 3 → Fin k → X) → ℕ) (hb : ∀ f, b f ≤ k)
    (hminor : ∀ j, 1 ≤ j → j ≤ k → ∀ f, j ≤ b f →
      UnitPivot.MinorsVanish (arrayMatrix digit f j))
    (hsmall : (B : ℝ) * (1 / (Fintype.card X : ℝ)) ^ 4 ≤ 1 / 2) :
    (∑ f : Fin 3 → Fin 3 → Fin k → X,
      (1 / (Fintype.card (Fin 3 → Fin 3 → Fin k → X) : ℝ)) * (B : ℝ) ^ b f) ≤ 2 := by
  have h := moment_le_two hB hk digit hinj hpos (fun z => b (drawEquiv z))
    (fun z => hb (drawEquiv z))
    (fun j hj hk z hz => hminor j hj hk (drawEquiv z) hz) hsmall
  have hcard := Fintype.card_congr (drawEquiv (X := X) (k := k))
  rw [hcard] at h
  have hsum := (drawEquiv (X := X) (k := k)).sum_comp
    (fun f => (1 / (Fintype.card (Fin 3 → Fin 3 → Fin k → X) : ℝ)) * (B : ℝ) ^ b f)
  rw [← hsum]
  exact h

noncomputable def prescribedDigit {r m B k : ℕ} [NeZero r] (hbound : r * m < B)
    (residue : Fin 3 → Fin 3 → Fin k → ZMod r)
    (a c : Fin 3) (v : Fin k) (x : Fin m) : Fin B :=
  ⟨(DigitUnits.digitFiberEquiv (residue a c v) m x).val,
    lt_of_le_of_lt (DigitUnits.digitFiberEquiv_bounds (residue a c v) m x).2.1 hbound⟩

lemma prescribedDigit_injective {r m B k : ℕ} [NeZero r] (hbound : r * m < B)
    (residue : Fin 3 → Fin 3 → Fin k → ZMod r) (a c : Fin 3) (v : Fin k) :
    Function.Injective (prescribedDigit hbound residue a c v) := by
  intro x y hxy
  apply (DigitUnits.digitFiberEquiv (residue a c v) m).injective
  apply Subtype.ext
  exact congrArg Fin.val hxy

lemma prescribedDigit_positive {r m B k : ℕ} [NeZero r] (hbound : r * m < B)
    (residue : Fin 3 → Fin 3 → Fin k → ZMod r) (a c : Fin 3) (v : Fin k) (x : Fin m) :
    0 < (prescribedDigit hbound residue a c v x).val :=
  (DigitUnits.digitFiberEquiv_bounds (residue a c v) m x).1

lemma prescribedDigit_residue {r m B k : ℕ} [NeZero r] (hbound : r * m < B)
    (residue : Fin 3 → Fin 3 → Fin k → ZMod r) (a c : Fin 3) (v : Fin k) (x : Fin m) :
    ((prescribedDigit hbound residue a c v x).val : ZMod r) = residue a c v :=
  (DigitUnits.digitFiberEquiv_bounds (residue a c v) m x).2.2

theorem prescribed_moment_le_two {r m B k : ℕ} [NeZero r] [NeZero m]
    (hB : B.Prime) (hk : 0 < k) (hbound : r * m < B)
    (residue : Fin 3 → Fin 3 → Fin k → ZMod r)
    (b : Draw (Fin m) k → ℕ) (hb : ∀ z, b z ≤ k)
    (hminor : ∀ j, 1 ≤ j → j ≤ k → ∀ z, j ≤ b z →
      UnitPivot.MinorsVanish (residueMatrix (prescribedDigit hbound residue) z j))
    (hsmall : (B : ℝ) * (1 / (m : ℝ)) ^ 4 ≤ 1 / 2) :
    (∑ z : Draw (Fin m) k, (1 / (Fintype.card (Draw (Fin m) k) : ℝ)) *
      (B : ℝ) ^ b z) ≤ 2 := by
  exact moment_le_two hB hk (prescribedDigit hbound residue)
    (prescribedDigit_injective hbound residue) (prescribedDigit_positive hbound residue)
    b hb hminor (by simpa using hsmall)

end Problem355.ConditionalMatrix

end OAI

-- OAI.Geometry.HeilbronnTriangle.DigitColumnLaw
namespace OAI


namespace Problem355.DigitColumnLaw

noncomputable section
open scoped BigOperators

abbrev Column (X : Type*) (k : ℕ) := Fin 3 → Fin k → X
abbrev Latent (Λ X : Type*) (k : ℕ) := Λ × Column X k
abbrev Array (X : Type*) (k : ℕ) := Fin 3 → Fin 3 → Fin k → X

def uniformWeight (α : Type*) [Fintype α] (_ : α) : ℝ := 1 / Fintype.card α

lemma uniformWeight_nonneg (α : Type*) [Fintype α] (a : α) :
    0 ≤ uniformWeight α a := by unfold uniformWeight; positivity

lemma sum_uniformWeight (α : Type*) [Fintype α] [Nonempty α] :
    ∑ a : α, uniformWeight α a = 1 := by
  have hcard : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  simp only [uniformWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_one_div_cancel hcard.ne'

lemma productWeight_uniform {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (s : ι → α) :
    ConditionalSamples.productWeight (uniformWeight α) s = uniformWeight (ι → α) s := by
  simp [ConditionalSamples.productWeight, uniformWeight]

def tripleEquiv {Λ X : Type*} {k : ℕ} :
    (Fin 3 → Latent Λ X k) ≃ ((Fin 3 → Λ) × Array X k) where
  toFun s := (fun c => (s c).1, fun a c v => (s c).2 a v)
  invFun t := fun c => (t.1 c, fun a v => t.2 a c v)
  left_inv s := by funext c; rfl
  right_inv t := by cases t; rfl

theorem expectation_triple {Λ X : Type*} [Fintype Λ] [Fintype X] {k : ℕ}
    (F : (Fin 3 → Λ) → Array X k → ℝ) :
    (∑ s : Fin 3 → Latent Λ X k,
      ConditionalSamples.productWeight (uniformWeight (Latent Λ X k)) s *
        F (tripleEquiv s).1 (tripleEquiv s).2) =
      ∑ labels : Fin 3 → Λ, uniformWeight (Fin 3 → Λ) labels *
        ∑ f : Array X k, uniformWeight (Array X k) f * F labels f := by
  simp_rw [productWeight_uniform]
  have hcard := Fintype.card_congr (tripleEquiv (Λ := Λ) (X := X) (k := k))
  have hsum := (tripleEquiv (Λ := Λ) (X := X) (k := k)).sum_comp
    (fun t => (1 / (Fintype.card (Fin 3 → Latent Λ X k) : ℝ)) * F t.1 t.2)
  change (∑ s : Fin 3 → Latent Λ X k,
    (1 / (Fintype.card (Fin 3 → Latent Λ X k) : ℝ)) *
      F (tripleEquiv s).1 (tripleEquiv s).2) = _
  rw [hsum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro labels _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [hcard]
  simp only [uniformWeight, Fintype.card_prod, Nat.cast_mul, one_div, mul_inv_rev]
  ring

theorem expectation_triple_le {Λ X : Type*} [Fintype Λ] [Nonempty Λ] [Fintype X] {k : ℕ}
    (F : (Fin 3 → Λ) → Array X k → ℝ) (M : ℝ)
    (hF : ∀ labels, (∑ f : Array X k, uniformWeight (Array X k) f * F labels f) ≤ M) :
    (∑ s : Fin 3 → Latent Λ X k,
      ConditionalSamples.productWeight (uniformWeight (Latent Λ X k)) s *
        F (tripleEquiv s).1 (tripleEquiv s).2) ≤ M := by
  rw [expectation_triple]
  calc
    _ ≤ ∑ labels : Fin 3 → Λ, uniformWeight (Fin 3 → Λ) labels * M := by
      apply Finset.sum_le_sum
      intro labels _
      exact mul_le_mul_of_nonneg_left (hF labels) (uniformWeight_nonneg _ labels)
    _ = M := by rw [← Finset.sum_mul, sum_uniformWeight, one_mul]

def residueColumn {Λ X : Type*} {B k : ℕ}
    (digit : Λ → Fin 3 → Fin k → X → Fin B)
    (x : Latent Λ X k) : Fin 3 → ZMod (B ^ k) :=
  fun a => ((∑ v : Fin k, (digit x.1 a v (x.2 a v)).val * B ^ v.val : ℕ) : ZMod (B ^ k))

theorem residueColumn_matrix {Λ X : Type*} {B k : ℕ}
    (digit : Λ → Fin 3 → Fin k → X → Fin B) (s : Fin 3 → Latent Λ X k) :
    (fun a c => residueColumn digit (s c) a) =
      ConditionalMatrix.arrayMatrix
        (fun a c v x => digit ((tripleEquiv s).1 c) a v x) (tripleEquiv s).2 k := rfl

end
end Problem355.DigitColumnLaw

end OAI

-- OAI.Geometry.HeilbronnTriangle.ConditionalSmith
namespace OAI


namespace Problem355.ConditionalMatrix

open scoped BigOperators

theorem arrayMatrix_map {X : Type*} {B k j : ℕ} (hjk : j ≤ k)
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (f : Fin 3 → Fin 3 → Fin k → X) :
    (arrayMatrix digit f k).map (ZMod.castHom (Nat.pow_dvd_pow B hjk) (ZMod (B ^ j))) =
      arrayMatrix digit f j := by
  ext a c
  simp only [Matrix.map_apply, arrayMatrix, map_natCast]

theorem array_moment_le_two_of_diagonal {X : Type*} [Fintype X] [Nonempty X]
    {B k : ℕ} (hB : B.Prime) (hk : 0 < k)
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (hinj : ∀ a c v, Function.Injective (digit a c v))
    (hpos : ∀ a c v x, 0 < (digit a c v x).val)
    (b e : (Fin 3 → Fin 3 → Fin k → X) → ℕ)
    (hbe : ∀ f, b f ≤ e f) (hek : ∀ f, e f ≤ k)
    (P Q : (Fin 3 → Fin 3 → Fin k → X) →
      Matrix.GeneralLinearGroup (Fin 3) (ZMod (B ^ k)))
    (hdiag : ∀ f, arrayMatrix digit f k =
      (P f : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))) *
        Matrix.diagonal ![1, ((B ^ b f : ℕ) : ZMod (B ^ k)),
          ((B ^ e f : ℕ) : ZMod (B ^ k))] *
      (Q f : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))))
    (hsmall : (B : ℝ) * (1 / (Fintype.card X : ℝ)) ^ 4 ≤ 1 / 2) :
    (∑ f : Fin 3 → Fin 3 → Fin k → X,
      (1 / (Fintype.card (Fin 3 → Fin 3 → Fin k → X) : ℝ)) * (B : ℝ) ^ b f) ≤ 2 := by
  apply array_moment_le_two hB hk digit hinj hpos b
    (fun f => (hbe f).trans (hek f)) _ hsmall
  intro j hjpos hj f hbf
  have h := (UnitPivot.minorsVanish_reduce_prime_power_iff hB (hbe f) hj
    (P f) (Q f) (arrayMatrix digit f k) (hdiag f)).mpr hbf
  simpa only [arrayMatrix_map hj] using h

theorem collision_moment_le_six_div {Λ X : Type*}
    [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] [Fintype X] [Nonempty X]
    {B k : ℕ} (hB : B.Prime) (hk : 0 < k)
    (digit : Λ → Λ → Λ → Fin 3 → Fin 3 → Fin k → X → Fin B)
    (hinj : ∀ a b c i l v, Function.Injective (digit a b c i l v))
    (hpos : ∀ a b c i l v x, 0 < (digit a b c i l v x).val)
    (val : Λ → Λ → Λ → (Fin 3 → Fin 3 → Fin k → X) → ℕ)
    (hval : ∀ a b c f, val a b c f ≤ k)
    (hminor : ∀ a b c j, 1 ≤ j → j ≤ k → ∀ f, j ≤ val a b c f →
      UnitPivot.MinorsVanish (arrayMatrix (digit a b c) f j))
    (hsmall : (B : ℝ) * (1 / (Fintype.card X : ℝ)) ^ 4 ≤ 1 / 2) :
    (∑ a : Λ, ∑ b : Λ, ∑ c : Λ, ∑ f : Fin 3 → Fin 3 → Fin k → X,
      (1 / (Fintype.card (Fin 3 → Fin 3 → Fin k → X) : ℝ)) *
        (if a = b ∨ a = c ∨ b = c then (B : ℝ) ^ val a b c f else 0)) /
          (Fintype.card Λ : ℝ) ^ 3 ≤ 6 / (Fintype.card Λ : ℝ) := by
  have h := Sampling.conditional_collision_moment_le
    (α := Λ) (Ω := Fin 3 → Fin 3 → Fin k → X)
    (fun _ _ _ _ => 1 / (Fintype.card (Fin 3 → Fin 3 → Fin k → X) : ℝ))
    (fun a b c f => (B : ℝ) ^ val a b c f) 2 (by norm_num)
    (fun a b c => array_moment_le_two hB hk (digit a b c) (hinj a b c)
      (hpos a b c) (val a b c) (hval a b c) (hminor a b c) hsmall)
  norm_num only [show (3 : ℝ) * 2 = 6 by norm_num] at h
  exact h

end Problem355.ConditionalMatrix

end OAI

-- OAI.Geometry.HeilbronnTriangle.SmithDigitMoment
namespace OAI


namespace Problem355.PrimePowerData

open scoped BigOperators

noncomputable def ofArray {X : Type*} {B k : ℕ}
    (hB : B.Prime) (hk : 0 < k)
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (hpos : ∀ a c v x, 0 < (digit a c v x).val)
    (f : Fin 3 → Fin 3 → Fin k → X) :
    PrimePowerData B k (ConditionalMatrix.arrayMatrix digit f k) :=
  ofUnit hB (ConditionalMatrix.encoded_isUnit hB hk hk
    (fun v => digit 0 0 v (f 0 0 v)) (fun v => hpos 0 0 v (f 0 0 v)))

theorem array_moment_le_two {X : Type*} [Fintype X] [Nonempty X]
    {B k : ℕ} (hB : B.Prime) (hk : 0 < k)
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (hinj : ∀ a c v, Function.Injective (digit a c v))
    (hpos : ∀ a c v x, 0 < (digit a c v x).val)
    (d : ∀ f : Fin 3 → Fin 3 → Fin k → X,
      PrimePowerData B k (ConditionalMatrix.arrayMatrix digit f k))
    (hsmall : (B : ℝ) * (1 / (Fintype.card X : ℝ)) ^ 4 ≤ 1 / 2) :
    (∑ f : Fin 3 → Fin 3 → Fin k → X,
      (1 / (Fintype.card (Fin 3 → Fin 3 → Fin k → X) : ℝ)) *
        (B : ℝ) ^ (d f).b) ≤ 2 := by
  exact ConditionalMatrix.array_moment_le_two_of_diagonal hB hk digit hinj hpos
    (fun f => (d f).b) (fun f => (d f).e) (fun f => (d f).b_le_e)
    (fun f => (d f).e_le_k) (fun f => (d f).left) (fun f => (d f).right)
    (fun f => (d f).diagonalization) hsmall

theorem chosen_array_moment_le_two {X : Type*} [Fintype X] [Nonempty X]
    {B k : ℕ} (hB : B.Prime) (hk : 0 < k)
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (hinj : ∀ a c v, Function.Injective (digit a c v))
    (hpos : ∀ a c v x, 0 < (digit a c v x).val)
    (hsmall : (B : ℝ) * (1 / (Fintype.card X : ℝ)) ^ 4 ≤ 1 / 2) :
    (∑ f : Fin 3 → Fin 3 → Fin k → X,
      (1 / (Fintype.card (Fin 3 → Fin 3 → Fin k → X) : ℝ)) *
        (B : ℝ) ^ (ofArray hB hk digit hpos f).b) ≤ 2 :=
  array_moment_le_two hB hk digit hinj hpos (ofArray hB hk digit hpos) hsmall

theorem collision_moment_le_six_div {Λ X : Type*}
    [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] [Fintype X] [Nonempty X]
    {B k : ℕ} (hB : B.Prime) (hk : 0 < k)
    (digit : Λ → Λ → Λ → Fin 3 → Fin 3 → Fin k → X → Fin B)
    (hinj : ∀ a b c i l v, Function.Injective (digit a b c i l v))
    (hpos : ∀ a b c i l v x, 0 < (digit a b c i l v x).val)
    (d : ∀ a b c : Λ, ∀ f : Fin 3 → Fin 3 → Fin k → X,
      PrimePowerData B k (ConditionalMatrix.arrayMatrix (digit a b c) f k))
    (hsmall : (B : ℝ) * (1 / (Fintype.card X : ℝ)) ^ 4 ≤ 1 / 2) :
    (∑ a : Λ, ∑ b : Λ, ∑ c : Λ, ∑ f : Fin 3 → Fin 3 → Fin k → X,
      (1 / (Fintype.card (Fin 3 → Fin 3 → Fin k → X) : ℝ)) *
        (if a = b ∨ a = c ∨ b = c then (B : ℝ) ^ (d a b c f).b else 0)) /
          (Fintype.card Λ : ℝ) ^ 3 ≤ 6 / (Fintype.card Λ : ℝ) := by
  apply ConditionalMatrix.collision_moment_le_six_div hB hk digit hinj hpos
    (fun a b c f => (d a b c f).b) (fun a b c f => (d a b c f).b_le_k) _ hsmall
  intro a b c j _ hj f hf
  have h := ((d a b c f).minors_vanish_iff hB hj).mpr hf
  rwa [ConditionalMatrix.arrayMatrix_map hj] at h

end Problem355.PrimePowerData

end OAI

-- OAI.Geometry.HeilbronnTriangle.MainDigitLaw
namespace OAI


noncomputable section

attribute [local irreducible] Problem355.heilbronnT Problem355.heilbronnM

namespace Problem355.MainDigitLaw

open Parameters FiniteFieldLabels
open scoped BigOperators

variable {r : ℕ} [Fact r.Prime]

abbrev Sample (r : ℕ) := Fin (r ^ 9)
abbrev Latent (r : ℕ) [Fact r.Prime] :=
  DigitColumnLaw.Latent (Label r) (Sample r) heilbronnK
abbrev Array (r : ℕ) := DigitColumnLaw.Array (Sample r) heilbronnK

variable (D : PrimeParameterData heilbronnK r)

omit [Fact r.Prime] in
lemma alphabet_bound : r * r ^ 9 < D.B := by
  convert D.alphabet_lt_base using 1
  ring

def digit (label : Label r) (a : Fin 3) (v : Fin heilbronnK)
    (x : Sample r) : Fin D.B :=
  ConditionalMatrix.prescribedDigit (alphabet_bound D)
    (fun i _ w => MainResidueSystem.finiteResidue r i w label) a 0 v x

lemma digit_injective (label : Label r) (a : Fin 3) (v : Fin heilbronnK) :
    Function.Injective (digit D label a v) :=
  ConditionalMatrix.prescribedDigit_injective (alphabet_bound D)
    (fun i _ w => MainResidueSystem.finiteResidue r i w label) a 0 v

lemma digit_positive (label : Label r) (a : Fin 3) (v : Fin heilbronnK)
    (x : Sample r) : 0 < (digit D label a v x).val :=
  ConditionalMatrix.prescribedDigit_positive (alphabet_bound D)
    (fun i _ w => MainResidueSystem.finiteResidue r i w label) a 0 v x

lemma digit_le (label : Label r) (a : Fin 3) (v : Fin heilbronnK)
    (x : Sample r) : (digit D label a v x).val ≤ r ^ 10 := by
  have hb := (DigitUnits.digitFiberEquiv_bounds
    (MainResidueSystem.finiteResidue r a v label) (r ^ 9) x).2.1
  change (digit D label a v x).val ≤ r * r ^ 9 at hb
  convert hb using 1
  ring

lemma digit_residue (label : Label r) (a : Fin 3) (v : Fin heilbronnK)
    (x : Sample r) :
    ((digit D label a v x).val : ZMod r) =
      MainResidueSystem.finiteResidue r a v label :=
  ConditionalMatrix.prescribedDigit_residue (alphabet_bound D)
    (fun i _ w => MainResidueSystem.finiteResidue r i w label) a 0 v x

def column (x : Latent r) : Fin 3 → ZMod (D.B ^ heilbronnK) :=
  @DigitColumnLaw.residueColumn (Label r) (Sample r) D.B heilbronnK (digit D) x

def arrayDigit (labels : Fin 3 → Label r) :
    Fin 3 → Fin 3 → Fin heilbronnK → Sample r → Fin D.B :=
  fun a c v x => digit D (labels c) a v x

def matrix (labels : Fin 3 → Label r) (f : Array r) :
    Matrix (Fin 3) (Fin 3) (ZMod (D.B ^ heilbronnK)) :=
  @ConditionalMatrix.arrayMatrix (Sample r) D.B heilbronnK
    (arrayDigit D labels) f heilbronnK

lemma column_matrix (s : Fin 3 → Latent r) :
    (fun a c => column D (s c) a) =
      matrix D (DigitColumnLaw.tripleEquiv s).1 (DigitColumnLaw.tripleEquiv s).2 := rfl

def smith (labels : Fin 3 → Label r) (f : Array r) :
    PrimePowerData D.B heilbronnK (matrix D labels f) :=
  PrimePowerData.ofArray (X := Sample r) (B := D.B) (k := heilbronnK)
    D.base_prime heilbronnK_pos (arrayDigit D labels)
    (fun a c v x => digit_positive D (labels c) a v x) f

omit [Fact r.Prime] in
lemma moment_parameter :
    (D.B : ℝ) * (1 / (Fintype.card (Sample r) : ℝ)) ^ 4 ≤ 1 / 2 := by
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast D.r_pos.ne'
  have hid : (r : ℝ) / (r : ℝ) ^ 10 = 1 / (r : ℝ) ^ 9 := by
    field_simp
  simpa only [Sample, Fintype.card_fin, Nat.cast_pow, hid] using D.digit_moment_bound

theorem conditional_moment (labels : Fin 3 → Label r) :
    (∑ f : Array r, DigitColumnLaw.uniformWeight (Array r) f *
      (D.B : ℝ) ^ (smith D labels f).b) ≤ 2 := by
  let : NeZero (r ^ 9) := ⟨pow_ne_zero _ D.r_pos.ne'⟩
  exact PrimePowerData.array_moment_le_two (X := Sample r) (B := D.B) (k := heilbronnK)
    D.base_prime heilbronnK_pos
    (arrayDigit D labels) (fun a c v => digit_injective D (labels c) a v)
    (fun a c v x => digit_positive D (labels c) a v x)
    (smith D labels) (moment_parameter D)

theorem triple_moment [Fintype (Label r)] :
    (∑ s : Fin 3 → Latent r,
      ConditionalSamples.productWeight (DigitColumnLaw.uniformWeight (Latent r)) s *
        (D.B : ℝ) ^ (smith D (DigitColumnLaw.tripleEquiv s).1
          (DigitColumnLaw.tripleEquiv s).2).b) ≤ 2 :=
  DigitColumnLaw.expectation_triple_le _ 2 (conditional_moment D)

end Problem355.MainDigitLaw

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.GcdPairCount
namespace OAI


namespace Problem355.GcdPairCount

open Finset

lemma sum_dvd_indicator (M d c : ℕ) :
    (∑ s ∈ Ioc 0 M, if d ∣ s then c else 0) = (M / d) * c := by
  rw [← Finset.sum_filter]
  simp [Nat.Ioc_filter_dvd_card_eq_div]

lemma common_divisor_square_sum (M d : ℕ) :
    (∑ s ∈ Ioc 0 M, ∑ t ∈ Ioc 0 M,
      if d ∣ s ∧ d ∣ t then d ^ 2 else 0) = (d * (M / d)) ^ 2 := by
  simp_rw [ite_and]
  simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp_rw [sum_dvd_indicator]
  ring

theorem sum_gcd_sq_le_cube (M : ℕ) :
    (∑ s ∈ Ioc 0 M, ∑ t ∈ Ioc 0 M, (Nat.gcd s t) ^ 2) ≤ M ^ 3 := by
  have hpoint (s : ℕ) (hs : s ∈ Ioc 0 M) (t : ℕ) (ht : t ∈ Ioc 0 M) :
      (Nat.gcd s t) ^ 2 ≤ ∑ d ∈ Ioc 0 M,
        if d ∣ s ∧ d ∣ t then d ^ 2 else 0 := by
    have hs' := Finset.mem_Ioc.mp hs
    have hg : Nat.gcd s t ∈ Ioc 0 M := by
      exact Finset.mem_Ioc.mpr ⟨Nat.gcd_pos_of_pos_left t hs'.1,
        (Nat.gcd_le_left t hs'.1).trans hs'.2⟩
    have h := Finset.single_le_sum
      (f := fun d => if d ∣ s ∧ d ∣ t then d ^ 2 else 0)
      (fun _ _ => Nat.zero_le _) hg
    simpa [Nat.gcd_dvd_left, Nat.gcd_dvd_right] using h
  calc
    (∑ s ∈ Ioc 0 M, ∑ t ∈ Ioc 0 M, (Nat.gcd s t) ^ 2)
        ≤ ∑ s ∈ Ioc 0 M, ∑ t ∈ Ioc 0 M, ∑ d ∈ Ioc 0 M,
            if d ∣ s ∧ d ∣ t then d ^ 2 else 0 := by
      exact Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => hpoint s hs t ht
    _ = ∑ s ∈ Ioc 0 M, ∑ d ∈ Ioc 0 M, ∑ t ∈ Ioc 0 M,
          if d ∣ s ∧ d ∣ t then d ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      exact Finset.sum_comm
    _ = ∑ d ∈ Ioc 0 M, ∑ s ∈ Ioc 0 M, ∑ t ∈ Ioc 0 M,
          if d ∣ s ∧ d ∣ t then d ^ 2 else 0 := Finset.sum_comm
    _ = ∑ d ∈ Ioc 0 M, (d * (M / d)) ^ 2 := by
      exact Finset.sum_congr rfl fun d hd => common_divisor_square_sum M d
    _ ≤ ∑ d ∈ Ioc 0 M, M ^ 2 := by
      apply Finset.sum_le_sum
      intro d hd
      exact Nat.pow_le_pow_left (Nat.mul_div_le M d) 2
    _ = M ^ 3 := by simp [pow_succ, Nat.mul_comm]

end Problem355.GcdPairCount

end OAI

-- OAI.Geometry.HeilbronnTriangle.ProportionalPairs
namespace OAI


open Finset

noncomputable section

namespace Problem355.ProportionalPairs

theorem proportional_parameter (a b x y : ℕ) (ha : 0 < a) (_hb : 0 < b)
    (hx : x < a) (hxy : a * y = b * x) :
    ∃ k < Nat.gcd a b,
      x = (a / Nat.gcd a b) * k ∧ y = (b / Nat.gcd a b) * k := by
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hag : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hbg : g * (b / g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hap : 0 < a / g := by nlinarith
  have hxy' : (a / g) * y = (b / g) * x := by
    apply Nat.mul_left_cancel hg
    simpa only [← mul_assoc, hag, hbg] using hxy
  have hd : a / g ∣ x :=
    (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
      ⟨y, hxy'.symm⟩
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, ?_, hk, ?_⟩
  · nlinarith
  · apply Nat.mul_left_cancel hap
    rw [hxy', hk]
    ring

theorem card_coordinate_pairs_le_gcd (N a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hNa : N ≤ a) :
    ((range N ×ˢ range N).filter fun p : ℕ × ℕ => a * p.2 = b * p.1).card ≤
      Nat.gcd a b := by
  let S := (range N ×ˢ range N).filter fun p : ℕ × ℕ => a * p.2 = b * p.1
  let g := Nat.gcd a b
  let f : ℕ × ℕ → ℕ := fun p => p.1 / (a / g)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hag : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hap : 0 < a / g := by nlinarith
  have hparam (p : ℕ × ℕ) (hp : p ∈ S) :
      ∃ k < g, p.1 = (a / g) * k ∧ p.2 = (b / g) * k := by
    have hp' := mem_filter.mp hp
    have hxp := mem_range.mp (mem_product.mp hp'.1).1
    exact proportional_parameter a b p.1 p.2 ha hb (lt_of_lt_of_le hxp hNa) hp'.2
  have hf (p : ℕ × ℕ) (hp : p ∈ S) : f p < g := by
    obtain ⟨k, hk, hx, hy⟩ := hparam p hp
    simpa only [f, hx, Nat.mul_div_right _ hap] using hk
  have hinj : Set.InjOn f ↑S := by
    intro p hp q hq hpq
    obtain ⟨k, hk, hx, hy⟩ := hparam p hp
    obtain ⟨l, hl, qx, qy⟩ := hparam q hq
    have hkl : k = l := by
      simpa only [f, hx, qx, Nat.mul_div_right _ hap] using hpq
    apply Prod.ext <;> simp_all
  simpa only [card_range] using
    (Finset.card_le_card_of_injOn f (fun p hp => mem_range.mpr (hf p hp)) hinj)

theorem sum_gcd_sq_le_cube_of_subset (M : ℕ) (H : Finset ℕ)
    (hH : H ⊆ Ico 1 (M + 1)) :
    (∑ a ∈ H, ∑ b ∈ H, Nat.gcd a b ^ 2) ≤ M ^ 3 := by
  calc
    _ ≤ ∑ a ∈ H, ∑ b ∈ Ico 1 (M + 1), Nat.gcd a b ^ 2 := by
      exact sum_le_sum fun a _ => sum_le_sum_of_subset hH
    _ ≤ ∑ a ∈ Ico 1 (M + 1), ∑ b ∈ Ico 1 (M + 1), Nat.gcd a b ^ 2 :=
      sum_le_sum_of_subset hH
    _ ≤ M ^ 3 := by
      have heq : Ico 1 (M + 1) = Ioc 0 M := by
        ext a
        simp only [mem_Ico, mem_Ioc]
        omega
      rw [heq]
      exact GcdPairCount.sum_gcd_sq_le_cube M

def coordinatePairs (N a b : ℕ) : Finset (ℕ × ℕ) :=
  (range N ×ˢ range N).filter fun p => a * p.2 = b * p.1

def proportionalPairParameters (N : ℕ) : Finset (Σ _a : ℕ, Σ _b : ℕ, (ℕ × ℕ) × (ℕ × ℕ)) :=
  (Ico N (2 * N)).sigma fun a =>
    (Ico N (2 * N)).sigma fun b => coordinatePairs N a b ×ˢ coordinatePairs N a b

theorem card_proportionalPairParameters_le (N : ℕ) (hN : 0 < N) :
    (proportionalPairParameters N).card ≤ 8 * N ^ 3 := by
  have hH : Ico N (2 * N) ⊆ Ico 1 (2 * N + 1) := by
    intro a ha
    simp only [mem_Ico] at ha ⊢
    omega
  calc
    _ = ∑ a ∈ Ico N (2 * N), ∑ b ∈ Ico N (2 * N),
        (coordinatePairs N a b).card ^ 2 := by
      simp only [proportionalPairParameters, card_sigma, card_product, pow_two]
    _ ≤ ∑ a ∈ Ico N (2 * N), ∑ b ∈ Ico N (2 * N), Nat.gcd a b ^ 2 := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b hb
      apply Nat.pow_le_pow_left
      exact card_coordinate_pairs_le_gcd N a b
        (lt_of_lt_of_le hN (mem_Ico.mp ha).1)
        (lt_of_lt_of_le hN (mem_Ico.mp hb).1) (mem_Ico.mp ha).1
    _ ≤ (2 * N) ^ 3 := sum_gcd_sq_le_cube_of_subset (2 * N) _ hH
    _ = 8 * N ^ 3 := by ring

abbrev NatColumn := (ℕ × ℕ) × ℕ

def columnBox (N : ℕ) : Finset NatColumn :=
  (range N ×ˢ range N) ×ˢ Ico N (2 * N)

def Proportional (u v : NatColumn) : Prop :=
  u.2 * v.1.1 = v.2 * u.1.1 ∧ u.2 * v.1.2 = v.2 * u.1.2

instance (u v : NatColumn) : Decidable (Proportional u v) :=
  inferInstanceAs (Decidable (_ ∧ _))

def proportionalPairs (N : ℕ) : Finset (NatColumn × NatColumn) :=
  (columnBox N ×ˢ columnBox N).filter fun p => Proportional p.1 p.2

theorem card_proportionalPairs_le (N : ℕ) (hN : 0 < N) :
    (proportionalPairs N).card ≤ 8 * N ^ 3 := by
  let f : NatColumn × NatColumn → Σ _a : ℕ, Σ _b : ℕ, (ℕ × ℕ) × (ℕ × ℕ) :=
    fun p => ⟨p.1.2, p.2.2, (p.1.1.1, p.2.1.1), (p.1.1.2, p.2.1.2)⟩
  have hf : Set.MapsTo f ↑(proportionalPairs N) ↑(proportionalPairParameters N) := by
    intro p hp
    change p ∈ proportionalPairs N at hp
    change f p ∈ proportionalPairParameters N
    have hfilter := Finset.mem_filter.mp hp
    have hpairs := Finset.mem_product.mp hfilter.1
    have hleft := Finset.mem_product.mp hpairs.1
    have hright := Finset.mem_product.mp hpairs.2
    have hleftCoords := Finset.mem_product.mp hleft.1
    have hrightCoords := Finset.mem_product.mp hright.1
    simp only [f, proportionalPairParameters, mem_sigma, mem_product,
      coordinatePairs, mem_filter]
    exact ⟨hleft.2, hright.2,
      ⟨⟨hleftCoords.1, hrightCoords.1⟩, hfilter.2.1⟩,
      ⟨⟨hleftCoords.2, hrightCoords.2⟩, hfilter.2.2⟩⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟨⟨px, py⟩, pz⟩, ⟨⟨qx, qy⟩, qz⟩⟩
      ⟨⟨⟨rx, ry⟩, rz⟩, ⟨⟨sx, sy⟩, sz⟩⟩ h
    simp only [f, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at h ⊢
    tauto
  exact (card_le_card_of_injOn f hf hinj.injOn).trans
    (card_proportionalPairParameters_le N hN)

def project (u : NatColumn) : ℝ × ℝ :=
  ((u.1.1 : ℝ) / u.2, (u.1.2 : ℝ) / u.2)

theorem project_eq_iff_proportional (u v : NatColumn) (hu : 0 < u.2) (hv : 0 < v.2) :
    project u = project v ↔ Proportional u v := by
  have hu' : (u.2 : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  have hv' : (v.2 : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  simp only [project, Prod.mk.injEq, div_eq_div_iff hu' hv', Proportional]
  constructor
  · rintro ⟨hx, hy⟩
    norm_cast at hx hy
    constructor <;> nlinarith
  · rintro ⟨hx, hy⟩
    constructor
    · exact_mod_cast (show u.1.1 * v.2 = v.1.1 * u.2 by nlinarith)
    · exact_mod_cast (show u.1.2 * v.2 = v.1.2 * u.2 by nlinarith)

theorem card_equal_projection_pairs_le (N : ℕ) (hN : 0 < N) :
    ((columnBox N ×ˢ columnBox N).filter fun p => project p.1 = project p.2).card ≤
      8 * N ^ 3 := by
  classical
  have heq : ((columnBox N ×ˢ columnBox N).filter fun p => project p.1 = project p.2) =
      proportionalPairs N := by
    ext p
    simp only [mem_filter, proportionalPairs]
    constructor
    · rintro ⟨hp, he⟩
      have hp' := mem_product.mp hp
      have hu := (mem_product.mp hp'.1).2
      have hv := (mem_product.mp hp'.2).2
      exact ⟨hp, (project_eq_iff_proportional _ _
        (lt_of_lt_of_le hN (mem_Ico.mp hu).1)
        (lt_of_lt_of_le hN (mem_Ico.mp hv).1)).mp he⟩
    · rintro ⟨hp, he⟩
      have hp' := mem_product.mp hp
      have hu := (mem_product.mp hp'.1).2
      have hv := (mem_product.mp hp'.2).2
      exact ⟨hp, (project_eq_iff_proportional _ _
        (lt_of_lt_of_le hN (mem_Ico.mp hu).1)
        (lt_of_lt_of_le hN (mem_Ico.mp hv).1)).mpr he⟩
  rw [heq]
  exact card_proportionalPairs_le N hN

theorem card_equal_projection_pairs_le_of_subset (N : ℕ) (hN : 0 < N)
    (U V : Finset NatColumn) (hU : U ⊆ columnBox N) (hV : V ⊆ columnBox N) :
    ((U ×ˢ V).filter fun p => project p.1 = project p.2).card ≤ 8 * N ^ 3 := by
  classical
  exact (card_le_card (filter_subset_filter _ (product_subset_product hU hV))).trans
    (card_equal_projection_pairs_le N hN)

theorem uniform_collision_fraction_le (N Q L : ℕ) (hQ : 0 < Q) (hL : 0 < L)
    (hN : N = Q * L) (U V : Finset NatColumn)
    (hU : U ⊆ columnBox N) (hV : V ⊆ columnBox N)
    (hUc : U.card = L ^ 3) (hVc : V.card = L ^ 3) :
    (((U ×ˢ V).filter fun p => project p.1 = project p.2).card : ℝ) /
        ((U.card : ℝ) * (V.card : ℝ)) ≤ 8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
  classical
  have hNpos : 0 < N := by rw [hN]; positivity
  have hcount : (((U ×ˢ V).filter fun p => project p.1 = project p.2).card : ℝ) ≤
      8 * (N : ℝ) ^ 3 := by
    exact_mod_cast card_equal_projection_pairs_le_of_subset N hNpos U V hU hV
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [hUc, hVc]
  push_cast
  calc
    _ ≤ (8 * (N : ℝ) ^ 3) / ((L : ℝ) ^ 3 * (L : ℝ) ^ 3) :=
      div_le_div_of_nonneg_right hcount (by positivity)
    _ = 8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
      rw [hN]
      push_cast
      field_simp

end Problem355.ProportionalPairs

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.LiftCollisions
namespace OAI


open Finset

noncomputable section

namespace Problem355.LiftCollisions

abbrev Column := Fin 3 → ℤ

def InBox (N : ℕ) (u : Column) : Prop :=
  0 ≤ u 0 ∧ u 0 < N ∧ 0 ≤ u 1 ∧ u 1 < N ∧ (N : ℤ) ≤ u 2 ∧ u 2 < 2 * N

def natColumn (u : Column) : ProportionalPairs.NatColumn :=
  (((u 0).toNat, (u 1).toNat), (u 2).toNat)

def intColumn (u : ProportionalPairs.NatColumn) : Column :=
  ![(u.1.1 : ℤ), (u.1.2 : ℤ), (u.2 : ℤ)]

lemma nonneg_of_inBox {N : ℕ} {u : Column} (hu : InBox N u) : ∀ i, 0 ≤ u i := by
  intro i
  fin_cases i <;> dsimp <;> simp only [InBox] at hu <;> omega

lemma intColumn_natColumn {u : Column} (hu : ∀ i, 0 ≤ u i) :
    intColumn (natColumn u) = u := by
  funext i
  fin_cases i <;> simp [intColumn, natColumn, Int.toNat_of_nonneg (hu _)]

lemma natColumn_mem_box {N : ℕ} {u : Column} (hu : InBox N u) :
    natColumn u ∈ ProportionalPairs.columnBox N := by
  simp only [natColumn, ProportionalPairs.columnBox, mem_product, mem_range, mem_Ico]
  simp only [InBox] at hu
  omega

def project (u : Column) : ℝ × ℝ :=
  ((u 0 : ℝ) / (u 2 : ℝ), (u 1 : ℝ) / (u 2 : ℝ))

lemma project_intColumn (u : ProportionalPairs.NatColumn) :
    project (intColumn u) = ProportionalPairs.project u := by
  simp [project, intColumn, ProportionalPairs.project]

lemma project_natColumn {u : Column} (hu : ∀ i, 0 ≤ u i) :
    ProportionalPairs.project (natColumn u) = project u := by
  rw [← project_intColumn, intColumn_natColumn hu]

theorem card_equal_projection_pairs_le (N : ℕ) (hN : 0 < N)
    (U V : Finset Column) (hU : ∀ u ∈ U, InBox N u) (hV : ∀ v ∈ V, InBox N v) :
    ((U ×ˢ V).filter fun p => project p.1 = project p.2).card ≤ 8 * N ^ 3 := by
  classical
  let f : Column × Column → ProportionalPairs.NatColumn × ProportionalPairs.NatColumn :=
    fun p => (natColumn p.1, natColumn p.2)
  let T := ((ProportionalPairs.columnBox N ×ˢ ProportionalPairs.columnBox N).filter
    fun p => ProportionalPairs.project p.1 = ProportionalPairs.project p.2)
  let S := ((U ×ˢ V).filter fun p => project p.1 = project p.2)
  have hf : Set.MapsTo f ↑S ↑T := by
    intro p hp
    change p ∈ S at hp
    change f p ∈ T
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    obtain ⟨hu, hv⟩ := mem_product.mp hp
    have hbu := hU p.1 hu
    have hbv := hV p.2 hv
    exact mem_filter.mpr ⟨mem_product.mpr ⟨natColumn_mem_box hbu, natColumn_mem_box hbv⟩,
      by simpa only [f, project_natColumn (nonneg_of_inBox hbu),
        project_natColumn (nonneg_of_inBox hbv)] using he⟩
  have hi : Set.InjOn f ↑S := by
    intro p hp q hq hpq
    change p ∈ S at hp
    change q ∈ S at hq
    have hp' := mem_product.mp (mem_filter.mp hp).1
    have hq' := mem_product.mp (mem_filter.mp hq).1
    have h1 := congrArg (fun z => intColumn z.1) hpq
    have h2 := congrArg (fun z => intColumn z.2) hpq
    simp only [f, intColumn_natColumn (nonneg_of_inBox (hU _ hp'.1)),
      intColumn_natColumn (nonneg_of_inBox (hU _ hq'.1))] at h1
    simp only [f, intColumn_natColumn (nonneg_of_inBox (hV _ hp'.2)),
      intColumn_natColumn (nonneg_of_inBox (hV _ hq'.2))] at h2
    exact Prod.ext h1 h2
  exact (card_le_card_of_injOn f hf hi).trans
    (ProportionalPairs.card_equal_projection_pairs_le N hN)

theorem uniform_collision_fraction_le (N Q L : ℕ) (hQ : 0 < Q) (hL : 0 < L)
    (hN : N = Q * L) (U V : Finset Column)
    (hU : ∀ u ∈ U, InBox N u) (hV : ∀ v ∈ V, InBox N v)
    (hUc : U.card = L ^ 3) (hVc : V.card = L ^ 3) :
    (((U ×ˢ V).filter fun p => project p.1 = project p.2).card : ℝ) /
        ((U.card : ℝ) * (V.card : ℝ)) ≤ 8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
  classical
  have hNpos : 0 < N := by rw [hN]; positivity
  have hcount : (((U ×ˢ V).filter fun p => project p.1 = project p.2).card : ℝ) ≤
      8 * (N : ℝ) ^ 3 := by
    exact_mod_cast card_equal_projection_pairs_le N hNpos U V hU hV
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [hUc, hVc]
  push_cast
  calc
    _ ≤ (8 * (N : ℝ) ^ 3) / ((L : ℝ) ^ 3 * (L : ℝ) ^ 3) :=
      div_le_div_of_nonneg_right hcount (by positivity)
    _ = 8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
      rw [hN]
      push_cast
      field_simp

def samplingShift (N : ℕ) : Fin 3 → ℤ := ![0, 0, (N : ℤ)]

def lifts (h q L : ℕ) (a b : Fin 3 → ℕ) : Finset Column :=
  CRT.integerColumnLifts h q L 3 a b (samplingShift (L * (h * q)))

lemma lifts_inBox (h q L : ℕ) (a b : Fin 3 → ℕ) (u : Column)
    (hu : u ∈ lifts h q L a b) : InBox (L * (h * q)) u := by
  have hv := (CRT.mem_integerColumnLifts_iff h q L 3 a b
    (samplingShift (L * (h * q))) u).mp hu
  have h0 := (hv 0).1
  have h1 := (hv 1).1
  have h2 := (hv 2).1
  simp [samplingShift] at h0 h1 h2
  dsimp [InBox]
  omega

lemma card_lifts (h q L : ℕ) (hh : 0 < h) (hq : 0 < q) (hc : h.Coprime q)
    (a b : Fin 3 → ℕ) (ha : ∀ i, a i < h) (hb : ∀ i, b i < q) :
    (lifts h q L a b).card = L ^ 3 := by
  apply CRT.card_integerColumnLifts h q L 3 hh hq hc a b ha hb
  · intro i
    fin_cases i <;> simp [samplingShift, Int.mul_emod]
  · intro i
    fin_cases i <;> simp [samplingShift, Int.mul_emod]

theorem crt_uniform_collision_fraction_le (h q L : ℕ)
    (hh : 0 < h) (hq : 0 < q) (hL : 0 < L) (hc : h.Coprime q)
    (a₁ b₁ a₂ b₂ : Fin 3 → ℕ)
    (ha₁ : ∀ i, a₁ i < h) (hb₁ : ∀ i, b₁ i < q)
    (ha₂ : ∀ i, a₂ i < h) (hb₂ : ∀ i, b₂ i < q) :
    (((lifts h q L a₁ b₁ ×ˢ lifts h q L a₂ b₂).filter
      fun p => project p.1 = project p.2).card : ℝ) /
        (((lifts h q L a₁ b₁).card : ℝ) * ((lifts h q L a₂ b₂).card : ℝ)) ≤
      8 * ((h * q : ℕ) : ℝ) ^ 6 / ((L * (h * q) : ℕ) : ℝ) ^ 3 := by
  apply uniform_collision_fraction_le _ (h * q) L (Nat.mul_pos hh hq) hL (Nat.mul_comm _ _)
  · exact lifts_inBox h q L a₁ b₁
  · exact lifts_inBox h q L a₂ b₂
  · exact card_lifts h q L hh hq hc a₁ b₁ ha₁ hb₁
  · exact card_lifts h q L hh hq hc a₂ b₂ ha₂ hb₂

end Problem355.LiftCollisions

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.IntegerSamplingPairs
namespace OAI


noncomputable section

open scoped BigOperators

namespace Problem355.IntegerSamplingPairs

open LiftCollisions

def collisionMass {X : Type*} [Fintype X] (col : X → Column)
    (p q : X → ℝ) : ℝ := by
  classical
  exact ∑ x, ∑ y, if project (col x) = project (col y) then p x * q y else 0

theorem collisionMass_le {X : Type*} [Fintype X]
    (col : X → Column) (hcol : Function.Injective col)
    (N Q L : ℕ) (hQ : 0 < Q) (hL : 0 < L) (hN : N = Q * L)
    (hbox : ∀ x, InBox N (col x)) (p q : X → ℝ)
    (hq0 : ∀ x, 0 ≤ q x)
    (hp : ∀ x, p x ≤ 1 / (L : ℝ) ^ 3)
    (hq : ∀ x, q x ≤ 1 / (L : ℝ) ^ 3) :
    collisionMass col p q ≤ 8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
  classical
  let U := Finset.univ.image col
  let S : Finset (X × X) := Finset.univ.filter
    (fun z => project (col z.1) = project (col z.2))
  let T := (U ×ˢ U).filter (fun z => project z.1 = project z.2)
  let f : X × X → Column × Column := fun z => (col z.1, col z.2)
  have hf : Set.MapsTo f ↑S ↑T := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨z.1, Finset.mem_univ _, rfl⟩,
       Finset.mem_image.mpr ⟨z.2, Finset.mem_univ _, rfl⟩⟩,
      (Finset.mem_filter.mp hz).2⟩
  have hi : Set.InjOn f ↑S := by
    intro a ha b hb hab
    exact Prod.ext (hcol (congrArg Prod.fst hab)) (hcol (congrArg Prod.snd hab))
  have hU : ∀ u ∈ U, InBox N u := by
    intro u hu
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
    exact hbox x
  have hNpos : 0 < N := by rw [hN]; positivity
  have hcount : (S.card : ℝ) ≤ 8 * (N : ℝ) ^ 3 := by
    exact_mod_cast (Finset.card_le_card_of_injOn f hf hi).trans
      (card_equal_projection_pairs_le N hNpos U U hU hU)
  have hsum : collisionMass col p q = ∑ z ∈ S, p z.1 * q z.2 := by
    simp only [collisionMass, S, Finset.sum_filter, Fintype.sum_prod_type]
  have hLne : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hQne : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  rw [hsum]
  calc
    (∑ z ∈ S, p z.1 * q z.2) ≤
        ∑ _z ∈ S, (1 / (L : ℝ) ^ 3) * (1 / (L : ℝ) ^ 3) := by
      apply Finset.sum_le_sum
      intro z hz
      exact mul_le_mul (hp z.1) (hq z.2) (hq0 z.2) (by positivity)
    _ = (S.card : ℝ) * ((1 / (L : ℝ) ^ 3) * (1 / (L : ℝ) ^ 3)) := by simp
    _ ≤ (8 * (N : ℝ) ^ 3) * ((1 / (L : ℝ) ^ 3) * (1 / (L : ℝ) ^ 3)) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = 8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
      rw [hN]
      push_cast
      field_simp

theorem conditionalColumnMass_le {X A B : Type*}
    (f : X → A) (g : X → B) (a : A) (V : Finset B)
    (s L : ℕ) (hs : 0 < s) (x : X) :
    LiftingProbability.conditionalColumnMass f g a V s L x ≤ 1 / (L : ℝ) ^ 3 := by
  classical
  unfold LiftingProbability.conditionalColumnMass
  split_ifs
  · have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    by_cases hL : L = 0
    · simp [hL]
    · apply one_div_le_one_div_of_le (by positivity)
      nlinarith [pow_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L) 3]
  · positivity

theorem mixture_mass_le {I X : Type*} [Fintype I]
    (w : I → ℝ) (p : I → X → ℝ) (C : ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (hp : ∀ i x, p i x ≤ C) (x : X) :
    (∑ i, w i * p i x) ≤ C := by
  calc
    (∑ i, w i * p i x) ≤ ∑ i, w i * C :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hp i x) (hw0 i))
    _ = C := by rw [← Finset.sum_mul, hw, one_mul]

theorem conditional_collisionMass_le {X A B : Type*} [Fintype X]
    (col : X → Column) (hcol : Function.Injective col)
    (N Q L : ℕ) (hQ : 0 < Q) (hL : 0 < L) (hN : N = Q * L)
    (hbox : ∀ x, InBox N (col x)) (f : X → A) (g : X → B)
    (a₁ a₂ : A) (V₁ V₂ : Finset B) (s₁ s₂ : ℕ)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    collisionMass col
      (LiftingProbability.conditionalColumnMass f g a₁ V₁ s₁ L)
      (LiftingProbability.conditionalColumnMass f g a₂ V₂ s₂ L) ≤
      8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
  apply collisionMass_le col hcol N Q L hQ hL hN hbox
  · exact LiftingProbability.conditionalColumnMass_nonneg f g a₂ V₂ s₂ L
  · exact conditionalColumnMass_le f g a₁ V₁ s₁ L hs₁
  · exact conditionalColumnMass_le f g a₂ V₂ s₂ L hs₂

theorem mixture_collisionMass_le {X I J : Type*}
    [Fintype X] [Fintype I] [Fintype J]
    (col : X → Column) (hcol : Function.Injective col)
    (N Q L : ℕ) (hQ : 0 < Q) (hL : 0 < L) (hN : N = Q * L)
    (hbox : ∀ x, InBox N (col x))
    (w : I → ℝ) (v : J → ℝ) (p : I → X → ℝ) (q : J → X → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hv0 : ∀ j, 0 ≤ v j)
    (hw : ∑ i, w i = 1) (hv : ∑ j, v j = 1)
    (hq0 : ∀ j x, 0 ≤ q j x)
    (hp : ∀ i x, p i x ≤ 1 / (L : ℝ) ^ 3)
    (hq : ∀ j x, q j x ≤ 1 / (L : ℝ) ^ 3) :
    collisionMass col (fun x => ∑ i, w i * p i x)
      (fun x => ∑ j, v j * q j x) ≤
      8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
  apply collisionMass_le col hcol N Q L hQ hL hN hbox
  · intro x
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hv0 j) (hq0 j x))
  · exact mixture_mass_le w p _ hw0 hw hp
  · exact mixture_mass_le v q _ hv0 hv hq

theorem collisionMass_eq_finTwo {X : Type*} [Fintype X]
    (col : X → Column) (p : X → ℝ) :
    collisionMass col p p =
      ∑ x : Fin 2 → X, (∏ i, p (x i)) *
        (if project (col (x 0)) = project (col (x 1)) then 1 else 0) := by
  classical
  symm
  calc
    _ = ∑ z : X × X,
        if project (col z.1) = project (col z.2) then p z.1 * p z.2 else 0 := by
      apply Fintype.sum_equiv (finTwoArrowEquiv X)
      intro x
      simp only [Fin.prod_univ_two]
      change (p (x 0) * p (x 1)) * (if _ then 1 else 0) = _
      split_ifs <;> simp_all
    _ = collisionMass col p p := by
      simp only [collisionMass, Fintype.sum_prod_type]

def boxColumn {N : ℕ} (x : IntegerSampling.Box N 3 (IntegerSampling.samplingShift N)) :
    Column := fun i => (x i).val

theorem boxColumn_injective (N : ℕ) :
    Function.Injective (@boxColumn N) := by
  intro x y h
  funext i
  exact Subtype.ext (congrFun h i)

theorem boxColumn_inBox {N : ℕ}
    (x : IntegerSampling.Box N 3 (IntegerSampling.samplingShift N)) :
    InBox N (boxColumn x) := by
  have hx := (x 0).property
  have hy := (x 1).property
  have hz : (N : ℤ) ≤ (x 2).val ∧ (x 2).val < (N : ℤ) + N := (x 2).property
  simp [IntegerSampling.samplingShift] at hx hy
  change 0 ≤ (x 0).val ∧ (x 0).val < N ∧ 0 ≤ (x 1).val ∧ (x 1).val < N ∧
    (N : ℤ) ≤ (x 2).val ∧ (x 2).val < 2 * N
  omega

@[simp] theorem project_boxColumn {N : ℕ}
    (x : IntegerSampling.Box N 3 (IntegerSampling.samplingShift N)) :
    project (boxColumn x) = IntegerSampling.project x := rfl

theorem columnLaw_collision_le (h q L s₁ s₂ : ℕ)
    (hh : 0 < h) (hq : 0 < q) (hL : 0 < L) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (a₁ a₂ : Fin 3 → ZMod h) (V₁ V₂ : Finset (Fin 3 → ZMod q)) :
    (∑ x : IntegerSampling.Box (L * (h * q)) 3
        (IntegerSampling.samplingShift (L * (h * q))), ∑ y,
      if IntegerSampling.project x = IntegerSampling.project y then
        IntegerSampling.columnLaw h q L _ a₁ V₁ s₁ x *
          IntegerSampling.columnLaw h q L _ a₂ V₂ s₂ y else 0) ≤
      8 * ((h * q : ℕ) : ℝ) ^ 6 / ((L * (h * q) : ℕ) : ℝ) ^ 3 := by
  have H := conditional_collisionMass_le boxColumn (boxColumn_injective _)
    (L * (h * q)) (h * q) L (Nat.mul_pos hh hq) hL (Nat.mul_comm _ _)
    boxColumn_inBox (IntegerSampling.residue h) (IntegerSampling.residue q)
    a₁ a₂ V₁ V₂ s₁ s₂ hs₁ hs₂
  simp only [collisionMass, project_boxColumn, IntegerSampling.columnLaw] at H ⊢
  convert H using 1
  congr 1

theorem box_finTwo_collision_le (N Q L : ℕ)
    (hQ : 0 < Q) (hL : 0 < L) (hN : N = Q * L)
    (p : IntegerSampling.Box N 3 (IntegerSampling.samplingShift N) → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp : ∀ x, p x ≤ 1 / (L : ℝ) ^ 3) :
    (∑ x : Fin 2 → IntegerSampling.Box N 3 (IntegerSampling.samplingShift N),
      (∏ i, p (x i)) *
        (if IntegerSampling.project (x 0) = IntegerSampling.project (x 1) then 1 else 0)) ≤
      8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
  have H := collisionMass_le boxColumn (boxColumn_injective N)
    N Q L hQ hL hN boxColumn_inBox p p hp0 hp hp
  rw [collisionMass_eq_finTwo] at H
  simp only [project_boxColumn] at H
  convert H using 1
  congr 1

theorem mixture_columnLaw_finTwo_collision_le {I : Type*} [Fintype I]
    (h q L : ℕ) (hh : 0 < h) (hq : 0 < q) (hL : 0 < L)
    (w : I → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (a : I → Fin 3 → ZMod h) (V : I → Finset (Fin 3 → ZMod q))
    (s : I → ℕ) (hs : ∀ i, 0 < s i) :
    (∑ x : Fin 2 → IntegerSampling.Box (L * (h * q)) 3
        (IntegerSampling.samplingShift (L * (h * q))),
      (∏ j, ∑ i, w i * IntegerSampling.columnLaw h q L _ (a i) (V i) (s i) (x j)) *
        (if IntegerSampling.project (x 0) = IntegerSampling.project (x 1) then 1 else 0)) ≤
      8 * ((h * q : ℕ) : ℝ) ^ 6 / ((L * (h * q) : ℕ) : ℝ) ^ 3 := by
  let p := fun x : IntegerSampling.Box (L * (h * q)) 3
      (IntegerSampling.samplingShift (L * (h * q))) =>
    ∑ i, w i * IntegerSampling.columnLaw h q L _ (a i) (V i) (s i) x
  have hp0 : ∀ x, 0 ≤ p x := by
    intro x
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw0 i)
      (IntegerSampling.columnLaw_nonneg h q L _ (a i) (V i) (s i) x))
  have hp : ∀ x, p x ≤ 1 / (L : ℝ) ^ 3 := by
    apply mixture_mass_le w _ _ hw0 hw
    intro i x
    exact conditionalColumnMass_le _ _ (a i) (V i) (s i) L (hs i) x
  have H := box_finTwo_collision_le _ (h * q) L (Nat.mul_pos hh hq) hL
    (Nat.mul_comm _ _) p hp0 hp
  convert H using 1

end Problem355.IntegerSamplingPairs

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.IntegerSharedCollisions
namespace OAI


noncomputable section

namespace Problem355.IntegerSamplingPairs

theorem pairMass_eq_average {Θ X : Type*} [Fintype Θ] [Fintype X]
    (rho : Θ → ℝ) (mu : Θ → X → ℝ) (point : Θ → X → Point) :
    SharedGeometricAlteration.pairMass rho mu point =
      ∑ θ, rho θ * ∑ x : Fin 2 → X, (∏ i, mu θ (x i)) *
        (if point θ (x 0) = point θ (x 1) then 1 else 0) := by
  classical
  simp only [SharedGeometricAlteration.pairMass, Fintype.sum_prod_type,
    ConditionalSamples.sharedWeight, ConditionalSamples.productWeight, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro θ hθ
  apply Finset.sum_congr rfl
  intro x hx
  split_ifs <;> simp

theorem shared_box_pairMass_le {Θ : Type*} [Fintype Θ]
    (N Q L : ℕ) (hQ : 0 < Q) (hL : 0 < L) (hN : N = Q * L)
    (rho : Θ → ℝ)
    (mu : Θ → IntegerSampling.Box N 3 (IntegerSampling.samplingShift N) → ℝ)
    (hrho0 : ∀ θ, 0 ≤ rho θ) (hrho : ∑ θ, rho θ = 1)
    (hmu0 : ∀ θ x, 0 ≤ mu θ x)
    (hmu : ∀ θ x, mu θ x ≤ 1 / (L : ℝ) ^ 3) :
    SharedGeometricAlteration.pairMass rho mu (fun _ => IntegerSampling.project) ≤
      8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
  rw [pairMass_eq_average]
  calc
    _ ≤ ∑ θ, rho θ * (8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3) := by
      apply Finset.sum_le_sum
      intro θ hθ
      apply mul_le_mul_of_nonneg_left _ (hrho0 θ)
      exact box_finTwo_collision_le N Q L hQ hL hN (mu θ) (hmu0 θ) (hmu θ)
    _ = _ := by rw [← Finset.sum_mul, hrho, one_mul]

theorem shared_mixture_columnLaw_pairMass_le {Θ I : Type*}
    [Fintype Θ] [Fintype I]
    (h q L : ℕ) (hh : 0 < h) (hq : 0 < q) (hL : 0 < L)
    (rho : Θ → ℝ) (hrho0 : ∀ θ, 0 ≤ rho θ) (hrho : ∑ θ, rho θ = 1)
    (w : Θ → I → ℝ) (hw0 : ∀ θ i, 0 ≤ w θ i) (hw : ∀ θ, ∑ i, w θ i = 1)
    (a : Θ → I → Fin 3 → ZMod h)
    (V : Θ → I → Finset (Fin 3 → ZMod q))
    (s : Θ → I → ℕ) (hs : ∀ θ i, 0 < s θ i) :
    SharedGeometricAlteration.pairMass rho
      (fun θ x => ∑ i, w θ i * IntegerSampling.columnLaw h q L
        (IntegerSampling.samplingShift (L * (h * q))) (a θ i) (V θ i) (s θ i) x)
      (fun _ => IntegerSampling.project) ≤
      8 * ((h * q : ℕ) : ℝ) ^ 6 / ((L * (h * q) : ℕ) : ℝ) ^ 3 := by
  apply shared_box_pairMass_le _ (h * q) L (Nat.mul_pos hh hq) hL
    (Nat.mul_comm _ _) rho _ hrho0 hrho
  · intro θ x
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw0 θ i)
      (IntegerSampling.columnLaw_nonneg h q L _ (a θ i) (V θ i) (s θ i) x))
  · intro θ
    apply mixture_mass_le (w θ) _ _ (hw0 θ) (hw θ)
    intro i x
    exact conditionalColumnMass_le _ _ (a θ i) (V θ i) (s θ i) L (hs θ i) x

end Problem355.IntegerSamplingPairs

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.IntegerPointLawPairs
namespace OAI


noncomputable section

namespace Problem355.IntegerPointLaw

open IntegerSampling ConditionalSamples ParameterSampling

theorem ofMixture_pairProbability_le {Θ D : Type} [Fintype Θ] [Fintype D]
    (h q L s : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hL : 0 < L) (hs : 0 < s)
    (rho : Θ → ℝ) (p : D → ℝ)
    (a : Θ → D → Fin 3 → ZMod h)
    (V : Θ → Finset (Fin 3 → ZMod q))
    (hrho : ∀ θ, 0 ≤ rho θ) (hsum : ∑ θ, rho θ = 1)
    (hp : ∀ d, 0 ≤ p d) (hpsum : ∑ d, p d = 1)
    (hV : ∀ θ, (V θ).card = s) :
    (ofMixture h q L s hc hL hs rho p a V hrho hsum hp hpsum hV).pairProbability ≤
      8 * ((h * q : ℕ) : ℝ) ^ 6 / ((L * (h * q) : ℕ) : ℝ) ^ 3 := by
  exact IntegerSamplingPairs.shared_mixture_columnLaw_pairMass_le
    h q L (NeZero.pos h) (NeZero.pos q) hL rho hrho hsum
    (fun _ => p) (fun _ => hp) (fun _ => hpsum) a (fun θ _ => V θ)
    (fun _ _ => s) (fun _ _ => hs)

theorem ofSpecialLinear_pairProbability_le {Ω D : Type}
    [Fintype Ω] [Fintype D]
    (h q L s : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hL : 0 < L) (hs : 0 < s)
    (w : Ω → ℝ) (p : D → ℝ) (c : D → Fin 3 → ZMod h)
    (V : Ω → Finset (Fin 3 → ZMod q))
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ d, 0 ≤ p d) (hpsum : ∑ d, p d = 1)
    (hV : ∀ ω, (V ω).card = s) :
    (ofSpecialLinear h q L s hc hL hs w p c V hw hwsum hp hpsum hV).pairProbability ≤
      8 * ((h * q : ℕ) : ℝ) ^ 6 / ((L * (h * q) : ℕ) : ℝ) ^ 3 := by
  unfold ofSpecialLinear ofIndependentEnvironments
  apply ofMixture_pairProbability_le

end Problem355.IntegerPointLaw

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.PrimeLiftParameters
namespace OAI


noncomputable section

namespace Problem355.Parameters.PrimeParameterData

variable {k r : ℕ} (D : PrimeParameterData k r)

def liftMultiplicity : ℕ := D.M ^ 9

lemma liftMultiplicity_pos : 0 < D.liftMultiplicity :=
  pow_pos D.M_pos _

lemma liftMultiplicity_mul_moduli :
    D.liftMultiplicity * (D.h * D.q) = D.N := by
  change D.M ^ 9 * D.M = D.M ^ 10
  exact (pow_succ D.M 9).symm

lemma moduli_dvd_N : D.h * D.q ∣ D.N := by
  rw [← D.liftMultiplicity_mul_moduli]
  exact dvd_mul_left _ _

lemma N_div_moduli : D.N / (D.h * D.q) = D.liftMultiplicity := by
  rw [← D.liftMultiplicity_mul_moduli]
  exact Nat.mul_div_left _ D.M_pos

lemma h_pos : 0 < D.h := lt_of_lt_of_le (by norm_num : 0 < 3) D.h_ge_three

end Problem355.Parameters.PrimeParameterData

namespace Problem355.PrimeLiftParameters

open Parameters Parameters.PrimeParameterData ParameterSampling

variable {k r : ℕ}

def pointLaw (D : PrimeParameterData k r)
    {Ω Δ : Type} [Fintype Ω] [Fintype Δ]
    (s : ℕ) (hs : 0 < s)
    (w : Ω → ℝ) (p : Δ → ℝ)
    (c : Δ → Fin 3 → ZMod D.h)
    (V : Ω → Finset (Fin 3 → ZMod D.q))
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ δ, 0 ≤ p δ) (hpsum : ∑ δ, p δ = 1)
    (hV : ∀ ω, (V ω).card = s) : PointLaw := by
  letI : NeZero D.h := ⟨ne_of_gt D.h_pos⟩
  letI : NeZero D.q := ⟨D.auxiliary_prime.ne_zero⟩
  exact IntegerPointLaw.ofSpecialLinear D.h D.q D.liftMultiplicity s
    D.coprime D.liftMultiplicity_pos hs w p c V hw hwsum hp hpsum hV

theorem pairProbability_le (D : PrimeParameterData k r)
    {Ω Δ : Type} [Fintype Ω] [Fintype Δ]
    (s : ℕ) (hs : 0 < s)
    (w : Ω → ℝ) (p : Δ → ℝ)
    (c : Δ → Fin 3 → ZMod D.h)
    (V : Ω → Finset (Fin 3 → ZMod D.q))
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ δ, 0 ≤ p δ) (hpsum : ∑ δ, p δ = 1)
    (hV : ∀ ω, (V ω).card = s) :
    (pointLaw D s hs w p c V hw hwsum hp hpsum hV).pairProbability ≤
      8 * (D.M : ℝ) ^ 6 / (D.N : ℝ) ^ 3 := by
  let : NeZero D.h := ⟨ne_of_gt D.h_pos⟩
  let : NeZero D.q := ⟨D.auxiliary_prime.ne_zero⟩
  have hpair := IntegerPointLaw.ofSpecialLinear_pairProbability_le
    D.h D.q D.liftMultiplicity s D.coprime D.liftMultiplicity_pos hs
    w p c V hw hwsum hp hpsum hV
  simpa only [pointLaw, D.liftMultiplicity_mul_moduli, M] using hpair

theorem configuration_of_triple_bound (D : PrimeParameterData k r)
    {Ω Δ : Type} [Fintype Ω] [Fintype Δ]
    (s : ℕ) (hs : 0 < s)
    (w : Ω → ℝ) (p : Δ → ℝ)
    (c : Δ → Fin 3 → ZMod D.h)
    (V : Ω → Finset (Fin 3 → ZMod D.q))
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ δ, 0 ≤ p δ) (hpsum : ∑ δ, p δ = 1)
    (hV : ∀ ω, (V ω).card = s)
    {Ct : ℝ} (hCt : 0 ≤ Ct)
    (hlarge : 32 + 24 * Ct * (31620 * k + 1 : ℝ) ^ 2 < r)
    (htriple :
      (pointLaw D s hs w p c V hw hwsum hp hpsum hV).tripleProbability
          (D.tau / (16 * (D.N : ℝ) ^ 3)) ≤
        Ct * (Real.log (2 * (D.N : ℝ))) ^ 2 * D.h /
          ((D.N : ℝ) ^ 3 * (r : ℝ) ^ 41)) :
    ∃ P : Finset Point, P.card = D.sampleCard ∧ pointsInUnitSquare P ∧
      triangleAreasAtLeast P (D.tau / (16 * (D.N : ℝ) ^ 3)) := by
  apply configuration_of_law D
    (pointLaw D s hs w p c V hw hwsum hp hpsum hV)
    (Cp := 8) (Ct := Ct) (by norm_num) hCt
  · simpa only [show (4 : ℝ) * 8 = 32 by norm_num] using hlarge
  · exact pairProbability_le D s hs w p c V hw hwsum hp hpsum hV
  · exact htriple

end Problem355.PrimeLiftParameters

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.ActualPointLaw
namespace OAI


noncomputable section

attribute [local irreducible] Problem355.heilbronnT Problem355.heilbronnM

namespace Problem355.ActualPointLaw

open Parameters FiniteFieldLabels

section WithAuxiliary
variable {r : ℕ} [Fact r.Prime] [Fintype (Label r)]

def withAuxiliary (D : PrimeParameterData heilbronnK r)
    [Fact D.q.Prime] (A : AuxiliarySampling.Law D.q (D.h ^ 2)) :
    ParameterSampling.PointLaw := by
  letI : NeZero (r ^ 9) := ⟨pow_ne_zero _ D.r_pos.ne'⟩
  exact PrimeLiftParameters.pointLaw D A.size A.size_pos A.weight
    (DigitColumnLaw.uniformWeight (MainDigitLaw.Latent r))
    (MainDigitLaw.column D) A.sets A.weight_nonneg A.weight_sum
    (DigitColumnLaw.uniformWeight_nonneg _) (DigitColumnLaw.sum_uniformWeight _)
    A.sets_card

theorem withAuxiliary_pairProbability_le
    (D : PrimeParameterData heilbronnK r)
    [Fact D.q.Prime] (A : AuxiliarySampling.Law D.q (D.h ^ 2)) :
    (withAuxiliary D A).pairProbability ≤
      8 * (D.M : ℝ) ^ 6 / (D.N : ℝ) ^ 3 := by
  unfold withAuxiliary
  apply PrimeLiftParameters.pairProbability_le

end WithAuxiliary

variable {r : ℕ} [Fact r.Prime]

def pointLaw (D : PrimeParameterData heilbronnK r) : ParameterSampling.PointLaw := by
  letI : Fintype (Label r) := Fintype.ofFinite (Label r)
  letI : Fact D.q.Prime := ⟨D.auxiliary_prime⟩
  have hH : 1 ≤ D.h ^ 2 := Nat.one_le_pow _ _ D.h_pos
  exact withAuxiliary D (Classical.choice
    (AuxiliarySampling.nonempty_law hH D.auxiliary_large))

theorem pairProbability_le (D : PrimeParameterData heilbronnK r) :
    (pointLaw D).pairProbability ≤ 8 * (D.M : ℝ) ^ 6 / (D.N : ℝ) ^ 3 := by
  let : Fintype (Label r) := Fintype.ofFinite (Label r)
  let : Fact D.q.Prime := ⟨D.auxiliary_prime⟩
  unfold pointLaw
  apply withAuxiliary_pairProbability_le

end Problem355.ActualPointLaw

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.MainDigitObstruction
namespace OAI


noncomputable section

namespace Problem355.MainDigitObstruction

open FiniteFieldLabels Parameters

def extendDigits {k : ℕ} (d : Fin k → ℕ) (v : ℕ) : ℤ :=
  if hv : v < k then d ⟨v, hv⟩ else 0

lemma extendDigits_at {k : ℕ} (d : Fin k → ℕ) (v : Fin k) :
    extendDigits d v.val = (d v : ℤ) := by
  simp only [extendDigits, dite_eq_left v.isLt]

lemma sum_extendDigits {B k : ℕ} (d : Fin k → ℕ) :
    (∑ v ∈ Finset.range k, extendDigits d v * (B : ℤ) ^ v) =
      ((∑ v : Fin k, d v * B ^ v.val : ℕ) : ℤ) := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [extendDigits_at, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]

theorem finite_small_det_forces_repeated_labels
    {r : ℕ} [Fact r.Prime] (hr : 2 < r)
    (D : PrimeParameterData heilbronnK r)
    (h : ℕ) (hh : h = D.h)
    (labels : Fin 3 → Label r)
    (d : Fin 3 → Fin 3 → Fin heilbronnK → ℕ)
    (hd : ∀ i j v, d i j v ≤ r ^ 10)
    (hresidue : ∀ i j v, (d i j v : ZMod r) =
      MainResidueSystem.finiteResidue r i v (labels j))
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (G : Matrix.SpecialLinearGroup (Fin 3) (ZMod h))
    (hAC : A.map (Int.castRingHom (ZMod h)) =
      G.val * (Matrix.of (fun i j =>
        ((∑ v : Fin heilbronnK, d i j v * D.B ^ v.val : ℕ) : ZMod h)) :
          Matrix (Fin 3) (Fin 3) (ZMod h)))
    (hsmall : |A.det| ≤ (D.tau : ℤ)) :
    ∃ i j : Fin 3, i ≠ j ∧ labels i = labels j := by
  let ds : Fin 3 → Fin 3 → ℕ → ℤ := fun i j => extendDigits (d i j)
  refine MainResidueSystem.small_det_forces_repeated_labels r hr D.B
    (r ^ 10 : ℕ) (by have := D.base_ge_three; omega) (by positivity)
    (by exact_mod_cast D.base_lower_original) labels ds ?_ ?_ A h hh G ?_ ?_
  · intro i j v hv
    change |extendDigits (d i j) v| ≤ ((r ^ 10 : ℕ) : ℤ)
    rw [show extendDigits (d i j) v = (d i j ⟨v, hv⟩ : ℤ) by
      simp only [extendDigits, dite_eq_left hv]]
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast hd i j ⟨v, hv⟩
  · intro i j v hv
    change ((extendDigits (d i j) v : ℤ) : ZMod r) = _
    simpa only [extendDigits, dite_eq_left hv, Int.cast_natCast,
      MainResidueSystem.finiteResidue] using hresidue i j ⟨v, hv⟩
  · have hmatrix :
        Matrix.map (fun i j => ∑ v ∈ Finset.range heilbronnK,
          ds i j v * (D.B : ℤ) ^ v) (Int.castRingHom (ZMod h)) =
          Matrix.of (fun i j =>
            ((∑ v : Fin heilbronnK, d i j v * D.B ^ v.val : ℕ) : ZMod h)) := by
      ext i j
      change (((∑ v ∈ Finset.range heilbronnK,
        extendDigits (d i j) v * (D.B : ℤ) ^ v) : ℤ) : ZMod h) = _
      rw [sum_extendDigits]
      simp only [Int.cast_natCast, Matrix.of_apply]
    rw [hmatrix]
    exact hAC
  · simpa only [PrimeParameterData.tau, threshold, Int.natCast_div,
      Nat.cast_pow, Nat.cast_ofNat] using hsmall

end Problem355.MainDigitObstruction

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.MainOrbitObstruction
namespace OAI


noncomputable section

namespace Problem355.MainOrbitObstruction

open OrbitSampling

def columnResidue (h : ℕ) (A : Matrix (Fin 3) (Fin 3) ℤ) :
    Fin 3 → Fin 3 → ZMod h := fun j i => (A i j : ZMod h)

lemma reduction_of_mem_orbit (h : ℕ) [NeZero h]
    (C : Fin 3 → Fin 3 → ZMod h) (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : columnResidue h A ∈ orbitFinset (MainGroup h) C) :
    ∃ G : MainGroup h, A.map (Int.castRingHom (ZMod h)) =
      G.val * Matrix.transpose C := by
  obtain ⟨G, hG⟩ := (mem_orbitFinset C _).mp hA
  refine ⟨G, ?_⟩
  change Matrix.transpose (columnResidue h A) = G.val * Matrix.transpose C
  rw [← hG, sl_action_transpose]

def encodedColumns (h B : ℕ) (d : Fin 3 → Fin 3 → ℕ → ℤ) :
    Fin 3 → Fin 3 → ZMod h :=
  fun j i => ((∑ v ∈ Finset.range heilbronnK, d i j v * (B : ℤ) ^ v : ℤ) : ZMod h)

variable (p : ℕ) [Fact p.Prime]

theorem small_det_forces_repeated_labels_of_mem_orbit (hp : 2 < p)
    (B : ℕ) (L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * (heilbronnK : ℤ) ^ 2 * L ^ 3 < B)
    (labels : Fin 3 → FiniteFieldLabels.Label p)
    (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (hd : ∀ i j v, v < heilbronnK → |d i j v| ≤ L)
    (hresidue : ∀ i j v, v < heilbronnK →
      (Int.castRingHom (ZMod p)) (d i j v) =
        MainResidueSystem.prescribedResidue p i v (labels j))
    (h : ℕ) [NeZero h] (hh : h = B ^ heilbronnK)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : columnResidue h A ∈ orbitFinset (MainGroup h) (encodedColumns h B d))
    (hsmall : |A.det| ≤ (B : ℤ) ^ (heilbronnK - 1) / 2) :
    ∃ i j : Fin 3, i ≠ j ∧ labels i = labels j := by
  obtain ⟨G, hG⟩ := reduction_of_mem_orbit h (encodedColumns h B d) A hA
  exact MainResidueSystem.small_det_forces_repeated_labels p hp B L hB hL hbase
    labels d hd hresidue A h hh G hG hsmall

theorem det_abs_gt_of_injective_labels (hp : 2 < p)
    (B : ℕ) (L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * (heilbronnK : ℤ) ^ 2 * L ^ 3 < B)
    (labels : Fin 3 → FiniteFieldLabels.Label p) (hinj : Function.Injective labels)
    (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (hd : ∀ i j v, v < heilbronnK → |d i j v| ≤ L)
    (hresidue : ∀ i j v, v < heilbronnK →
      (Int.castRingHom (ZMod p)) (d i j v) =
        MainResidueSystem.prescribedResidue p i v (labels j))
    (h : ℕ) [NeZero h] (hh : h = B ^ heilbronnK)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : columnResidue h A ∈ orbitFinset (MainGroup h) (encodedColumns h B d)) :
    (B : ℤ) ^ (heilbronnK - 1) / 2 < |A.det| := by
  by_contra hn
  obtain ⟨i, j, hij, heq⟩ := small_det_forces_repeated_labels_of_mem_orbit p hp
    B L hB hL hbase labels d hd hresidue h hh A hA (le_of_not_gt hn)
  exact hij (hinj heq)

theorem lifted_small_event_eq_zero_of_injective_labels
    {X Ω Y : Type*} [DecidableEq X] [Fintype Ω]
    (hp : 2 < p) (B : ℕ) (L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * (heilbronnK : ℤ) ^ 2 * L ^ 3 < B)
    (labels : Fin 3 → FiniteFieldLabels.Label p) (hinj : Function.Injective labels)
    (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (hd : ∀ i j v, v < heilbronnK → |d i j v| ≤ L)
    (hresidue : ∀ i j v, v < heilbronnK →
      (Int.castRingHom (ZMod p)) (d i j v) =
        MainResidueSystem.prescribedResidue p i v (labels j))
    (h : ℕ) [NeZero h] (hh : h = B ^ heilbronnK)
    (A : X → Matrix (Fin 3) (Fin 3) ℤ) (g : X → Fin 3 → Y)
    (w : Ω → ℝ) (V : Ω → Finset Y) (s M : ℕ) (S : Finset X)
    (τ : ℤ) (hτ : τ ≤ (B : ℤ) ^ (heilbronnK - 1) / 2) :
    (∑ x ∈ S.filter (fun x => |(A x).det| ≤ τ),
      LiftingProbability.liftedMass (fun x => columnResidue h (A x)) g
        (orbitFinset (MainGroup h) (encodedColumns h B d)) w V s M x) = 0 := by
  apply LiftingProbability.lifted_small_event_eq_zero
  intro x _ hx
  exact hτ.trans_lt (det_abs_gt_of_injective_labels p hp B L hB hL hbase
    labels hinj d hd hresidue h hh (A x) hx)

end Problem355.MainOrbitObstruction

end

end OAI

