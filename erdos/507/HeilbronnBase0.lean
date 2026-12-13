module

public import Mathlib

/- OpenAI Math 0a7d702, Apache 2.0. -/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
-- OAI.Geometry.HeilbronnTriangle.OrbitCardinality
namespace OAI


namespace Problem355.OrbitCardinality

variable {G U X : Type*} [Group G] [Group U] [MulAction G X]

theorem relIndex_mul_index_comm (H N : Subgroup G) :
    H.relIndex N * N.index = H.index * N.relIndex H := by
  calc
    H.relIndex N * N.index = (H ⊓ N).index := by
      rw [← Subgroup.inf_relIndex_right H N]
      exact Subgroup.relIndex_mul_index inf_le_right
    _ = N.relIndex H * H.index := by
      rw [← Subgroup.inf_relIndex_left H N]
      exact (Subgroup.relIndex_mul_index inf_le_left).symm
    _ = H.index * N.relIndex H := Nat.mul_comm _ _

theorem stabilizer_subgroup (N : Subgroup G) (x : X) :
    (MulAction.stabilizer G x).subgroupOf N = MulAction.stabilizer N x := by
  ext g
  rfl

theorem kernel_orbit_card_mul_card (f : G →* U) (hf : Function.Surjective f) (x : X) :
    Nat.card (MulAction.orbit f.ker x) * Nat.card U =
      Nat.card (MulAction.orbit G x) * Nat.card ((MulAction.stabilizer G x).map f) := by
  have h := relIndex_mul_index_comm (MulAction.stabilizer G x) f.ker
  rw [Subgroup.relIndex, stabilizer_subgroup, MulAction.index_stabilizer,
    Subgroup.index_ker, f.range_eq_top_of_surjective hf,
    Nat.card_congr (Subgroup.topEquiv : (⊤ : Subgroup U) ≃* U).toEquiv,
    MulAction.index_stabilizer, Subgroup.relIndex_ker] at h
  exact h

def orbitFiberEquivStabilizer (x : X) (g : G) :
    {a : G // a • x = g • x} ≃ MulAction.stabilizer G x where
  toFun a := ⟨g⁻¹ * a.1, by
    change (g⁻¹ * a.1) • x = x
    rw [mul_smul, a.2, inv_smul_smul]⟩
  invFun a := ⟨g * a.1, by
    rw [mul_smul, a.2]⟩
  left_inv a := by
    apply Subtype.ext
    simp
  right_inv a := by
    apply Subtype.ext
    simp

theorem card_orbit_fiber (x y : X) (hy : y ∈ MulAction.orbit G x) :
    Nat.card {g : G // g • x = y} = Nat.card (MulAction.stabilizer G x) := by
  obtain ⟨g, rfl⟩ := hy
  exact Nat.card_congr (orbitFiberEquivStabilizer x g)

theorem orbit_card_mul_stabilizer_card (x : X) :
    Nat.card (MulAction.orbit G x) * Nat.card (MulAction.stabilizer G x) =
      Nat.card G := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G x)

theorem orbit_bound_of_cardinal_estimates
    {o small total stab image u h D E c : ℝ}
    (ho : 0 ≤ o) (hu : 0 < u) (hh : 0 < h) (hD : 0 < D) (hE : 0 < E)
    (horbit : o * stab = total) (hkernel : small * u = o * image)
    (htotal : c * h ^ 9 ≤ total) (hstab : stab ≤ D ^ 3 * E ^ 3)
    (himage : E * u ≤ h * image) :
    c * h ^ 8 / (D ^ 3 * E ^ 2) ≤ small := by
  have hmul : (c * h ^ 8) * (h * E * u) ≤
      (small * (D ^ 3 * E ^ 2)) * (h * E * u) := by
    calc
      (c * h ^ 8) * (h * E * u) = c * h ^ 9 * (E * u) := by ring
      _ ≤ total * (E * u) := mul_le_mul_of_nonneg_right htotal (by positivity)
      _ = o * stab * (E * u) := by rw [horbit]
      _ ≤ o * (D ^ 3 * E ^ 3) * (E * u) := by
        apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left hstab ho
        · positivity
      _ ≤ o * (D ^ 3 * E ^ 3) * (h * image) :=
        mul_le_mul_of_nonneg_left himage (by positivity)
      _ = (o * image) * (D ^ 3 * E ^ 3) * h := by ring
      _ = (small * u) * (D ^ 3 * E ^ 3) * h := by rw [hkernel]
      _ = (small * (D ^ 3 * E ^ 2)) * (h * E * u) := by ring
  apply (div_le_iff₀ (show 0 < D ^ 3 * E ^ 2 by positivity)).2
  exact le_of_mul_le_mul_right hmul (by positivity)

theorem kernel_orbit_bound [Finite G] [Finite U]
    (f : G →* U) (hf : Function.Surjective f) (x : X)
    {h D E c : ℝ} (hh : 0 < h) (hD : 0 < D) (hE : 0 < E)
    (htotal : c * h ^ 9 ≤ (Nat.card G : ℝ))
    (hstab : (Nat.card (MulAction.stabilizer G x) : ℝ) ≤ D ^ 3 * E ^ 3)
    (himage : E * (Nat.card U : ℝ) ≤
      h * (Nat.card ((MulAction.stabilizer G x).map f) : ℝ)) :
    c * h ^ 8 / (D ^ 3 * E ^ 2) ≤ (Nat.card (MulAction.orbit f.ker x) : ℝ) := by
  have hu : (0 : ℝ) < Nat.card U := by exact_mod_cast Nat.card_pos (α := U)
  have horbit : (Nat.card (MulAction.orbit G x) : ℝ) *
      Nat.card (MulAction.stabilizer G x) = Nat.card G := by
    exact_mod_cast orbit_card_mul_stabilizer_card (G := G) x
  have hkernel : (Nat.card (MulAction.orbit f.ker x) : ℝ) * Nat.card U =
      (Nat.card (MulAction.orbit G x) : ℝ) *
        Nat.card ((MulAction.stabilizer G x).map f) := by
    exact_mod_cast kernel_orbit_card_mul_card f hf x
  exact orbit_bound_of_cardinal_estimates (Nat.cast_nonneg _) hu hh hD hE
    horbit hkernel htotal hstab himage

end Problem355.OrbitCardinality

end OAI

-- OAI.Geometry.HeilbronnTriangle.OrbitUniform
namespace OAI


namespace Problem355.OrbitUniform

variable {G X : Type*} [Group G] [MulAction G X]

theorem orbit_fiber_probability [Finite G] (x y : X)
    (hy : y ∈ MulAction.orbit G x) :
    (Nat.card {g : G // g • x = y} : ℝ) / Nat.card G =
      1 / Nat.card (MulAction.orbit G x) := by
  rw [OrbitCardinality.card_orbit_fiber x y hy,
    ← OrbitCardinality.orbit_card_mul_stabilizer_card (G := G) x, Nat.cast_mul]
  have hs : (Nat.card (MulAction.stabilizer G x) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := MulAction.stabilizer G x)).ne'
  rw [mul_comm (Nat.card (MulAction.orbit G x) : ℝ), div_mul_eq_div_div,
    div_self hs]

theorem uniform_mass_eq_fiber_probability [Fintype G] [DecidableEq X] (x y : X) :
    (∑ g : G, if g • x = y then (1 / (Nat.card G : ℝ)) else 0) =
      (Nat.card {g : G // g • x = y} : ℝ) / Nat.card G := by
  classical
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one_div]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem uniform_mass_of_mem_orbit [Fintype G] [DecidableEq X] (x y : X)
    (hy : y ∈ MulAction.orbit G x) :
    (∑ g : G, if g • x = y then (1 / (Nat.card G : ℝ)) else 0) =
      1 / Nat.card (MulAction.orbit G x) := by
  rw [uniform_mass_eq_fiber_probability]
  exact orbit_fiber_probability x y hy

theorem uniform_mass_of_not_mem_orbit [Fintype G] [DecidableEq X] (x y : X)
    (hy : y ∉ MulAction.orbit G x) :
    (∑ g : G, if g • x = y then (1 / (Nat.card G : ℝ)) else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro g _
  apply ite_eq_right
  intro hg
  exact hy ⟨g, hg⟩

end Problem355.OrbitUniform

end OAI

-- OAI.Geometry.HeilbronnTriangle.Definitions
namespace OAI


noncomputable section

namespace Problem355

abbrev Point := ℝ × ℝ

def triangleArea (p q r : Point) : ℝ :=
  abs ((q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)) / 2

def pointInUnitSquare (p : Point) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1

def pointsInUnitSquare (P : Finset Point) : Prop := by
  classical
  exact ∀ p, p ∈ P → pointInUnitSquare p

def triangleAreasAtLeast (P : Finset Point) (a : ℝ) : Prop := by
  classical
  exact ∀ p, p ∈ P → ∀ q, q ∈ P → ∀ r, r ∈ P →
    p ≠ q → p ≠ r → q ≠ r → a ≤ triangleArea p q r

def hasTriangleAreaAtMost (P : Finset Point) (a : ℝ) : Prop := by
  classical
  exact ∃ p, p ∈ P ∧ ∃ q, q ∈ P ∧ ∃ r, r ∈ P ∧
    p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ triangleArea p q r ≤ a

def heilbronnD : ℕ := 41

def heilbronnM : ℕ := Nat.choose (4 * heilbronnD - 1) heilbronnD

def heilbronnT : ℕ := Nat.choose heilbronnM 3

@[irreducible] def heilbronnK : ℕ := heilbronnT ^ 2 + 1

def heilbronnExponent : ℝ :=
  1 / (100000 * (heilbronnK : ℝ))

def eventualAlmostUpperBound (epsilon : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → 3 ≤ n →
    ∀ P : Finset Point, P.card = n → pointsInUnitSquare P →
      hasTriangleAreaAtMost P
        (C * Real.rpow (n : ℝ) (-2 + epsilon))

end Problem355

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.CRTLifting
namespace OAI


namespace Problem355.CRT

abbrev ResidueLift (M L a : ℕ) := {x : Fin (L * M) // x.val % M = a}

def residueLiftEquiv (M L a : ℕ) (hM : 0 < M) (ha : a < M) :
    ResidueLift M L a ≃ Fin L where
  toFun x := ⟨x.val.val / M, (Nat.div_lt_iff_lt_mul hM).2 x.val.isLt⟩
  invFun j := ⟨⟨a + M * j.val, by
    have hj := j.isLt
    nlinarith⟩, by
    change (a + M * j.val) % M = a
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]⟩
  left_inv x := by
    apply Subtype.ext
    apply Fin.ext
    change a + M * (x.val.val / M) = x.val.val
    calc
      a + M * (x.val.val / M) = x.val.val % M + M * (x.val.val / M) := by
        exact congrArg (fun z => z + M * (x.val.val / M)) x.property.symm
      _ = x.val.val := Nat.mod_add_div _ _
  right_inv j := by
    apply Fin.ext
    change (a + M * j.val) / M = j.val
    rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt ha, zero_add]

theorem card_residueLift (M L a : ℕ) (hM : 0 < M) (ha : a < M) :
    Fintype.card (ResidueLift M L a) = L := by
  simpa using Fintype.card_congr (residueLiftEquiv M L a hM ha)

abbrev DoubleResidueLift (h q L a b : ℕ) :=
  {x : Fin (L * (h * q)) // x.val % h = a ∧ x.val % q = b}

def crtRepresentative (h q : ℕ) (hc : h.Coprime q) (a b : ℕ) : ℕ :=
  Nat.chineseRemainder hc a b

 theorem doubleResidue_iff (h q a b x : ℕ) (hh : 0 < h) (hq : 0 < q)
    (hc : h.Coprime q) (ha : a < h) (hb : b < q) :
    (x % h = a ∧ x % q = b) ↔
      x % (h * q) = crtRepresentative h q hc a b := by
  have hr : crtRepresentative h q hc a b < h * q :=
    Nat.chineseRemainder_lt_mul hc a b (Nat.ne_of_gt hh) (Nat.ne_of_gt hq)
  have hrep := (Nat.chineseRemainder hc a b).property
  change (x % h = a ∧ x % q = b) ↔
    x % (h * q) = (Nat.chineseRemainder hc a b).val
  change (Nat.chineseRemainder hc a b).val < h * q at hr
  rw [← Nat.mod_eq_of_lt hr]
  change (x % h = a ∧ x % q = b) ↔
    Nat.ModEq (h * q) x (Nat.chineseRemainder hc a b).val
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
  constructor
  · rintro ⟨hxa, hxb⟩
    constructor
    · exact (show Nat.ModEq h x a from by simpa [Nat.ModEq, Nat.mod_eq_of_lt ha] using hxa).trans hrep.1.symm
    · exact (show Nat.ModEq q x b from by simpa [Nat.ModEq, Nat.mod_eq_of_lt hb] using hxb).trans hrep.2.symm
  · rintro ⟨hxa, hxb⟩
    constructor
    · simpa [Nat.ModEq, Nat.mod_eq_of_lt ha] using hxa.trans hrep.1
    · simpa [Nat.ModEq, Nat.mod_eq_of_lt hb] using hxb.trans hrep.2

def doubleResidueLiftEquiv (h q L a b : ℕ) (hh : 0 < h) (hq : 0 < q)
    (hc : h.Coprime q) (ha : a < h) (hb : b < q) :
    DoubleResidueLift h q L a b ≃ Fin L :=
  (Equiv.subtypeEquivRight fun (x : Fin (L * (h * q))) => doubleResidue_iff h q a b x.val hh hq hc ha hb).trans
    (residueLiftEquiv (h * q) L (crtRepresentative h q hc a b)
      (Nat.mul_pos hh hq)
      (Nat.chineseRemainder_lt_mul hc a b (Nat.ne_of_gt hh) (Nat.ne_of_gt hq)))

theorem card_doubleResidueLift (h q L a b : ℕ) (hh : 0 < h) (hq : 0 < q)
    (hc : h.Coprime q) (ha : a < h) (hb : b < q) :
    Fintype.card (DoubleResidueLift h q L a b) = L := by
  simpa using Fintype.card_congr (doubleResidueLiftEquiv h q L a b hh hq hc ha hb)

abbrev ResidueBox (h q L d : ℕ) (a b : Fin d → ℕ) :=
  {u : Fin d → Fin (L * (h * q)) //
    ∀ i, (u i).val % h = a i ∧ (u i).val % q = b i}

theorem card_residueBox (h q L d : ℕ) (hh : 0 < h) (hq : 0 < q)
    (hc : h.Coprime q) (a b : Fin d → ℕ)
    (ha : ∀ i, a i < h) (hb : ∀ i, b i < q) :
    Fintype.card (ResidueBox h q L d a b) = L ^ d := by
  calc
    Fintype.card (ResidueBox h q L d a b) =
        Fintype.card (∀ i : Fin d, DoubleResidueLift h q L (a i) (b i)) :=
      Fintype.card_congr (Equiv.subtypePiEquivPi
        (β := fun _ : Fin d => Fin (L * (h * q)))
        (p := fun i x => x.val % h = a i ∧ x.val % q = b i))
    _ = ∏ i : Fin d, Fintype.card (DoubleResidueLift h q L (a i) (b i)) :=
      Fintype.card_pi
    _ = L ^ d := by
      simp [card_doubleResidueLift h q L _ _ hh hq hc, ha, hb]

theorem card_column_lifts (h q L : ℕ) (hh : 0 < h) (hq : 0 < q)
    (hc : h.Coprime q) (a b : Fin 3 → ℕ)
    (ha : ∀ i, a i < h) (hb : ∀ i, b i < q) :
    Fintype.card (ResidueBox h q L 3 a b) = L ^ 3 :=
  card_residueBox h q L 3 hh hq hc a b ha hb

theorem translate_box_length (h q L x : ℕ) :
    (L * (h * q) + x) % h = x % h ∧
    (L * (h * q) + x) % q = x % q := by
  constructor <;> simp [Nat.add_mod, Nat.mul_mod]

def intervalEquiv (N : ℕ) (t : ℤ) : Fin N ≃ Set.Ico t (t + N) where
  toFun j := ⟨t + j.val, by constructor <;> omega⟩
  invFun x := ⟨(x.val - t).toNat, by
    have hx : t ≤ x.val ∧ x.val < t + N := x.property
    omega⟩
  left_inv j := by
    apply Fin.ext
    simp
  right_inv x := by
    apply Subtype.ext
    have hx : t ≤ x.val ∧ x.val < t + N := x.property
    change t + ↑(x.val - t).toNat = x.val
    omega

abbrev IntegerDoubleResidueLift (h q L a b : ℕ) (t : ℤ) :=
  {x : Set.Ico t (t + (L * (h * q) : ℕ)) //
    x.val % (h : ℤ) = (a : ℤ) ∧ x.val % (q : ℤ) = (b : ℤ)}

def integerDoubleResidueLiftEquiv (h q L a b : ℕ) (t : ℤ)
    (htH : t % (h : ℤ) = 0) (htQ : t % (q : ℤ) = 0) :
    DoubleResidueLift h q L a b ≃ IntegerDoubleResidueLift h q L a b t :=
  Equiv.subtypeEquiv (intervalEquiv (L * (h * q)) t) (by
    intro x
    change (x.val % h = a ∧ x.val % q = b) ↔
      ((t + (x.val : ℤ)) % (h : ℤ) = (a : ℤ) ∧
       (t + (x.val : ℤ)) % (q : ℤ) = (b : ℤ))
    simp only [Int.add_emod, htH, htQ, zero_add, Nat.mod_mod,
      ← Int.natCast_mod, Int.natCast_inj])

theorem card_integerDoubleResidueLift (h q L a b : ℕ) (hh : 0 < h) (hq : 0 < q)
    (hc : h.Coprime q) (ha : a < h) (hb : b < q) (t : ℤ)
    (htH : t % (h : ℤ) = 0) (htQ : t % (q : ℤ) = 0) :
    Fintype.card (IntegerDoubleResidueLift h q L a b t) = L := by
  rw [← Fintype.card_congr (integerDoubleResidueLiftEquiv h q L a b t htH htQ)]
  exact card_doubleResidueLift h q L a b hh hq hc ha hb

abbrev IntegerResidueBox (h q L d : ℕ) (a b : Fin d → ℕ) (t : Fin d → ℤ) :=
  ∀ i, IntegerDoubleResidueLift h q L (a i) (b i) (t i)

theorem card_integerResidueBox (h q L d : ℕ) (hh : 0 < h) (hq : 0 < q)
    (hc : h.Coprime q) (a b : Fin d → ℕ)
    (ha : ∀ i, a i < h) (hb : ∀ i, b i < q) (t : Fin d → ℤ)
    (htH : ∀ i, t i % (h : ℤ) = 0) (htQ : ∀ i, t i % (q : ℤ) = 0) :
    Fintype.card (IntegerResidueBox h q L d a b t) = L ^ d := by
  change Fintype.card (∀ i, IntegerDoubleResidueLift h q L (a i) (b i) (t i)) = _
  rw [Fintype.card_pi]
  simp [card_integerDoubleResidueLift h q L _ _ hh hq hc, ha, hb, htH, htQ]

def integerBoxColumn {h q L d : ℕ} {a b : Fin d → ℕ} {t : Fin d → ℤ}
    (u : IntegerResidueBox h q L d a b t) : Fin d → ℤ :=
  fun i => (u i).val.val

theorem integerBoxColumn_injective {h q L d : ℕ} {a b : Fin d → ℕ} {t : Fin d → ℤ} :
    Function.Injective (@integerBoxColumn h q L d a b t) := by
  intro u v huv
  funext i
  apply Subtype.ext
  apply Subtype.ext
  exact congrFun huv i

noncomputable def integerColumnLifts (h q L d : ℕ) (a b : Fin d → ℕ) (t : Fin d → ℤ) :
    Finset (Fin d → ℤ) := by
  classical
  exact Finset.univ.image (@integerBoxColumn h q L d a b t)

 theorem mem_integerColumnLifts_iff (h q L d : ℕ) (a b : Fin d → ℕ) (t v : Fin d → ℤ) :
    v ∈ integerColumnLifts h q L d a b t ↔
      ∀ i, (t i ≤ v i ∧ v i < t i + (L * (h * q) : ℕ)) ∧
        v i % (h : ℤ) = (a i : ℤ) ∧ v i % (q : ℤ) = (b i : ℤ) := by
  classical
  simp only [integerColumnLifts, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, rfl⟩ i
    exact ⟨(u i).val.property, (u i).property⟩
  · intro hv
    exact ⟨fun i => ⟨⟨v i, (hv i).1⟩, (hv i).2⟩, rfl⟩

theorem card_integerColumnLifts (h q L d : ℕ) (hh : 0 < h) (hq : 0 < q)
    (hc : h.Coprime q) (a b : Fin d → ℕ)
    (ha : ∀ i, a i < h) (hb : ∀ i, b i < q) (t : Fin d → ℤ)
    (htH : ∀ i, t i % (h : ℤ) = 0) (htQ : ∀ i, t i % (q : ℤ) = 0) :
    (integerColumnLifts h q L d a b t).card = L ^ d := by
  classical
  rw [integerColumnLifts, Finset.card_image_of_injective _ integerBoxColumn_injective,
    Finset.card_univ]
  exact card_integerResidueBox h q L d hh hq hc a b ha hb t htH htQ

end Problem355.CRT

noncomputable section

namespace Problem355.CRT

def zmodResidueLiftEquiv (m t : ℕ) [NeZero m] (r : ZMod m) :
    {x : Fin (t * m) // (x.val : ZMod m) = r} ≃ Fin t where
  toFun x := x.val.divNat
  invFun y := ⟨finProdFinEquiv (y, ⟨r.val, r.val_lt⟩), by
    change ((r.val + m * y.val : ℕ) : ZMod m) = r
    simp⟩
  left_inv x := by
    apply Subtype.ext
    apply Fin.ext
    change r.val + m * (x.val.val / m) = x.val.val
    have hr : x.val.val % m = r.val := by
      simpa using congrArg ZMod.val x.property
    rw [← hr]
    exact Nat.mod_add_div _ _
  right_inv y := by
    apply Fin.ext
    change (r.val + m * y.val) / m = y.val
    rw [Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (NeZero.ne m)),
      Nat.div_eq_of_lt r.val_lt, Nat.zero_add]

theorem card_residue_lifts (m t : ℕ) [NeZero m] (r : ZMod m) :
    Fintype.card {x : Fin (t * m) // (x.val : ZMod m) = r} = t := by
  rw [Fintype.card_congr (zmodResidueLiftEquiv m t r), Fintype.card_fin]

theorem crt_residue_iff (h q : ℕ) (hc : h.Coprime q)
    (a : ZMod h) (b : ZMod q) (x : ℕ) :
    ((x : ZMod h) = a ∧ (x : ZMod q) = b) ↔
      (x : ZMod (h * q)) = (ZMod.chineseRemainder hc).symm (a, b) := by
  constructor
  · intro hx
    apply (ZMod.chineseRemainder hc).injective
    simpa only [map_natCast, RingEquiv.apply_symm_apply, Prod.ext_iff, Prod.fst_natCast, Prod.snd_natCast] using hx
  · intro hx
    have hh := congrArg (ZMod.chineseRemainder hc) hx
    simpa only [map_natCast, RingEquiv.apply_symm_apply, Prod.ext_iff, Prod.fst_natCast, Prod.snd_natCast] using hh

def crtLiftEquiv (h q t : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (a : ZMod h) (b : ZMod q) :
    {x : Fin (t * (h * q)) //
      (x.val : ZMod h) = a ∧ (x.val : ZMod q) = b} ≃ Fin t :=
  (Equiv.subtypeEquivRight fun (x : Fin (t * (h * q))) => crt_residue_iff h q hc a b x.val).trans
    (zmodResidueLiftEquiv (h * q) t ((ZMod.chineseRemainder hc).symm (a, b)))

theorem card_crt_lifts (h q t : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (a : ZMod h) (b : ZMod q) :
    Fintype.card {x : Fin (t * (h * q)) //
      (x.val : ZMod h) = a ∧ (x.val : ZMod q) = b} = t := by
  rw [Fintype.card_congr (crtLiftEquiv h q t hc a b), Fintype.card_fin]

def crtVectorLiftEquiv (h q t d : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (a : Fin d → ZMod h) (b : Fin d → ZMod q) :
    {x : Fin d → Fin (t * (h * q)) // ∀ i,
      ((x i).val : ZMod h) = a i ∧ ((x i).val : ZMod q) = b i} ≃
      (Fin d → Fin t) :=
  Equiv.subtypePiEquivPi.trans
    (Equiv.piCongrRight fun i => crtLiftEquiv h q t hc (a i) (b i))

theorem card_crt_vector_lifts (h q t d : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (a : Fin d → ZMod h) (b : Fin d → ZMod q) :
    Fintype.card {x : Fin d → Fin (t * (h * q)) // ∀ i,
      ((x i).val : ZMod h) = a i ∧ ((x i).val : ZMod q) = b i} = t ^ d := by
  rw [Fintype.card_congr (crtVectorLiftEquiv h q t d hc a b)]
  simp

def intIntervalEquiv (N : ℕ) (s : ℤ) : Fin N ≃ Set.Ico s (s + N) where
  toFun x := ⟨s + x.val, by
    constructor
    · omega
    · have hx := x.is_lt
      omega⟩
  invFun x := ⟨(x.val - s).toNat, by
    rcases x.property with ⟨hx0, hx1⟩
    omega⟩
  left_inv x := by
    apply Fin.ext
    simp
  right_inv x := by
    apply Subtype.ext
    rcases x.property with ⟨hx0, hx1⟩
    dsimp
    omega

def intCRTLiftEquiv (h q t : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (s : ℤ) (a : ZMod h) (b : ZMod q) :
    {x : Set.Ico s (s + (t * (h * q) : ℕ)) //
      (x.val : ZMod h) = a ∧ (x.val : ZMod q) = b} ≃ Fin t := by
  let e := (intIntervalEquiv (t * (h * q)) s).subtypeEquiv
    (p := fun x => (x.val : ZMod h) = a - (s : ZMod h) ∧
      (x.val : ZMod q) = b - (s : ZMod q))
    (q := fun x => (x.val : ZMod h) = a ∧ (x.val : ZMod q) = b)
    (by
      intro x
      change ((x.val : ZMod h) = a - (s : ZMod h) ∧
        (x.val : ZMod q) = b - (s : ZMod q)) ↔
        (((s + x.val : ℤ) : ZMod h) = a ∧ ((s + x.val : ℤ) : ZMod q) = b)
      simp only [eq_sub_iff_add_eq, Int.cast_add, Int.cast_natCast]
      simp only [add_comm])
  exact e.symm.trans (crtLiftEquiv h q t hc (a - (s : ZMod h)) (b - (s : ZMod q)))

theorem card_int_crt_lifts (h q t : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (s : ℤ) (a : ZMod h) (b : ZMod q) :
    Fintype.card {x : Set.Ico s (s + (t * (h * q) : ℕ)) //
      (x.val : ZMod h) = a ∧ (x.val : ZMod q) = b} = t := by
  rw [Fintype.card_congr (intCRTLiftEquiv h q t hc s a b), Fintype.card_fin]

def intCRTVectorLiftEquiv (h q t d : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (s : Fin d → ℤ)
    (a : Fin d → ZMod h) (b : Fin d → ZMod q) :
    {x : (i : Fin d) → Set.Ico (s i) (s i + (t * (h * q) : ℕ)) // ∀ i,
      ((x i).val : ZMod h) = a i ∧ ((x i).val : ZMod q) = b i} ≃
      (Fin d → Fin t) :=
  Equiv.subtypePiEquivPi.trans
    (Equiv.piCongrRight fun i => intCRTLiftEquiv h q t hc (s i) (a i) (b i))

theorem card_int_crt_vector_lifts (h q t d : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (s : Fin d → ℤ)
    (a : Fin d → ZMod h) (b : Fin d → ZMod q) :
    Fintype.card
      {x : (i : Fin d) → Set.Ico (s i) (s i + (t * (h * q) : ℕ)) // ∀ i,
        ((x i).val : ZMod h) = a i ∧ ((x i).val : ZMod q) = b i} = t ^ d := by
  rw [Fintype.card_congr (intCRTVectorLiftEquiv h q t d hc s a b)]
  simp

theorem card_int_crt_vector_lifts_of_dvd (h q N d : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hN : h * q ∣ N) (s : Fin d → ℤ)
    (a : Fin d → ZMod h) (b : Fin d → ZMod q) :
    Fintype.card
      {x : (i : Fin d) → Set.Ico (s i) (s i + N) // ∀ i,
        ((x i).val : ZMod h) = a i ∧ ((x i).val : ZMod q) = b i} =
      (N / (h * q)) ^ d := by
  have heq : N / (h * q) * (h * q) = N := Nat.div_mul_cancel hN
  have H := card_int_crt_vector_lifts h q (N / (h * q)) d hc s a b
  rw [heq] at H
  exact H

theorem int_crt_vector_lifts_nonempty (h q t d : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (ht : 0 < t) (s : Fin d → ℤ)
    (a : Fin d → ZMod h) (b : Fin d → ZMod q) :
    Nonempty
      {x : (i : Fin d) → Set.Ico (s i) (s i + (t * (h * q) : ℕ)) // ∀ i,
        ((x i).val : ZMod h) = a i ∧ ((x i).val : ZMod q) = b i} :=
  ⟨(intCRTVectorLiftEquiv h q t d hc s a b).symm (fun _ => ⟨0, ht⟩)⟩

end Problem355.CRT

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.LiftingProbability
namespace OAI


noncomputable section

open scoped BigOperators

namespace Problem355.LiftingProbability

theorem sum_comp_of_constant_fibres {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (M : ℕ)
    (hf : ∀ y, (Finset.univ.filter (fun x => f x = y)).card = M)
    (p : Y → ℝ) :
    (∑ x, p (f x)) = (M : ℝ) * ∑ y, p y := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ f (fun x => p (f x)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  calc
    (∑ x ∈ Finset.univ.filter (fun x => f x = y), p (f x)) =
        ∑ _x ∈ Finset.univ.filter (fun x => f x = y), p y := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ = (M : ℝ) * p y := by simp [hf]

theorem sum_uniform_lift {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (M : ℕ) (hM : 0 < M)
    (hf : ∀ y, (Finset.univ.filter (fun x => f x = y)).card = M)
    (p : Y → ℝ) (hp : ∑ y, p y = 1) :
    (∑ x, p (f x) / (M : ℝ)) = 1 := by
  classical
  rw [← Finset.sum_div, sum_comp_of_constant_fibres f M hf p, hp, mul_one]
  exact div_self (by exact_mod_cast Nat.ne_of_gt hM)

abbrev TripleIn {B : Type*} (V : Finset B) (b : Fin 3 → B) : Prop :=
  ∀ i, b i ∈ V

theorem card_triples {B : Type*} [Fintype B] [DecidableEq B] (V : Finset B) :
    (Finset.univ.filter (TripleIn V)).card = V.card ^ 3 := by
  classical
  calc
    (Finset.univ.filter (TripleIn V)).card = Fintype.card {b : Fin 3 → B // TripleIn V b} :=
      (Fintype.card_subtype _).symm
    _ = Fintype.card (Fin 3 → V) := by
      exact Fintype.card_congr (Equiv.subtypePiEquivPi
        (β := fun _ : Fin 3 => B) (p := fun _ b => b ∈ V))
    _ = V.card ^ 3 := by simp

def inclusionMass {Ω B : Type*} [Fintype Ω]
    (w : Ω → ℝ) (V : Ω → Finset B) (b : Fin 3 → B) : ℝ := by
  classical
  exact ∑ ω, if TripleIn (V ω) b then w ω else 0

 theorem inclusionMass_nonneg {Ω B : Type*} [Fintype Ω]
    (w : Ω → ℝ) (V : Ω → Finset B) (hw : ∀ ω, 0 ≤ w ω) (b : Fin 3 → B) :
    0 ≤ inclusionMass w V b := by
  classical
  unfold inclusionMass
  exact Finset.sum_nonneg fun ω _ => by split_ifs <;> simp_all

theorem sum_inclusionMass {Ω B : Type*} [Fintype Ω] [Fintype B]
    (w : Ω → ℝ) (V : Ω → Finset B) (s : ℕ)
    (hV : ∀ ω, (V ω).card = s) (hw : ∑ ω, w ω = 1) :
    (∑ b : Fin 3 → B, inclusionMass w V b) = (s : ℝ) ^ 3 := by
  classical
  simp only [inclusionMass]
  rw [Finset.sum_comm]
  calc
    (∑ ω, ∑ b : Fin 3 → B, if TripleIn (V ω) b then w ω else 0) =
        ∑ ω, (s : ℝ) ^ 3 * w ω := by
      apply Finset.sum_congr rfl
      intro ω hω
      rw [← Finset.sum_filter]
      simp [card_triples, hV]
    _ = (s : ℝ) ^ 3 := by rw [← Finset.mul_sum, hw, mul_one]

def mainMass {A : Type*} (O : Finset A) (a : A) : ℝ := by
  classical
  exact if a ∈ O then 1 / (O.card : ℝ) else 0

theorem mainMass_nonneg {A : Type*} (O : Finset A) (a : A) : 0 ≤ mainMass O a := by
  classical
  unfold mainMass
  split_ifs <;> positivity

theorem sum_mainMass {A : Type*} [Fintype A] (O : Finset A) (hO : O.Nonempty) :
    (∑ a, mainMass O a) = 1 := by
  classical
  unfold mainMass
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hc : (O.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hO
  exact mul_one_div_cancel hc

def auxiliaryMass {Ω B : Type*} [Fintype Ω]
    (w : Ω → ℝ) (V : Ω → Finset B) (s : ℕ) (b : Fin 3 → B) : ℝ :=
  inclusionMass w V b / (s : ℝ) ^ 3

theorem auxiliaryMass_nonneg {Ω B : Type*} [Fintype Ω]
    (w : Ω → ℝ) (V : Ω → Finset B) (s : ℕ) (hw : ∀ ω, 0 ≤ w ω) (b : Fin 3 → B) :
    0 ≤ auxiliaryMass w V s b :=
  div_nonneg (inclusionMass_nonneg w V hw b) (pow_nonneg (Nat.cast_nonneg _) _)

theorem sum_auxiliaryMass {Ω B : Type*} [Fintype Ω] [Fintype B]
    (w : Ω → ℝ) (V : Ω → Finset B) (s : ℕ) (hs : 0 < s)
    (hV : ∀ ω, (V ω).card = s) (hw : ∑ ω, w ω = 1) :
    (∑ b : Fin 3 → B, auxiliaryMass w V s b) = 1 := by
  classical
  unfold auxiliaryMass
  rw [← Finset.sum_div, sum_inclusionMass w V s hV hw]
  exact div_self (pow_ne_zero _ (by exact_mod_cast Nat.ne_of_gt hs))

def residueMass {A Ω B : Type*} [Fintype Ω]
    (O : Finset A) (w : Ω → ℝ) (V : Ω → Finset B) (s : ℕ)
    (r : A × (Fin 3 → B)) : ℝ :=
  mainMass O r.1 * auxiliaryMass w V s r.2

theorem sum_residueMass {A Ω B : Type*} [Fintype A] [Fintype Ω] [Fintype B]
    (O : Finset A) (hO : O.Nonempty) (w : Ω → ℝ) (V : Ω → Finset B)
    (s : ℕ) (hs : 0 < s) (hV : ∀ ω, (V ω).card = s) (hw : ∑ ω, w ω = 1) :
    (∑ r, residueMass O w V s r) = 1 := by
  classical
  simp only [residueMass, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, sum_auxiliaryMass w V s hs hV hw, mul_one]
  exact sum_mainMass O hO

def liftedMass {X A Ω B : Type*} [Fintype Ω]
    (f : X → A) (g : X → (Fin 3 → B))
    (O : Finset A) (w : Ω → ℝ) (V : Ω → Finset B) (s M : ℕ) (x : X) : ℝ :=
  residueMass O w V s (f x, g x) / (M : ℝ)

theorem liftedMass_nonneg {X A Ω B : Type*} [Fintype Ω]
    (f : X → A) (g : X → (Fin 3 → B))
    (O : Finset A) (w : Ω → ℝ) (V : Ω → Finset B) (s M : ℕ)
    (hw : ∀ ω, 0 ≤ w ω) (x : X) :
    0 ≤ liftedMass f g O w V s M x :=
  div_nonneg (mul_nonneg (mainMass_nonneg O (f x))
    (auxiliaryMass_nonneg w V s hw (g x))) (Nat.cast_nonneg _)

theorem sum_liftedMass {X A Ω B : Type*} [Fintype X] [Fintype A] [Fintype Ω]
    [Fintype B] [DecidableEq A] [DecidableEq B]
    (f : X → A) (g : X → (Fin 3 → B))
    (O : Finset A) (hO : O.Nonempty) (w : Ω → ℝ) (V : Ω → Finset B)
    (s M : ℕ) (hs : 0 < s) (hM : 0 < M)
    (hV : ∀ ω, (V ω).card = s) (hw : ∑ ω, w ω = 1)
    (hf : ∀ r : A × (Fin 3 → B),
      (Finset.univ.filter (fun x => (f x, g x) = r)).card = M) :
    (∑ x, liftedMass f g O w V s M x) = 1 := by
  classical
  exact sum_uniform_lift (fun x => (f x, g x)) M hM hf
    (residueMass O w V s) (sum_residueMass O hO w V s hs hV hw)

def auxiliaryWeight {Ω B : Type*} [Fintype Ω]
    (q s : ℕ) (w : Ω → ℝ) (V : Ω → Finset B) (b : Fin 3 → B) : ℝ :=
  (((q : ℝ) ^ 3) / (s : ℝ)) ^ 3 * inclusionMass w V b

theorem lifting_normalization (h q L s o : ℝ) (z : ℝ)
    (hh : h ≠ 0) (hq : q ≠ 0) (hL : L ≠ 0) (hs : s ≠ 0) (ho : o ≠ 0) :
    (1 / o) * (z / s ^ 3) / L ^ 9 =
      h ^ 9 / ((L * (h * q)) ^ 9 * o) * ((q ^ 3 / s) ^ 3 * z) := by
  field_simp

theorem liftedMass_eq_weight {X A Ω B : Type*} [Fintype Ω] [DecidableEq A]
    (f : X → A) (g : X → (Fin 3 → B))
    (O : Finset A) (hO : O.Nonempty) (w : Ω → ℝ) (V : Ω → Finset B)
    (s h q L : ℕ) (hs : 0 < s) (hh : 0 < h) (hq : 0 < q) (hL : 0 < L) (x : X) :
    liftedMass f g O w V s (L ^ 9) x =
      if f x ∈ O then
        (h : ℝ) ^ 9 / ((L * (h * q) : ℕ) ^ 9 * (O.card : ℝ)) *
          auxiliaryWeight q s w V (g x)
      else 0 := by
  classical
  unfold liftedMass residueMass mainMass auxiliaryMass auxiliaryWeight
  split_ifs with hx
  · simp only [Nat.cast_pow, Nat.cast_mul]
    apply lifting_normalization
    · exact_mod_cast Nat.ne_of_gt hh
    · exact_mod_cast Nat.ne_of_gt hq
    · exact_mod_cast Nat.ne_of_gt hL
    · exact_mod_cast Nat.ne_of_gt hs
    · exact_mod_cast Finset.card_ne_zero.mpr hO
  · simp

theorem exact_lifting_identity {X A Ω B : Type*} [Fintype Ω] [DecidableEq A]
    (f : X → A) (g : X → (Fin 3 → B))
    (O : Finset A) (hO : O.Nonempty) (w : Ω → ℝ) (V : Ω → Finset B)
    (s h q L : ℕ) (hs : 0 < s) (hh : 0 < h) (hq : 0 < q) (hL : 0 < L)
    (E : Finset X) :
    (∑ x ∈ E, liftedMass f g O w V s (L ^ 9) x) =
      (h : ℝ) ^ 9 / ((L * (h * q) : ℕ) ^ 9 * (O.card : ℝ)) *
        ∑ x ∈ E.filter (fun x => f x ∈ O), auxiliaryWeight q s w V (g x) := by
  classical
  simp_rw [liftedMass_eq_weight f g O hO w V s h q L hs hh hq hL]
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  split_ifs <;> simp

def conditionalColumnMass {X A B : Type*}
    (f : X → A) (g : X → B) (a : A) (V : Finset B) (s L : ℕ) (x : X) : ℝ := by
  classical
  exact if f x = a ∧ g x ∈ V then 1 / ((s : ℝ) * (L : ℝ) ^ 3) else 0

theorem conditionalColumnMass_nonneg {X A B : Type*}
    (f : X → A) (g : X → B) (a : A) (V : Finset B) (s L : ℕ) (x : X) :
    0 ≤ conditionalColumnMass f g a V s L x := by
  classical
  unfold conditionalColumnMass
  split_ifs <;> positivity

theorem sum_conditionalColumnMass {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (f : X → A) (g : X → B) (a : A) (V : Finset B) (s L : ℕ)
    (hs : 0 < s) (hL : 0 < L) (hV : V.card = s)
    (hf : ∀ r : A × B, (Finset.univ.filter (fun x => (f x, g x) = r)).card = L ^ 3) :
    (∑ x, conditionalColumnMass f g a V s L x) = 1 := by
  classical
  have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
  let p : A × B → ℝ := fun r => (if r.1 = a then 1 else 0) * mainMass V r.2
  have hp : (∑ r, p r) = 1 := by
    dsimp [p]
    rw [Fintype.sum_prod_type]
    change (∑ x : A, ∑ y : B, ((if x = a then 1 else 0) : ℝ) * mainMass V y) = 1
    simp_rw [← Finset.mul_sum]
    simp_rw [sum_mainMass V hVne]
    simp only [mul_one]
    simp
  have hnormal := sum_uniform_lift (fun x => (f x, g x)) (L ^ 3)
    (pow_pos hL _) hf p hp
  calc
    (∑ x, conditionalColumnMass f g a V s L x) =
        ∑ x, p (f x, g x) / ((L ^ 3 : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro x hx
      dsimp [p]
      by_cases hfa : f x = a <;> by_cases hgv : g x ∈ V <;>
        simp [conditionalColumnMass, mainMass, hfa, hgv, hV, div_eq_mul_inv, mul_inv_rev,
          mul_comm]
    _ = 1 := hnormal

theorem product_conditionalColumnMass {X A B : Type*} [DecidableEq A] [DecidableEq B]
    (f : X → A) (g : X → B) (a : Fin 3 → A) (V : Finset B) (s L : ℕ)
    (x : Fin 3 → X) :
    (∏ i, conditionalColumnMass f g (a i) V s L (x i)) =
      if (fun i => f (x i)) = a ∧ TripleIn V (fun i => g (x i)) then
        1 / ((s : ℝ) ^ 3 * (L : ℝ) ^ 9) else 0 := by
  classical
  have hp : (∀ i, f (x i) = a i ∧ g (x i) ∈ V) ↔
      (fun i => f (x i)) = a ∧ TripleIn V (fun i => g (x i)) := by
    simp only [TripleIn, funext_iff, forall_and]
  by_cases hall : ∀ i, f (x i) = a i ∧ g (x i) ∈ V
  · calc
      (∏ i, conditionalColumnMass f g (a i) V s L (x i)) =
          ∏ _i : Fin 3, (1 : ℝ) / ((s : ℝ) * (L : ℝ) ^ 3) := by
        apply Finset.prod_congr rfl
        intro i hi
        simp [conditionalColumnMass, hall i]
      _ = _ := by simp [hp.mp hall, mul_pow, ← pow_mul]
  · obtain ⟨i, hi⟩ := not_forall.mp hall
    have hz : conditionalColumnMass f g (a i) V s L (x i) = 0 := by
      simp [conditionalColumnMass, hi]
    have hzero : (∏ i, conditionalColumnMass f g (a i) V s L (x i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hz
    have hnot : ¬ ((fun i => f (x i)) = a ∧ TripleIn V (fun i => g (x i))) :=
      fun h => hall (hp.mpr h)
    rw [hzero]
    simp [hnot]

theorem sum_independent_indicators {Θ Ω : Type*} [Fintype Θ] [Fintype Ω]
    (ρ : Θ → ℝ) (w : Ω → ℝ) (P : Θ → Prop) (Q : Ω → Prop)
    [DecidablePred P] [DecidablePred Q] (K : ℝ) :
    (∑ θ, ρ θ * ∑ ω, w ω * (if P θ ∧ Q ω then K else 0)) =
      (∑ θ, if P θ then ρ θ else 0) * (∑ ω, if Q ω then w ω else 0) * K := by
  classical
  calc
    (∑ θ, ρ θ * ∑ ω, w ω * (if P θ ∧ Q ω then K else 0)) =
        ∑ θ, (if P θ then ρ θ else 0) * ((∑ ω, if Q ω then w ω else 0) * K) := by
      apply Finset.sum_congr rfl
      intro θ hθ
      by_cases hP : P θ
      · simp only [hP, true_and, ite_true]
        congr 1
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro ω hω
        by_cases hQ : Q ω <;> simp [hQ]
      · simp [hP]
    _ = _ := by rw [← Finset.sum_mul, mul_assoc]

def pushforwardMass {Θ A : Type*} [Fintype Θ]
    (ρ : Θ → ℝ) (F : Θ → A) (a : A) : ℝ := by
  classical
  exact ∑ θ, if a = F θ then ρ θ else 0

theorem averaged_columns_eq_liftedMass
    {X A B Θ Ω : Type*} [Fintype Θ] [Fintype Ω]
    (f : X → A) (g : X → B) (F : Θ → (Fin 3 → A))
    (ρ : Θ → ℝ) (w : Ω → ℝ) (V : Ω → Finset B)
    (O : Finset (Fin 3 → A)) (s L : ℕ)
    (hpush : ∀ a, pushforwardMass ρ F a = mainMass O a)
    (x : Fin 3 → X) :
    (∑ θ, ρ θ * ∑ ω, w ω *
      ∏ i, conditionalColumnMass f g (F θ i) (V ω) s L (x i)) =
      liftedMass (fun x i => f (x i)) (fun x i => g (x i))
        O w V s (L ^ 9) x := by
  classical
  simp_rw [product_conditionalColumnMass]
  rw [sum_independent_indicators]
  have hmain : (∑ θ, if (fun i => f (x i)) = F θ then ρ θ else 0) =
      mainMass O (fun i => f (x i)) := by
    calc
      (∑ θ, if (fun i => f (x i)) = F θ then ρ θ else 0) =
          pushforwardMass ρ F (fun i => f (x i)) := by
        unfold pushforwardMass
        apply Finset.sum_congr rfl
        intro θ hθ
        by_cases h : (fun i => f (x i)) = F θ <;> simp [h]
      _ = _ := hpush _
  rw [hmain]
  unfold liftedMass residueMass auxiliaryMass inclusionMass
  simp only [Nat.cast_pow, div_eq_mul_inv, mul_inv_rev]
  ring

end Problem355.LiftingProbability

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.IntegerSampling
namespace OAI


noncomputable section

namespace Problem355.IntegerSampling

abbrev Box (N d : ℕ) (shift : Fin d → ℤ) :=
  (i : Fin d) → Set.Ico (shift i) (shift i + N)

def residue (m : ℕ) {N d : ℕ} {shift : Fin d → ℤ} (x : Box N d shift) :
    Fin d → ZMod m := fun i => ((x i).val : ZMod m)

theorem card_joint_residue_fibre (h q L d : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (shift : Fin d → ℤ)
    (r : (Fin d → ZMod h) × (Fin d → ZMod q)) :
    (Finset.univ.filter (fun x : Box (L * (h * q)) d shift =>
      (residue h x, residue q x) = r)).card = L ^ d := by
  classical
  calc
    (Finset.univ.filter (fun x : Box (L * (h * q)) d shift =>
      (residue h x, residue q x) = r)).card =
        Fintype.card {x : Box (L * (h * q)) d shift //
          (residue h x, residue q x) = r} := (Fintype.card_subtype _).symm
    _ = Fintype.card {x : Box (L * (h * q)) d shift // ∀ i,
        ((x i).val : ZMod h) = r.1 i ∧ ((x i).val : ZMod q) = r.2 i} := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight fun x => by
        simp only [Prod.ext_iff, residue, funext_iff, forall_and]
    _ = L ^ d := CRT.card_int_crt_vector_lifts h q L d hc shift r.1 r.2

def columnLaw (h q L : ℕ) (shift : Fin 3 → ℤ)
    (a : Fin 3 → ZMod h) (V : Finset (Fin 3 → ZMod q)) (s : ℕ)
    (x : Box (L * (h * q)) 3 shift) : ℝ :=
  LiftingProbability.conditionalColumnMass (residue h) (residue q) a V s L x

 theorem columnLaw_nonneg (h q L : ℕ) (shift : Fin 3 → ℤ)
    (a : Fin 3 → ZMod h) (V : Finset (Fin 3 → ZMod q)) (s : ℕ)
    (x : Box (L * (h * q)) 3 shift) : 0 ≤ columnLaw h q L shift a V s x :=
  LiftingProbability.conditionalColumnMass_nonneg (residue h) (residue q) a V s L x

theorem sum_columnLaw (h q L : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hL : 0 < L) (shift : Fin 3 → ℤ)
    (a : Fin 3 → ZMod h) (V : Finset (Fin 3 → ZMod q)) (s : ℕ)
    (hs : 0 < s) (hV : V.card = s) :
    (∑ x, columnLaw h q L shift a V s x) = 1 := by
  classical
  apply LiftingProbability.sum_conditionalColumnMass (residue h) (residue q)
    a V s L hs hL hV
  exact card_joint_residue_fibre h q L 3 hc shift

theorem card_triple_joint_residue_fibre (h q L : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (shift : Fin 3 → ℤ)
    (r : (Fin 3 → Fin 3 → ZMod h) × (Fin 3 → Fin 3 → ZMod q)) :
    (Finset.univ.filter (fun x : Fin 3 → Box (L * (h * q)) 3 shift =>
      ((fun i => residue h (x i)), (fun i => residue q (x i))) = r)).card = L ^ 9 := by
  classical
  calc
    (Finset.univ.filter (fun x : Fin 3 → Box (L * (h * q)) 3 shift =>
      ((fun i => residue h (x i)), (fun i => residue q (x i))) = r)).card =
        Fintype.card {x : Fin 3 → Box (L * (h * q)) 3 shift //
          ((fun i => residue h (x i)), (fun i => residue q (x i))) = r} :=
      (Fintype.card_subtype _).symm
    _ = Fintype.card {x : Fin 3 → Box (L * (h * q)) 3 shift // ∀ i,
        (residue h (x i), residue q (x i)) = (r.1 i, r.2 i)} := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight fun x => by
        simp only [Prod.ext_iff, funext_iff, forall_and]
    _ = Fintype.card (∀ i : Fin 3, {x : Box (L * (h * q)) 3 shift //
        (residue h x, residue q x) = (r.1 i, r.2 i)}) :=
      Fintype.card_congr (Equiv.subtypePiEquivPi
        (β := fun _ : Fin 3 => Box (L * (h * q)) 3 shift)
        (p := fun i x => (residue h x, residue q x) = (r.1 i, r.2 i)))
    _ = ∏ i : Fin 3, Fintype.card {x : Box (L * (h * q)) 3 shift //
        (residue h x, residue q x) = (r.1 i, r.2 i)} := Fintype.card_pi
    _ = L ^ 9 := by
      simp only [Fintype.card_subtype, card_joint_residue_fibre h q L 3 hc shift,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

theorem sum_tripleLaw {Ω : Type*} [Fintype Ω]
    (h q L : ℕ) [NeZero h] [NeZero q] (hc : h.Coprime q) (hL : 0 < L)
    (shift : Fin 3 → ℤ) (O : Finset (Fin 3 → Fin 3 → ZMod h)) (hO : O.Nonempty)
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q)) (s : ℕ) (hs : 0 < s)
    (hV : ∀ ω, (V ω).card = s) (hw : ∑ ω, w ω = 1) :
    (∑ x : Fin 3 → Box (L * (h * q)) 3 shift,
      LiftingProbability.liftedMass (fun x i => residue h (x i))
        (fun x i => residue q (x i)) O w V s (L ^ 9) x) = 1 := by
  classical
  apply LiftingProbability.sum_liftedMass _ _ O hO w V s (L ^ 9) hs (pow_pos hL _) hV hw
  exact card_triple_joint_residue_fibre h q L hc shift

def samplingShift (N : ℕ) : Fin 3 → ℤ := ![0, 0, (N : ℤ)]

def project {N : ℕ} (x : Box N 3 (samplingShift N)) : Point :=
  (((x 0).val : ℝ) / ((x 2).val : ℝ), ((x 1).val : ℝ) / ((x 2).val : ℝ))

theorem project_in_unitSquare {N : ℕ} (hN : 0 < N)
    (x : Box N 3 (samplingShift N)) : pointInUnitSquare (project x) := by
  have hx : 0 ≤ (x 0).val ∧ (x 0).val < (N : ℤ) := by
    simpa [samplingShift] using (x 0).property
  have hy : 0 ≤ (x 1).val ∧ (x 1).val < (N : ℤ) := by
    simpa [samplingShift] using (x 1).property
  have hz : (N : ℤ) ≤ (x 2).val ∧ (x 2).val < (N : ℤ) + N := by
    exact (x 2).property
  have hzpos : 0 < ((x 2).val : ℝ) := by
    have : (0 : ℤ) < (x 2).val := lt_of_lt_of_le (by exact_mod_cast hN) hz.1
    exact_mod_cast this
  unfold pointInUnitSquare project
  exact ⟨div_nonneg (by exact_mod_cast hx.1) hzpos.le,
    (div_le_one hzpos).mpr (by exact_mod_cast hx.2.le.trans hz.1),
    div_nonneg (by exact_mod_cast hy.1) hzpos.le,
    (div_le_one hzpos).mpr (by exact_mod_cast hy.2.le.trans hz.1)⟩

end Problem355.IntegerSampling

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.OrbitSampling
namespace OAI


noncomputable section

namespace Problem355.OrbitSampling

def orbitFinset (G : Type*) {X : Type*} [Group G] [MulAction G X] [Fintype X]
    (x : X) : Finset X := by
  classical
  exact Finset.univ.filter (fun y => y ∈ MulAction.orbit G x)

 theorem mem_orbitFinset {G X : Type*} [Group G] [MulAction G X] [Fintype X]
    (x y : X) : y ∈ orbitFinset G x ↔ y ∈ MulAction.orbit G x := by
  classical
  simp [orbitFinset]

 theorem orbitFinset_nonempty {G X : Type*} [Group G] [MulAction G X] [Fintype X]
    (x : X) : (orbitFinset G x).Nonempty := by
  exact ⟨x, (mem_orbitFinset x x).mpr (MulAction.mem_orbit_self x)⟩

 theorem card_orbitFinset {G X : Type*} [Group G] [MulAction G X] [Fintype X]
    (x : X) : (orbitFinset G x).card = Nat.card (MulAction.orbit G x) := by
  classical
  simp only [orbitFinset, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem uniform_pushforward {G X : Type*} [Group G] [Fintype G]
    [MulAction G X] [Fintype X] (x y : X) :
    LiftingProbability.pushforwardMass (fun _ : G => 1 / (Nat.card G : ℝ))
      (fun g => g • x) y = LiftingProbability.mainMass (orbitFinset G x) y := by
  classical
  have hsum : LiftingProbability.pushforwardMass (fun _ : G => 1 / (Nat.card G : ℝ))
      (fun g => g • x) y =
      ∑ g : G, if g • x = y then 1 / (Nat.card G : ℝ) else 0 := by
    unfold LiftingProbability.pushforwardMass
    apply Finset.sum_congr rfl
    intro g hg
    by_cases h : g • x = y
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hsum]
  by_cases hy : y ∈ MulAction.orbit G x
  · rw [OrbitUniform.uniform_mass_of_mem_orbit x y hy]
    have hym := (mem_orbitFinset x y).mpr hy
    simp [LiftingProbability.mainMass, hym, card_orbitFinset]
  · rw [OrbitUniform.uniform_mass_of_not_mem_orbit x y hy]
    have hym : y ∉ orbitFinset G x := mt (mem_orbitFinset x y).mp hy
    simp [LiftingProbability.mainMass, hym]

abbrev MainGroup (h : ℕ) := Matrix.SpecialLinearGroup (Fin 3) (ZMod h)

theorem sl_averaged_columns_eq_liftedMass {Ω : Type*} [Fintype Ω]
    (h q L : ℕ) [NeZero h] [NeZero q] (shift : Fin 3 → ℤ)
    (C : Fin 3 → Fin 3 → ZMod h) (w : Ω → ℝ)
    (V : Ω → Finset (Fin 3 → ZMod q)) (s : ℕ)
    (x : Fin 3 → IntegerSampling.Box (L * (h * q)) 3 shift) :
    (∑ G : MainGroup h, (1 / (Nat.card (MainGroup h) : ℝ)) *
      ∑ ω, w ω * ∏ i,
        IntegerSampling.columnLaw h q L shift ((G • C) i) (V ω) s (x i)) =
      LiftingProbability.liftedMass
        (fun x i => IntegerSampling.residue h (x i))
        (fun x i => IntegerSampling.residue q (x i))
        (orbitFinset (MainGroup h) C) w V s (L ^ 9) x := by
  classical
  exact LiftingProbability.averaged_columns_eq_liftedMass
    (IntegerSampling.residue h) (IntegerSampling.residue q)
    (fun G : MainGroup h => G • C) (fun _ => 1 / (Nat.card (MainGroup h) : ℝ))
    w V (orbitFinset (MainGroup h) C) s L (uniform_pushforward C) x

theorem sl_action_transpose (h : ℕ) (G : MainGroup h)
    (C : Fin 3 → Fin 3 → ZMod h) :
    Matrix.transpose (G • C) = G.val * Matrix.transpose C := by
  ext i j
  rfl

theorem sl_action_det (h : ℕ) (G : MainGroup h)
    (C : Fin 3 → Fin 3 → ZMod h) :
    Matrix.det (Matrix.transpose (G • C)) = Matrix.det (Matrix.transpose C) := by
  rw [sl_action_transpose, Matrix.det_mul, G.property, one_mul]

def integralMatrix {N : ℕ} {shift : Fin 3 → ℤ}
    (x : Fin 3 → IntegerSampling.Box N 3 shift) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => (x j i).val

theorem integralMatrix_reduction_of_mem_orbit (h q L : ℕ) [NeZero h]
    (shift : Fin 3 → ℤ) (C : Fin 3 → Fin 3 → ZMod h)
    (x : Fin 3 → IntegerSampling.Box (L * (h * q)) 3 shift)
    (hx : (fun i => IntegerSampling.residue h (x i)) ∈ orbitFinset (MainGroup h) C) :
    ∃ G : MainGroup h, (integralMatrix x).map (Int.cast : ℤ → ZMod h) =
      G.val * Matrix.transpose C := by
  obtain ⟨G, hG⟩ := (mem_orbitFinset C _).mp hx
  refine ⟨G, ?_⟩
  change Matrix.transpose (fun i => IntegerSampling.residue h (x i)) = G.val * Matrix.transpose C
  rw [← hG, sl_action_transpose]

theorem sl_exact_lifting_identity {Ω : Type*} [Fintype Ω]
    (h q L : ℕ) [NeZero h] [NeZero q] (hL : 0 < L) (shift : Fin 3 → ℤ)
    (C : Fin 3 → Fin 3 → ZMod h) (w : Ω → ℝ)
    (V : Ω → Finset (Fin 3 → ZMod q)) (s : ℕ) (hs : 0 < s)
    (E : Finset (Fin 3 → IntegerSampling.Box (L * (h * q)) 3 shift)) :
    (∑ x ∈ E, ∑ G : MainGroup h, (1 / (Nat.card (MainGroup h) : ℝ)) *
      ∑ ω, w ω * ∏ i,
        IntegerSampling.columnLaw h q L shift ((G • C) i) (V ω) s (x i)) =
      (h : ℝ) ^ 9 / ((L * (h * q) : ℕ) ^ 9 * ((orbitFinset (MainGroup h) C).card : ℝ)) *
        ∑ x ∈ E.filter (fun x =>
          (fun i => IntegerSampling.residue h (x i)) ∈ orbitFinset (MainGroup h) C),
          LiftingProbability.auxiliaryWeight q s w V
            (fun i => IntegerSampling.residue q (x i)) := by
  classical
  simp_rw [sl_averaged_columns_eq_liftedMass]
  exact LiftingProbability.exact_lifting_identity _ _ _ (orbitFinset_nonempty C)
    w V s h q L hs (Nat.pos_of_ne_zero (NeZero.ne h))
    (Nat.pos_of_ne_zero (NeZero.ne q)) hL E

end Problem355.OrbitSampling

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.HomogeneousGeometry
namespace OAI


noncomputable section

namespace Problem355.Homogeneous

abbrev Column := Fin 3 → ℝ

def project (u : Column) : ℝ × ℝ := (u 0 / u 2, u 1 / u 2)

def columns (u v w : Column) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![u 0, v 0, w 0; u 1, v 1, w 1; u 2, v 2, w 2]

theorem project_cross_eq (u v w : Column)
    (hu : u 2 ≠ 0) (hv : v 2 ≠ 0) (hw : w 2 ≠ 0) :
    ((v 0 / v 2 - u 0 / u 2) * (w 1 / w 2 - u 1 / u 2) -
      (v 1 / v 2 - u 1 / u 2) * (w 0 / w 2 - u 0 / u 2)) =
      (columns u v w).det / (u 2 * v 2 * w 2) := by
  simp [columns, Matrix.det_fin_three]
  field_simp
  ring

theorem project_area_eq (u v w : Column)
    (hu : 0 < u 2) (hv : 0 < v 2) (hw : 0 < w 2) :
    triangleArea (project u) (project v) (project w) =
      |(columns u v w).det| / (2 * u 2 * v 2 * w 2) := by
  unfold triangleArea project
  dsimp only
  rw [project_cross_eq u v w (ne_of_gt hu) (ne_of_gt hv) (ne_of_gt hw),
    abs_div, abs_of_pos (mul_pos (mul_pos hu hv) hw), div_div]
  congr 1
  ring

def InBox (N : ℝ) (u : Column) : Prop :=
  0 ≤ u 0 ∧ u 0 < N ∧ 0 ≤ u 1 ∧ u 1 < N ∧ N ≤ u 2 ∧ u 2 < 2 * N

theorem project_in_unit_square {N : ℝ} (hN : 0 < N) {u : Column}
    (hu : InBox N u) : pointInUnitSquare (project u) := by
  rcases hu with ⟨hu0, hu0N, hu1, hu1N, hNu2, _⟩
  have hu2 : 0 < u 2 := lt_of_lt_of_le hN hNu2
  exact ⟨div_nonneg hu0 hu2.le, (div_le_one hu2).2 (le_trans hu0N.le hNu2),
    div_nonneg hu1 hu2.le, (div_le_one hu2).2 (le_trans hu1N.le hNu2)⟩

theorem project_area_lower_bound {N τ : ℝ} (hN : 0 < N) (hτ : 0 ≤ τ)
    (u v w : Column)
    (hu : N ≤ u 2) (hu' : u 2 ≤ 2 * N)
    (hv : N ≤ v 2) (hv' : v 2 ≤ 2 * N)
    (hw : N ≤ w 2) (hw' : w 2 ≤ 2 * N)
    (hdet : τ ≤ |(columns u v w).det|) :
    τ / (16 * N ^ 3) ≤ triangleArea (project u) (project v) (project w) := by
  have hu0 : 0 < u 2 := lt_of_lt_of_le hN hu
  have hv0 : 0 < v 2 := lt_of_lt_of_le hN hv
  have hw0 : 0 < w 2 := lt_of_lt_of_le hN hw
  have hden0 : 0 < 2 * u 2 * v 2 * w 2 := by positivity
  have hden : 2 * u 2 * v 2 * w 2 ≤ 16 * N ^ 3 := by
    calc
      2 * u 2 * v 2 * w 2 ≤ 2 * (2 * N) * (2 * N) * (2 * N) := by gcongr
      _ = 16 * N ^ 3 := by ring
  rw [project_area_eq u v w hu0 hv0 hw0]
  exact (div_le_div_of_nonneg_left hτ hden0 hden).trans
    (div_le_div_of_nonneg_right hdet hden0.le)

theorem project_area_lower_bound_of_box {N τ : ℝ} (hN : 0 < N) (hτ : 0 ≤ τ)
    {u v w : Column} (hu : InBox N u) (hv : InBox N v) (hw : InBox N w)
    (hdet : τ ≤ |(columns u v w).det|) :
    τ / (16 * N ^ 3) ≤ triangleArea (project u) (project v) (project w) :=
  project_area_lower_bound hN hτ u v w hu.2.2.2.2.1 hu.2.2.2.2.2.le
    hv.2.2.2.2.1 hv.2.2.2.2.2.le hw.2.2.2.2.1 hw.2.2.2.2.2.le hdet

end Problem355.Homogeneous

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.Deletion
namespace OAI


namespace Problem355.Alteration

theorem exists_large_subset_avoiding {α : Type*} (S : Finset α)
    (F : Finset (Finset α)) (hne : ∀ B ∈ F, B.Nonempty) :
    ∃ T : Finset α, T ⊆ S ∧ S.card ≤ T.card + F.card ∧
      ∀ B ∈ F, ¬ B ⊆ T := by
  classical
  let chooseVertex (B : {B // B ∈ F}) : α := (hne B.1 B.2).choose
  have chooseVertex_mem (B : {B // B ∈ F}) : chooseVertex B ∈ B.1 :=
    (hne B.1 B.2).choose_spec
  let D : Finset α := F.attach.image chooseVertex
  have hD : D.card ≤ F.card := by
    calc
      D.card ≤ F.attach.card := Finset.card_image_le
      _ = F.card := Finset.card_attach
  refine ⟨S \ D, Finset.sdiff_subset, ?_, ?_⟩
  · exact (Finset.card_le_card_sdiff_add_card (s := S) (t := D)).trans (Nat.add_le_add_left hD _)
  · intro B hB hBT
    let b : {B // B ∈ F} := ⟨B, hB⟩
    have hbD : chooseVertex b ∈ D := Finset.mem_image.mpr ⟨b, Finset.mem_attach _ _, rfl⟩
    exact (Finset.mem_sdiff.mp (hBT (chooseVertex_mem b))).2 hbD

theorem exists_large_subset_avoiding_sub {α : Type*} (S : Finset α)
    (F : Finset (Finset α)) (hne : ∀ B ∈ F, B.Nonempty) :
    ∃ T : Finset α, T ⊆ S ∧ S.card - F.card ≤ T.card ∧
      ∀ B ∈ F, ¬ B ⊆ T := by
  obtain ⟨T, hTS, hcard, havoid⟩ := exists_large_subset_avoiding S F hne
  exact ⟨T, hTS, by omega, havoid⟩

theorem exists_subset_card_eq_avoiding {α : Type*} (S : Finset α)
    (F : Finset (Finset α)) (hne : ∀ B ∈ F, B.Nonempty)
    (n : ℕ) (hbudget : n + F.card ≤ S.card) :
    ∃ T : Finset α, T ⊆ S ∧ T.card = n ∧ ∀ B ∈ F, ¬ B ⊆ T := by
  obtain ⟨U, hUS, hcard, havoid⟩ := exists_large_subset_avoiding S F hne
  have hnU : n ≤ U.card := by omega
  obtain ⟨T, hTU, hTcard⟩ := Finset.exists_subset_card_eq hnU
  exact ⟨T, hTU.trans hUS, hTcard, fun B hB hBT => havoid B hB (hBT.trans hTU)⟩

end Problem355.Alteration

end OAI

-- OAI.Geometry.HeilbronnTriangle.SampleDeletion
namespace OAI


namespace Problem355.Alteration

noncomputable def collisionEdges {ι β : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → β) :
    Finset (Finset ι) := by
  classical
  exact (S.powersetCard 2).filter (fun e =>
    ∃ i ∈ e, ∃ j ∈ e, i ≠ j ∧ f i = f j)

noncomputable def badTripleEdges {ι β : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → β)
    (bad : β → β → β → Prop) : Finset (Finset ι) := by
  classical
  exact (S.powersetCard 3).filter (fun e =>
    ∃ i ∈ e, ∃ j ∈ e, ∃ k ∈ e,
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ bad (f i) (f j) (f k))

theorem pair_mem_collisionEdges {ι β : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → β)
    {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) (hf : f i = f j) :
    {i, j} ∈ collisionEdges S f := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hij⟩, ?_⟩
  · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hi hj
  · exact ⟨i, by simp, j, by simp, hij, hf⟩

theorem triple_mem_badTripleEdges {ι β : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → β)
    (bad : β → β → β → Prop) {i j k : ι}
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hbad : bad (f i) (f j) (f k)) :
    {i, j, k} ∈ badTripleEdges S f bad := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨?_,
    Finset.card_triple_eq_three_iff.mpr ⟨hij, hik, hjk⟩⟩, ?_⟩
  · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hi (And.intro hj hk)
  · exact ⟨i, by simp, j, by simp, k, by simp, hij, hik, hjk, hbad⟩

theorem collisionEdges_card_le {ι β : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → β) :
    (collisionEdges S f).card ≤ Nat.choose S.card 2 := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_powersetCard 2 S)

theorem badTripleEdges_card_le {ι β : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → β)
    (bad : β → β → β → Prop) :
    (badTripleEdges S f bad).card ≤ Nat.choose S.card 3 := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_powersetCard 3 S)

theorem exists_sample_subset_avoiding {ι β : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → β)
    (bad : β → β → β → Prop) (n : ℕ)
    (hbudget : n + (collisionEdges S f).card + (badTripleEdges S f bad).card ≤ S.card) :
    ∃ T : Finset ι, T ⊆ S ∧ T.card = n ∧ Set.InjOn f (T : Set ι) ∧
      ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T,
        i ≠ j → i ≠ k → j ≠ k → ¬ bad (f i) (f j) (f k) := by
  classical
  let F := collisionEdges S f ∪ badTripleEdges S f bad
  have hne : ∀ e ∈ F, e.Nonempty := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · have hc : e.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
      exact Finset.card_pos.mp (by omega)
    · have hc : e.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
      exact Finset.card_pos.mp (by omega)
  have hFcard : F.card ≤ (collisionEdges S f).card + (badTripleEdges S f bad).card :=
    Finset.card_union_le _ _
  obtain ⟨T, hTS, hcard, havoid⟩ :=
    exists_subset_card_eq_avoiding S F hne n (by omega)
  refine ⟨T, hTS, hcard, ?_, ?_⟩
  · intro i hi j hj hf
    change i ∈ T at hi
    change j ∈ T at hj
    by_contra hij
    have he : {i, j} ∈ F := Finset.mem_union_left _
      (pair_mem_collisionEdges S f (hTS hi) (hTS hj) hij hf)
    exact havoid _ he (by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hi hj)
  · intro i hi j hj k hk hij hik hjk hbad
    have he : {i, j, k} ∈ F := Finset.mem_union_right _
      (triple_mem_badTripleEdges S f bad (hTS hi) (hTS hj) (hTS hk) hij hik hjk hbad)
    exact havoid _ he (by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hi (And.intro hj hk))

end Problem355.Alteration

end OAI

-- OAI.Geometry.HeilbronnTriangle.RandomAlteration
namespace OAI


namespace Problem355.Alteration

theorem weighted_card_eq_sum {Ω α : Type*} [DecidableEq α] (outcomes : Finset Ω) (E : Finset α)
    (weight : Ω → ℝ) (A : Ω → Finset α)
    (hA : ∀ ω ∈ outcomes, A ω ⊆ E) :
    (∑ ω ∈ outcomes, weight ω * (A ω).card) =
      ∑ a ∈ E, ∑ ω ∈ outcomes, if a ∈ A ω then weight ω else 0 := by
  classical
  calc
    (∑ ω ∈ outcomes, weight ω * (A ω).card) =
        ∑ ω ∈ outcomes, ∑ a ∈ E, if a ∈ A ω then weight ω else 0 := by
      apply Finset.sum_congr rfl
      intro ω hω
      have hfilter : E.filter (fun a => a ∈ A ω) = A ω := by
        ext a
        simp only [Finset.mem_filter]
        exact ⟨And.right, fun ha => ⟨hA ω hω ha, ha⟩⟩
      have hcard : ((A ω).card : ℝ) = ∑ a ∈ E, if a ∈ A ω then 1 else 0 := by
        rw [Finset.sum_boole, hfilter]
      rw [hcard, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      split_ifs <;> simp
    _ = _ := Finset.sum_comm

theorem weighted_card_le {Ω α : Type*} [DecidableEq α] (outcomes : Finset Ω) (E : Finset α)
    (weight : Ω → ℝ) (A : Ω → Finset α) (bound : ℝ)
    (hA : ∀ ω ∈ outcomes, A ω ⊆ E)
    (hmarginal : ∀ a ∈ E,
      (∑ ω ∈ outcomes, if a ∈ A ω then weight ω else 0) ≤ bound) :
    (∑ ω ∈ outcomes, weight ω * (A ω).card) ≤ (E.card : ℝ) * bound := by
  classical
  rw [weighted_card_eq_sum outcomes E weight A hA]
  calc
    (∑ a ∈ E, ∑ ω ∈ outcomes, if a ∈ A ω then weight ω else 0) ≤
        ∑ _a ∈ E, bound := Finset.sum_le_sum hmarginal
    _ = _ := by simp

theorem exists_nat_lt_of_weighted_sum_lt {Ω : Type*} (outcomes : Finset Ω)
    (weight : Ω → ℝ) (g : Ω → ℕ) (m : ℕ)
    (hweight : ∀ ω ∈ outcomes, 0 ≤ weight ω)
    (hnorm : ∑ ω ∈ outcomes, weight ω = 1)
    (hmean : (∑ ω ∈ outcomes, weight ω * g ω) < (m : ℝ)) :
    ∃ ω ∈ outcomes, g ω < m := by
  by_contra hnone
  push Not at hnone
  have hle : (m : ℝ) ≤ ∑ ω ∈ outcomes, weight ω * g ω := by
    calc
      (m : ℝ) = ∑ ω ∈ outcomes, weight ω * m := by
        rw [← Finset.sum_mul, hnorm, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun ω hω =>
        mul_le_mul_of_nonneg_left (by exact_mod_cast hnone ω hω) (hweight ω hω)
  exact (not_lt_of_ge hle) hmean

theorem exists_good_sample_of_marginal_bounds {Ω ι β : Type*} [DecidableEq ι]
    (outcomes : Finset Ω) (weight : Ω → ℝ) (S : Finset ι)
    (f : Ω → ι → β) (bad : β → β → β → Prop) (n : ℕ)
    (hweight : ∀ ω ∈ outcomes, 0 ≤ weight ω)
    (hnorm : ∑ ω ∈ outcomes, weight ω = 1)
    (hn : n ≤ S.card) (p q : ℝ)
    (hpair : ∀ e ∈ S.powersetCard 2,
      (∑ ω ∈ outcomes, if e ∈ collisionEdges S (f ω) then weight ω else 0) ≤ p)
    (htriple : ∀ e ∈ S.powersetCard 3,
      (∑ ω ∈ outcomes, if e ∈ badTripleEdges S (f ω) bad then weight ω else 0) ≤ q)
    (hsmall : (Nat.choose S.card 2 : ℝ) * p + (Nat.choose S.card 3 : ℝ) * q <
      ((S.card - n + 1 : ℕ) : ℝ)) :
    ∃ ω ∈ outcomes, ∃ T : Finset ι, T ⊆ S ∧ T.card = n ∧
      Set.InjOn (f ω) (T : Set ι) ∧
      ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T,
        i ≠ j → i ≠ k → j ≠ k → ¬ bad (f ω i) (f ω j) (f ω k) := by
  classical
  have hpairMean := weighted_card_le outcomes (S.powersetCard 2) weight
    (fun ω => collisionEdges S (f ω)) p
    (fun ω _ => Finset.filter_subset _ _) hpair
  have htripleMean := weighted_card_le outcomes (S.powersetCard 3) weight
    (fun ω => badTripleEdges S (f ω) bad) q
    (fun ω _ => Finset.filter_subset _ _) htriple
  simp only [Finset.card_powersetCard] at hpairMean htripleMean
  let g : Ω → ℕ := fun ω =>
    (collisionEdges S (f ω)).card + (badTripleEdges S (f ω) bad).card
  have hmean : (∑ ω ∈ outcomes, weight ω * g ω) < ((S.card - n + 1 : ℕ) : ℝ) := by
    calc
      (∑ ω ∈ outcomes, weight ω * g ω) =
          (∑ ω ∈ outcomes, weight ω * (collisionEdges S (f ω)).card) +
          (∑ ω ∈ outcomes, weight ω * (badTripleEdges S (f ω) bad).card) := by
        simp only [g, Nat.cast_add, mul_add, Finset.sum_add_distrib]
      _ ≤ (Nat.choose S.card 2 : ℝ) * p + (Nat.choose S.card 3 : ℝ) * q :=
        add_le_add hpairMean htripleMean
      _ < _ := hsmall
  obtain ⟨ω, hω, hg⟩ := exists_nat_lt_of_weighted_sum_lt outcomes weight g
    (S.card - n + 1) hweight hnorm hmean
  have hbudget : n + (collisionEdges S (f ω)).card +
      (badTripleEdges S (f ω) bad).card ≤ S.card := by
    dsimp [g] at hg
    omega
  obtain ⟨T, hTS, hcard, hinj, hgood⟩ :=
    exists_sample_subset_avoiding S (f ω) bad n hbudget
  exact ⟨ω, hω, T, hTS, hcard, hinj, hgood⟩

end Problem355.Alteration

end OAI

-- OAI.Geometry.HeilbronnTriangle.GeometricAlteration
namespace OAI


namespace Problem355.Alteration

def smallTriangle (a : ℝ) (p q r : Point) : Prop :=
  p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ triangleArea p q r < a

theorem image_configuration {ι : Type*} (T : Finset ι) (f : ι → Point) (a : ℝ)
    (hinj : Set.InjOn f (T : Set ι))
    (hsquare : ∀ i ∈ T, pointInUnitSquare (f i))
    (hgood : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T,
      i ≠ j → i ≠ k → j ≠ k → ¬ smallTriangle a (f i) (f j) (f k)) :
    ∃ P : Finset Point, P.card = T.card ∧ pointsInUnitSquare P ∧
      triangleAreasAtLeast P a := by
  classical
  refine ⟨T.image f, Finset.card_image_of_injOn hinj, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact hsquare i hi
  · intro p hp q hq r hr hpq hpr hqr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
    have hij : i ≠ j := fun h => hpq (congrArg f h)
    have hik : i ≠ k := fun h => hpr (congrArg f h)
    have hjk : j ≠ k := fun h => hqr (congrArg f h)
    apply le_of_not_gt
    intro harea
    exact hgood i hi j hj k hk hij hik hjk ⟨hpq, hpr, hqr, harea⟩

theorem exists_point_configuration_of_marginal_bounds
    {Ω ι : Type*} [DecidableEq ι]
    (outcomes : Finset Ω) (weight : Ω → ℝ) (S : Finset ι)
    (f : Ω → ι → Point) (n : ℕ) (a : ℝ)
    (hweight : ∀ ω ∈ outcomes, 0 ≤ weight ω)
    (hnorm : ∑ ω ∈ outcomes, weight ω = 1)
    (hsquare : ∀ ω ∈ outcomes, ∀ i ∈ S, pointInUnitSquare (f ω i))
    (hn : n ≤ S.card) (p q : ℝ)
    (hpair : ∀ e ∈ S.powersetCard 2,
      (∑ ω ∈ outcomes, if e ∈ collisionEdges S (f ω) then weight ω else 0) ≤ p)
    (htriple : ∀ e ∈ S.powersetCard 3,
      (∑ ω ∈ outcomes,
        if e ∈ badTripleEdges S (f ω) (smallTriangle a) then weight ω else 0) ≤ q)
    (hsmall : (Nat.choose S.card 2 : ℝ) * p + (Nat.choose S.card 3 : ℝ) * q <
      ((S.card - n + 1 : ℕ) : ℝ)) :
    ∃ P : Finset Point, P.card = n ∧ pointsInUnitSquare P ∧
      triangleAreasAtLeast P a := by
  obtain ⟨ω, hω, T, hTS, hcard, hinj, hgood⟩ :=
    exists_good_sample_of_marginal_bounds outcomes weight S f (smallTriangle a) n
      hweight hnorm hn p q hpair htriple hsmall
  obtain ⟨P, hPcard, hPsquare, hParea⟩ := image_configuration T (f ω) a hinj
    (fun i hi => hsquare ω hω i (hTS hi)) hgood
  exact ⟨P, hPcard.trans hcard, hPsquare, hParea⟩

end Problem355.Alteration

end OAI

-- OAI.Geometry.HeilbronnTriangle.DeterminantResidue
namespace OAI

namespace Problem355.DeterminantResidue

lemma small_eq_of_modEq {h τ a b : ℤ} (hwidth : 2 * τ < h)
    (ha : |a| ≤ τ) (hb : |b| ≤ τ) (hab : a ≡ b [ZMOD h]) : a = b := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hdist : |b - a| < h := by
    rw [abs_lt]
    omega
  have hz := Int.eq_zero_of_abs_lt_dvd (Int.modEq_iff_dvd.mp hab) hdist
  omega

lemma small_eq_of_zmod_eq {h : ℕ} {τ a b : ℤ} (hwidth : 2 * τ < h)
    (ha : |a| ≤ τ) (hb : |b| ≤ τ) (hab : (a : ZMod h) = b) : a = b :=
  small_eq_of_modEq hwidth ha hb ((ZMod.intCast_eq_intCast_iff a b h).mp hab)

lemma small_residue_subsingleton {h : ℕ} {τ : ℤ} (hwidth : 2 * τ < h)
    (c : ZMod h) : Set.Subsingleton {a : ℤ | |a| ≤ τ ∧ (a : ZMod h) = c} := by
  intro a ha b hb
  exact small_eq_of_zmod_eq hwidth ha.1 hb.1 (ha.2.trans hb.2.symm)

lemma small_filter_eq_fiber {α : Type*} [DecidableEq α] (s : Finset α)
    (d : α → ℤ) {h : ℕ} {τ : ℤ} (hwidth : 2 * τ < h)
    (c : ZMod h) (hres : ∀ x ∈ s, (d x : ZMod h) = c)
    {a : α} (ha : a ∈ s) (hasmall : |d a| ≤ τ) :
    s.filter (fun x => |d x| ≤ τ) = s.filter (fun x => d x = d a) := by
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hsmall⟩
    exact ⟨hx, small_eq_of_zmod_eq hwidth hsmall hasmall
      ((hres x hx).trans (hres a ha).symm)⟩
  · rintro ⟨hx, heq⟩
    exact ⟨hx, heq ▸ hasmall⟩

lemma sum_small_le_of_fiber_bound {α : Type*} [DecidableEq α]
    (s : Finset α) (d : α → ℤ) (w : α → ℝ) {h : ℕ} {τ : ℤ}
    (hwidth : 2 * τ < h) (c : ZMod h)
    (hres : ∀ x ∈ s, (d x : ZMod h) = c) {B : ℝ} (hB : 0 ≤ B)
    (hfiber : ∀ t : ℤ, |t| ≤ τ → ∑ x ∈ s.filter (fun x => d x = t), w x ≤ B) :
    ∑ x ∈ s.filter (fun x => |d x| ≤ τ), w x ≤ B := by
  by_cases hempty : (s.filter (fun x => |d x| ≤ τ)).Nonempty
  · obtain ⟨a, ha⟩ := hempty
    have hamem := (Finset.mem_filter.mp ha).1
    have hasmall := (Finset.mem_filter.mp ha).2
    rw [small_filter_eq_fiber s d hwidth c hres hamem hasmall]
    exact hfiber (d a) hasmall
  · rw [Finset.not_nonempty_iff_eq_empty.mp hempty]
    simpa using hB

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma cast_det (h : ℕ) (A : Matrix ι ι ℤ) :
    (A.det : ZMod h) = (A.map (Int.castRingHom (ZMod h))).det := by
  exact (Int.castRingHom (ZMod h)).map_det A

lemma det_residue_of_specialLinear {h : ℕ} (A : Matrix ι ι ℤ)
    (C : Matrix ι ι (ZMod h)) (G : Matrix.SpecialLinearGroup ι (ZMod h))
    (hA : A.map (Int.castRingHom (ZMod h)) = (G : Matrix ι ι (ZMod h)) * C) :
    (A.det : ZMod h) = C.det := by
  rw [cast_det h A, hA, Matrix.det_mul, G.prop, one_mul]

lemma small_determinants_eq_of_same_orbit {h : ℕ} {τ : ℤ}
    (hwidth : 2 * τ < h) (A B : Matrix ι ι ℤ)
    (C : Matrix ι ι (ZMod h))
    (G H : Matrix.SpecialLinearGroup ι (ZMod h))
    (hA : A.map (Int.castRingHom (ZMod h)) = (G : Matrix ι ι (ZMod h)) * C)
    (hB : B.map (Int.castRingHom (ZMod h)) = (H : Matrix ι ι (ZMod h)) * C)
    (ha : |A.det| ≤ τ) (hb : |B.det| ≤ τ) : A.det = B.det :=
  small_eq_of_zmod_eq hwidth ha hb
    ((det_residue_of_specialLinear A C G hA).trans
      (det_residue_of_specialLinear B C H hB).symm)

lemma cast_det_ne_zero_of_abs_lt {q : ℕ} (A : Matrix ι ι ℤ)
    (hne : A.det ≠ 0) (hsmall : |A.det| < q) : (A.det : ZMod q) ≠ 0 := by
  intro hz
  exact hne (Int.eq_zero_of_abs_lt_dvd
    ((ZMod.intCast_zmod_eq_zero_iff_dvd A.det q).mp hz) hsmall)

lemma affineIndependent_cols_mod_of_small_nonzero_det {q : ℕ} [Fact q.Prime]
    (A : Matrix ι ι ℤ) (hne : A.det ≠ 0) (hsmall : |A.det| < q) :
    AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col := by
  apply LinearIndependent.affineIndependent
  apply Matrix.linearIndependent_cols_of_det_ne_zero
  rw [← cast_det q A]
  exact cast_det_ne_zero_of_abs_lt A hne hsmall

lemma sum_small_determinants_le {h : ℕ} {τ : ℤ} (hwidth : 2 * τ < h)
    (s : Finset (Matrix ι ι ℤ)) (C : Matrix ι ι (ZMod h))
    (horbit : ∀ A ∈ s, ∃ G : Matrix.SpecialLinearGroup ι (ZMod h),
      A.map (Int.castRingHom (ZMod h)) = (G : Matrix ι ι (ZMod h)) * C)
    (w : Matrix ι ι ℤ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hfiber : ∀ t : ℤ, |t| ≤ τ →
      ∑ A ∈ s.filter (fun A => A.det = t), w A ≤ B) :
    ∑ A ∈ s.filter (fun A => |A.det| ≤ τ), w A ≤ B := by
  apply sum_small_le_of_fiber_bound s Matrix.det w hwidth C.det _ hB hfiber
  intro A hA
  obtain ⟨G, hG⟩ := horbit A hA
  exact det_residue_of_specialLinear A C G hG

lemma sum_nonzero_det_weights_le {q : ℕ} [Fact q.Prime]
    (s : Finset (Matrix ι ι ℤ)) {t : ℤ} (ht : t ≠ 0) (htq : |t| < q)
    (hdet : ∀ A ∈ s, A.det = t) (w : Matrix ι ι ℤ → ℝ)
    {K M : ℝ} (hK : 0 ≤ K) (hcard : (s.card : ℝ) ≤ M)
    (hw : ∀ A ∈ s,
      AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col → w A ≤ K) :
    ∑ A ∈ s, w A ≤ M * K := by
  calc
    ∑ A ∈ s, w A ≤ ∑ _A ∈ s, K := by
      apply Finset.sum_le_sum
      intro A hA
      apply hw A hA
      apply affineIndependent_cols_mod_of_small_nonzero_det A
      · simpa [hdet A hA] using ht
      · simpa [hdet A hA] using htq
    _ = (s.card : ℝ) * K := by simp
    _ ≤ M * K := mul_le_mul_of_nonneg_right hcard hK

end Problem355.DeterminantResidue

end OAI

-- OAI.Geometry.HeilbronnTriangle.RepeatedLabels
namespace OAI

namespace Problem355.Sampling

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem sum_repeated_labels_le (f : α → α → α → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hbound : ∀ a b c, f a b c ≤ M)
    (hzero : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → f a b c = 0) :
    (∑ a, ∑ b, ∑ c, f a b c) ≤ 3 * (Fintype.card α : ℝ) ^ 2 * M := by
  have hpoint (a b c : α) : f a b c ≤
      (if a = b then M else 0) + (if a = c then M else 0) +
        (if b = c then M else 0) := by
    have hf := hbound a b c
    by_cases hab : a = b
    · simp only [ite_eq_left hab]
      split_ifs <;> linarith
    by_cases hac : a = c
    · simp only [ite_eq_right hab, ite_eq_left hac, zero_add]
      split_ifs <;> linarith
    by_cases hbc : b = c
    · simp only [ite_eq_right hab, ite_eq_right hac, ite_eq_left hbc, zero_add]
      exact hf
    simp only [ite_eq_right hab, ite_eq_right hac, ite_eq_right hbc, add_zero,
      hzero a b c hab hac hbc, le_refl]
  calc
    (∑ a, ∑ b, ∑ c, f a b c) ≤
        ∑ a : α, ∑ b : α, ∑ c : α,
          ((if a = b then M else 0) + (if a = c then M else 0) +
            (if b = c then M else 0)) := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      exact Finset.sum_le_sum fun c hc => hpoint a b c
    _ = 3 * (Fintype.card α : ℝ) ^ 2 * M := by
      simp only [Finset.sum_add_distrib]
      simp
      ring

theorem average_repeated_labels_le [Nonempty α]
    (f : α → α → α → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hbound : ∀ a b c, f a b c ≤ M)
    (hzero : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → f a b c = 0) :
    (∑ a, ∑ b, ∑ c, f a b c) / (Fintype.card α : ℝ) ^ 3 ≤
      3 * M / (Fintype.card α : ℝ) := by
  have hcard : 0 < (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ (pow_pos hcard 3)).2
  calc
    (∑ a, ∑ b, ∑ c, f a b c) ≤
        3 * (Fintype.card α : ℝ) ^ 2 * M :=
      sum_repeated_labels_le f M hM hbound hzero
    _ = 3 * M / (Fintype.card α : ℝ) * (Fintype.card α : ℝ) ^ 3 := by
      field_simp

theorem card_repeated_labels_le :
    (Finset.univ.filter fun t : α × α × α =>
      t.1 = t.2.1 ∨ t.1 = t.2.2 ∨ t.2.1 = t.2.2).card ≤
        3 * Fintype.card α ^ 2 := by
  have h := sum_repeated_labels_le
    (fun a b c : α => if a = b ∨ a = c ∨ b = c then (1 : ℝ) else 0)
    1 (by norm_num)
    (by intro a b c; split_ifs <;> norm_num)
    (by intro a b c hab hac hbc; simp [hab, hac, hbc])
  have hid : ((Finset.univ.filter fun t : α × α × α =>
      t.1 = t.2.1 ∨ t.1 = t.2.2 ∨ t.2.1 = t.2.2).card : ℝ) =
      ∑ a : α, ∑ b : α, ∑ c : α,
        if a = b ∨ a = c ∨ b = c then (1 : ℝ) else 0 := by
    rw [← Finset.sum_boole]
    simp only [Fintype.sum_prod_type]
  rw [← hid] at h
  norm_num only [mul_one] at h
  exact_mod_cast h

theorem repeated_labels_probability_le [Nonempty α] :
    ((Finset.univ.filter fun t : α × α × α =>
      t.1 = t.2.1 ∨ t.1 = t.2.2 ∨ t.2.1 = t.2.2).card : ℝ) /
        (Fintype.card α : ℝ) ^ 3 ≤ 3 / (Fintype.card α : ℝ) := by
  have hcard : 0 < (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ (pow_pos hcard 3)).2
  calc
    ((Finset.univ.filter fun t : α × α × α =>
        t.1 = t.2.1 ∨ t.1 = t.2.2 ∨ t.2.1 = t.2.2).card : ℝ) ≤
        3 * (Fintype.card α : ℝ) ^ 2 := by
      exact_mod_cast (card_repeated_labels_le (α := α))
    _ = 3 / (Fintype.card α : ℝ) * (Fintype.card α : ℝ) ^ 3 := by
      field_simp

theorem conditional_collision_moment_le [Nonempty α]
    {Ω : Type*} [Fintype Ω]
    (weight D : α → α → α → Ω → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hmoment : ∀ a b c, (∑ ω, weight a b c ω * D a b c ω) ≤ M) :
    (∑ a, ∑ b, ∑ c, ∑ ω,
      weight a b c ω *
        (if a = b ∨ a = c ∨ b = c then D a b c ω else 0)) /
          (Fintype.card α : ℝ) ^ 3 ≤ 3 * M / (Fintype.card α : ℝ) := by
  apply average_repeated_labels_le _ M hM
  · intro a b c
    by_cases h : a = b ∨ a = c ∨ b = c
    · simpa only [ite_eq_left h] using hmoment a b c
    · simpa only [ite_eq_right h, mul_zero, Finset.sum_const_zero] using hM
  · intro a b c hab hac hbc
    simp [hab, hac, hbc]

end Problem355.Sampling

end OAI

-- OAI.Geometry.HeilbronnTriangle.BadTripleAverage
namespace OAI


namespace Problem355.Sampling

open Finset

variable {α Ω : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [Fintype Ω]

theorem bad_triple_average_le
    (weight D probability : α → α → α → Ω → ℝ)
    (A M : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hweight : ∀ a b c ω, 0 ≤ weight a b c ω)
    (hmoment : ∀ a b c, (∑ ω, weight a b c ω * D a b c ω) ≤ M)
    (hzero : ∀ a b c ω, a ≠ b → a ≠ c → b ≠ c → probability a b c ω = 0)
    (hbad : ∀ a b c ω, a = b ∨ a = c ∨ b = c →
      probability a b c ω ≤ A * D a b c ω) :
    (∑ a, ∑ b, ∑ c, ∑ ω, weight a b c ω * probability a b c ω) /
        (Fintype.card α : ℝ) ^ 3 ≤ 3 * A * M / (Fintype.card α : ℝ) := by
  have hbound (a b c : α) :
      (∑ ω, weight a b c ω * probability a b c ω) ≤ A * M := by
    by_cases hrep : a = b ∨ a = c ∨ b = c
    · calc
        (∑ ω, weight a b c ω * probability a b c ω) ≤
            ∑ ω, weight a b c ω * (A * D a b c ω) :=
          Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (hbad a b c ω hrep) (hweight a b c ω)
        _ = A * (∑ ω, weight a b c ω * D a b c ω) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ω hω
          ring
        _ ≤ A * M := mul_le_mul_of_nonneg_left (hmoment a b c) hA
    · have hab : a ≠ b := fun h => hrep (Or.inl h)
      have hac : a ≠ c := fun h => hrep (Or.inr (Or.inl h))
      have hbc : b ≠ c := fun h => hrep (Or.inr (Or.inr h))
      simp only [hzero a b c _ hab hac hbc, mul_zero, Finset.sum_const_zero]
      exact mul_nonneg hA hM
  have h := average_repeated_labels_le
    (fun a b c => ∑ ω, weight a b c ω * probability a b c ω)
    (A * M) (mul_nonneg hA hM) hbound (by
      intro a b c hab hac hbc
      simp only [hzero a b c _ hab hac hbc, mul_zero, Finset.sum_const_zero])
  simpa only [mul_assoc] using h

theorem bad_triple_average_le_six
    (weight D probability : α → α → α → Ω → ℝ)
    (A : ℝ) (hA : 0 ≤ A)
    (hweight : ∀ a b c ω, 0 ≤ weight a b c ω)
    (hmoment : ∀ a b c, (∑ ω, weight a b c ω * D a b c ω) ≤ 2)
    (hzero : ∀ a b c ω, a ≠ b → a ≠ c → b ≠ c → probability a b c ω = 0)
    (hbad : ∀ a b c ω, a = b ∨ a = c ∨ b = c →
      probability a b c ω ≤ A * D a b c ω) :
    (∑ a, ∑ b, ∑ c, ∑ ω, weight a b c ω * probability a b c ω) /
        (Fintype.card α : ℝ) ^ 3 ≤ 6 * A / (Fintype.card α : ℝ) := by
  have h := bad_triple_average_le weight D probability A 2 hA (by norm_num)
    hweight hmoment hzero hbad
  convert h using 1
  ring

theorem lifting_weighted_count_bound
    {h N D E orbit c₀ C L mass : ℝ}
    (hh : 0 < h) (hN : 0 < N) (hD : 0 < D) (hE : 0 < E)
    (ho : 0 < orbit) (hc₀ : 0 < c₀)
    (hmass : 0 ≤ mass)
    (horbit : c₀ * h ^ 8 / (D ^ 3 * E ^ 2) ≤ orbit)
    (hcount : mass ≤ C * L ^ 2 * N ^ 6 / (D ^ 2 * E ^ 2)) :
    h ^ 9 / (N ^ 9 * orbit) * mass ≤
      (C / c₀) * L ^ 2 * h * D / N ^ 3 := by
  have hinv : 1 / orbit ≤ (D ^ 3 * E ^ 2) / (c₀ * h ^ 8) := by
    apply (div_le_div_iff₀ ho (by positivity)).2
    have hl := (div_le_iff₀ (by positivity : 0 < D ^ 3 * E ^ 2)).1 horbit
    simpa only [one_mul, mul_one, mul_comm] using hl
  calc
    h ^ 9 / (N ^ 9 * orbit) * mass = (h ^ 9 / N ^ 9) * (1 / orbit) * mass := by
      ring
    _ ≤ (h ^ 9 / N ^ 9) * ((D ^ 3 * E ^ 2) / (c₀ * h ^ 8)) * mass :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv (by positivity)) hmass
    _ ≤ (h ^ 9 / N ^ 9) * ((D ^ 3 * E ^ 2) / (c₀ * h ^ 8)) *
        (C * L ^ 2 * N ^ 6 / (D ^ 2 * E ^ 2)) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = (C / c₀) * L ^ 2 * h * D / N ^ 3 := by
      field_simp

theorem bad_triple_average_of_lifting_bounds
    (weight D E orbit mass probability : α → α → α → Ω → ℝ)
    {h N c₀ C L : ℝ} (hh : 0 < h) (hN : 0 < N) (hc₀ : 0 < c₀) (hC : 0 ≤ C)
    (hweight : ∀ a b c ω, 0 ≤ weight a b c ω)
    (hD : ∀ a b c ω, 0 < D a b c ω)
    (hE : ∀ a b c ω, 0 < E a b c ω)
    (ho : ∀ a b c ω, 0 < orbit a b c ω)
    (hmass : ∀ a b c ω, 0 ≤ mass a b c ω)
    (hmoment : ∀ a b c, (∑ ω, weight a b c ω * D a b c ω) ≤ 2)
    (hzero : ∀ a b c ω, a ≠ b → a ≠ c → b ≠ c → probability a b c ω = 0)
    (horbit : ∀ a b c ω, c₀ * h ^ 8 /
      ((D a b c ω) ^ 3 * (E a b c ω) ^ 2) ≤ orbit a b c ω)
    (hcount : ∀ a b c ω, a = b ∨ a = c ∨ b = c →
      mass a b c ω ≤ C * L ^ 2 * N ^ 6 /
        ((D a b c ω) ^ 2 * (E a b c ω) ^ 2))
    (hlift : ∀ a b c ω, a = b ∨ a = c ∨ b = c →
      probability a b c ω ≤ h ^ 9 / (N ^ 9 * orbit a b c ω) * mass a b c ω) :
    (∑ a, ∑ b, ∑ c, ∑ ω, weight a b c ω * probability a b c ω) /
      (Fintype.card α : ℝ) ^ 3 ≤
        6 * (C / c₀) * L ^ 2 * h / (N ^ 3 * (Fintype.card α : ℝ)) := by
  have h := bad_triple_average_le_six weight D probability
    ((C / c₀) * L ^ 2 * h / N ^ 3) (by positivity)
    hweight hmoment hzero (by
      intro a b c ω hrep
      calc
        probability a b c ω ≤
            h ^ 9 / (N ^ 9 * orbit a b c ω) * mass a b c ω :=
          hlift a b c ω hrep
        _ ≤ (C / c₀) * L ^ 2 * h * D a b c ω / N ^ 3 :=
          lifting_weighted_count_bound hh hN (hD a b c ω) (hE a b c ω)
            (ho a b c ω) hc₀ (hmass a b c ω) (horbit a b c ω) (hcount a b c ω hrep)
        _ = ((C / c₀) * L ^ 2 * h / N ^ 3) * D a b c ω := by ring)
  convert h using 1
  ring

end Problem355.Sampling

end OAI

-- OAI.Geometry.HeilbronnTriangle.DigitObstruction
namespace OAI


namespace Problem355.DigitEncoding

open Finset

theorem no_small_representative {h τ s x : ℤ}
    (hh : 0 < h) (hτ : 2 * τ < h)
    (hs : 2 * |s| < h) (hsτ : τ < |s|)
    (hx : x ≡ s [ZMOD h]) : τ < |x| := by
  by_contra hn
  have hxτ : |x| ≤ τ := le_of_not_gt hn
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hx
  by_cases hm0 : m = 0
  · subst m
    simp only [mul_zero, sub_eq_zero] at hm
    subst s
    omega
  · have hm1 : 1 ≤ |m| := Int.one_le_abs hm0
    have htri : |s - x| ≤ |s| + |x| := abs_sub s x
    rw [hm, abs_mul, abs_of_pos hh] at htri
    have hsmall : 2 * |x| < h :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hxτ (by omega)) hτ
    nlinarith only [hsmall, hs, htri, hm1, hh]

theorem partial_sum_bound (B : ℤ) (hB : 2 ≤ B) (E : ℕ → ℤ)
    (k : ℕ) (hE : ∀ i < k, 50 * |E i| ≤ 3 * (B - 1)) :
    50 * |∑ i ∈ range k, E i * B ^ i| ≤ 3 * (B ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun i hi => hE i (Nat.lt_succ_of_lt hi))
    have hk := hE k (Nat.lt_succ_self k)
    have hpow : 0 ≤ B ^ k := pow_nonneg (by omega) k
    have htri := abs_add_le (∑ i ∈ range k, E i * B ^ i) (E k * B ^ k)
    rw [abs_mul, abs_of_nonneg hpow] at htri
    rw [sum_range_succ, pow_succ]
    nlinarith

theorem distinguished_digit_bound (B : ℤ) (hB : 2 ≤ B) (E : ℕ → ℤ)
    (k : ℕ) (hE : ∀ i < k, 50 * |E i| ≤ 3 * (B - 1))
    (hk : E k ≠ 0) :
    47 * B ^ k + 3 ≤ 50 * |∑ i ∈ range (k + 1), E i * B ^ i| := by
  have hprev := partial_sum_bound B hB E k hE
  have hpow : 0 ≤ B ^ k := pow_nonneg (by omega) k
  have hk1 : 1 ≤ |E k| := Int.one_le_abs hk
  have htri := abs_sub (∑ i ∈ range (k + 1), E i * B ^ i)
    (∑ i ∈ range k, E i * B ^ i)
  rw [sum_range_succ, add_sub_cancel_left, abs_mul, abs_of_nonneg hpow] at htri
  rw [sum_range_succ]
  nlinarith

theorem digit_obstruction (B : ℤ) (hB : 2 ≤ B) (E : ℕ → ℤ)
    (k : ℕ) (hE : ∀ i < k + 1, 50 * |E i| ≤ 3 * (B - 1))
    (hk : E k ≠ 0) {x : ℤ}
    (hx : x ≡ ∑ i ∈ range (k + 1), E i * B ^ i [ZMOD B ^ (k + 1)]) :
    B ^ k / 2 < |x| := by
  have hfull := partial_sum_bound B hB E (k + 1) hE
  have hlead := distinguished_digit_bound B hB E k
    (fun i hi => hE i (Nat.lt_succ_of_lt hi)) hk
  have hp : 0 < B ^ k := pow_pos (by omega) k
  have hh : 0 < B ^ (k + 1) := pow_pos (by omega) (k + 1)
  have hdiv : 2 * (B ^ k / 2) ≤ B ^ k := by omega
  have hsmall : 2 * (B ^ k / 2) < B ^ (k + 1) := by
    rw [pow_succ]
    nlinarith
  apply no_small_representative hh hsmall _ _ hx
  · nlinarith
  · nlinarith

theorem small_residue_forces_zero (B : ℤ) (hB : 2 ≤ B) (E : ℕ → ℤ)
    (k : ℕ) (hE : ∀ i < k + 1, 50 * |E i| ≤ 3 * (B - 1))
    {x : ℤ} (hx : x ≡ ∑ i ∈ range (k + 1), E i * B ^ i [ZMOD B ^ (k + 1)])
    (hxsmall : |x| ≤ B ^ k / 2) : E k = 0 := by
  by_contra hk
  exact (not_lt_of_ge hxsmall) (digit_obstruction B hB E k hE hk hx)

theorem sum_modEq_prefix (B : ℤ) (E : ℕ → ℤ) (k m : ℕ) (hkm : k ≤ m) :
    (∑ i ∈ range m, E i * B ^ i) ≡
      (∑ i ∈ range k, E i * B ^ i) [ZMOD B ^ k] := by
  induction m, hkm using Nat.le_induction with
  | base => exact Int.ModEq.refl _
  | succ m hkm ih =>
    rw [sum_range_succ]
    have hdvd : B ^ k ∣ E m * B ^ m :=
      dvd_mul_of_dvd_right (pow_dvd_pow B hkm) _
    simpa using ih.add hdvd.modEq_zero_int

theorem polynomial_eval_modEq_prefix (p : Polynomial ℤ) (B : ℤ) (k : ℕ) :
    p.eval B ≡ (∑ i ∈ range k, p.coeff i * B ^ i) [ZMOD B ^ k] := by
  rw [Polynomial.eval_eq_sum_range' (n := max (p.natDegree + 1) k)
    (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))]
  exact sum_modEq_prefix B p.coeff k _ (le_max_right _ _)

theorem polynomial_obstruction (p : Polynomial ℤ) (B : ℤ) (hB : 2 ≤ B)
    (k : ℕ) (hE : ∀ i ≤ k, 50 * |p.coeff i| ≤ 3 * (B - 1))
    (hk : p.coeff k ≠ 0) {x : ℤ}
    (hx : x ≡ p.eval B [ZMOD B ^ (k + 1)]) : B ^ k / 2 < |x| := by
  exact digit_obstruction B hB p.coeff k
    (fun i hi => hE i (Nat.lt_succ_iff.mp hi)) hk
    (hx.trans (polynomial_eval_modEq_prefix p B (k + 1)))

theorem coefficient_bound_normalized {B L k e : ℤ}
    (hbase : 100 * k ^ 2 * L ^ 3 < B)
    (he : |e| ≤ 6 * k ^ 2 * L ^ 3) :
    50 * |e| ≤ 3 * (B - 1) := by
  have hbase' : 100 * k ^ 2 * L ^ 3 ≤ B - 1 := by omega
  nlinarith

theorem determinant_modEq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A C : Matrix ι ι ℤ} {h : ℤ}
    (hAC : ∀ i j, A i j ≡ C i j [ZMOD h]) :
    A.det ≡ C.det [ZMOD h] := by
  simp only [Matrix.det_apply']
  apply Int.ModEq.sum
  intro σ _
  apply (Int.ModEq.refl _).mul
  exact Int.ModEq.prod (fun i _ => hAC (σ i) i)

theorem determinant_obstruction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι (Polynomial ℤ)) (B : ℤ) (hB : 2 ≤ B) (k : ℕ)
    (hcoeff : ∀ i ≤ k, 50 * |C.det.coeff i| ≤ 3 * (B - 1))
    (hk : C.det.coeff k ≠ 0) (A : Matrix ι ι ℤ)
    (hAC : ∀ i j, A i j ≡ (C i j).eval B [ZMOD B ^ (k + 1)]) :
    B ^ k / 2 < |A.det| := by
  apply polynomial_obstruction C.det B hB k hcoeff hk
  have heval := (Polynomial.evalRingHom B).map_det C
  change C.det.eval B = (C.map (Polynomial.eval B)).det at heval
  rw [heval]
  exact determinant_modEq hAC

theorem determinant_modEq_of_specialLinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ℕ) (G : Matrix.SpecialLinearGroup ι (ZMod h))
    (A C : Matrix ι ι ℤ)
    (hAC : A.map (Int.castRingHom (ZMod h)) =
      (G : Matrix ι ι (ZMod h)) * C.map (Int.castRingHom (ZMod h))) :
    A.det ≡ C.det [ZMOD h] := by
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_det, Int.cast_det]
  change (A.map (Int.castRingHom (ZMod h))).det =
    (C.map (Int.castRingHom (ZMod h))).det
  rw [hAC, Matrix.det_mul, G.det_coe, one_mul]

end Problem355.DigitEncoding

end OAI

-- OAI.Geometry.HeilbronnTriangle.LiftedBadEvent
namespace OAI


namespace Problem355.LiftingProbability

open Finset

noncomputable section

 theorem auxiliaryWeight_nonneg {Ω B : Type*} [Fintype Ω]
    (q s : ℕ) (w : Ω → ℝ) (V : Ω → Finset B)
    (hw : ∀ ω, 0 ≤ w ω) (b : Fin 3 → B) :
    0 ≤ auxiliaryWeight q s w V b := by
  unfold auxiliaryWeight
  exact mul_nonneg (by positivity) (inclusionMass_nonneg w V hw b)

theorem lifted_small_event_eq_zero
    {X A Ω B : Type*} [DecidableEq X] [Fintype Ω]
    (f : X → A) (g : X → (Fin 3 → B)) (d : X → ℤ)
    (O : Finset A) (w : Ω → ℝ) (V : Ω → Finset B)
    (s M : ℕ) (S : Finset X) (τ : ℤ)
    (hlarge : ∀ x ∈ S, f x ∈ O → τ < |d x|) :
    (∑ x ∈ S.filter (fun x => |d x| ≤ τ), liftedMass f g O w V s M x) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro x hx
  have hxS := (Finset.mem_filter.mp hx).1
  have hxτ := (Finset.mem_filter.mp hx).2
  have hnot : f x ∉ O := fun hf => (not_lt_of_ge hxτ) (hlarge x hxS hf)
  simp [liftedMass, residueMass, mainMass, hnot]

theorem lifted_small_event_eq_zero_of_polynomial
    {X A Ω B : Type*} [DecidableEq X] [Fintype Ω]
    (f : X → A) (g : X → (Fin 3 → B)) (d : X → ℤ)
    (O : Finset A) (w : Ω → ℝ) (V : Ω → Finset B)
    (s M : ℕ) (S : Finset X) (τ : ℤ)
    (p : Polynomial ℤ) (base : ℤ) (hbase : 2 ≤ base) (k : ℕ)
    (hcoeff : ∀ i ≤ k, 50 * |p.coeff i| ≤ 3 * (base - 1))
    (hk : p.coeff k ≠ 0) (hτ : τ ≤ base ^ k / 2)
    (hres : ∀ x ∈ S, f x ∈ O → d x ≡ p.eval base [ZMOD base ^ (k + 1)]) :
    (∑ x ∈ S.filter (fun x => |d x| ≤ τ), liftedMass f g O w V s M x) = 0 := by
  apply lifted_small_event_eq_zero f g d O w V s M S τ
  intro x hx hf
  exact lt_of_le_of_lt hτ
    (DigitEncoding.polynomial_obstruction p base hbase k hcoeff hk (hres x hx hf))

theorem lifted_small_event_le
    {X A Ω B : Type*} [DecidableEq X] [DecidableEq A] [Fintype Ω]
    (f : X → A) (g : X → (Fin 3 → B)) (d : X → ℤ)
    (O : Finset A) (hO : O.Nonempty) (w : Ω → ℝ) (V : Ω → Finset B)
    (s h q L : ℕ) (hs : 0 < s) (hh : 0 < h) (hq : 0 < q) (hL : 0 < L)
    (hw : ∀ ω, 0 ≤ w ω) (S : Finset X)
    {τ : ℤ} (hwidth : 2 * τ < h) (c : ZMod h)
    (hres : ∀ x ∈ S, f x ∈ O → (d x : ZMod h) = c)
    {D E c₀ C R : ℝ} (hD : 0 < D) (hE : 0 < E) (hc₀ : 0 < c₀) (hC : 0 ≤ C)
    (horbit : c₀ * (h : ℝ) ^ 8 / (D ^ 3 * E ^ 2) ≤ (O.card : ℝ))
    (hcount : ∀ t : ℤ, |t| ≤ τ →
      (∑ x ∈ (S.filter (fun x => f x ∈ O)).filter (fun x => d x = t),
        auxiliaryWeight q s w V (g x)) ≤
          C * R ^ 2 * ((L * (h * q) : ℕ) : ℝ) ^ 6 / (D ^ 2 * E ^ 2)) :
    (∑ x ∈ S.filter (fun x => |d x| ≤ τ), liftedMass f g O w V s (L ^ 9) x) ≤
      (C / c₀) * R ^ 2 * (h : ℝ) * D / ((L * (h * q) : ℕ) : ℝ) ^ 3 := by
  classical
  rw [exact_lifting_identity f g O hO w V s h q L hs hh hq hL]
  rw [Finset.filter_comm]
  apply Sampling.lifting_weighted_count_bound
  · exact_mod_cast hh
  · exact_mod_cast (Nat.mul_pos hL (Nat.mul_pos hh hq))
  · exact hD
  · exact hE
  · exact_mod_cast Finset.card_pos.mpr hO
  · exact hc₀
  · exact Finset.sum_nonneg fun x hx => auxiliaryWeight_nonneg q s w V hw (g x)
  · exact horbit
  · apply DeterminantResidue.sum_small_le_of_fiber_bound
      (S.filter (fun x => f x ∈ O)) d (fun x => auxiliaryWeight q s w V (g x))
      hwidth c
    · intro x hx
      exact hres x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
    · positivity
    · exact hcount

end
end Problem355.LiftingProbability

end OAI

-- OAI.Geometry.HeilbronnTriangle.ProjectiveBadEvent
namespace OAI


namespace Problem355.Homogeneous

open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

def projectedDistinct (u v w : Column) : Prop :=
  project u ≠ project v ∧ project u ≠ project w ∧ project v ≠ project w

def integerColumn (A : Matrix (Fin 3) (Fin 3) ℤ) (j : Fin 3) : Column :=
  fun i => (A i j : ℝ)

 theorem integer_columns_det (A : Matrix (Fin 3) (Fin 3) ℤ) :
    (columns (integerColumn A 0) (integerColumn A 1) (integerColumn A 2)).det =
      (A.det : ℝ) := by
  simp [columns, integerColumn, Matrix.det_fin_three]

theorem smallTriangle_low_determinant {N τ : ℝ} (hN : 0 < N) (hτ : 0 ≤ τ)
    {u v w : Column} (hu : InBox N u) (hv : InBox N v) (hw : InBox N w)
    (hsmall : Alteration.smallTriangle (τ / (16 * N ^ 3))
      (project u) (project v) (project w)) :
    projectedDistinct u v w ∧ |(columns u v w).det| < τ := by
  refine ⟨⟨hsmall.1, hsmall.2.1, hsmall.2.2.1⟩, ?_⟩
  by_contra hn
  have hbound := project_area_lower_bound_of_box hN hτ hu hv hw (le_of_not_gt hn)
  exact (not_le_of_gt hsmall.2.2.2) hbound

theorem smallTriangle_integer_determinant {N : ℝ} {τ : ℤ}
    (hN : 0 < N) (hτ : 0 ≤ τ) {u v w : Column}
    (hu : InBox N u) (hv : InBox N v) (hw : InBox N w)
    (d : ℤ) (hd : (columns u v w).det = (d : ℝ))
    (hsmall : Alteration.smallTriangle ((τ : ℝ) / (16 * N ^ 3))
      (project u) (project v) (project w)) :
    projectedDistinct u v w ∧ |d| ≤ τ := by
  have h := smallTriangle_low_determinant hN (by exact_mod_cast hτ) hu hv hw hsmall
  refine ⟨h.1, ?_⟩
  have hreal : |(d : ℝ)| < (τ : ℝ) := by simpa only [hd] using h.2
  have hint : |d| < τ := by exact_mod_cast hreal
  exact hint.le

theorem smallTriangle_mass_le_distinct_low_determinant
    {X : Type*} [DecidableEq X] (S : Finset X)
    (u v w : X → Column) (d : X → ℤ) (μ : X → ℝ)
    {N : ℝ} {τ : ℤ} (hN : 0 < N) (hτ : 0 ≤ τ)
    (hu : ∀ x ∈ S, InBox N (u x)) (hv : ∀ x ∈ S, InBox N (v x))
    (hw : ∀ x ∈ S, InBox N (w x))
    (hd : ∀ x ∈ S, (columns (u x) (v x) (w x)).det = (d x : ℝ))
    (hμ : ∀ x ∈ S, 0 ≤ μ x) :
    (∑ x ∈ S.filter (fun x => Alteration.smallTriangle
      ((τ : ℝ) / (16 * N ^ 3)) (project (u x)) (project (v x)) (project (w x))), μ x) ≤
    ∑ x ∈ (S.filter (fun x => projectedDistinct (u x) (v x) (w x))).filter
      (fun x => |d x| ≤ τ), μ x := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨hxS, hxsmall⟩ := Finset.mem_filter.mp hx
    have h := smallTriangle_integer_determinant hN hτ
      (hu x hxS) (hv x hxS) (hw x hxS) (d x) (hd x hxS) hxsmall
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxS, h.1⟩, h.2⟩
  · intro x hx _
    exact hμ x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1

end
end Problem355.Homogeneous

end OAI

-- OAI.Geometry.HeilbronnTriangle.IntegerMatrixEvents
namespace OAI


noncomputable section

namespace Problem355.IntegerMatrixEvents
attribute [local instance] Classical.propDecidable

open Finset Matrix
open IntegerSampling OrbitSampling

abbrev IntMatrix := Matrix (Fin 3) (Fin 3) ℤ

theorem integralMatrix_injective {N : ℕ} {shift : Fin 3 → ℤ} :
    Function.Injective (@integralMatrix N shift) := by
  intro x y h
  funext j i
  apply Subtype.ext
  exact congrFun (congrFun h i) j

def InBox (N : ℕ) (shift : Fin 3 → ℤ) (A : IntMatrix) : Prop :=
  ∀ i j, shift i ≤ A i j ∧ A i j < shift i + N

def integralMatrixEquiv (N : ℕ) (shift : Fin 3 → ℤ) :
    (Fin 3 → Box N 3 shift) ≃ {A : IntMatrix // InBox N shift A} where
  toFun x := ⟨integralMatrix x, fun i j => (x j i).property⟩
  invFun A := fun j i => ⟨A.val i j, A.property i j⟩
  left_inv _ := rfl
  right_inv _ := rfl

def matrices (N : ℕ) (shift : Fin 3 → ℤ) : Finset IntMatrix := by
  classical
  exact Finset.univ.image (@integralMatrix N shift)

@[simp] theorem mem_matrices {N : ℕ} {shift : Fin 3 → ℤ} {A : IntMatrix} :
    A ∈ matrices N shift ↔ InBox N shift A := by
  classical
  constructor
  · intro h
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
    exact fun i j => (x j i).property
  · intro h
    exact Finset.mem_image.mpr
      ⟨(integralMatrixEquiv N shift).symm ⟨A, h⟩, Finset.mem_univ _, rfl⟩

@[simp] theorem integralMatrix_residue {N : ℕ} {shift : Fin 3 → ℤ}
    (m : ℕ) (x : Fin 3 → Box N 3 shift) :
    (integralMatrix x).map (Int.cast : ℤ → ZMod m) =
      Matrix.transpose (fun j => residue m (x j)) := rfl

@[simp] theorem integralMatrix_project {N : ℕ}
    (x : Fin 3 → Box N 3 (samplingShift N)) (j : Fin 3) :
    Homogeneous.project (Homogeneous.integerColumn (integralMatrix x) j) =
      IntegerSampling.project (x j) := rfl

theorem sum_image_integralMatrix {N : ℕ} {shift : Fin 3 → ℤ}
    (S : Finset (Fin 3 → Box N 3 shift)) (W : IntMatrix → ℝ) :
    (∑ x ∈ S, W (integralMatrix x)) =
      ∑ A ∈ S.image integralMatrix, W A := by
  classical
  rw [Finset.sum_image]
  exact fun x _ y _ h => integralMatrix_injective h

theorem image_matrix_event {N : ℕ} {shift : Fin 3 → ℤ}
    (P : IntMatrix → Prop) :
    ((Finset.univ : Finset (Fin 3 → Box N 3 shift)).filter
      (fun x => P (integralMatrix x))).image integralMatrix =
      (matrices N shift).filter P := by
  classical
  ext A
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    matrices]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, hx⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact ⟨x, hx, rfl⟩

theorem sum_matrix_event {N : ℕ} {shift : Fin 3 → ℤ}
    (P : IntMatrix → Prop) (W : IntMatrix → ℝ) :
    (∑ x ∈ (Finset.univ : Finset (Fin 3 → Box N 3 shift)).filter
      (fun x => P (integralMatrix x)), W (integralMatrix x)) =
      ∑ A ∈ (matrices N shift).filter P, W A := by
  classical
  rw [sum_image_integralMatrix, image_matrix_event]

def matrixWeight {Ω : Type*} [Fintype Ω] (q s : ℕ)
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q)) (A : IntMatrix) : ℝ :=
  LiftingProbability.auxiliaryWeight q s w V
    (fun j i => (A i j : ZMod q))

@[simp] theorem matrixWeight_integralMatrix {Ω : Type*} [Fintype Ω]
    {N : ℕ} {shift : Fin 3 → ℤ} (q s : ℕ)
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q))
    (x : Fin 3 → Box N 3 shift) :
    matrixWeight q s w V (integralMatrix x) =
      LiftingProbability.auxiliaryWeight q s w V
        (fun j => residue q (x j)) := rfl

theorem sum_auxiliaryWeight_event {Ω : Type*} [Fintype Ω]
    {N : ℕ} {shift : Fin 3 → ℤ} (q s : ℕ)
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q))
    (P : IntMatrix → Prop) :
    (∑ x ∈ (Finset.univ : Finset (Fin 3 → Box N 3 shift)).filter
      (fun x => P (integralMatrix x)),
      LiftingProbability.auxiliaryWeight q s w V (fun j => residue q (x j))) =
      ∑ A ∈ (matrices N shift).filter P, matrixWeight q s w V A := by
  exact sum_matrix_event P (matrixWeight q s w V)

theorem sampling_coord_bounds {N : ℕ} {A : IntMatrix}
    (hA : A ∈ matrices N (samplingShift N)) (i j : Fin 3) :
    0 ≤ A i j ∧ A i j < 2 * (N : ℤ) := by
  have h := (mem_matrices.mp hA) i j
  have hN : (0 : ℤ) ≤ N := Nat.cast_nonneg N
  fin_cases i <;> norm_num [samplingShift] at h ⊢ <;> omega

theorem sampling_coord_abs_le {N : ℕ} {A : IntMatrix}
    (hA : A ∈ matrices N (samplingShift N)) (i j : Fin 3) :
    |(A i j : ℝ)| ≤ 2 * (N : ℝ) := by
  obtain ⟨hzero, hupper⟩ := sampling_coord_bounds hA i j
  have h : |A i j| ≤ 2 * (N : ℤ) := by
    rw [abs_of_nonneg hzero]
    exact hupper.le
  exact_mod_cast h

theorem sampling_height_pos {N : ℕ} (hN : 0 < N) {A : IntMatrix}
    (hA : A ∈ matrices N (samplingShift N)) (j : Fin 3) : 0 < A 2 j := by
  have h := (mem_matrices.mp hA) 2 j
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  exact hNz.trans_le h.1

end Problem355.IntegerMatrixEvents

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.ZModAnnihilator
namespace OAI


namespace Problem355

theorem zmod_card_mul_eq_zero (m d : ℕ) [NeZero m] :
    Nat.card {x : ZMod m // (d : ZMod m) * x = 0} = Nat.gcd m d := by
  simpa only [Nat.card_zmod, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply,
    nsmul_eq_mul] using IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod m) d

theorem zmod_card_mul_eq_zero_of_dvd (m d : ℕ) [NeZero m] (hd : d ∣ m) :
    Nat.card {x : ZMod m // (d : ZMod m) * x = 0} = d := by
  rw [zmod_card_mul_eq_zero, Nat.gcd_eq_right hd]

theorem zmod_card_pow_mul_eq_zero (B k e : ℕ) [NeZero B] (he : e ≤ k) :
    Nat.card {x : ZMod (B ^ k) // (B ^ e : ZMod (B ^ k)) * x = 0} = B ^ e := by
  simpa only [Nat.cast_pow] using
    zmod_card_mul_eq_zero_of_dvd (B ^ k) (B ^ e) (pow_dvd_pow B he)

def matrixFixedDiagonalEquiv {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Ring R] (d : ι → R) :
    {A : Matrix ι ι R // A * Matrix.diagonal d = Matrix.diagonal d} ≃
      (ι → (j : ι) → {x : R // x * d j = 0}) where
  toFun A i j := ⟨(A.1 - 1) i j, by
    have hzero : (A.1 - 1) * Matrix.diagonal d = 0 := by
      rw [Matrix.sub_mul, A.2, Matrix.one_mul, sub_self]
    simpa only [Matrix.mul_diagonal, Matrix.zero_apply] using
      congrArg (fun M : Matrix ι ι R => M i j) hzero⟩
  invFun f := ⟨(Matrix.of (fun i j => (f i j).1)) + 1, by
    have hzero : (Matrix.of (fun i j => (f i j).1)) * Matrix.diagonal d = 0 := by
      ext i j
      simpa only [Matrix.mul_diagonal, Matrix.zero_apply, Matrix.of_apply] using (f i j).2
    rw [Matrix.add_mul, hzero, Matrix.one_mul, zero_add]⟩
  left_inv A := by
    apply Subtype.ext
    exact sub_add_cancel A.1 1
  right_inv f := by
    funext i j
    apply Subtype.ext
    change ((Matrix.of (fun i j => (f i j).1)) + 1 - 1) i j = (f i j).1
    rw [add_sub_cancel_right]
    rfl

theorem card_matrix_fixed_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) [NeZero m] (d : ι → ℕ) :
    Nat.card {A : Matrix ι ι (ZMod m) //
      A * Matrix.diagonal (fun j => (d j : ZMod m)) =
        Matrix.diagonal (fun j => (d j : ZMod m))} =
      (∏ j, Nat.gcd m (d j)) ^ Fintype.card ι := by
  rw [Nat.card_congr (matrixFixedDiagonalEquiv (fun j => (d j : ZMod m)))]
  rw [Nat.card_fun, Nat.card_pi, Nat.card_eq_fintype_card]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  simpa only [mul_comm] using zmod_card_mul_eq_zero m (d j)

theorem card_matrix_fixed_diagonal_three (m D E : ℕ) [NeZero m]
    (hD : D ∣ m) (hE : E ∣ m) :
    Nat.card {A : Matrix (Fin 3) (Fin 3) (ZMod m) //
      A * Matrix.diagonal ![1, (D : ZMod m), (E : ZMod m)] =
        Matrix.diagonal ![1, (D : ZMod m), (E : ZMod m)]} = D ^ 3 * E ^ 3 := by
  have hv : (fun j : Fin 3 => (![1, D, E] j : ZMod m)) =
      ![1, (D : ZMod m), (E : ZMod m)] := by
    funext j
    fin_cases j <;> simp
  have hc := card_matrix_fixed_diagonal (ι := Fin 3) m ![1, D, E]
  rw [hv] at hc
  simpa [Fin.prod_univ_succ, Nat.gcd_eq_right hD, Nat.gcd_eq_right hE,
    mul_pow] using hc

theorem card_unit_matrix_fixed_diagonal_three_le (m D E : ℕ) [NeZero m]
    (hD : D ∣ m) (hE : E ∣ m) :
    Nat.card {A : (Matrix (Fin 3) (Fin 3) (ZMod m))ˣ //
      (A : Matrix (Fin 3) (Fin 3) (ZMod m)) *
          Matrix.diagonal ![1, (D : ZMod m), (E : ZMod m)] =
        Matrix.diagonal ![1, (D : ZMod m), (E : ZMod m)]} ≤ D ^ 3 * E ^ 3 := by
  rw [← card_matrix_fixed_diagonal_three m D E hD hE]
  apply Nat.card_le_card_of_injective (fun A => ⟨(A.1 : Matrix _ _ _), A.2⟩)
  intro A B h
  apply Subtype.ext
  apply Units.ext
  exact congrArg Subtype.val h

end Problem355

end OAI

-- OAI.Geometry.HeilbronnTriangle.StabilizerConjugation
namespace OAI


namespace Problem355

def unitLeftStabilizerEquiv {M : Type*} [Monoid M] (P Q : Mˣ) (D : M) :
    {A : Mˣ // (A : M) * D = D} ≃
      {A : Mˣ // (A : M) * ((P : M) * D * (Q : M)) =
        (P : M) * D * (Q : M)} :=
  (MulAut.conj P).toEquiv.subtypeEquiv fun A => by
    change (A : M) * D = D ↔
      ((P : M) * (A : M) * ((P⁻¹ : Mˣ) : M)) *
        ((P : M) * D * (Q : M)) = (P : M) * D * (Q : M)
    constructor
    · intro h
      simpa only [mul_assoc, Units.inv_mul_cancel_left] using
        congrArg (fun x : M => (P : M) * x * (Q : M)) h
    · intro h
      have hh := congrArg (fun x : M => ((P⁻¹ : Mˣ) : M) * x * ((Q⁻¹ : Mˣ) : M)) h
      simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv, one_mul, mul_one] using hh

theorem card_unit_left_stabilizer_eq {M : Type*} [Monoid M]
    (P Q : Mˣ) (D : M) :
    Nat.card {A : Mˣ // (A : M) * ((P : M) * D * (Q : M)) =
      (P : M) * D * (Q : M)} =
      Nat.card {A : Mˣ // (A : M) * D = D} :=
  (Nat.card_congr (unitLeftStabilizerEquiv P Q D)).symm

theorem unitLeftStabilizerEquiv_map {M G : Type*} [Monoid M] [CommGroup G]
    (P Q : Mˣ) (D : M) (φ : Mˣ →* G)
    (A : {A : Mˣ // (A : M) * D = D}) :
    φ (unitLeftStabilizerEquiv P Q D A).1 = φ A.1 := by
  change φ (P * A.1 * P⁻¹) = φ A.1
  simp [mul_assoc]

theorem range_unit_left_stabilizer_eq {M G : Type*} [Monoid M] [CommGroup G]
    (P Q : Mˣ) (D : M) (φ : Mˣ →* G) :
    Set.range (fun A : {A : Mˣ // (A : M) * ((P : M) * D * (Q : M)) =
      (P : M) * D * (Q : M)} => φ A.1) =
      Set.range (fun A : {A : Mˣ // (A : M) * D = D} => φ A.1) := by
  ext y
  constructor
  · rintro ⟨A, hA⟩
    obtain ⟨B, rfl⟩ := (unitLeftStabilizerEquiv P Q D).surjective A
    exact ⟨B, (unitLeftStabilizerEquiv_map P Q D φ B).symm.trans hA⟩
  · rintro ⟨A, hA⟩
    exact ⟨unitLeftStabilizerEquiv P Q D A,
      (unitLeftStabilizerEquiv_map P Q D φ A).trans hA⟩

theorem card_unit_matrix_stabilizer_le_of_diagonalization
    (m D E : ℕ) [NeZero m] (hD : D ∣ m) (hE : E ∣ m)
    (C : Matrix (Fin 3) (Fin 3) (ZMod m))
    (P Q : (Matrix (Fin 3) (Fin 3) (ZMod m))ˣ)
    (hC : C = (P : Matrix _ _ _) *
      Matrix.diagonal ![1, (D : ZMod m), (E : ZMod m)] * (Q : Matrix _ _ _)) :
    Nat.card {A : (Matrix (Fin 3) (Fin 3) (ZMod m))ˣ //
      (A : Matrix (Fin 3) (Fin 3) (ZMod m)) * C = C} ≤ D ^ 3 * E ^ 3 := by
  subst C
  rw [card_unit_left_stabilizer_eq]
  exact card_unit_matrix_fixed_diagonal_three_le m D E hD hE

end Problem355

end OAI

-- OAI.Geometry.HeilbronnTriangle.DiagonalDetImage
namespace OAI


noncomputable section

namespace Problem355.DiagonalDetImage

open Matrix

variable {R : Type*} [CommRing R]

def diagonalThree (D E : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.diagonal ![1, D, E]

def finalDiagonalUnit (u : Rˣ) : Matrix.GeneralLinearGroup (Fin 3) R :=
  Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![1, 1, (u : R)]) (by
    simp [Matrix.det_diagonal, Fin.prod_univ_succ])

@[simp] theorem finalDiagonalUnit_val (u : Rˣ) :
    (finalDiagonalUnit u : Matrix (Fin 3) (Fin 3) R) =
      Matrix.diagonal ![1, 1, (u : R)] := by
  simp [finalDiagonalUnit]

@[simp] theorem finalDiagonalUnit_det (u : Rˣ) :
    Matrix.GeneralLinearGroup.det (finalDiagonalUnit u) = u := by
  apply Units.ext
  simp [Matrix.GeneralLinearGroup.det, Matrix.det_diagonal, Fin.prod_univ_succ]

theorem finalDiagonalUnit_fixes (D E : R) (u : Rˣ)
    (hu : ((u : R) - 1) * E = 0) :
    (finalDiagonalUnit u : Matrix (Fin 3) (Fin 3) R) * diagonalThree D E =
      diagonalThree D E := by
  have huE : (u : R) * E = E := by
    simpa [sub_mul, sub_eq_zero] using hu
  rw [finalDiagonalUnit_val, diagonalThree, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [huE]

def determinantValues (D E : R) : Set Rˣ :=
  {u | ∃ g : Matrix.GeneralLinearGroup (Fin 3) R,
    (g : Matrix (Fin 3) (Fin 3) R) * diagonalThree D E = diagonalThree D E ∧
      Matrix.GeneralLinearGroup.det g = u}

theorem mem_determinantValues (D E : R) (u : Rˣ)
    (hu : ((u : R) - 1) * E = 0) : u ∈ determinantValues D E :=
  ⟨finalDiagonalUnit u, finalDiagonalUnit_fixes D E u hu, finalDiagonalUnit_det u⟩

theorem card_determinantValues_lower [Fintype R] (D E : R) :
    Nat.card {u : Rˣ // ((u : R) - 1) * E = 0} ≤
      Nat.card (determinantValues D E) := by
  classical
  apply Nat.card_le_card_of_injective
    (fun u => (⟨u.val, mem_determinantValues D E u.val u.property⟩ : determinantValues D E))
  intro u v h
  apply Subtype.ext
  exact congrArg (fun w : determinantValues D E => w.val) h

def annihilatorEquivCongruenceUnits (E : R)
    (hunit : ∀ x : R, x * E = 0 → IsUnit (1 + x)) :
    {x : R // x * E = 0} ≃ {u : Rˣ // ((u : R) - 1) * E = 0} where
  toFun x := ⟨(hunit x.val x.property).unit, by
    rw [IsUnit.unit_spec]
    simpa using x.property⟩
  invFun u := ⟨(u.val : R) - 1, u.property⟩
  left_inv x := by
    apply Subtype.ext
    simp only [IsUnit.unit_spec, add_sub_cancel_left]
  right_inv u := by
    apply Subtype.ext
    apply Units.ext
    simp only [IsUnit.unit_spec]
    ring

theorem isUnit_one_add_of_annihilates_prime_power
    {p k e : ℕ} (hp : p.Prime) (he : e < k)
    (x : ZMod (p ^ k)) (hx : x * (p ^ e : ℕ) = 0) :
    IsUnit (1 + x) := by
  have hp0 : 0 < p := hp.pos
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le e) he
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hcast : ((x.val * p ^ e : ℕ) : ZMod (p ^ k)) = 0 := by
    simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using hx
  have hd : p ^ k ∣ x.val * p ^ e :=
    (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hd' : p ^ (k - e) ∣ x.val := by
    apply Nat.dvd_of_mul_dvd_mul_right (pow_pos hp0 e)
    simpa only [← pow_add, Nat.sub_add_cancel he.le] using hd
  have hpval : p ∣ x.val :=
    (dvd_pow_self p (by omega : k - e ≠ 0)).trans hd'
  have hpnot : ¬ p ∣ 1 + x.val := by
    intro h
    have hpone : p ∣ 1 := (Nat.dvd_add_iff_left hpval).mpr h
    exact hp.not_dvd_one hpone
  have hu : IsUnit ((1 + x.val : ℕ) : ZMod (p ^ k)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).mpr hpnot
  simpa only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] using hu

theorem card_congruenceUnits_eq_annihilator
    {p k e : ℕ} (hp : p.Prime) (he : e < k) :
    Nat.card {u : (ZMod (p ^ k))ˣ //
      ((u : ZMod (p ^ k)) - 1) * (p ^ e : ℕ) = 0} =
    Nat.card {x : ZMod (p ^ k) // x * (p ^ e : ℕ) = 0} := by
  exact (Nat.card_congr (annihilatorEquivCongruenceUnits ((p ^ e : ℕ) : ZMod (p ^ k))
    (isUnit_one_add_of_annihilates_prime_power hp he))).symm

theorem card_congruenceUnits_prime_power
    {p k e : ℕ} (hp : p.Prime) (he : e < k) :
    Nat.card {u : (ZMod (p ^ k))ˣ //
      ((u : ZMod (p ^ k)) - 1) * (p ^ e : ℕ) = 0} = p ^ e := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [card_congruenceUnits_eq_annihilator hp he]
  simpa only [Nat.cast_pow, mul_comm] using
    Problem355.zmod_card_pow_mul_eq_zero p k e he.le

theorem determinantValues_zero (D : R) :
    determinantValues D 0 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro u
  exact mem_determinantValues D 0 u (by simp)

theorem card_determinantValues_prime_power_zero
    {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (D : ZMod (p ^ k)) :
    Nat.card (determinantValues D ((p ^ k : ℕ) : ZMod (p ^ k))) =
      p ^ (k - 1) * (p - 1) := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  simp only [ZMod.natCast_self, determinantValues_zero]
  rw [Nat.card_congr (Equiv.Set.univ _)]
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp hk]

theorem card_determinantValues_prime_power_lower
    {p k e : ℕ} (hp : p.Prime) (he : e < k) (D : ZMod (p ^ k)) :
    p ^ e ≤ Nat.card (determinantValues D ((p ^ e : ℕ) : ZMod (p ^ k))) := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  simpa only [card_congruenceUnits_prime_power hp he] using
    card_determinantValues_lower D ((p ^ e : ℕ) : ZMod (p ^ k))

theorem card_determinantValues_ratio
    {p k e : ℕ} (hp : p.Prime) (he : e ≤ k) (D : ZMod (p ^ k)) :
    p ^ e * Nat.card (ZMod (p ^ k))ˣ ≤
      p ^ k * Nat.card (determinantValues D ((p ^ e : ℕ) : ZMod (p ^ k))) := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rcases he.eq_or_lt with rfl | he
  · simp only [ZMod.natCast_self, determinantValues_zero]
    rw [Nat.card_congr (Equiv.Set.univ _)]
  · have h1 := card_determinantValues_prime_power_lower hp he D
    have h2 : Nat.card (ZMod (p ^ k))ˣ ≤ p ^ k := by
      simpa only [Nat.card_zmod] using
        Nat.card_le_card_of_injective
          (fun u : (ZMod (p ^ k))ˣ => (u : ZMod (p ^ k))) Units.val_injective
    exact (Nat.mul_le_mul_left (p ^ e) h2).trans
      (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (p ^ k) h1)

theorem determinantValues_eq_stabilizer_map (D E : R) :
    determinantValues D E =
      ((MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin 3) R)
        (diagonalThree D E)).map Matrix.GeneralLinearGroup.det : Set Rˣ) := by
  ext u
  simp only [determinantValues, Set.mem_ofPred_eq, SetLike.mem_coe,
    Subgroup.mem_map, MulAction.mem_stabilizer_iff]
  rfl

theorem determinant_mem_of_diagonal_form
    (D E : R) (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (C : Matrix (Fin 3) (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * diagonalThree D E *
      (Q : Matrix (Fin 3) (Fin 3) R))
    (u : Rˣ) (hu : u ∈ determinantValues D E) :
    u ∈ (MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin 3) R) C).map
      Matrix.GeneralLinearGroup.det := by
  rcases hu with ⟨g, hg, hdet⟩
  apply Subgroup.mem_map.mpr
  refine ⟨P * g * P⁻¹, ?_, ?_⟩
  · apply MulAction.mem_stabilizer_iff.mpr
    change (↑(P * g * P⁻¹) : Matrix (Fin 3) (Fin 3) R) * C = C
    rw [hC]
    simp only [Units.val_mul]
    calc
      ((P : Matrix (Fin 3) (Fin 3) R) * ↑g * ↑(P⁻¹)) *
          (↑P * diagonalThree D E * ↑Q) =
          (P : Matrix (Fin 3) (Fin 3) R) *
            (↑g * diagonalThree D E) * ↑Q := by
        have hc : (↑(P⁻¹) : Matrix (Fin 3) (Fin 3) R) *
            ((↑P : Matrix (Fin 3) (Fin 3) R) * (diagonalThree D E * (Q : Matrix (Fin 3) (Fin 3) R))) =
            diagonalThree D E * (Q : Matrix (Fin 3) (Fin 3) R) := by
          rw [← Matrix.mul_assoc, P.inv_mul, Matrix.one_mul]
        simpa only [Matrix.mul_assoc] using
          congrArg (fun M : Matrix (Fin 3) (Fin 3) R =>
            (P : Matrix (Fin 3) (Fin 3) R) * ((g : Matrix (Fin 3) (Fin 3) R) * M)) hc
      _ = _ := by rw [hg]
  · simp only [map_mul, map_inv]
    rw [mul_right_comm, mul_inv_cancel, one_mul, hdet]

theorem card_stabilizer_det_image_ratio_of_diagonal_form
    {p k e : ℕ} (hp : p.Prime) (he : e ≤ k)
    (D : ZMod (p ^ k))
    (P Q : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)))
    (C : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)))
    (hC : C = (P : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) *
      diagonalThree D ((p ^ e : ℕ) : ZMod (p ^ k)) *
      (Q : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)))) :
    p ^ e * Nat.card (ZMod (p ^ k))ˣ ≤
      p ^ k * Nat.card
        ((MulAction.stabilizer
          (Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k))) C).map
            Matrix.GeneralLinearGroup.det) := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  apply (card_determinantValues_ratio hp he D).trans
  apply Nat.mul_le_mul_left
  apply Nat.card_le_card_of_injective
    (fun u : determinantValues D ((p ^ e : ℕ) : ZMod (p ^ k)) =>
      (⟨u.val, determinant_mem_of_diagonal_form D _ P Q C hC u.val u.property⟩ :
        (MulAction.stabilizer
          (Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k))) C).map
            Matrix.GeneralLinearGroup.det))
  intro u v h
  apply Subtype.ext
  exact congrArg (fun w :
    ((MulAction.stabilizer
      (Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k))) C).map
        Matrix.GeneralLinearGroup.det) => w.val) h

end Problem355.DiagonalDetImage

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.PrimePowerGL
namespace OAI


namespace Problem355.PrimePowerGL

open Matrix

theorem map_GL_surjective {R S n : Type*} [CommRing R] [CommRing S]
    [Fintype n] [DecidableEq n] (f : R →+* S)
    (hf : Function.Surjective f) (hu : ∀ x, IsUnit (f x) → IsUnit x) :
    Function.Surjective (Matrix.GeneralLinearGroup.map (n := n) f) := by
  classical
  intro A
  choose B hB using fun i j => hf (A i j)
  have hmap : Matrix.map (Matrix.of B) f = (A : Matrix n n S) := by
    ext i j
    exact hB i j
  have hdet : IsUnit (Matrix.det (Matrix.of B)) := hu _ (by
    rw [RingHom.map_det]
    change IsUnit (Matrix.det (Matrix.map (Matrix.of B) f))
    rw [hmap]
    exact A.det.isUnit)
  let U : GL n R := Matrix.GeneralLinearGroup.mk'' (Matrix.of B) hdet
  refine ⟨U, ?_⟩
  apply Units.ext
  exact hmap

theorem prime_power_reflects_units (p k : ℕ) (hp : p.Prime) (hk : 0 < k)
    (x : ZMod (p ^ k)) :
    IsUnit (ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hk)) (ZMod p) x) ↔
      IsUnit x := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp0⟩
  conv_rhs => rw [← ZMod.natCast_zmod_val x]
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  simp only [map_natCast]
  rw [ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime,
    Nat.coprime_pow_right_iff hk]

theorem prime_power_GL_surjective (p k : ℕ) (hp : p.Prime) (hk : 0 < k)
    (n : Type*) [Fintype n] [DecidableEq n] :
    Function.Surjective (Matrix.GeneralLinearGroup.map (n := n)
      (ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hk)) (ZMod p))) := by
  apply map_GL_surjective
  · exact ZMod.castHom_surjective _
  · intro x hx
    exact (prime_power_reflects_units p k hp hk x).mp hx

noncomputable def fiberEquivKer {R S : Type*} [AddGroup R] [AddGroup S]
    (f : R →+ S) (hf : Function.Surjective f) (y : S) :
    {x : R // f x = y} ≃ f.ker := by
  classical
  let r := Classical.choose (hf y)
  have hr : f r = y := Classical.choose_spec (hf y)
  refine
    { toFun := fun x => ⟨x.1 - r, ?_⟩
      invFun := fun x => ⟨x.1 + r, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · change f (x.1 - r) = 0
    simp [map_sub, x.2, hr]
  · have hx : f x.1 = 0 := x.2
    simp [map_add, hx, hr]
  · intro x
    apply Subtype.ext
    simp
  · intro x
    apply Subtype.ext
    simp

noncomputable def unitsEquivSigmaFiber {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (hu : ∀ x, IsUnit (f x) → IsUnit x) :
    Rˣ ≃ Σ y : Sˣ, {x : R // f x = (y : S)} where
  toFun x := ⟨Units.map f.toMonoidHom x, ⟨x, rfl⟩⟩
  invFun x := (hu x.2.1 (by rw [x.2.2]; exact x.1.isUnit)).unit
  left_inv x := by apply Units.ext; simp
  right_inv x := by
    rcases x with ⟨y, x, hx⟩
    apply Sigma.ext
    · apply Units.ext
      simp [hx]
    · apply (Subtype.heq_iff_coe_eq (fun z => by simp [hx])).mpr
      simp

theorem card_units_of_surjective {R S : Type*} [Ring R] [Ring S]
    [Fintype R] [Fintype S] (f : R →+* S)
    (hf : Function.Surjective f) (hu : ∀ x, IsUnit (f x) → IsUnit x) :
    Nat.card Rˣ = Nat.card Sˣ * Nat.card f.toAddMonoidHom.ker := by
  classical
  let : Fintype Sˣ := Fintype.ofFinite _
  calc
    Nat.card Rˣ = ∑ y : Sˣ, Nat.card {x : R // f x = (y : S)} := by
      rw [Nat.card_congr (unitsEquivSigmaFiber f hu), Nat.card_sigma]
    _ = ∑ _ : Sˣ, Nat.card f.toAddMonoidHom.ker := by
      apply Finset.sum_congr rfl
      intro y hy
      exact Nat.card_congr (fiberEquivKer f.toAddMonoidHom hf y)
    _ = Nat.card Sˣ * Nat.card f.toAddMonoidHom.ker := by
      simp [Nat.card_eq_fintype_card]

noncomputable def matrixKernelEquiv {R S n : Type*} [Ring R] [Ring S]
    [Fintype n] [DecidableEq n] (f : R →+* S) :
    (f.mapMatrix (m := n)).toAddMonoidHom.ker ≃
      (n → n → f.toAddMonoidHom.ker) where
  toFun A i j := ⟨A.1 i j, by
    have hA : f.mapMatrix A.1 = 0 := A.2
    exact congrFun (congrFun hA i) j⟩
  invFun A := ⟨fun i j => (A i j).1, by
    ext i j
    exact (A i j).2⟩
  left_inv A := by rfl
  right_inv A := by rfl

theorem card_matrix_kernel {R S n : Type*} [Ring R] [Ring S]
    [Fintype n] [DecidableEq n] (f : R →+* S) :
    Nat.card (f.mapMatrix (m := n)).toAddMonoidHom.ker =
      Nat.card f.toAddMonoidHom.ker ^ (Fintype.card n * Fintype.card n) := by
  rw [Nat.card_congr (matrixKernelEquiv f), Nat.card_fun, Nat.card_fun,
    ← pow_mul, Nat.card_eq_fintype_card (α := n)]

theorem card_GL_of_surjective {R S n : Type*} [CommRing R] [CommRing S]
    [Fintype R] [Fintype S] [Fintype n] [DecidableEq n] (f : R →+* S)
    (hf : Function.Surjective f) (hu : ∀ x, IsUnit (f x) → IsUnit x) :
    Nat.card (GL n R) = Nat.card (GL n S) *
      Nat.card f.toAddMonoidHom.ker ^ (Fintype.card n * Fintype.card n) := by
  have hfM : Function.Surjective (f.mapMatrix (m := n)) := by
    intro A
    choose B hB using fun i j => hf (A i j)
    exact ⟨B, by ext i j; exact hB i j⟩
  have huM : ∀ A : Matrix n n R, IsUnit (f.mapMatrix A) → IsUnit A := by
    intro A hA
    rw [Matrix.isUnit_iff_isUnit_det] at hA ⊢
    apply hu
    rwa [RingHom.map_det]
  change Nat.card (Matrix n n R)ˣ = _
  rw [card_units_of_surjective (f.mapMatrix) hfM huM, card_matrix_kernel]

theorem card_prime_power_kernel (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    Nat.card (ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hk))
      (ZMod p)).toAddMonoidHom.ker = p ^ (k - 1) := by
  let f := ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hk)) (ZMod p)
  have hf : Function.Surjective f := ZMod.castHom_surjective _
  have hrange : f.toAddMonoidHom.range = ⊤ := AddMonoidHom.range_eq_top.mpr hf
  have h := f.toAddMonoidHom.ker.card_mul_index
  rw [AddSubgroup.index_ker, hrange] at h
  rw [Nat.card_congr AddSubgroup.topEquiv.toEquiv] at h
  simp only [Nat.card_zmod] at h
  apply Nat.eq_of_mul_eq_mul_right hp.pos
  calc
    Nat.card f.toAddMonoidHom.ker * p = p ^ k := h
    _ = p ^ (k - 1) * p := by
      rw [← pow_succ]
      congr 1
      omega

theorem card_GL_prime_power (p k : ℕ) (hp : p.Prime) (hk : 0 < k)
    (n : Type*) [Fintype n] [DecidableEq n] :
    Nat.card (GL n (ZMod (p ^ k))) =
      Nat.card (GL n (ZMod p)) * p ^ ((k - 1) * (Fintype.card n * Fintype.card n)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f := ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hk)) (ZMod p)
  rw [card_GL_of_surjective f (ZMod.castHom_surjective _) (fun x hx =>
    (prime_power_reflects_units p k hp hk x).mp hx)]
  rw [card_prime_power_kernel p k hp hk, ← pow_mul]

theorem card_GL_three_field (F : Type*) [Field F] [Fintype F] :
    Nat.card (GL (Fin 3) F) =
      (Fintype.card F ^ 3 - 1) * (Fintype.card F ^ 3 - Fintype.card F) *
        (Fintype.card F ^ 3 - Fintype.card F ^ 2) := by
  simp [Matrix.card_GL_field, Fin.prod_univ_succ, mul_assoc]

theorem card_GL_three_field_lower (F : Type*) [Field F] [Fintype F] :
    (21 / 64 : ℝ) * (Fintype.card F : ℝ) ^ 9 ≤
      (Nat.card (GL (Fin 3) F) : ℝ) := by
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq0 : 0 < q := by omega
  have h1 : 1 ≤ q ^ 3 := Nat.one_le_pow _ _ hq0
  have hq3 : q ≤ q ^ 3 := Nat.le_pow (by norm_num)
  have hq23 : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right hq0 (by norm_num)
  rw [card_GL_three_field]
  change (21 / 64 : ℝ) * (q : ℝ) ^ 9 ≤
    (((q ^ 3 - 1) * (q ^ 3 - q) * (q ^ 3 - q ^ 2) : ℕ) : ℝ)
  push_cast [Nat.cast_sub h1, Nat.cast_sub hq3, Nat.cast_sub hq23]
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqnonneg : (0 : ℝ) ≤ q := by positivity
  have hpow2 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have hpow3 : (8 : ℝ) ≤ (q : ℝ) ^ 3 := by
    nlinarith [mul_le_mul hpow2 hqr (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 2)]
  have ha : (7 / 8 : ℝ) * (q : ℝ) ^ 3 ≤ (q : ℝ) ^ 3 - 1 := by nlinarith
  have hb : (3 / 4 : ℝ) * (q : ℝ) ^ 3 ≤ (q : ℝ) ^ 3 - q := by
    nlinarith [mul_le_mul_of_nonneg_right hpow2 hqnonneg]
  have hc : (1 / 2 : ℝ) * (q : ℝ) ^ 3 ≤ (q : ℝ) ^ 3 - (q : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hqr (sq_nonneg (q : ℝ))]
  calc
    (21 / 64 : ℝ) * (q : ℝ) ^ 9 =
      ((7 / 8 : ℝ) * (q : ℝ) ^ 3) * ((3 / 4 : ℝ) * (q : ℝ) ^ 3) *
        ((1 / 2 : ℝ) * (q : ℝ) ^ 3) := by ring
    _ ≤ ((q : ℝ) ^ 3 - 1) * ((q : ℝ) ^ 3 - q) *
        ((q : ℝ) ^ 3 - (q : ℝ) ^ 2) := by
      apply mul_le_mul
      · exact mul_le_mul ha hb (by positivity) (by linarith [ha])
      · exact hc
      · positivity
      · exact mul_nonneg (by linarith [ha]) (by linarith [hb])

theorem card_GL_three_prime_power_lower (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    (21 / 64 : ℝ) * ((p ^ k : ℕ) : ℝ) ^ 9 ≤
      (Nat.card (GL (Fin 3) (ZMod (p ^ k))) : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hfield := card_GL_three_field_lower (ZMod p)
  simp only [ZMod.card] at hfield
  rw [card_GL_prime_power p k hp hk (Fin 3)]
  simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
  norm_num only [show 3 * 3 = 9 by norm_num]
  have hpow : ((p : ℝ) ^ k) ^ 9 =
      (p : ℝ) ^ 9 * (p : ℝ) ^ ((k - 1) * 9) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hpow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hfield (by positivity)

end Problem355.PrimePowerGL

end OAI

-- OAI.Geometry.HeilbronnTriangle.OrbitEstimate
namespace OAI


namespace Problem355.Section04Orbit

open Matrix

variable {R : Type*} [CommRing R]

def slOrbit (C : Matrix (Fin 3) (Fin 3) R) : Set (Matrix (Fin 3) (Fin 3) R) :=
  Set.range fun g : Matrix.SpecialLinearGroup (Fin 3) R => (g : Matrix _ _ _) * C

theorem slOrbit_eq_kernel_orbit (C : Matrix (Fin 3) (Fin 3) R) :
    slOrbit C = MulAction.orbit
      (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin 3) R →* Rˣ).ker C := by
  ext M
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨⟨Matrix.SpecialLinearGroup.toGL g, ?_⟩, rfl⟩
    exact Matrix.SpecialLinearGroup.coeToGL_det g
  · rintro ⟨g, rfl⟩
    have hd : (g.1 : Matrix (Fin 3) (Fin 3) R).det = 1 := by
      exact congrArg Units.val g.2
    exact ⟨⟨g.1.val, hd⟩, rfl⟩

theorem slOrbit_lower_bound_of_diagonal_form
    {p k b e : ℕ} (hp : p.Prime) (hb : b ≤ k) (he : e ≤ k)
    (C : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)))
    (P Q : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)))
    (hC : C = (P : Matrix _ _ _) *
      Matrix.diagonal ![1, ((p ^ b : ℕ) : ZMod (p ^ k)), ((p ^ e : ℕ) : ZMod (p ^ k))] *
      (Q : Matrix _ _ _))
    {c : ℝ}
    (hGL : c * ((p ^ k : ℕ) : ℝ) ^ 9 ≤
      (Nat.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k))) : ℝ)) :
    c * ((p ^ k : ℕ) : ℝ) ^ 8 /
      (((p ^ b : ℕ) : ℝ) ^ 3 * ((p ^ e : ℕ) : ℝ) ^ 2) ≤
        (Nat.card (slOrbit C) : ℝ) := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hs := Problem355.card_unit_matrix_stabilizer_le_of_diagonalization
    (p ^ k) (p ^ b) (p ^ e) (pow_dvd_pow p hb) (pow_dvd_pow p he) C P Q hC
  have hi := DiagonalDetImage.card_stabilizer_det_image_ratio_of_diagonal_form
    hp he ((p ^ b : ℕ) : ZMod (p ^ k)) P Q C hC
  rw [slOrbit_eq_kernel_orbit]
  apply OrbitCardinality.kernel_orbit_bound Matrix.GeneralLinearGroup.det
      Matrix.GeneralLinearGroup.det_surjective C
      (by exact_mod_cast pow_pos hp.pos k)
      (by exact_mod_cast pow_pos hp.pos b)
      (by exact_mod_cast pow_pos hp.pos e) hGL
  · exact_mod_cast hs
  · exact_mod_cast hi

theorem slOrbit_lower_bound
    {p k b e : ℕ} (hp : p.Prime) (hk : 0 < k) (hb : b ≤ k) (he : e ≤ k)
    (C : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)))
    (P Q : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)))
    (hC : C = (P : Matrix _ _ _) *
      Matrix.diagonal ![1, ((p ^ b : ℕ) : ZMod (p ^ k)), ((p ^ e : ℕ) : ZMod (p ^ k))] *
      (Q : Matrix _ _ _)) :
    (21 / 64 : ℝ) * ((p ^ k : ℕ) : ℝ) ^ 8 /
      (((p ^ b : ℕ) : ℝ) ^ 3 * ((p ^ e : ℕ) : ℝ) ^ 2) ≤
        (Nat.card (slOrbit C) : ℝ) :=
  slOrbit_lower_bound_of_diagonal_form hp hb he C P Q hC
    (PrimePowerGL.card_GL_three_prime_power_lower p k hp hk)

end Problem355.Section04Orbit

end OAI

-- OAI.Geometry.HeilbronnTriangle.DiagonalStabilizer
namespace OAI


noncomputable section

namespace Problem355.DiagonalStabilizer

open Matrix

variable {R : Type*} [CommRing R]

def diagonal3 (D E : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.diagonal ![1, D, E]

abbrev Ann (a : R) := {x : R // x * a = 0}

abbrev FixingMatrices (D E : R) :=
  {A : Matrix (Fin 3) (Fin 3) R // A * diagonal3 D E = diagonal3 D E}

lemma fixing_entry {D E : R} (A : FixingMatrices D E) (i j : Fin 3) :
    A.val i j * ![1, D, E] j = if i = j then ![1, D, E] j else 0 := by
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) R => M i j) A.property
  by_cases hij : i = j
  · simpa [diagonal3, Matrix.mul_diagonal, Matrix.diagonal_apply, hij] using h
  · simpa [diagonal3, Matrix.mul_diagonal, Matrix.diagonal_apply, hij] using h

lemma fixing_first_column {D E : R} (A : FixingMatrices D E) (i : Fin 3) :
    A.val i 0 = if i = 0 then 1 else 0 := by
  simpa using fixing_entry A i 0

lemma fixing_other_column {D E : R} (A : FixingMatrices D E) (i j : Fin 3) :
    (A.val i j - if i = j then 1 else 0) * ![1, D, E] j = 0 := by
  have h := fixing_entry A i j
  by_cases hij : i = j
  · simpa [hij, sub_mul] using sub_eq_zero.mpr h
  · simpa [hij] using h

def encode {D E : R} (A : FixingMatrices D E) :
    (Fin 3 → Ann D) × (Fin 3 → Ann E) :=
  (fun i => ⟨A.val i 1 - if i = 1 then 1 else 0,
      by simpa using fixing_other_column A i 1⟩,
   fun i => ⟨A.val i 2 - if i = 2 then 1 else 0,
      by simpa using fixing_other_column A i 2⟩)

lemma encode_injective {D E : R} : Function.Injective (encode (D := D) (E := E)) := by
  intro A A' h
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases j
  · change A.val i 0 = A'.val i 0
    exact (fixing_first_column A i).trans (fixing_first_column A' i).symm
  · change A.val i 1 = A'.val i 1
    have hv := congrArg (fun z => ((Prod.fst z) i).val) h
    simpa only [encode, sub_left_inj] using hv
  · change A.val i 2 = A'.val i 2
    have hv := congrArg (fun z => ((Prod.snd z) i).val) h
    simpa only [encode, sub_left_inj] using hv

theorem card_fixingMatrices_le [Finite R] (D E : R) :
    Nat.card (FixingMatrices D E) ≤ Nat.card (Ann D) ^ 3 * Nat.card (Ann E) ^ 3 := by
  simpa only [Nat.card_prod, Nat.card_fun, Nat.card_fin] using
    Nat.card_le_card_of_injective (encode (D := D) (E := E)) encode_injective

abbrev FixingUnits (C : Matrix (Fin 3) (Fin 3) R) :=
  {A : Matrix.GeneralLinearGroup (Fin 3) R // (A.val : Matrix (Fin 3) (Fin 3) R) * C = C}

def forgetUnits {D E : R} (A : FixingUnits (diagonal3 D E)) : FixingMatrices D E :=
  ⟨A.val.val, A.property⟩

lemma forgetUnits_injective {D E : R} :
    Function.Injective (forgetUnits (D := D) (E := E)) := by
  intro A A' h
  apply Subtype.ext
  apply Units.ext
  exact congrArg Subtype.val h

theorem card_fixingUnits_diagonal_le [Finite R] (D E : R) :
    Nat.card (FixingUnits (diagonal3 D E)) ≤
      Nat.card (Ann D) ^ 3 * Nat.card (Ann E) ^ 3 := by
  exact (Nat.card_le_card_of_injective forgetUnits forgetUnits_injective).trans
    (card_fixingMatrices_le D E)

def conjugateFixing {C D : Matrix (Fin 3) (Fin 3) R}
    (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * D * (Q : Matrix (Fin 3) (Fin 3) R))
    (A : FixingUnits C) : FixingUnits D := by
  refine ⟨P⁻¹ * A.val * P, ?_⟩
  have h := A.property
  simp only [hC] at h
  have h' : (A.val.val * P.val * D) * Q.val = (P.val * D) * Q.val := by
    simpa only [Matrix.mul_assoc] using h
  have h'' : A.val.val * P.val * D = P.val * D := Q.isUnit.mul_right_cancel h'
  apply P.isUnit.mul_left_cancel
  simpa only [Units.val_mul, ← Matrix.mul_assoc, Units.mul_inv, one_mul] using h''

lemma conjugateFixing_injective {C D : Matrix (Fin 3) (Fin 3) R}
    (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * D * (Q : Matrix (Fin 3) (Fin 3) R)) :
    Function.Injective (conjugateFixing P Q hC) := by
  intro A A' h
  apply Subtype.ext
  have h' := congrArg Subtype.val h
  change P⁻¹ * A.val * P = P⁻¹ * A'.val * P at h'
  exact mul_left_cancel (mul_right_cancel h')

theorem card_fixingUnits_of_diagonal_form_le [Finite R]
    (C : Matrix (Fin 3) (Fin 3) R) (D E : R)
    (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * diagonal3 D E *
      (Q : Matrix (Fin 3) (Fin 3) R)) :
    Nat.card (FixingUnits C) ≤ Nat.card (Ann D) ^ 3 * Nat.card (Ann E) ^ 3 := by
  exact (Nat.card_le_card_of_injective (conjugateFixing P Q hC)
    (conjugateFixing_injective P Q hC)).trans (card_fixingUnits_diagonal_le D E)

theorem card_stabilizer_of_diagonal_form_le [Finite R]
    (C : Matrix (Fin 3) (Fin 3) R) (D E : R)
    (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * diagonal3 D E *
      (Q : Matrix (Fin 3) (Fin 3) R)) :
    Nat.card (MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin 3) R) C) ≤
      Nat.card (Ann D) ^ 3 * Nat.card (Ann E) ^ 3 := by
  change Nat.card (FixingUnits C) ≤ _
  exact card_fixingUnits_of_diagonal_form_le C D E P Q hC

end Problem355.DiagonalStabilizer

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.RowLattice
namespace OAI


noncomputable section

namespace Problem355.RowLattice

open Matrix DiagonalStabilizer

variable {R : Type*} [CommRing R]

abbrev RowKernel (C : Matrix (Fin 3) (Fin 3) R) :=
  {v : Fin 3 → R // v ᵥ* C = 0}

def rowImage (C : Matrix (Fin 3) (Fin 3) R) : AddSubgroup (Fin 3 → R) :=
  C.vecMulLinear.toAddMonoidHom.range

lemma rowImage_index_eq_card_kernel [Finite R] (C : Matrix (Fin 3) (Fin 3) R) :
    (rowImage C).index = Nat.card (RowKernel C) := by
  exact AddSubgroup.index_range

def diagonalKernelEquiv (D E : R) :
    RowKernel (diagonal3 D E) ≃ Ann D × Ann E where
  toFun v :=
    (⟨v.val 1, by
      have h := congrFun v.property 1
      simpa [diagonal3, Matrix.vecMul_diagonal] using h⟩,
     ⟨v.val 2, by
      have h := congrFun v.property 2
      simpa [diagonal3, Matrix.vecMul_diagonal] using h⟩)
  invFun v := ⟨![0, v.1.val, v.2.val], by
    funext i
    fin_cases i
    · simp [diagonal3, Matrix.vecMul_diagonal]
    · simpa [diagonal3, Matrix.vecMul_diagonal] using v.1.property
    · simpa [diagonal3, Matrix.vecMul_diagonal] using v.2.property⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    fin_cases i
    · have h := congrFun v.property 0
      simpa [diagonal3, Matrix.vecMul_diagonal] using h.symm
    · rfl
    · rfl
  right_inv v := by
    apply Prod.ext <;> apply Subtype.ext <;> rfl

lemma card_diagonal_kernel (D E : R) :
    Nat.card (RowKernel (diagonal3 D E)) = Nat.card (Ann D) * Nat.card (Ann E) := by
  rw [Nat.card_congr (diagonalKernelEquiv D E), Nat.card_prod]

def kernelEquivOfDiagonalForm {C D : Matrix (Fin 3) (Fin 3) R}
    (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * D *
      (Q : Matrix (Fin 3) (Fin 3) R)) : RowKernel C ≃ RowKernel D where
  toFun v := ⟨v.val ᵥ* P.val, by
    apply Matrix.vecMul_injective_of_isUnit Q.isUnit
    simpa only [Matrix.vecMul_vecMul, hC, Matrix.zero_vecMul] using v.property⟩
  invFun v := ⟨v.val ᵥ* (P⁻¹).val, by
    calc
      (v.val ᵥ* (P⁻¹).val) ᵥ* C =
          (((v.val ᵥ* (P⁻¹).val) ᵥ* P.val) ᵥ* D) ᵥ* Q.val := by
        simp only [Matrix.vecMul_vecMul, hC, Matrix.mul_assoc]
      _ = 0 := by
        have hp : (v.val ᵥ* (P⁻¹).val) ᵥ* P.val = v.val := by
          rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]
        rw [hp, v.property, Matrix.zero_vecMul]⟩
  left_inv v := by
    apply Subtype.ext
    simp only [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
  right_inv v := by
    apply Subtype.ext
    simp only [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]

lemma rowImage_index_of_diagonal_form [Finite R]
    (C : Matrix (Fin 3) (Fin 3) R) (D E : R)
    (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * diagonal3 D E *
      (Q : Matrix (Fin 3) (Fin 3) R)) :
    (rowImage C).index = Nat.card (Ann D) * Nat.card (Ann E) := by
  rw [rowImage_index_eq_card_kernel,
    Nat.card_congr (kernelEquivOfDiagonalForm P Q hC), card_diagonal_kernel]

def reduction (h : ℕ) : (Fin 3 → ℤ) →+ (Fin 3 → ZMod h) where
  toFun v i := (v i : ZMod h)
  map_zero' := by ext i; simp
  map_add' v w := by ext i; simp

lemma reduction_surjective (h : ℕ) : Function.Surjective (reduction h) := by
  intro v
  choose w hw using fun i : Fin 3 => ZMod.intCast_surjective (v i)
  exact ⟨w, funext hw⟩

def integerRowLattice (h : ℕ) (C : Matrix (Fin 3) (Fin 3) (ZMod h)) :
    AddSubgroup (Fin 3 → ℤ) :=
  (rowImage C).comap (reduction h)

lemma integerRowLattice_index (h : ℕ) (C : Matrix (Fin 3) (Fin 3) (ZMod h)) :
    (integerRowLattice h C).index = (rowImage C).index := by
  exact AddSubgroup.index_comap_of_surjective _ (reduction_surjective h)

theorem integerRowLattice_index_prime_power
    (B k b e : ℕ) [NeZero B] (hb : b ≤ k) (he : e ≤ k)
    (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))
    (P Q : Matrix.GeneralLinearGroup (Fin 3) (ZMod (B ^ k)))
    (hC : C = (P : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))) *
      diagonal3 (R := ZMod (B ^ k)) (B ^ b) (B ^ e) *
      (Q : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))) :
    (integerRowLattice (B ^ k) C).index = B ^ b * B ^ e := by
  have hD : Nat.card (Ann (R := ZMod (B ^ k)) (B ^ b)) = B ^ b := by
    simpa only [Ann, mul_comm] using zmod_card_pow_mul_eq_zero B k b hb
  have hE : Nat.card (Ann (R := ZMod (B ^ k)) (B ^ e)) = B ^ e := by
    simpa only [Ann, mul_comm] using zmod_card_pow_mul_eq_zero B k e he
  rw [integerRowLattice_index, rowImage_index_of_diagonal_form C _ _ P Q hC, hD, hE]

lemma smul_mem_rowImage_diagonal (D E : R) (hDE : D ∣ E) (v : Fin 3 → R) :
    E • v ∈ rowImage (diagonal3 D E) := by
  obtain ⟨a, ha⟩ := hDE
  refine ⟨![E * v 0, a * v 1, v 2], ?_⟩
  change ![E * v 0, a * v 1, v 2] ᵥ* diagonal3 D E = E • v
  funext i
  fin_cases i <;> simp [diagonal3, Matrix.vecMul_diagonal, ha] <;> ring

lemma smul_mem_rowImage_of_diagonal_form
    (C : Matrix (Fin 3) (Fin 3) R) (D E : R) (hDE : D ∣ E)
    (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * diagonal3 D E *
      (Q : Matrix (Fin 3) (Fin 3) R)) (v : Fin 3 → R) :
    E • v ∈ rowImage C := by
  obtain ⟨w, hw⟩ := smul_mem_rowImage_diagonal D E hDE (v ᵥ* (Q⁻¹).val)
  change w ᵥ* diagonal3 D E = E • (v ᵥ* (Q⁻¹).val) at hw
  refine ⟨w ᵥ* (P⁻¹).val, ?_⟩
  change (w ᵥ* (P⁻¹).val) ᵥ* C = E • v
  calc
    (w ᵥ* (P⁻¹).val) ᵥ* C = (w ᵥ* diagonal3 D E) ᵥ* Q.val := by
      simp only [hC, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Units.inv_mul, one_mul]
    _ = (E • (v ᵥ* (Q⁻¹).val)) ᵥ* Q.val := by rw [hw]
    _ = E • v := by
      rw [Matrix.smul_vecMul, Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]

lemma rowImage_eq_rowSpan (C : Matrix (Fin 3) (Fin 3) R) :
    rowImage C = (Submodule.span R (Set.range C.row)).toAddSubgroup := by
  exact congrArg Submodule.toAddSubgroup (range_vecMulLinear C)

theorem nsmul_mem_integerRowLattice_prime_power
    (B k b e : ℕ) (hbe : b ≤ e)
    (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))
    (P Q : Matrix.GeneralLinearGroup (Fin 3) (ZMod (B ^ k)))
    (hC : C = (P : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))) *
      diagonal3 (R := ZMod (B ^ k)) (B ^ b) (B ^ e) *
      (Q : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))) (v : Fin 3 → ℤ) :
    (B ^ e) • v ∈ integerRowLattice (B ^ k) C := by
  change reduction (B ^ k) ((B ^ e) • v) ∈ rowImage C
  have hv := smul_mem_rowImage_of_diagonal_form C
    (B ^ b : ZMod (B ^ k)) (B ^ e : ZMod (B ^ k))
    (pow_dvd_pow (B : ZMod (B ^ k)) hbe) P Q hC (reduction (B ^ k) v)
  have hcast : reduction (B ^ k) ((B ^ e) • v) =
      (B ^ e : ZMod (B ^ k)) • reduction (B ^ k) v := by
    ext i
    simp [reduction, nsmul_eq_mul]
  rw [hcast]
  exact hv

instance integerRowLattice_finiteIndex (h : ℕ) [NeZero h]
    (C : Matrix (Fin 3) (Fin 3) (ZMod h)) : (integerRowLattice h C).FiniteIndex where
  index_ne_zero := by
    rw [integerRowLattice_index]
    exact AddSubgroup.FiniteIndex.index_ne_zero

theorem integerRowLattice_finrank (h : ℕ) [NeZero h]
    (C : Matrix (Fin 3) (Fin 3) (ZMod h)) :
    Module.finrank ℤ (integerRowLattice h C) = 3 := by
  simpa using AddSubgroup.finrank_eq_of_finiteIndex (integerRowLattice h C)

lemma rowImage_left_unit (C : Matrix (Fin 3) (Fin 3) R)
    (P : Matrix.GeneralLinearGroup (Fin 3) R) :
    rowImage ((P : Matrix (Fin 3) (Fin 3) R) * C) = rowImage C := by
  ext v
  constructor
  · rintro ⟨w, hw⟩
    change w ᵥ* (P.val * C) = v at hw
    refine ⟨w ᵥ* P.val, ?_⟩
    change (w ᵥ* P.val) ᵥ* C = v
    simpa only [Matrix.vecMul_vecMul] using hw
  · rintro ⟨w, hw⟩
    change w ᵥ* C = v at hw
    refine ⟨w ᵥ* (P⁻¹).val, ?_⟩
    change (w ᵥ* (P⁻¹).val) ᵥ* (P.val * C) = v
    simpa only [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Units.inv_mul, one_mul] using hw

lemma row_mem_integerRowLattice_of_reduction_eq (h : ℕ)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (C G : Matrix (Fin 3) (Fin 3) (ZMod h))
    (hA : A.map (Int.castRingHom (ZMod h)) = G * C) (i : Fin 3) :
    A.row i ∈ integerRowLattice h C := by
  change reduction h (A.row i) ∈ rowImage C
  refine ⟨G.row i, ?_⟩
  have hrow := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod h) => M.row i) hA
  exact hrow.symm

end Problem355.RowLattice

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.OrbitRowLattice
namespace OAI


namespace Problem355.OrbitRowLattice

open Matrix

variable {R : Type*} [CommRing R]

theorem rowImage_mul_left_unit
    (P : Matrix.GeneralLinearGroup (Fin 3) R) (C : Matrix (Fin 3) (Fin 3) R) :
    RowLattice.rowImage ((P : Matrix _ _ _) * C) = RowLattice.rowImage C := by
  ext y
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v ᵥ* (P : Matrix _ _ _), ?_⟩
    change v ᵥ* (P.val * C) = y at hv
    change (v ᵥ* P.val) ᵥ* C = y
    rw [Matrix.vecMul_vecMul]
    exact hv
  · rintro ⟨v, hv⟩
    refine ⟨v ᵥ* ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix _ _ _), ?_⟩
    change (v ᵥ* (P⁻¹).val) ᵥ* (P.val * C) = y
    calc
      (v ᵥ* (P⁻¹).val) ᵥ* (P.val * C) = v ᵥ* C := by
        rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      _ = y := hv

theorem rowImage_eq_of_mem_slOrbit
    {C A : Matrix (Fin 3) (Fin 3) R} (hA : A ∈ Section04Orbit.slOrbit C) :
    RowLattice.rowImage A = RowLattice.rowImage C := by
  obtain ⟨g, rfl⟩ := hA
  exact rowImage_mul_left_unit (Matrix.SpecialLinearGroup.toGL g) C

theorem row_mem_rowImage (C : Matrix (Fin 3) (Fin 3) R) (i : Fin 3) :
    C i ∈ RowLattice.rowImage C := by
  refine ⟨Pi.single i 1, ?_⟩
  ext j
  simp [Matrix.single_vecMul]

theorem row_mem_integerRowLattice_of_reduction_mem_slOrbit
    (h : ℕ) (C : Matrix (Fin 3) (Fin 3) (ZMod h))
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : A.map (Int.castRingHom (ZMod h)) ∈ Section04Orbit.slOrbit C) (i : Fin 3) :
    A i ∈ RowLattice.integerRowLattice h C := by
  change (fun j => (A i j : ZMod h)) ∈ RowLattice.rowImage C
  rw [← rowImage_eq_of_mem_slOrbit hA]
  exact row_mem_rowImage (A.map (Int.castRingHom (ZMod h))) i

theorem det_eq_of_mem_slOrbit
    {C A : Matrix (Fin 3) (Fin 3) R} (hA : A ∈ Section04Orbit.slOrbit C) :
    A.det = C.det := by
  obtain ⟨g, rfl⟩ := hA
  rw [Matrix.det_mul, g.property, one_mul]

theorem det_cast_eq_of_reduction_mem_slOrbit
    (h : ℕ) (C : Matrix (Fin 3) (Fin 3) (ZMod h))
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : A.map (Int.castRingHom (ZMod h)) ∈ Section04Orbit.slOrbit C) :
    (A.det : ZMod h) = C.det := by
  have hd := det_eq_of_mem_slOrbit hA
  change (Int.castRingHom (ZMod h)) A.det = C.det
  rw [RingHom.map_det]
  exact hd

theorem small_representative_unique {a b h T : ℤ}
    (hmod : a ≡ b [ZMOD h]) (ha : |a| ≤ T) (hb : |b| ≤ T) (hT : 2 * T < h) :
    a = b := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hab : |b - a| < h := abs_lt.mpr ⟨by omega, by omega⟩
  have hd : h ∣ |b - a| := (dvd_abs h (b - a)).mpr (Int.modEq_iff_dvd.mp hmod)
  have hz : |b - a| = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) hab hd
  exact (sub_eq_zero.mp (abs_eq_zero.mp hz)).symm

theorem small_determinants_unique
    (h : ℕ) (C : Matrix (Fin 3) (Fin 3) (ZMod h))
    (A B : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : A.map (Int.castRingHom (ZMod h)) ∈ Section04Orbit.slOrbit C)
    (hB : B.map (Int.castRingHom (ZMod h)) ∈ Section04Orbit.slOrbit C)
    {T : ℤ} (ha : |A.det| ≤ T) (hb : |B.det| ≤ T) (hT : 2 * T < h) :
    A.det = B.det := by
  apply small_representative_unique (h := (h : ℤ)) (T := T) _ ha hb hT
  apply (ZMod.intCast_eq_intCast_iff _ _ h).mp
  exact (det_cast_eq_of_reduction_mem_slOrbit h C A hA).trans
    (det_cast_eq_of_reduction_mem_slOrbit h C B hB).symm

end Problem355.OrbitRowLattice

end OAI

-- OAI.Geometry.HeilbronnTriangle.IntegerMatrixFibers
namespace OAI


noncomputable section
namespace Problem355.IntegerMatrixEvents
open Finset Matrix IntegerSampling OrbitSampling
attribute [local instance] Classical.propDecidable

def fixedDetProperty (h : ℕ) [NeZero h]
    (C : Fin 3 → Fin 3 → ZMod h) (t : ℤ) (A : IntMatrix) : Prop :=
  Homogeneous.projectedDistinct (Homogeneous.integerColumn A 0)
      (Homogeneous.integerColumn A 1) (Homogeneous.integerColumn A 2) ∧
    (fun j i => (A i j : ZMod h)) ∈ orbitFinset (MainGroup h) C ∧ A.det = t

def fixedDetEvent (N h : ℕ) [NeZero h]
    (C : Fin 3 → Fin 3 → ZMod h) (t : ℤ) : Finset IntMatrix :=
  (matrices N (samplingShift N)).filter (fixedDetProperty h C t)

theorem sum_fixedDet_event {Ω : Type*} [Fintype Ω]
    (N h q s : ℕ) [NeZero h]
    (C : Fin 3 → Fin 3 → ZMod h) (t : ℤ)
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q)) :
    (∑ x ∈ (Finset.univ : Finset (Fin 3 → Box N 3 (samplingShift N))).filter
      (fun x => fixedDetProperty h C t (integralMatrix x)),
      LiftingProbability.auxiliaryWeight q s w V (fun j => residue q (x j))) =
      ∑ A ∈ fixedDetEvent N h C t, matrixWeight q s w V A := by
  exact sum_auxiliaryWeight_event q s w V (fixedDetProperty h C t)
theorem fixedDetProperty_integralMatrix {N h : ℕ} [NeZero h]
    (C : Fin 3 → Fin 3 → ZMod h) (t : ℤ)
    (x : Fin 3 → Box N 3 (samplingShift N)) :
    fixedDetProperty h C t (integralMatrix x) ↔
      Homogeneous.projectedDistinct (Homogeneous.integerColumn (integralMatrix x) 0)
        (Homogeneous.integerColumn (integralMatrix x) 1)
        (Homogeneous.integerColumn (integralMatrix x) 2) ∧
      (fun j => residue h (x j)) ∈ orbitFinset (MainGroup h) C ∧
      (integralMatrix x).det = t := by
  rfl

theorem fixedDetProperty_reduction {h : ℕ} [NeZero h]
    {C : Fin 3 → Fin 3 → ZMod h} {t : ℤ} {A : IntMatrix}
    (hA : fixedDetProperty h C t A) :
    A.map (Int.castRingHom (ZMod h)) ∈ Section04Orbit.slOrbit (Matrix.transpose C) := by
  obtain ⟨G, hG⟩ := (mem_orbitFinset C _).mp hA.2.1
  refine ⟨G, ?_⟩
  change G.val * Matrix.transpose C = A.map (Int.castRingHom (ZMod h))
  rw [← sl_action_transpose]
  exact congrArg Matrix.transpose hG

theorem fixedDetEvent_rows {N h : ℕ} [NeZero h]
    {C : Fin 3 → Fin 3 → ZMod h} {t : ℤ} {A : IntMatrix}
    (hA : A ∈ fixedDetEvent N h C t) (i : Fin 3) :
    A i ∈ RowLattice.integerRowLattice h (Matrix.transpose C) := by
  exact OrbitRowLattice.row_mem_integerRowLattice_of_reduction_mem_slOrbit
    h (Matrix.transpose C) A (fixedDetProperty_reduction (Finset.mem_filter.mp hA).2) i

theorem fixedDetEvent_det {N h : ℕ} [NeZero h]
    {C : Fin 3 → Fin 3 → ZMod h} {t : ℤ} {A : IntMatrix}
    (hA : A ∈ fixedDetEvent N h C t) : A.det = t :=
  (Finset.mem_filter.mp hA).2.2.2

theorem fixedDetEvent_coord {N h : ℕ} [NeZero h]
    {C : Fin 3 → Fin 3 → ZMod h} {t : ℤ} {A : IntMatrix}
    (hA : A ∈ fixedDetEvent N h C t) (i j : Fin 3) :
    |(A i j : ℝ)| ≤ 2 * (N : ℝ) :=
  sampling_coord_abs_le (Finset.mem_filter.mp hA).1 i j

theorem fixedDetEvent_height {N h : ℕ} [NeZero h] (hN : 0 < N)
    {C : Fin 3 → Fin 3 → ZMod h} {t : ℤ} {A : IntMatrix}
    (hA : A ∈ fixedDetEvent N h C t) (j : Fin 3) : A 2 j ≠ 0 :=
  (sampling_height_pos hN (Finset.mem_filter.mp hA).1 j).ne'

theorem fixedDetEvent_projections {N h : ℕ} [NeZero h]
    {C : Fin 3 → Fin 3 → ZMod h} {t : ℤ} {A : IntMatrix}
    (hA : A ∈ fixedDetEvent N h C t) (i j : Fin 3) (hij : i ≠ j) :
    Homogeneous.project (Homogeneous.integerColumn A i) ≠
      Homogeneous.project (Homogeneous.integerColumn A j) := by
  obtain ⟨h01, h02, h12⟩ := (Finset.mem_filter.mp hA).2.1
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact h01
  · exact h02
  · exact h01.symm
  · exact False.elim (hij rfl)
  · exact h12
  · exact h02.symm
  · exact h12.symm
  · exact False.elim (hij rfl)

theorem sum_fixedDet_nested_event {Ω : Type*} [Fintype Ω]
    (N h q s : ℕ) [NeZero h]
    (C : Fin 3 → Fin 3 → ZMod h) (t : ℤ)
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q)) :
    (∑ x ∈ (((Finset.univ : Finset (Fin 3 → Box N 3 (samplingShift N))).filter
      (fun x => project (x 0) ≠ project (x 1) ∧
        project (x 0) ≠ project (x 2) ∧ project (x 1) ≠ project (x 2))).filter
      (fun x => (fun j => residue h (x j)) ∈ orbitFinset (MainGroup h) C)).filter
      (fun x => (integralMatrix x).det = t),
      LiftingProbability.auxiliaryWeight q s w V (fun j => residue q (x j))) =
      ∑ A ∈ fixedDetEvent N h C t, matrixWeight q s w V A := by
  rw [← sum_fixedDet_event N h q s C t w V]
  apply Finset.sum_congr
  · ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      fixedDetProperty_integralMatrix, Homogeneous.projectedDistinct,
      integralMatrix_project]
    tauto
  · intro x hx
    rfl

end Problem355.IntegerMatrixEvents

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.PrimeParameters
namespace OAI


noncomputable section

namespace Problem355.PrimeParameters

theorem exists_base_prime (k r : ℕ) (hk : 0 < k) (hr : 0 < r) :
    ∃ B : ℕ, B.Prime ∧ 100 * k ^ 2 * r ^ 30 < B ∧
      B ≤ 200 * k ^ 2 * r ^ 30 := by
  obtain ⟨B, hB, hlo, hhi⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (100 * k ^ 2 * r ^ 30) (by positivity)
  refine ⟨B, hB, hlo, ?_⟩
  nlinarith only [hhi]

theorem exists_base_prime_le_pow (k r : ℕ) (hk : 0 < k)
    (hr : 200 * k ^ 2 ≤ r) :
    ∃ B : ℕ, B.Prime ∧ 100 * k ^ 2 * r ^ 30 < B ∧
      B ≤ 200 * k ^ 2 * r ^ 30 ∧ B ≤ r ^ 31 := by
  have hk2 : 0 < k ^ 2 := by positivity
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  obtain ⟨B, hB, hlo, hhi⟩ := exists_base_prime k r hk hr0
  refine ⟨B, hB, hlo, hhi, hhi.trans ?_⟩
  calc
    200 * k ^ 2 * r ^ 30 ≤ r * r ^ 30 := Nat.mul_le_mul_right _ hr
    _ = r ^ 31 := by ring

theorem exists_auxiliary_prime (h : ℕ) (hh : 2 ≤ h) :
    ∃ q : ℕ, q.Prime ∧ h ^ 100 < q ∧ q ≤ 2 * h ^ 100 ∧
      q ≤ h ^ 101 ∧ h.Coprime q := by
  have hh0 : 0 < h := by omega
  obtain ⟨q, hq, hlo, hhi⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (h ^ 100) (by positivity)
  have hhpow : h ≤ h ^ 100 := by
    simpa using (Nat.pow_le_pow_right (by omega : 0 < h) (by norm_num : 1 ≤ 100))
  refine ⟨q, hq, hlo, hhi, ?_, ?_⟩
  · calc
      q ≤ 2 * h ^ 100 := hhi
      _ ≤ h * h ^ 100 := Nat.mul_le_mul_right _ hh
      _ = h ^ 101 := by ring
  · exact (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hh0 (hhpow.trans_lt hlo))).symm

theorem auxiliary_prime_large (h q : ℕ) (hh : 2 ≤ h) (hq : h ^ 100 < q) :
    2000 * (h ^ 2) ^ 2 ≤ q := by
  have hpow : 2000 ≤ h ^ 96 := by
    calc
      2000 ≤ 2 ^ 96 := by norm_num
      _ ≤ h ^ 96 := Nat.pow_le_pow_left hh 96
  have hprod : 2000 * h ^ 4 ≤ h ^ 96 * h ^ 4 :=
    Nat.mul_le_mul_right _ hpow
  have heq : h ^ 96 * h ^ 4 = h ^ 100 := by ring
  have heq' : (h ^ 2) ^ 2 = h ^ 4 := by ring
  rw [heq']
  exact (hprod.trans_eq heq).trans hq.le

theorem exists_prime_parameters (k r : ℕ) (hk : 0 < k)
    (hr : 200 * k ^ 2 ≤ r) :
    ∃ B q : ℕ, B.Prime ∧ q.Prime ∧
      100 * k ^ 2 * r ^ 30 < B ∧ B ≤ 200 * k ^ 2 * r ^ 30 ∧
      B ≤ r ^ 31 ∧ (B ^ k) ^ 100 < q ∧ q ≤ 2 * (B ^ k) ^ 100 ∧
      q ≤ (B ^ k) ^ 101 ∧ (B ^ k).Coprime q ∧
      2000 * ((B ^ k) ^ 2) ^ 2 ≤ q := by
  obtain ⟨B, hB, hlo, hhi, hpoly⟩ := exists_base_prime_le_pow k r hk hr
  have hBk : 2 ≤ B ^ k := by
    calc
      2 ≤ B := hB.two_le
      _ ≤ B ^ k := by
        simpa using Nat.pow_le_pow_right hB.pos hk
  obtain ⟨q, hq, hqlo, hqhi, hqpoly, hcop⟩ := exists_auxiliary_prime (B ^ k) hBk
  exact ⟨B, q, hB, hq, hlo, hhi, hpoly, hqlo, hqhi, hqpoly, hcop,
    auxiliary_prime_large (B ^ k) q hBk hqlo⟩

theorem digit_moment_parameter_le_half (k r B : ℕ) (hk : 0 < k)
    (hr : 400 * k ^ 2 ≤ r) (hB : B ≤ 200 * k ^ 2 * r ^ 30) :
    (B : ℝ) * ((r : ℝ) / (r : ℝ) ^ 10) ^ 4 ≤ 1 / 2 := by
  have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast hrpos
  have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast hrpos
  have hc : (400 : ℝ) * (k : ℝ) ^ 2 ≤ (r : ℝ) ^ 6 := by
    calc
      (400 : ℝ) * (k : ℝ) ^ 2 ≤ (r : ℝ) := by exact_mod_cast hr
      _ ≤ (r : ℝ) ^ 6 := by
        simpa using pow_le_pow_right₀ hr1 (by norm_num : 1 ≤ 6)
  have hb : (B : ℝ) ≤ 200 * (k : ℝ) ^ 2 * (r : ℝ) ^ 30 := by exact_mod_cast hB
  have hm := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (r : ℝ) ^ 30)
  have heq : (r : ℝ) ^ 6 * (r : ℝ) ^ 30 = (r : ℝ) ^ 36 := by ring
  rw [heq] at hm
  have hid : (B : ℝ) * ((r : ℝ) / (r : ℝ) ^ 10) ^ 4 =
      (B : ℝ) / (r : ℝ) ^ 36 := by
    field_simp
  rw [hid]
  apply (div_le_iff₀ (by positivity : 0 < (r : ℝ) ^ 36)).2
  nlinarith only [hb, hm]

theorem exists_base_for_sampling (k r : ℕ) (hk : 0 < k)
    (hr : 400 * k ^ 2 ≤ r) :
    ∃ B : ℕ, B.Prime ∧ 100 * k ^ 2 * r ^ 30 < B ∧
      B ≤ 200 * k ^ 2 * r ^ 30 ∧ B ≤ r ^ 31 ∧ r ^ 10 < B ∧
      (B : ℝ) * ((r : ℝ) / (r : ℝ) ^ 10) ^ 4 ≤ 1 / 2 := by
  have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hr' : 200 * k ^ 2 ≤ r := by nlinarith only [hr]
  obtain ⟨B, hB, hlo, hhi, hpoly⟩ := exists_base_prime_le_pow k r hk hr'
  refine ⟨B, hB, hlo, hhi, hpoly, ?_, digit_moment_parameter_le_half k r B hk hr hhi⟩
  apply lt_of_le_of_lt _ hlo
  calc
    r ^ 10 ≤ r ^ 30 := Nat.pow_le_pow_right hrpos (by norm_num)
    _ ≤ 100 * k ^ 2 * r ^ 30 := by
      have hc : 1 ≤ 100 * k ^ 2 := by
        have hpos : 0 < 100 * k ^ 2 := by positivity
        omega
      simpa using Nat.mul_le_mul_right (r ^ 30) hc

theorem exists_odd_prime_sequence :
    ∃ r : ℕ → ℕ, Filter.Tendsto r Filter.atTop Filter.atTop ∧
      ∀ j, (r j).Prime ∧ Odd (r j) ∧ j ≤ r j := by
  choose r hr using fun j : ℕ => Nat.exists_infinite_primes (max j 3)
  refine ⟨r, ?_, ?_⟩
  · exact Filter.tendsto_atTop_mono (fun j => (Nat.le_max_left j 3).trans (hr j).1)
      Filter.tendsto_id
  · intro j
    have hthree : 3 ≤ r j := (Nat.le_max_right j 3).trans (hr j).1
    exact ⟨(hr j).2, (hr j).2.odd_of_ne_two (by omega),
      (Nat.le_max_left j 3).trans (hr j).1⟩

end Problem355.PrimeParameters

end

end OAI

-- OAI.Geometry.HeilbronnTriangle.Parameters
namespace OAI


namespace Problem355

lemma heilbronnM_ge_three : 3 ≤ heilbronnM := by
  have h : Nat.choose (41 + 1) 41 ≤ Nat.choose (4 * 41 - 1) 41 :=
    Nat.choose_le_choose 41 (by norm_num)
  rw [Nat.choose_succ_self_right] at h
  exact le_trans (by norm_num : 3 ≤ 42) h

lemma heilbronnT_pos : 0 < heilbronnT := by
  exact Nat.choose_pos (n := heilbronnM) (k := 3) heilbronnM_ge_three

private def squareAddOne (t : ℕ) : ℕ := t ^ 2 + 1

private lemma squareAddOne_def (t : ℕ) : squareAddOne t = t ^ 2 + 1 := rfl

lemma heilbronnK_eq : heilbronnK = heilbronnT ^ 2 + 1 := by
  with_unfolding_all exact squareAddOne_def heilbronnT

private lemma squareAddOne_ge {t : ℕ} (ht : 0 < t) : 2 ≤ squareAddOne t := by
  unfold squareAddOne
  nlinarith

lemma heilbronnK_ge_two : 2 ≤ heilbronnK := by
  with_unfolding_all exact squareAddOne_ge (t := heilbronnT) heilbronnT_pos

lemma heilbronnK_pos : 0 < heilbronnK :=
  lt_of_lt_of_le (by norm_num : 0 < 2) heilbronnK_ge_two

private noncomputable def exponentOf (k : ℕ) : ℝ := 1 / (100000 * (k : ℝ))

private lemma exponentOf_pos {k : ℕ} (hk : 0 < k) : 0 < exponentOf k := by
  unfold exponentOf
  positivity

private lemma exponentOf_le {k : ℕ} (hk : 2 ≤ k) : exponentOf k ≤ 1 / 200000 := by
  unfold exponentOf
  have h : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith

lemma heilbronnExponent_pos : 0 < heilbronnExponent :=
  exponentOf_pos (k := heilbronnK) heilbronnK_pos

lemma heilbronnExponent_le : heilbronnExponent ≤ 1 / 200000 :=
  exponentOf_le (k := heilbronnK) heilbronnK_ge_two

end Problem355

namespace Problem355.Parameters

def threshold (B k : ℕ) : ℕ := B ^ (k - 1) / 2

lemma base_le_previous_power {B k : ℕ} (hB : 1 ≤ B) (hk : 2 ≤ k) :
    B ≤ B ^ (k - 1) := by
  have h : 1 ≤ k - 1 := by omega
  simpa using (pow_le_pow_right' hB h)

lemma threshold_pos {B k : ℕ} (hB : 3 ≤ B) (hk : 2 ≤ k) :
    0 < threshold B k := by
  have h := base_le_previous_power (by omega : 1 ≤ B) hk
  unfold threshold
  omega

lemma previous_power_le_three_threshold {B k : ℕ} (hB : 3 ≤ B) (hk : 2 ≤ k) :
    B ^ (k - 1) ≤ 3 * threshold B k := by
  have h := base_le_previous_power (by omega : 1 ≤ B) hk
  unfold threshold
  omega

lemma twice_threshold_lt_power {B k : ℕ} (hB : 3 ≤ B) (hk : 2 ≤ k) :
    2 * threshold B k < B ^ k := by
  have hm := base_le_previous_power (by omega : 1 ≤ B) hk
  have he : k = (k - 1) + 1 := by omega
  have hpowe : B ^ k = B ^ (k - 1) * B := by nth_rw 1 [he]; rw [pow_succ]
  rw [hpowe]
  unfold threshold
  have hd : 2 * (B ^ (k - 1) / 2) ≤ B ^ (k - 1) := by omega
  have hp : 0 < B ^ (k - 1) := by omega
  nlinarith

lemma power_le_three_base_threshold {B k : ℕ} (hB : 3 ≤ B) (hk : 2 ≤ k) :
    B ^ k ≤ 3 * B * threshold B k := by
  have h := previous_power_le_three_threshold hB hk
  have he : k = (k - 1) + 1 := by omega
  calc
    B ^ k = B ^ (k - 1) * B := by nth_rw 1 [he]; rw [pow_succ]
    _ ≤ (3 * threshold B k) * B := Nat.mul_le_mul_right B h
    _ = 3 * B * threshold B k := by ring

lemma ratio_bound {B k : ℕ} (hB : 3 ≤ B) (hk : 2 ≤ k) :
    ((B ^ k : ℕ) : ℝ) / (threshold B k : ℝ) ≤ 3 * (B : ℝ) := by
  have ht : (0 : ℝ) < (threshold B k : ℝ) := by exact_mod_cast threshold_pos hB hk
  apply (div_le_iff₀ ht).2
  exact_mod_cast power_le_three_base_threshold hB hk

lemma base_polynomial_bound {B r k : ℕ}
    (hB : B ≤ 200 * k ^ 2 * r ^ 30) (hr : 200 * k ^ 2 ≤ r) :
    B ≤ r ^ 31 := by
  calc
    B ≤ 200 * k ^ 2 * r ^ 30 := hB
    _ ≤ r * r ^ 30 := Nat.mul_le_mul_right _ hr
    _ = r ^ 31 := by ring

lemma auxiliary_polynomial_bound {q h : ℕ} (hh : 2 ≤ h)
    (hq : q ≤ 2 * h ^ 100) : q ≤ h ^ 101 := by
  calc
    q ≤ 2 * h ^ 100 := hq
    _ ≤ h * h ^ 100 := Nat.mul_le_mul_right _ hh
    _ = h ^ 101 := by ring

lemma box_polynomial_bound {B r q k : ℕ}
    (hB : B ≤ r ^ 31) (hq : q ≤ (B ^ k) ^ 101) :
    (B ^ k * q) ^ 10 ≤ r ^ (31620 * k) := by
  calc
    (B ^ k * q) ^ 10 ≤ (B ^ k * (B ^ k) ^ 101) ^ 10 := by gcongr
    _ = B ^ (1020 * k) := by ring
    _ ≤ (r ^ 31) ^ (1020 * k) := Nat.pow_le_pow_left hB _
    _ = r ^ (31620 * k) := by rw [← pow_mul]; congr 1; ring

end Problem355.Parameters

end OAI

