/-!
# Unordered Hard Disks in a Strip (`ucell(n, w)`): Coefficient Arithmetic Certificates

Scope note: This file formalizes **coefficient arithmetic only** (it does NOT formalize the `ucel`
chain complex, homology groups, or the Alpert–Manin discrete Morse matching rule; see `NOTE.pdf`
and `verify.py` for the full homological refutation of Alpert–Manin, Geom. Topol. 28 (2024), §9.2, Thm. 9.7).

Proves and kernel-verifies (zero `sorry`):
1. General prime divisibility (`del_o2p_zero_mod_p`, using Euclid's lemma as primality hypothesis):
   for every prime `p >= 2` and every `k`, `p ∣ boundaryCoeff (2 * p) k` and `boundaryCoeff (2 * p) 2 = p`.
2. Scalar boundary-cancellation arithmetic for `beta_{3,1}` (`bockstein_3_1_is_cycle`) and
   `beta_{5,1}` (`bockstein_5_1_is_cycle`), plus concrete mod-3/mod-5 checks (`del_o6_zero_mod_3`,
   `del_o10_zero_mod_5`).
3. The rational generating-function denominator cancellation identity (`even_poincare_denominator_cancel`)
   and 7 spot-checked values of the recurrence `bettiQEven` (`bettiQ_w4_certified`; no formal link
   to homology in Lean).

Self-contained Lean 4 (`leanprover/lean4:v4.35.0`, Init only, zero `sorry`).
-/

namespace HardDisksStrip

/-- Binomial coefficient `Nat.choose` (standard structural recursion, kernel-computable). -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Boundary coefficient `c(m, k)` of the face `o^k | o^{m-k}` in `del(o^m)` in `ucel`. -/
def boundaryCoeff (m k : Nat) : Int :=
  if k == 0 || k >= m then 0
  else
    let r := m - k
    if k % 2 == 1 && r % 2 == 1 then 0
    else if m % 2 == 0 && k % 2 == 0 then
      Int.ofNat (choose (m / 2) (k / 2))
    else if m % 2 == 1 && k % 2 == 0 then
      Int.ofNat (choose ((m - 1) / 2) (k / 2))
    else if m % 2 == 1 && k % 2 == 1 then
      -Int.ofNat (choose ((m - 1) / 2) ((k - 1) / 2))
    else 0

/-- For `m = 6`, every boundary coefficient `c(6, k)` is divisible by 3, so `del(o^6) = 0 mod 3`. -/
theorem del_o6_zero_mod_3 : ∀ k : Fin 7, boundaryCoeff 6 k.val % 3 = 0 := by
  decide

/-- For `m = 10` (`p = 5`), every boundary coefficient `c(10, k)` is divisible by 5,
    so `del(o^{10}) = 0 mod 5`. -/
theorem del_o10_zero_mod_5 : ∀ k : Fin 11, boundaryCoeff 10 k.val % 5 = 0 := by
  decide

/-- Coefficient of `(2, 2, 2)` in `del((2, 4) + (4, 2))` over `Z` is `0`. -/
theorem bockstein_3_1_is_cycle :
    (-(boundaryCoeff 4 2) + boundaryCoeff 4 2 : Int) = 0 := by
  decide

/-- The leading term `(2, 4)` of `beta_{3,1} = (1/3) del(o^6)` has coefficient `1 != 0 mod 3`,
    and its max block weight is `4 <= w` for all `w >= 4`. -/
theorem bockstein_3_1_leading_nonzero_mod_3 :
    (boundaryCoeff 6 2 / 3) % 3 = 1 := by
  decide

/-- For `p = 5`, the Bockstein cycle `beta_{5,1} = (1/5) del(o^{10})` is
    `(2, 8) + 2*(4, 6) + 2*(6, 4) + (8, 2)`.
    Check cancellation of every 3-block face `(2,2,6), (2,4,4), (2,6,2), (4,2,4), (4,4,2), (6,2,2)`. -/
theorem bockstein_5_1_is_cycle :
    let a1 := boundaryCoeff 10 2 / 5
    let a2 := boundaryCoeff 10 4 / 5
    let a3 := boundaryCoeff 10 6 / 5
    let a4 := boundaryCoeff 10 8 / 5
    (-a1 * boundaryCoeff 8 2 + a2 * boundaryCoeff 4 2 = 0) ∧
    (-a1 * boundaryCoeff 8 4 + a3 * boundaryCoeff 6 2 = 0) ∧
    (-a1 * boundaryCoeff 8 6 + a4 * boundaryCoeff 8 2 = 0) ∧
    (-a2 * boundaryCoeff 6 2 + a3 * boundaryCoeff 6 4 = 0) ∧
    (-a2 * boundaryCoeff 6 4 + a4 * boundaryCoeff 8 4 = 0) ∧
    (-a3 * boundaryCoeff 4 2 + a4 * boundaryCoeff 8 6 = 0) ∧
    (a1 % 5 = 1) := by
  decide

/-- Algebraic identity behind Theorem 3(4): for even `w >= 4`, with `b = x^{w+1} t^{w-1}` and
    `a = x^{w+2} t^w = x * t * b`, the denominator `(1 - x)(1 - a) - (1 + x^2 t) b` simplifies
    identically to `1 - x - b - a`. -/
theorem even_poincare_denominator_cancel (x t a b : Int) (h : a = x * t * b) :
    (1 - x) * (1 - a) - (1 + x * x * t) * b = 1 - x - b - a := by
  subst h
  have h1 : (1 - x) * (1 - x * t * b) = 1 - x - x * t * b + x * (x * t * b) := by
    simp [Int.mul_sub, Int.sub_mul, Int.mul_assoc]
    omega
  have h2 : (1 + x * x * t) * b = b + x * (x * t * b) := by
    simp [Int.add_mul, Int.mul_assoc]
  rw [h1, h2]
  omega

/-- Structurally recursive fuel-based DP for `1 / (1 - x - x^{w+1} t^{w-1} - x^{w+2} t^w)`
    so that `decide` reduces it directly in the Lean kernel. -/
def bettiQEvenFuel (w : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, n, j =>
      if n == 0 then
        if j == 0 then 1 else 0
      else
        let t1 := bettiQEvenFuel w fuel (n - 1) j
        let t2 := if n ≥ w + 1 ∧ j ≥ w - 1 then bettiQEvenFuel w fuel (n - (w + 1)) (j - (w - 1)) else 0
        let t3 := if n ≥ w + 2 ∧ j ≥ w then bettiQEvenFuel w fuel (n - (w + 2)) (j - w) else 0
        t1 + t2 + t3

def bettiQEvenAux (w n j : Nat) : Nat :=
  bettiQEvenFuel w (n + 1) n j

def bettiQEven (w n j : Nat) : Nat :=
  bettiQEvenAux w n j + (if n ≥ 2 ∧ j ≥ 1 then bettiQEvenAux w (n - 2) (j - 1) else 0)

/-- Spot-check certified values of `bettiQEven` at `w = 4, n = 6, 8` matching direct Q-homology. -/
theorem bettiQ_w4_certified :
    bettiQEven 4 6 0 = 1 ∧ bettiQEven 4 6 1 = 1 ∧ bettiQEven 4 6 3 = 2 ∧ bettiQEven 4 6 4 = 1 ∧
    bettiQEven 4 8 3 = 4 ∧ bettiQEven 4 8 4 = 5 ∧ bettiQEven 4 8 5 = 1 := by
  decide

/-- `choose p 1 = p` for all `p : Nat`. -/
theorem choose_one (p : Nat) : choose p 1 = p := by
  induction p with
  | zero => rfl
  | succ m ih => simp [choose, ih]; omega

/-- Elementary binomial absorption identity: `(k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k`. -/
theorem succ_mul_choose_eq : ∀ (n k : Nat), (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, _ + 1 => by simp [choose]
  | n + 1, 0 => by
    rw [Nat.zero_add, Nat.one_mul, choose_one, choose, Nat.mul_one]
  | n + 1, k + 1 => by
    have ih1 := succ_mul_choose_eq n k
    have ih2 := succ_mul_choose_eq n (k + 1)
    have hstep1 : choose (n + 2) (k + 2) = choose (n + 1) (k + 1) + choose (n + 1) (k + 2) := rfl
    have hstep2 : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
    change (k + 2) * choose (n + 2) (k + 2) = (n + 2) * choose (n + 1) (k + 1)
    rw [hstep1]
    have hmul : (k + 2) * (choose (n + 1) (k + 1) + choose (n + 1) (k + 2)) =
        (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) + (k + 2) * choose (n + 1) (k + 2) := by
      simp [Nat.mul_add, Nat.add_mul]; omega
    rw [hmul, ih1, ih2, hstep2]
    simp [Nat.mul_add, Nat.add_mul]
    omega

/-- General prime divisibility of binomial coefficients (Euclid's lemma form):
    for any prime `p` (i.e. `p >= 2` and `p | a*b -> p | a \/ p | b`) and any `0 < k < p`,
    `p ∣ choose p k`. -/
theorem prime_dvd_choose (p : Nat) (hp2 : p ≥ 2)
    (hprime : ∀ a b, p ∣ a * b → p ∣ a ∨ p ∣ b)
    (k : Nat) (hk0 : 0 < k) (hkp : k < p) : p ∣ choose p k := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have habs := succ_mul_choose_eq m j
  have hdvd : (m + 1) ∣ (j + 1) * choose (m + 1) (j + 1) := ⟨choose m j, habs⟩
  cases hprime (j + 1) (choose (m + 1) (j + 1)) hdvd with
  | inl hjk =>
    rcases hjk with ⟨q, hq⟩
    cases q with
    | zero => omega
    | succ q' =>
      have : (m + 1) * (q' + 1) ≥ m + 1 := Nat.le_mul_of_pos_right _ (by omega)
      omega
  | inr h => exact h

/-- General Theorem (ALL odd primes `p`):
    1. For EVERY `k : Nat`, `boundaryCoeff (2 * p) k` is divisible by `p` (so `del(o^{2p}) = 0 mod p`).
    2. Its leading Bockstein coefficient `boundaryCoeff (2 * p) 2 / p = 1`, hence `= 1 != 0 mod p`. -/
theorem del_o2p_zero_mod_p (p : Nat) (hp2 : p ≥ 2)
    (hprime : ∀ a b, p ∣ a * b → p ∣ a ∨ p ∣ b) :
    (∀ k : Nat, (p : Int) ∣ boundaryCoeff (2 * p) k) ∧
    boundaryCoeff (2 * p) 2 = (p : Int) := by
  constructor
  · intro k
    unfold boundaryCoeff
    by_cases h0 : k == 0 || k >= 2 * p
    · simp [h0]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have hk_gt : 0 < k := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h0; omega
      have hk_lt : k < 2 * p := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h0; omega
      by_cases hodd : k % 2 == 1 && (2 * p - k) % 2 == 1
      · simp [hodd]
      · simp only [hodd, Bool.false_eq_true, ↓reduceIte]
        have heven_k : k % 2 = 0 := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hodd; omega
        have heven_m : (2 * p) % 2 = 0 := by omega
        simp only [heven_m, heven_k, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        have hdiv : 2 * p / 2 = p := by omega
        rw [hdiv]
        have hk2_gt : 0 < k / 2 := by omega
        have hk2_lt : k / 2 < p := by omega
        obtain ⟨q, hq⟩ := prime_dvd_choose p hp2 hprime (k / 2) hk2_gt hk2_lt
        refine ⟨Int.ofNat q, ?_⟩
        rw [hq]
        rfl
  · unfold boundaryCoeff
    have h1 : (2 == 0 || decide (2 ≥ 2 * p)) = false := by
      simp; omega
    have h2 : (2 % 2 == 1 && (2 * p - 2) % 2 == 1) = false := by simp
    have h3 : ((2 * p) % 2 == 0 && 2 % 2 == 0) = true := by simp
    simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
    have hdiv : 2 * p / 2 = p := by omega
    rw [hdiv, choose_one]
    rfl

end HardDisksStrip
