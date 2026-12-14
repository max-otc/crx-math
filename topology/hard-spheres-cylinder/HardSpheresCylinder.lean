/-!
# Hard Spheres in a Narrow 3D Cylinder (`2 <= D < 1 + 2/sqrt(3)`)

Scope note: Part 1 (`jung_three_points_sq_sum`, `three_spheres_z_gap_sq`) is proved over **`Int`**
(the real-valued statement in the accompanying note follows by the identical real-algebra identity / integer
scaling). Parts 2–3 prove exact algebraic identities on formal words in `T(1, a, b)`; the topological
homotopy equivalence (the topological cellular model in the accompanying note) is proved on paper and not formalized in Lean.

Formalizes and proves (for ALL `n >= 0`, Init-only Lean 4):
1. **Integer 3-Sphere Vertical Separation Gap (`jung_three_points_sq_sum`, `three_spheres_z_gap_sq`):**
   Over `Int`, if `x_i^2 + y_i^2 <= R2` and `(x_i - x_j)^2 + (y_i - y_j)^2 + (z_i - z_j)^2 >= S2`,
   then at least one pair satisfies `(z_i - z_j)^2 >= S2 - 3 * R2`.
2. **Complete Integral Homology Algebra of `U_3(n)` (`d_sq_zero`, `homotopy_eq_two_id`):**
   Models the free DG tensor algebra `T(1, a, b)` with `|1|=0 (wt 1)`, `|a|=1 (wt 2)`, `|b|=2 (wt 2)` and
   graded Leibniz differential `d(1) = 0, d(a) = 0, d(b) = 2*a`. Proves `d(d(f)) = 0` for every chain `f`
   and `(d h + h d)(f) u = 2 * f u` for every word `u != 1^n`.
3. **Exact Jacobsthal Exponential Growth (`jacobsthal_closed_form`):**
   Proves `3 * J(n) = 2^{n+1} + (-1)^n` for all `n >= 0`.

Self-contained Lean 4 (`leanprover/lean4:v4.35.0`, Init only).
-/

namespace HardSpheresCylinder

/-! ### Part 1: Jung 3-Point Identity & 3-Sphere Vertical Separation Gap -/

/-- Every integer square is nonnegative. -/
theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hn hn
    have heq : (-a) * (-a) = a * a := by simp [Int.neg_mul, Int.mul_neg]
    rw [heq] at hmul
    exact hmul

/-- Exact planar identity:
    `||p1-p2||^2 + ||p2-p3||^2 + ||p3-p1||^2 + ||p1+p2+p3||^2 = 3*(||p1||^2 + ||p2||^2 + ||p3||^2)`. -/
theorem jung_three_points_sq_sum (x1 y1 x2 y2 x3 y3 : Int) :
    ((x1 - x2) * (x1 - x2) + (y1 - y2) * (y1 - y2)) +
    ((x2 - x3) * (x2 - x3) + (y2 - y3) * (y2 - y3)) +
    ((x3 - x1) * (x3 - x1) + (y3 - y1) * (y3 - y1)) +
    ((x1 + x2 + x3) * (x1 + x2 + x3) + (y1 + y2 + y3) * (y1 + y2 + y3)) =
    3 * (x1 * x1 + y1 * y1 + (x2 * x2 + y2 * y2) + (x3 * x3 + y3 * y3)) := by
  have hx : (x1 - x2) * (x1 - x2) + (x2 - x3) * (x2 - x3) + (x3 - x1) * (x3 - x1) +
            (x1 + x2 + x3) * (x1 + x2 + x3) = 3 * (x1 * x1 + x2 * x2 + x3 * x3) := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul]
    have c12 : x2 * x1 = x1 * x2 := Int.mul_comm _ _
    have c13 : x3 * x1 = x1 * x3 := Int.mul_comm _ _
    have c23 : x3 * x2 = x2 * x3 := Int.mul_comm _ _
    rw [c12, c13, c23]; omega
  have hy : (y1 - y2) * (y1 - y2) + (y2 - y3) * (y2 - y3) + (y3 - y1) * (y3 - y1) +
            (y1 + y2 + y3) * (y1 + y2 + y3) = 3 * (y1 * y1 + y2 * y2 + y3 * y3) := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul]
    have c12 : y2 * y1 = y1 * y2 := Int.mul_comm _ _
    have c13 : y3 * y1 = y1 * y3 := Int.mul_comm _ _
    have c23 : y3 * y2 = y2 * y3 := Int.mul_comm _ _
    rw [c12, c13, c23]; omega
  omega

/-- Theorem 1 (3-Sphere Vertical Separation Gap in a Narrow Cylinder):
    For any 3 unit-diameter (scaled to `S`) hard spheres in a cylinder of center-radius `R`
    (so `||p_i||^2 <= R2` and `||p_i - p_j||^2 + (z_i - z_j)^2 >= S2` for all `i != j`),
    at least one pairwise vertical separation squared is `>= S2 - 3 * R2`. -/
theorem three_spheres_z_gap_sq (R2 S2 x1 y1 z1 x2 y2 z2 x3 y3 z3 : Int)
    (hr1 : x1 * x1 + y1 * y1 ≤ R2)
    (hr2 : x2 * x2 + y2 * y2 ≤ R2)
    (hr3 : x3 * x3 + y3 * y3 ≤ R2)
    (hd12 : (x1 - x2) * (x1 - x2) + (y1 - y2) * (y1 - y2) + (z1 - z2) * (z1 - z2) ≥ S2)
    (hd23 : (x2 - x3) * (x2 - x3) + (y2 - y3) * (y2 - y3) + (z2 - z3) * (z2 - z3) ≥ S2)
    (hd31 : (x3 - x1) * (x3 - x1) + (y3 - y1) * (y3 - y1) + (z3 - z1) * (z3 - z1) ≥ S2) :
    (z1 - z2) * (z1 - z2) ≥ S2 - 3 * R2 ∨
    (z2 - z3) * (z2 - z3) ≥ S2 - 3 * R2 ∨
    (z3 - z1) * (z3 - z1) ≥ S2 - 3 * R2 := by
  have hj := jung_three_points_sq_sum x1 y1 x2 y2 x3 y3
  have hsqx : 0 ≤ (x1 + x2 + x3) * (x1 + x2 + x3) := int_sq_nonneg _
  have hsqy : 0 ≤ (y1 + y2 + y3) * (y1 + y2 + y3) := int_sq_nonneg _
  omega

/-! ### Part 2: Free DG Tensor Algebra `U_3 = (T(1, a, b), d(b) = 2a)` and Integral Homotopy -/

/-- Letters of the unordered narrow-cylinder complex `U_3(n)`:
    `one` (wt 1, deg 0), `a` (wt 2, deg 1), `b` (wt 2, deg 2). -/
inductive Letter where
  | one
  | a
  | b
  deriving DecidableEq, Repr

abbrev Word := List Letter

/-- Formal integral chain `f : Word -> Int` assigning the coefficient of each basis word. -/
abbrev Chain := Word → Int

/-- Graded Leibniz differential `dOp` (evaluating `(d f)(u)` directly as sum over preimages `b -> a`). -/
def dAux (f : Chain) (pref : Word) : Word → Int → Int
  | [], _ => 0
  | .one :: xs, sgn => dAux f (pref ++ [.one]) xs sgn
  | .a :: xs, sgn => 2 * sgn * f (pref ++ .b :: xs) + dAux f (pref ++ [.a]) xs (-sgn)
  | .b :: xs, sgn => dAux f (pref ++ [.b]) xs sgn

def dOp (f : Chain) (u : Word) : Int := dAux f [] u 1

/-- Explicit integral contracting homotopy `hOp`:
    on basis words, `h(1^k :: a :: u) = 1^k :: b :: u` and `h(1^k :: b :: u) = 0`, `h(1^n) = 0`. -/
def hAux (f : Chain) (pref : Word) : Word → Int
  | [] => 0
  | .one :: xs => hAux f (pref ++ [.one]) xs
  | .a :: _ => 0
  | .b :: xs => f (pref ++ .a :: xs)

def hOp (f : Chain) (v : Word) : Int := hAux f [] v

theorem dAux_neg (f : Chain) (pref : Word) (rest : Word) (sgn : Int) :
    dAux f pref rest (-sgn) = - dAux f pref rest sgn := by
  induction rest generalizing pref sgn with
  | nil => simp [dAux]
  | cons x xs ih =>
    cases x with
    | one => simp only [dAux]; exact ih (pref ++ [Letter.one]) sgn
    | b => simp only [dAux]; exact ih (pref ++ [Letter.b]) sgn
    | a =>
      simp only [dAux]
      have hsub := ih (pref ++ [Letter.a]) (-sgn)
      rw [hsub]
      have h2 : 2 * -sgn * f (pref ++ Letter.b :: xs) = -(2 * sgn * f (pref ++ Letter.b :: xs)) := by
        simp [Int.mul_neg, Int.neg_mul]
      omega

theorem dAux_prepend_one (f : Chain) (pref rest : Word) (sgn : Int) :
    dAux f (.one :: pref) rest sgn = dAux (fun w => f (.one :: w)) pref rest sgn := by
  induction rest generalizing pref sgn with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | one => simp only [dAux]; exact ih (pref ++ [Letter.one]) sgn
    | b => simp only [dAux]; exact ih (pref ++ [Letter.b]) sgn
    | a =>
      simp only [dAux, List.cons_append]
      rw [ih (pref ++ [Letter.a]) (-sgn)]

theorem dAux_prepend_a (f : Chain) (pref rest : Word) (sgn : Int) :
    dAux f (.a :: pref) rest sgn = dAux (fun w => f (.a :: w)) pref rest sgn := by
  induction rest generalizing pref sgn with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | one => simp only [dAux]; exact ih (pref ++ [Letter.one]) sgn
    | b => simp only [dAux]; exact ih (pref ++ [Letter.b]) sgn
    | a =>
      simp only [dAux, List.cons_append]
      rw [ih (pref ++ [Letter.a]) (-sgn)]

theorem dAux_prepend_b (f : Chain) (pref rest : Word) (sgn : Int) :
    dAux f (.b :: pref) rest sgn = dAux (fun w => f (.b :: w)) pref rest sgn := by
  induction rest generalizing pref sgn with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | one => simp only [dAux]; exact ih (pref ++ [Letter.one]) sgn
    | b => simp only [dAux]; exact ih (pref ++ [Letter.b]) sgn
    | a =>
      simp only [dAux, List.cons_append]
      rw [ih (pref ++ [Letter.a]) (-sgn)]

theorem hAux_prepend_one (f : Chain) (pref rest : Word) :
    hAux f (.one :: pref) rest = hAux (fun w => f (.one :: w)) pref rest := by
  induction rest generalizing pref with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | one => simp only [hAux]; exact ih (pref ++ [Letter.one])
    | a => rfl
    | b => simp only [hAux, List.cons_append]

theorem dOp_one (f : Chain) (u : Word) :
    dOp f (.one :: u) = dOp (fun w => f (.one :: w)) u := by
  simp only [dOp, dAux, List.nil_append]
  exact dAux_prepend_one f [] u 1

theorem dOp_a (f : Chain) (u : Word) :
    dOp f (.a :: u) = 2 * f (.b :: u) - dOp (fun w => f (.a :: w)) u := by
  simp only [dOp, dAux, List.nil_append, Int.mul_one]
  rw [dAux_prepend_a, dAux_neg]
  omega

theorem dOp_b (f : Chain) (u : Word) :
    dOp f (.b :: u) = dOp (fun w => f (.b :: w)) u := by
  simp only [dOp, dAux, List.nil_append]
  exact dAux_prepend_b f [] u 1

theorem hOp_one (f : Chain) (u : Word) :
    hOp f (.one :: u) = hOp (fun w => f (.one :: w)) u := by
  simp only [hOp, hAux, List.nil_append]
  exact hAux_prepend_one f [] u

theorem hOp_a (f : Chain) (u : Word) : hOp f (.a :: u) = 0 := rfl

theorem hOp_b (f : Chain) (u : Word) : hOp f (.b :: u) = f (.a :: u) := rfl

theorem dAux_linear_comb (v pref : Word) (sgn : Int) (g k : Chain) :
    dAux (fun w => 2 * g w - k w) pref v sgn = 2 * dAux g pref v sgn - dAux k pref v sgn := by
  induction v generalizing pref sgn with
  | nil => simp [dAux]
  | cons x xs ih =>
    cases x with
    | one => simp only [dAux]; exact ih (pref ++ [Letter.one]) sgn
    | b => simp only [dAux]; exact ih (pref ++ [Letter.b]) sgn
    | a =>
      simp only [dAux]
      rw [ih (pref ++ [Letter.a]) (-sgn)]
      have hm : 2 * sgn * (2 * g (pref ++ Letter.b :: xs) - k (pref ++ Letter.b :: xs)) =
          2 * (2 * sgn * g (pref ++ Letter.b :: xs)) - 2 * sgn * k (pref ++ Letter.b :: xs) := by
        simp only [Int.mul_sub]
        have : 2 * sgn * (2 * g (pref ++ Letter.b :: xs)) = 2 * (2 * sgn * g (pref ++ Letter.b :: xs)) := by ac_rfl
        rw [this]
      omega

/-- Theorem 2a (Exact Chain Complex Law for ALL `n >= 0`):
    `d(d(f)) = 0` for EVERY chain `f : Word -> Int` and EVERY word `u : Word`. -/
theorem d_sq_zero : ∀ (u : Word) (f : Chain), dOp (dOp f) u = 0
  | [], _ => rfl
  | .one :: u, f => by
    rw [dOp_one]
    have hfun : (fun w => dOp f (.one :: w)) = dOp (fun w => f (.one :: w)) := by
      funext w; exact dOp_one f w
    rw [hfun]
    exact d_sq_zero u (fun w => f (.one :: w))
  | .b :: u, f => by
    rw [dOp_b]
    have hfun : (fun w => dOp f (.b :: w)) = dOp (fun w => f (.b :: w)) := by
      funext w; exact dOp_b f w
    rw [hfun]
    exact d_sq_zero u (fun w => f (.b :: w))
  | .a :: u, f => by
    rw [dOp_a]
    have hb : dOp f (.b :: u) = dOp (fun w => f (.b :: w)) u := dOp_b f u
    have hfun : (fun w => dOp f (.a :: w)) =
        (fun w => 2 * f (.b :: w) - dOp (fun v => f (.a :: v)) w) := by
      funext w; exact dOp_a f w
    rw [hb, hfun]
    have hlin0 := dAux_linear_comb u [] 1 (fun w => f (.b :: w)) (dOp (fun v => f (.a :: v)))
    change 2 * dOp (fun w => f (.b :: w)) u -
      dAux (fun w => 2 * f (.b :: w) - dOp (fun v => f (.a :: v)) w) [] u 1 = 0
    rw [hlin0]
    have hzero : dOp (dOp (fun v => f (.a :: v))) u = 0 := d_sq_zero u (fun v => f (.a :: v))
    change 2 * dOp (fun w => f (.b :: w)) u -
      (2 * dOp (fun w => f (.b :: w)) u - dOp (dOp (fun v => f (.a :: v))) u) = 0
    rw [hzero]
    omega

/-- Predicate: word `w` contains at least one non-`one` letter (`a` or `b`). -/
def hasPassingBlock : Word → Prop
  | [] => False
  | .one :: xs => hasPassingBlock xs
  | .a :: _ => True
  | .b :: _ => True

/-- Theorem 2b (Exact Integral Contracting Homotopy for ALL `n >= 0`):
    For EVERY chain `f : Word -> Int` and EVERY word `u` with `hasPassingBlock u` (i.e. `u != 1^n`),
    `(d(h(f)) + h(d(f))) u = 2 * f u`.
    Consequences for EVERY `n >= 0`:
    - `U_3(n)` is acyclic over `Q` and over every odd prime field `F_p`,
    - Every reduced integral homology group `H_j(U_3(n); Z)` (`j >= 1`) is pure 2-torsion (`2 * [z] = 0`). -/
theorem homotopy_eq_two_id :
    ∀ (u : Word) (f : Chain), hasPassingBlock u →
      dOp (hOp f) u + hOp (dOp f) u = 2 * f u
  | [], _, h => False.elim h
  | .one :: u, f, h => by
    rw [dOp_one, hOp_one]
    have h1 : (fun w => hOp f (.one :: w)) = hOp (fun w => f (.one :: w)) := by
      funext w; exact hOp_one f w
    have h2 : (fun w => dOp f (.one :: w)) = dOp (fun w => f (.one :: w)) := by
      funext w; exact dOp_one f w
    rw [h1, h2]
    exact homotopy_eq_two_id u (fun w => f (.one :: w)) h
  | .a :: u, f, _ => by
    rw [dOp_a, hOp_a, hOp_b]
    have hfun : (fun w => hOp f (.a :: w)) = (fun _ => 0) := by
      funext w; exact hOp_a f w
    rw [hfun]
    have hd0 : ∀ (v pref : Word) (sgn : Int), dAux (fun _ => 0) pref v sgn = 0 := by
      intro v
      induction v with
      | nil => intro _ _; rfl
      | cons x xs ih =>
        intro pref sgn
        cases x with
        | one => simp only [dAux]; exact ih _ _
        | b => simp only [dAux]; exact ih _ _
        | a => simp only [dAux, Int.mul_zero, Int.zero_add]; exact ih _ _
    have hz : dOp (fun _ => 0) u = 0 := hd0 u [] 1
    rw [hz]; omega
  | .b :: u, f, _ => by
    rw [dOp_b, hOp_b, dOp_a]
    have hfun : (fun w => hOp f (.b :: w)) = (fun w => f (.a :: w)) := by
      funext w; exact hOp_b f w
    rw [hfun]
    have hfin : dOp (fun w => f (Letter.a :: w)) u + (2 * f (Letter.b :: u) - dOp (fun w => f (Letter.a :: w)) u) = 2 * f (Letter.b :: u) := by omega
    exact hfin

/-! ### Part 3: Exact Jacobsthal Total F_2-Betti Numbers `3 * J(n) = 2^{n+1} + (-1)^n` -/

/-- Exact total F_2-Betti number `J(n)` of `UConf_n^{cyl}(D)` for `2 <= D < 1 + 2/sqrt(3)`:
    number of `{1, a, b}`-words of total weight `n` (`wt(1)=1, wt(a)=wt(b)=2`). -/
def jacobsthal : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n + 2 => jacobsthal (n + 1) + 2 * jacobsthal n

/-- Theorem 3 (Exact Closed-Form Jacobsthal Growth for ALL `n >= 0`):
    - Even `n = 2k`: `3 * J(2k) = 2^{2k+1} + 1`
    - Odd  `n = 2k+1`: `3 * J(2k+1) + 1 = 2^{2k+2}` -/
theorem jacobsthal_closed_form :
    ∀ k : Nat,
      3 * jacobsthal (2 * k) = 2 ^ (2 * k + 1) + 1 ∧
      3 * jacobsthal (2 * k + 1) + 1 = 2 ^ (2 * k + 2)
  | 0 => by decide
  | k + 1 => by
    obtain ⟨he, ho⟩ := jacobsthal_closed_form k
    have hstepE : jacobsthal (2 * (k + 1)) = jacobsthal (2 * k + 1) + 2 * jacobsthal (2 * k) := rfl
    have hstepO : jacobsthal (2 * (k + 1) + 1) = jacobsthal (2 * (k + 1)) + 2 * jacobsthal (2 * k + 1) := rfl
    have hp1 : 2 ^ (2 * (k + 1) + 1) = 2 * 2 ^ (2 * k + 2) := by
      have : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have hp2 : 2 ^ (2 * (k + 1) + 2) = 2 * 2 ^ (2 * (k + 1) + 1) := by
      have : 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have hp0 : 2 ^ (2 * k + 2) = 2 * 2 ^ (2 * k + 1) := by
      have : 2 * k + 2 = (2 * k + 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    constructor
    · rw [hstepE, hp1]; omega
    · rw [hstepO, hstepE, hp2, hp1]; omega

end HardSpheresCylinder
