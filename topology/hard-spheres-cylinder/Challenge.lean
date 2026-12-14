/-!
# Challenge for `HardSpheresCylinder`

Definitions copied verbatim from `HardSpheresCylinder.lean`; each main theorem has its statement verbatim
and proof `sorry`. Judged by `lake comparator` with `comparator.json`.
-/

namespace HardSpheresCylinder

theorem jung_three_points_sq_sum (x1 y1 x2 y2 x3 y3 : Int) :
    ((x1 - x2) * (x1 - x2) + (y1 - y2) * (y1 - y2)) +
    ((x2 - x3) * (x2 - x3) + (y2 - y3) * (y2 - y3)) +
    ((x3 - x1) * (x3 - x1) + (y3 - y1) * (y3 - y1)) +
    ((x1 + x2 + x3) * (x1 + x2 + x3) + (y1 + y2 + y3) * (y1 + y2 + y3)) =
    3 * (x1 * x1 + y1 * y1 + (x2 * x2 + y2 * y2) + (x3 * x3 + y3 * y3)) := by
  sorry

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
  sorry

inductive Letter where
  | one
  | a
  | b
  deriving DecidableEq, Repr

abbrev Word := List Letter

abbrev Chain := Word → Int

def dAux (f : Chain) (pref : Word) : Word → Int → Int
  | [], _ => 0
  | .one :: xs, sgn => dAux f (pref ++ [.one]) xs sgn
  | .a :: xs, sgn => 2 * sgn * f (pref ++ .b :: xs) + dAux f (pref ++ [.a]) xs (-sgn)
  | .b :: xs, sgn => dAux f (pref ++ [.b]) xs sgn

def dOp (f : Chain) (u : Word) : Int := dAux f [] u 1

def hAux (f : Chain) (pref : Word) : Word → Int
  | [] => 0
  | .one :: xs => hAux f (pref ++ [.one]) xs
  | .a :: _ => 0
  | .b :: xs => f (pref ++ .a :: xs)

def hOp (f : Chain) (v : Word) : Int := hAux f [] v

theorem d_sq_zero : ∀ (u : Word) (f : Chain), dOp (dOp f) u = 0 := by
  sorry

def hasPassingBlock : Word → Prop
  | [] => False
  | .one :: xs => hasPassingBlock xs
  | .a :: _ => True
  | .b :: _ => True

theorem homotopy_eq_two_id :
    ∀ (u : Word) (f : Chain), hasPassingBlock u →
      dOp (hOp f) u + hOp (dOp f) u = 2 * f u := by
  sorry

def jacobsthal : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n + 2 => jacobsthal (n + 1) + 2 * jacobsthal n

theorem jacobsthal_closed_form :
    ∀ k : Nat,
      3 * jacobsthal (2 * k) = 2 ^ (2 * k + 1) + 1 ∧
      3 * jacobsthal (2 * k + 1) + 1 = 2 ^ (2 * k + 2) := by
  sorry

end HardSpheresCylinder
