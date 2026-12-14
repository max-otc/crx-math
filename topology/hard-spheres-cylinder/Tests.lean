import HardSpheresCylinder

/-!
# Definition unit tests for `HardSpheresCylinder`

Small cases that must hold and must fail, run against the definitions used by the five compared
theorems: `dOp`, `hOp`, `hasPassingBlock` and `jacobsthal`, and the integer statements of
`jung_three_points_sq_sum` and `three_spheres_z_gap_sq`. One check applies `three_spheres_z_gap_sq`;
the others close by `decide`, `rfl` or `simp`.

Statement re-check: three must-fail cases show that a compared statement is not vacuous. The constant
`3` in the gap bound cannot become `2`; `d_sq_zero` fails without the sign rule; the homotopy identity
fails on `1^n`, which `hasPassingBlock` excludes.

Run: `lake build HardSpheresCylinder`, then `lake env lean Tests.lean` (exit 0, no output).
-/

namespace HardSpheresCylinder.Tests

open Letter

/-- The basis chain of the word `w`: `1` on `w`, `0` elsewhere. -/
def e (w : Word) : Chain := fun v => if v = w then 1 else 0

/-! ## `jung_three_points_sq_sum` and `three_spheres_z_gap_sq` -/

/-- Must hold: the planar identity at the points `(1, 2)`, `(-3, 0)`, `(4, -5)`. -/
example :
    ((1 - -3) * (1 - -3) + (2 - 0) * (2 - 0)) + ((-3 - 4) * (-3 - 4) + (0 - -5) * (0 - -5)) +
    ((4 - 1) * (4 - 1) + (-5 - 2) * (-5 - 2)) +
    ((1 + -3 + 4) * (1 + -3 + 4) + (2 + 0 + -5) * (2 + 0 + -5)) =
    (3 * (1 * 1 + 2 * 2 + (-3 * -3 + 0 * 0) + (4 * 4 + -5 * -5)) : Int) := by decide

/-- Must fail: the identity without the centroid term `(x1 + x2 + x3)^2 + (y1 + y2 + y3)^2`. -/
example :
    ¬ (((1 - -3) * (1 - -3) + (2 - 0) * (2 - 0)) + ((-3 - 4) * (-3 - 4) + (0 - -5) * (0 - -5)) +
    ((4 - 1) * (4 - 1) + (-5 - 2) * (-5 - 2)) =
    (3 * (1 * 1 + 2 * 2 + (-3 * -3 + 0 * 0) + (4 * 4 + -5 * -5)) : Int)) := by decide

/-- Must hold: the six hypotheses of `three_spheres_z_gap_sq` hold for the centres `(7, 0, 0)`,
`(-3, 6, 0)`, `(-3, -6, 0)` with `R2 = 49`, `S2 = 136`, so the theorem applies. -/
example : (0 - 0 : Int) * (0 - 0) ≥ 136 - 3 * 49 ∨ (0 - 0 : Int) * (0 - 0) ≥ 136 - 3 * 49 ∨
    (0 - 0 : Int) * (0 - 0) ≥ 136 - 3 * 49 :=
  three_spheres_z_gap_sq 49 136 7 0 0 (-3) 6 0 (-3) (-6) 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Must fail: at the same centres the bound with `2 * R2` in place of `3 * R2` is false. -/
example : ¬ ((0 - 0 : Int) * (0 - 0) ≥ 136 - 2 * 49 ∨ (0 - 0 : Int) * (0 - 0) ≥ 136 - 2 * 49 ∨
    (0 - 0 : Int) * (0 - 0) ≥ 136 - 2 * 49) := by decide

/-! ## `dOp`: `∂b = 2a`, graded Leibniz rule -/

/-- Must hold: `dOp` is `0` on the empty word. -/
example (f : Chain) : dOp f [] = 0 := rfl

/-- Must hold: the coefficient of `b` in `∂` is `2` at `a`. -/
example : dOp (e [b]) [a] = 2 := by decide

/-- Must fail: the coefficient is not `1`. -/
example : ¬ dOp (e [b]) [a] = 1 := by decide

/-- Must hold: `1` and `b` carry no `a`, so `dOp` is `0` on them. -/
example : dOp (e [b]) [one] = 0 ∧ dOp (e [a]) [b] = 0 := by decide

/-- Must hold: `1` is passed over, `b` is even and keeps the sign. -/
example : dOp (e [one, b]) [one, a] = 2 ∧ dOp (e [b, b]) [b, a] = 2 := by decide

/-- Must hold: `a` is odd; the second `a` in `aa` carries the sign `-1`. -/
example : dOp (e [b, a]) [a, a] = 2 ∧ dOp (e [a, b]) [a, a] = -2 := by decide

/-- Must fail: the second `a` does not carry `+1`. -/
example : ¬ dOp (e [a, b]) [a, a] = 2 := by decide

/-- `dOp` with the sign flip at `a` removed: a variant for the must-fail check below. -/
def dAuxNoSign (f : Chain) (pref : Word) : Word → Int
  | [] => 0
  | .one :: xs => dAuxNoSign f (pref ++ [.one]) xs
  | .a :: xs => 2 * f (pref ++ .b :: xs) + dAuxNoSign f (pref ++ [.a]) xs
  | .b :: xs => dAuxNoSign f (pref ++ [.b]) xs

/-- The unsigned variant of `dOp`. -/
def dOpNoSign (f : Chain) (u : Word) : Int := dAuxNoSign f [] u

/-- Must hold: `dOp (dOp f) = 0` at `aa` for `f = e [b, b]`. -/
example : dOp (dOp (e [b, b])) [a, a] = 0 := by decide

/-- Must fail: without the sign rule `d^2 ≠ 0` at the same point, so `d_sq_zero` is not vacuous. -/
example : ¬ dOpNoSign (dOpNoSign (e [b, b])) [a, a] = 0 := by decide

/-! ## `hOp`: the homotopy acts on the first block other than `1` -/

/-- Must hold: `h` sends `b` to `a` and is `0` on `a` and on `1`. -/
example : hOp (e [a]) [b] = 1 ∧ hOp (e [a]) [a] = 0 ∧ hOp (e [one]) [one] = 0 := by decide

/-- Must hold: leading `1`s are passed over; only the first `b` changes. -/
example : hOp (e [one, a]) [one, b] = 1 ∧ hOp (e [a, b]) [b, b] = 1 ∧
    hOp (e [b, a]) [b, b] = 0 := by decide

/-- Must fail: `h` does not drop the leading `1`. -/
example : ¬ hOp (e [a]) [one, b] = 1 := by decide

/-! ## `hasPassingBlock` and `homotopy_eq_two_id` -/

/-- Must hold: words with a letter other than `1`. -/
example : hasPassingBlock [one, a] ∧ hasPassingBlock [b] ∧ hasPassingBlock [one, one, b] := by
  simp [hasPassingBlock]

/-- Must fail: the empty word and `1^3`. -/
example : ¬ hasPassingBlock [] ∧ ¬ hasPassingBlock [one, one, one] := by
  simp [hasPassingBlock]

/-- Must hold: the homotopy identity at `a` for `f = e [a]`. -/
example : dOp (hOp (e [a])) [a] + hOp (dOp (e [a])) [a] = 2 * e [a] [a] := by decide

/-- Must fail: the identity is false at `11` for the constant chain `1`; the hypothesis
`hasPassingBlock u` is needed. -/
example :
    ¬ dOp (hOp (fun _ => 1)) [one, one] + hOp (dOp (fun _ => 1)) [one, one] =
      2 * (fun _ => (1 : Int)) [one, one] := by decide

/-! ## `jacobsthal`: values and the word count -/

/-- Must hold: the first eight values. -/
example : (List.range 8).map jacobsthal = [1, 1, 3, 5, 11, 21, 43, 85] := by decide

/-- Must fail: `jacobsthal 5` is not `22`. -/
example : ¬ jacobsthal 5 = 22 := by decide

/-- Must fail: the closed form with the sign of `(-1)^n` reversed, at `n = 4`. -/
example : ¬ 3 * jacobsthal 4 = 2 ^ 5 - 1 := by decide

/-- Weight of a letter: `1` has weight 1, `a` and `b` have weight 2. -/
def weight : Letter → Nat
  | .one => 1
  | .a => 2
  | .b => 2

/-- All words of length `L`. -/
def wordsOfLength : Nat → List Word
  | 0 => [[]]
  | L + 1 => (wordsOfLength L).flatMap fun w => [one :: w, a :: w, b :: w]

/-- Words of total weight `n`, found by search over all words of length at most `n`. -/
def wordsOfWeight (n : Nat) : List Word :=
  ((List.range (n + 1)).flatMap wordsOfLength).filter fun w => (w.map weight).sum == n

/-- Must hold: for `n ≤ 6`, `jacobsthal n` is the number of words of weight `n`, by search. -/
example : (List.range 7).map (fun n => (wordsOfWeight n).length) = (List.range 7).map jacobsthal := by
  decide +kernel

end HardSpheresCylinder.Tests
