/-!
# Challenge for `UnorderedGraphTC`

Definitions copied verbatim from `UnorderedGraphTC.lean`; each main theorem has its statement verbatim
and proof `sorry`. Judged by `lake comparator` with `comparator.json`.
-/

namespace UnorderedGraphTC

abbrev Edge := Nat × Nat

abbrev VSet := List Nat

abbrev Cell0 := VSet

abbrev Cell1 := VSet × Edge

abbrev Cell2 := VSet × Edge × Edge

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x == y then y :: ys else y :: insertSorted x ys

def chooseSubsets : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | r + 1, x :: xs =>
      (chooseSubsets r xs).map (x :: ·) ++ chooseSubsets (r + 1) xs

def edgeDisjointVert (v : Nat) (e : Edge) : Bool := v != e.1 && v != e.2

def edgesDisjoint (e0 e1 : Edge) : Bool :=
  e0.1 != e1.1 && e0.1 != e1.2 && e0.2 != e1.1 && e0.2 != e1.2

def vertsRange (n : Nat) : List Nat := List.range n

def ud0 (n k : Nat) : List Cell0 := chooseSubsets k (vertsRange n)

def ud1 (n : Nat) (es : List Edge) (k : Nat) : List Cell1 :=
  if k == 0 then []
  else
    es.flatMap fun e =>
      let rem := (vertsRange n).filter (fun v => edgeDisjointVert v e)
      (chooseSubsets (k - 1) rem).map (fun vs => (vs, e))

def ud2 (n : Nat) (es : List Edge) (k : Nat) : List Cell2 :=
  if k < 2 then []
  else
    let rec pairs : List Edge → List (Edge × Edge)
      | [] => []
      | e :: rest => (rest.filter (edgesDisjoint e)).map (fun e2 => (e, e2)) ++ pairs rest
    (pairs es).flatMap fun (e0, e1) =>
      let rem := (vertsRange n).filter (fun v => edgeDisjointVert v e0 && edgeDisjointVert v e1)
      (chooseSubsets (k - 2) rem).map (fun vs => (vs, e0, e1))

def sqFaces (q : Cell2) : List Cell1 :=
  let (vs, e0, e1) := q
  [ (insertSorted e0.1 vs, e1),
    (insertSorted e0.2 vs, e1),
    (insertSorted e1.1 vs, e0),
    (insertSorted e1.2 vs, e0) ]

def canCollapseAllSquares : Nat → List Cell2 → Bool
  | 0, qs => qs.isEmpty
  | _ + 1, [] => true
  | fuel + 1, qs =>
      let allF := qs.flatMap sqFaces
      let isFree (f : Cell1) : Bool := (allF.filter (· == f)).length == 1
      match qs.find? (fun q => (sqFaces q).any isFree) with
      | none => false
      | some q => canCollapseAllSquares fuel (qs.filter (· != q))

def K4_edges : List Edge := [(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]

def K23_edges : List Edge := [(0,2), (0,3), (0,4), (1,2), (1,3), (1,4)]

def K24_edges : List Edge := [(0,2), (0,3), (0,4), (0,5), (1,2), (1,3), (1,4), (1,5)]

theorem UD2_K4_collapses_1D :
    let v0 := ud0 4 2
    let e1 := ud1 4 K4_edges 2
    let q2 := ud2 4 K4_edges 2
    v0.length = 6 ∧ e1.length = 12 ∧ q2.length = 3 ∧
    canCollapseAllSquares 5 q2 = true := by
  sorry

theorem UD2_UD3_Theta3_collapse_1D :
    let q2 := ud2 5 K23_edges 2
    let q3 := ud2 5 K23_edges 3
    (ud0 5 2).length = 10 ∧ (ud1 5 K23_edges 2).length = 18 ∧ q2.length = 6 ∧
    canCollapseAllSquares 10 q2 = true ∧
    (ud0 5 3).length = 10 ∧ (ud1 5 K23_edges 3).length = 18 ∧ q3.length = 6 ∧
    canCollapseAllSquares 10 q3 = true := by
  sorry

theorem UD3_Theta4_closed_surface_Sigma3 :
    let v0 := ud0 6 3
    let e1 := ud1 6 K24_edges 3
    let q2 := ud2 6 K24_edges 3
    let allF := q2.flatMap sqFaces
    v0.length = 20 ∧ e1.length = 48 ∧ q2.length = 24 ∧
    (Int.ofNat v0.length - Int.ofNat e1.length + Int.ofNat q2.length = -4) ∧
    e1.all (fun e => (allF.filter (· == e)).length == 2) = true := by
  sorry

theorem codim1_isotropic_zd4_zero (l1 l2 l3 l4 x1 x2 x3 x4 y1 y2 y3 y4 : Int) :
    let c (la lb xa xb : Int) : Int := la * xb - lb * xa
    c l1 l2 x1 x2 * c l3 l4 y3 y4 + c l3 l4 x3 x4 * c l1 l2 y1 y2
    - c l1 l3 x1 x3 * c l2 l4 y2 y4 - c l2 l4 x2 x4 * c l1 l3 y1 y3
    + c l1 l4 x1 x4 * c l2 l3 y2 y3 + c l2 l3 x2 x3 * c l1 l4 y1 y4 = 0 := by
  sorry

end UnorderedGraphTC
