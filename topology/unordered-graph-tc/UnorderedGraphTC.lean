/-!
# Unordered Graph Configuration Spaces `UD_k(Gamma)`: Collapses, Cell Counts & Scalar Identity

Scope note: This file kernel-verifies **only** the following finite cubical collapses, cell counts,
and scalar algebraic identity (vertex links, orientability, `zcl`, and `TC` are proved in the accompanying note and are not formalized in Lean):
1. `UD2_K4_collapses_1D`: 3 elementary cubical collapses of `UD_2(K_4)` to a 1D graph (6 vertices,
   9 edges, `chi = -3`).
2. `UD2_UD3_Theta3_collapse_1D`: 6 elementary cubical collapses of `UD_2(Theta_3^sub2)` and
   `UD_3(Theta_3^sub2)` to 1D graphs (10 vertices, 12 edges, `chi = -2`).
3. `UD3_Theta4_closed_surface_Sigma3`: cell counts `(20, 48, 24)`, every edge in exactly 2 squares,
   and `chi = -4` for `UD_3(K_{2,4})` (vertex-link and orientability checks are in the accompanying note).
4. `codim1_isotropic_zd4_zero`: scalar Plücker/isotropic coordinate identity over `Int` showing
   vanishing of the 4-fold zero-divisor cup product in `H^2 ⊗ H^2` under a codimension-1 isotropic
   subspace of `H^1`.

Self-contained Lean 4 (`leanprover/lean4:v4.35.0`, Init only).
-/

namespace UnorderedGraphTC

abbrev Edge := Nat × Nat

/-- A sorted `k`-element subset of vertices represented as a strictly increasing `List Nat`. -/
abbrev VSet := List Nat

/-- A 0-cell of `UD_k(G)`: `k` distinct vertices. -/
abbrev Cell0 := VSet

/-- A 1-cell of `UD_k(G)`: `(k-1)` stationary vertices and 1 moving edge `(u < v)`. -/
abbrev Cell1 := VSet × Edge

/-- A 2-cell (square) of `UD_k(G)`: `(k-2)` stationary vertices and 2 disjoint edges `e0 < e1`. -/
abbrev Cell2 := VSet × Edge × Edge

/-- Insert `x` into a sorted list `xs`. -/
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x == y then y :: ys else y :: insertSorted x ys

/-- All `r`-element subsets of a sorted list `xs`. -/
def chooseSubsets : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | r + 1, x :: xs =>
      (chooseSubsets r xs).map (x :: ·) ++ chooseSubsets (r + 1) xs

/-- Endpoints of an edge. -/
def edgeDisjointVert (v : Nat) (e : Edge) : Bool := v != e.1 && v != e.2
def edgesDisjoint (e0 e1 : Edge) : Bool :=
  e0.1 != e1.1 && e0.1 != e1.2 && e0.2 != e1.1 && e0.2 != e1.2

/-- 0-cells, 1-cells, and 2-cells of `UD_k(G)` on vertices `0 .. n-1` and edge list `es`. -/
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

/-- The 4 boundary 1-cells of a 2-cell `(vs, e0, e1)`. -/
def sqFaces (q : Cell2) : List Cell1 :=
  let (vs, e0, e1) := q
  [ (insertSorted e0.1 vs, e1),
    (insertSorted e0.2 vs, e1),
    (insertSorted e1.1 vs, e0),
    (insertSorted e1.2 vs, e0) ]

/-- Check if a list of 2-cells can be completely collapsed away into a 1D graph by greedy free-edge removal. -/
def canCollapseAllSquares : Nat → List Cell2 → Bool
  | 0, qs => qs.isEmpty
  | _ + 1, [] => true
  | fuel + 1, qs =>
      let allF := qs.flatMap sqFaces
      let isFree (f : Cell1) : Bool := (allF.filter (· == f)).length == 1
      match qs.find? (fun q => (sqFaces q).any isFree) with
      | none => false
      | some q => canCollapseAllSquares fuel (qs.filter (· != q))

/-- Complete graph `K_4` (4 vertices, 6 edges). -/
def K4_edges : List Edge := [(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]

/-- Subdivided `Theta_3` (`K_{2,3}`: 5 vertices `0,1` essential, `2,3,4` midpoints; 6 edges). -/
def K23_edges : List Edge := [(0,2), (0,3), (0,4), (1,2), (1,3), (1,4)]

/-- Subdivided `Theta_4` (`K_{2,4}`: 6 vertices `0,1` essential, `2,3,4,5` midpoints; 8 edges). -/
def K24_edges : List Edge := [(0,2), (0,3), (0,4), (0,5), (1,2), (1,3), (1,4), (1,5)]

/-- Theorem 1: `UD_2(K_4)` has `f = (6, 12, 3)`, `chi = -3`, and collapses completely to a 1D graph
    (used in the accompanying note to derive `B_2(K_4) ~ V_4 S^1` and `TC(B_2(K_4)) = 2`). -/
theorem UD2_K4_collapses_1D :
    let v0 := ud0 4 2
    let e1 := ud1 4 K4_edges 2
    let q2 := ud2 4 K4_edges 2
    v0.length = 6 ∧ e1.length = 12 ∧ q2.length = 3 ∧
    canCollapseAllSquares 5 q2 = true := by
  decide

/-- Theorem 2: `UD_2(K_{2,3})` and `UD_3(K_{2,3})` (subdivided models of `B_2(Theta_3)` and `B_3(Theta_3)`)
    both have `f = (10, 18, 6)`, `chi = -2`, and collapse completely to 1D graphs
    (used in the accompanying note to derive `TC(B_2(Theta_3)) = TC(B_3(Theta_3)) = 2`). -/
theorem UD2_UD3_Theta3_collapse_1D :
    let q2 := ud2 5 K23_edges 2
    let q3 := ud2 5 K23_edges 3
    (ud0 5 2).length = 10 ∧ (ud1 5 K23_edges 2).length = 18 ∧ q2.length = 6 ∧
    canCollapseAllSquares 10 q2 = true ∧
    (ud0 5 3).length = 10 ∧ (ud1 5 K23_edges 3).length = 18 ∧ q3.length = 6 ∧
    canCollapseAllSquares 10 q3 = true := by
  decide

/-- Theorem 3: `UD_3(K_{2,4})` (subdivided model of `B_3(Theta_4)`) has `f = (20, 48, 24)`, `chi = -4`,
    and every one of its 48 edges lies in exactly 2 squares (used in the accompanying note alongside
    Ko--Park's genus-3 surface identification and the `m >= 5` relative-cycle proof). -/
theorem UD3_Theta4_closed_surface_Sigma3 :
    let v0 := ud0 6 3
    let e1 := ud1 6 K24_edges 3
    let q2 := ud2 6 K24_edges 3
    let allF := q2.flatMap sqFaces
    v0.length = 20 ∧ e1.length = 48 ∧ q2.length = 24 ∧
    (Int.ofNat v0.length - Int.ofNat e1.length + Int.ofNat q2.length = -4) ∧
    e1.all (fun e => (allF.filter (· == e)).length == 2) = true := by
  decide

/-- Proposition 2(2) of the note (codimension-1 isotropic obstruction to 4-fold zero-divisor cup products):
    In ANY graded-commutative algebra `H^*` over ANY ring (formulated over `Int`, hence specializing
    to `Q` and `F_p` for every prime `p`), if `H^1 = R * e + W` where `W cup W = 0` and `x cup x = 0`,
    then writing `a_i = l_i * e + w_i` yields `a_i cup a_j = l_i * (e cup w_j) - l_j * (e cup w_i)`.
    Consequently, for ANY 4 classes `a_1, a_2, a_3, a_4` and ANY coordinate pair `(p, q)` in `H^2 ⊗ H^2`,
    the signed 4-fold zero-divisor cup product
      `(a1 u a2) ⊗ (a3 u a4) + (a3 u a4) ⊗ (a1 u a2)
     - (a1 u a3) ⊗ (a2 u a4) - (a2 u a4) ⊗ (a1 u a3)
     + (a1 u a4) ⊗ (a2 u a3) + (a2 u a3) ⊗ (a1 u a4)`
    vanishes identically. With the computations in `verify.py` (check 4), this gives `zcl = 3`
    for `B_k(W_4)` and `B_k(W_5)`, `k = 3, 4` (Table 1 of the note). -/
theorem codim1_isotropic_zd4_zero (l1 l2 l3 l4 x1 x2 x3 x4 y1 y2 y3 y4 : Int) :
    let c (la lb xa xb : Int) : Int := la * xb - lb * xa
    c l1 l2 x1 x2 * c l3 l4 y3 y4 + c l3 l4 x3 x4 * c l1 l2 y1 y2
    - c l1 l3 x1 x3 * c l2 l4 y2 y4 - c l2 l4 x2 x4 * c l1 l3 y1 y3
    + c l1 l4 x1 x4 * c l2 l3 y2 y3 + c l2 l3 x2 x3 * c l1 l4 y1 y4 = 0 := by
  dsimp only
  -- Expand into canonical right-associated monomials and cancel via omega:
  have h1 : (l1 * x2 - l2 * x1) * (l3 * y4 - l4 * y3) =
      l1 * (l3 * (x2 * y4)) - l1 * (l4 * (x2 * y3)) - l2 * (l3 * (x1 * y4)) + l2 * (l4 * (x1 * y3)) := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc]
    have ha : l1 * (x2 * (l3 * y4)) = l1 * (l3 * (x2 * y4)) := by ac_rfl
    have hb : l1 * (x2 * (l4 * y3)) = l1 * (l4 * (x2 * y3)) := by ac_rfl
    have hc : l2 * (x1 * (l3 * y4)) = l2 * (l3 * (x1 * y4)) := by ac_rfl
    have hd : l2 * (x1 * (l4 * y3)) = l2 * (l4 * (x1 * y3)) := by ac_rfl
    rw [ha, hb, hc, hd]; omega
  have h2 : (l3 * x4 - l4 * x3) * (l1 * y2 - l2 * y1) =
      l1 * (l3 * (x4 * y2)) - l2 * (l3 * (x4 * y1)) - l1 * (l4 * (x3 * y2)) + l2 * (l4 * (x3 * y1)) := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc]
    have ha : l3 * (x4 * (l1 * y2)) = l1 * (l3 * (x4 * y2)) := by ac_rfl
    have hb : l3 * (x4 * (l2 * y1)) = l2 * (l3 * (x4 * y1)) := by ac_rfl
    have hc : l4 * (x3 * (l1 * y2)) = l1 * (l4 * (x3 * y2)) := by ac_rfl
    have hd : l4 * (x3 * (l2 * y1)) = l2 * (l4 * (x3 * y1)) := by ac_rfl
    rw [ha, hb, hc, hd]; omega
  have h3 : (l1 * x3 - l3 * x1) * (l2 * y4 - l4 * y2) =
      l1 * (l2 * (x3 * y4)) - l1 * (l4 * (x3 * y2)) - l2 * (l3 * (x1 * y4)) + l3 * (l4 * (x1 * y2)) := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc]
    have ha : l1 * (x3 * (l2 * y4)) = l1 * (l2 * (x3 * y4)) := by ac_rfl
    have hb : l1 * (x3 * (l4 * y2)) = l1 * (l4 * (x3 * y2)) := by ac_rfl
    have hc : l3 * (x1 * (l2 * y4)) = l2 * (l3 * (x1 * y4)) := by ac_rfl
    have hd : l3 * (x1 * (l4 * y2)) = l3 * (l4 * (x1 * y2)) := by ac_rfl
    rw [ha, hb, hc, hd]; omega
  have h4 : (l2 * x4 - l4 * x2) * (l1 * y3 - l3 * y1) =
      l1 * (l2 * (x4 * y3)) - l2 * (l3 * (x4 * y1)) - l1 * (l4 * (x2 * y3)) + l3 * (l4 * (x2 * y1)) := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc]
    have ha : l2 * (x4 * (l1 * y3)) = l1 * (l2 * (x4 * y3)) := by ac_rfl
    have hb : l2 * (x4 * (l3 * y1)) = l2 * (l3 * (x4 * y1)) := by ac_rfl
    have hc : l4 * (x2 * (l1 * y3)) = l1 * (l4 * (x2 * y3)) := by ac_rfl
    have hd : l4 * (x2 * (l3 * y1)) = l3 * (l4 * (x2 * y1)) := by ac_rfl
    rw [ha, hb, hc, hd]; omega
  have h5 : (l1 * x4 - l4 * x1) * (l2 * y3 - l3 * y2) =
      l1 * (l2 * (x4 * y3)) - l1 * (l3 * (x4 * y2)) - l2 * (l4 * (x1 * y3)) + l3 * (l4 * (x1 * y2)) := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc]
    have ha : l1 * (x4 * (l2 * y3)) = l1 * (l2 * (x4 * y3)) := by ac_rfl
    have hb : l1 * (x4 * (l3 * y2)) = l1 * (l3 * (x4 * y2)) := by ac_rfl
    have hc : l4 * (x1 * (l2 * y3)) = l2 * (l4 * (x1 * y3)) := by ac_rfl
    have hd : l4 * (x1 * (l3 * y2)) = l3 * (l4 * (x1 * y2)) := by ac_rfl
    rw [ha, hb, hc, hd]; omega
  have h6 : (l2 * x3 - l3 * x2) * (l1 * y4 - l4 * y1) =
      l1 * (l2 * (x3 * y4)) - l2 * (l4 * (x3 * y1)) - l1 * (l3 * (x2 * y4)) + l3 * (l4 * (x2 * y1)) := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc]
    have ha : l2 * (x3 * (l1 * y4)) = l1 * (l2 * (x3 * y4)) := by ac_rfl
    have hb : l2 * (x3 * (l4 * y1)) = l2 * (l4 * (x3 * y1)) := by ac_rfl
    have hc : l3 * (x2 * (l1 * y4)) = l1 * (l3 * (x2 * y4)) := by ac_rfl
    have hd : l3 * (x2 * (l4 * y1)) = l3 * (l4 * (x2 * y1)) := by ac_rfl
    rw [ha, hb, hc, hd]; omega
  rw [h1, h2, h3, h4, h5, h6]
  omega

end UnorderedGraphTC
