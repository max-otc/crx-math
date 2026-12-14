import UnorderedGraphTC

/-!
# Definition unit tests for `UnorderedGraphTC`

Small cases that must hold and must fail, run against the definitions used by the four compared
theorems: `insertSorted`, `chooseSubsets`, `edgeDisjointVert`, `edgesDisjoint`, `ud0`, `ud1`, `ud2`,
`sqFaces`, `canCollapseAllSquares` and the edge lists, and the integer statement of
`codim1_isotropic_zd4_zero`. One check applies that theorem; the others close by `decide`.

Statement re-check: the three finite theorems close by `decide`. The tests show that the cell lists
are the cells of the discrete model (every face of a square is a listed 1-cell), that the collapse
check rejects a complex with no free face (the closed surface `UD_3(K_{2,4})`) and that wrong counts
are rejected.

Run: `lake build UnorderedGraphTC`, then `lake env lean Tests.lean` (exit 0, no output).
-/

namespace UnorderedGraphTC.Tests

/-! ## `insertSorted`, `chooseSubsets` -/

/-- Must hold: insertion keeps the list sorted and adds no duplicate. -/
example : insertSorted 2 [1, 3] = [1, 2, 3] ∧ insertSorted 0 [1, 3] = [0, 1, 3] ∧
    insertSorted 5 [1, 3] = [1, 3, 5] ∧ insertSorted 3 [1, 3] = [1, 3] := by decide

/-- Must fail: insertion does not prepend. -/
example : ¬ insertSorted 2 [1, 3] = [2, 1, 3] := by decide

/-- Must hold: the 2-subsets of `{0, 1, 2}` in order; `0`-subsets and too-large subsets. -/
example : chooseSubsets 2 [0, 1, 2] = [[0, 1], [0, 2], [1, 2]] ∧ chooseSubsets 0 [5] = [[]] ∧
    chooseSubsets 3 [0, 1] = [] := by decide

/-- Must hold: the subset counts of a 6-set are the binomial coefficients. -/
example : (List.range 7).map (fun k => (chooseSubsets k (List.range 6)).length) =
    [1, 6, 15, 20, 15, 6, 1] := by decide

/-- Must fail: `{0, 1, 2}` has three 2-subsets, not four. -/
example : ¬ (chooseSubsets 2 [0, 1, 2]).length = 4 := by decide

/-! ## Disjointness -/

/-- Must hold: a vertex off the edge, and two disjoint edges. -/
example : edgeDisjointVert 2 (0, 1) = true ∧ edgesDisjoint (0, 1) (2, 3) = true := by decide

/-- Must fail: an end vertex is not disjoint from its edge; edges with a shared end are not
disjoint, in either position. -/
example : ¬ edgeDisjointVert 1 (0, 1) = true ∧ ¬ edgesDisjoint (0, 1) (1, 2) = true ∧
    ¬ edgesDisjoint (0, 1) (2, 0) = true := by decide

/-! ## Cells `ud0`, `ud1`, `ud2` -/

/-- Must hold: the 0-cells of `UD_2` on three vertices. -/
example : ud0 3 2 = [[0, 1], [0, 2], [1, 2]] := by decide

/-- Must hold: the 1-cells of `UD_2` on the path `0 - 1 - 2`: one token on an edge, one on the
vertex off it. No 1-cells for `k = 0`. -/
example : ud1 3 [(0, 1), (1, 2)] 2 = [([2], (0, 1)), ([0], (1, 2))] ∧
    ud1 3 [(0, 1), (1, 2)] 0 = [] := by decide

/-- Must hold: no 1-cell of `UD_2(K_4)` puts a token on its own edge. -/
example : (ud1 4 K4_edges 2).all (fun c => c.1.all (edgeDisjointVert · c.2)) = true := by decide

/-- Must hold: the 2-cells of `UD_2(K_4)` are the three perfect matchings. -/
example : ud2 4 K4_edges 2 =
    [([], (0, 1), (2, 3)), ([], (0, 2), (1, 3)), ([], (0, 3), (1, 2))] := by decide

/-- Must hold: no 2-cell on a path (its edges meet) and none for `k < 2`. -/
example : ud2 3 [(0, 1), (1, 2)] 2 = [] ∧ ud2 4 K4_edges 1 = [] := by decide

/-- Must fail: `UD_2(K_4)` does not have four 2-cells. -/
example : ¬ (ud2 4 K4_edges 2).length = 4 := by decide

/-! ## `sqFaces` -/

/-- Must hold: the four faces of a square, with sorted vertex sets. -/
example : sqFaces ([], (0, 1), (2, 3)) = [([0], (2, 3)), ([1], (2, 3)), ([2], (0, 1)), ([3], (0, 1))] ∧
    sqFaces ([5], (0, 1), (2, 3)) =
      [([0, 5], (2, 3)), ([1, 5], (2, 3)), ([2, 5], (0, 1)), ([3, 5], (0, 1))] := by decide

/-- Must hold: every face of every square is a listed 1-cell, in `UD_2(K_4)`, `UD_3(K_{2,3})` and
`UD_3(K_{2,4})`. -/
example : (ud2 4 K4_edges 2).all (fun q => (sqFaces q).all (ud1 4 K4_edges 2).contains) = true ∧
    (ud2 5 K23_edges 3).all (fun q => (sqFaces q).all (ud1 5 K23_edges 3).contains) = true ∧
    (ud2 6 K24_edges 3).all (fun q => (sqFaces q).all (ud1 6 K24_edges 3).contains) = true := by
  decide +kernel

/-! ## `canCollapseAllSquares` -/

/-- Must hold: one square collapses with fuel 1; the empty list collapses with fuel 0. -/
example : canCollapseAllSquares 1 [([], (0, 1), (2, 3))] = true ∧
    canCollapseAllSquares 0 [] = true := by decide

/-- Must fail: a nonempty list does not collapse with fuel 0. -/
example : ¬ canCollapseAllSquares 0 [([], (0, 1), (2, 3))] = true := by decide

/-- Must fail: the closed surface `UD_3(K_{2,4})` has no free face, so it does not collapse. -/
example : ¬ canCollapseAllSquares 30 (ud2 6 K24_edges 3) = true := by decide +kernel

/-- Must fail: the Euler characteristic of `UD_3(K_{2,4})` is not `-2`. -/
example : ¬ (Int.ofNat (ud0 6 3).length - Int.ofNat (ud1 6 K24_edges 3).length +
    Int.ofNat (ud2 6 K24_edges 3).length = -2) := by decide +kernel

/-! ## `codim1_isotropic_zd4_zero` -/

/-- Must fail: with the sign of the last term reversed, the sum is `24`, not `0`, at
`l = (1, 2, 3, 5)`, `x = (2, -1, 0, 3)`, `y = (1, 4, -2, 1)`. -/
example :
    let c (la lb xa xb : Int) : Int := la * xb - lb * xa
    ¬ (c 1 2 2 (-1) * c 3 5 (-2) 1 + c 3 5 0 3 * c 1 2 1 4
      - c 1 3 2 0 * c 2 5 4 1 - c 2 5 (-1) 3 * c 1 3 1 (-2)
      + c 1 5 2 3 * c 2 3 4 (-2) - c 2 3 (-1) 0 * c 1 5 1 1 = 0) := by decide

/-- Must hold: the identity at the same point. -/
example :
    let c (la lb xa xb : Int) : Int := la * xb - lb * xa
    c 1 2 2 (-1) * c 3 5 (-2) 1 + c 3 5 0 3 * c 1 2 1 4
      - c 1 3 2 0 * c 2 5 4 1 - c 2 5 (-1) 3 * c 1 3 1 (-2)
      + c 1 5 2 3 * c 2 3 4 (-2) + c 2 3 (-1) 0 * c 1 5 1 1 = 0 :=
  codim1_isotropic_zd4_zero 1 2 3 5 2 (-1) 0 3 1 4 (-2) 1

end UnorderedGraphTC.Tests
