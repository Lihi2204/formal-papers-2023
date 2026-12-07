module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suresh Manjanath Hegde, Shashanka
   Kulamarva, "A Graph-Theoretic Model for a Generic Three-Jug Puzzle", arXiv:2308.13868 (v4),
   https://arxiv.org/abs/2308.13868. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13868.Algorithm

/-!
# Worked Examples and Diagram Verification

This module formalizes and verifies the concrete examples and TikZ figures in Hegde and
Kulamarva (`arXiv:2308.13868v4`, Sections 1--2), together with a non-solvable instance:

1. **Figure 1 (`\label{fig:ThreeJug}`, Section 1)**: the classic `(10, 7, 3)` puzzle starting at
   `(10, 0, 0)` (`(0, 0)` in `G_Q`), verifying the exact 9-pour directed path
   `(0,0) → (7,0) → (4,3) → (4,0) → (1,3) → (1,0) → (0,1) → (7,1) → (5,3) → (5,0)` and its
   optimality (`edist = 9`).
2. **Figure 2 (`\label{fig:ModelExample}`, Section 2)**: the model graph `G_Q` for
   `Q = (7, 4, 2, 6)`, verifying that `jugGraph` matches the exact 60 directed edges depicted in
   Figure 2, that initial distribution `(5, 0, 1)` (`(0, 1)`) admits a 4-pour solution to `(3, 0)`,
   and that initial distribution `(6, 0, 0)` (`(0, 0)`) has no solution.
3. **Unsolvable instance**: the generic puzzle `(12, 8, 4, 10)` starting at `(10, 0, 0)` has no
   equal-halves solution.

## Main declarations

- `Papers.arxiv_2308_13868.fig1Puzzle`, `Papers.arxiv_2308_13868.fig1Path`,
  `Papers.arxiv_2308_13868.fig1Path_isDirectedPathFromTo`,
  `Papers.arxiv_2308_13868.fig1Puzzle_edist_eq_nine`,
  `Papers.arxiv_2308_13868.fig1Puzzle_hasEqualHalvesSolution`
- `Papers.arxiv_2308_13868.fig2Quad`, `Papers.arxiv_2308_13868.fig2Edges`,
  `Papers.arxiv_2308_13868.fig2_jugGraph_adj_iff_mem_edges`,
  `Papers.arxiv_2308_13868.fig2PuzzleSolvable_hasEqualHalvesSolution`,
  `Papers.arxiv_2308_13868.fig2PuzzleUnsolvable_not_hasEqualHalvesSolution`
- `Papers.arxiv_2308_13868.unsolvablePuzzle_not_hasEqualHalvesSolution`

## Source correspondence

- `ThreeJug.tex` (`arXiv:2308.13868v4`):
  - Section 1, Figure 1: `fig1Puzzle`, `fig1Path`,
    `fig1Path_isDirectedPathFromTo`, `fig1Puzzle_edist_eq_nine`,
    `fig1Puzzle_hasEqualHalvesSolution`.
  - Section 2, Figure 2: `fig2Quad`, `fig2Edges`,
    `fig2_jugGraph_adj_iff_mem_edges`, `fig2PuzzleSolvable_hasEqualHalvesSolution`,
    `fig2PuzzleUnsolvable_not_hasEqualHalvesSolution`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_13868

/-! ### 1. Figure 1: The Three-Jug Puzzle `(10, 7, 3)` -/

/-- The classic `(10, 7, 3)` three-jug puzzle from Section 1 with
`d = 10` gallons initially in jug `A`. -/
def fig1Puzzle : ThreeJugPuzzle := ⟨10, 7, 3, 10, 10, 0, 0⟩

/-- `fig1Puzzle` satisfies all hypotheses of the Generic Three-Jug Puzzle. -/
theorem fig1Puzzle_isGeneric : fig1Puzzle.IsGeneric := by
  rw [ThreeJugPuzzle.isGeneric_iff, JugQuadruple.isAdmissible_iff, JugQuadruple.isDistribution_iff]
  decide

/-- Helper constructor for vertices in `GridVertex 7 3`. -/
def v73 (i j : ℕ) (hi : i ≤ 7 := by omega) (hj : j ≤ 3 := by omega) : GridVertex 7 3 :=
  GridVertex.mkNat i j hi hj

/-- The 10-vertex (9-pour) directed path depicted in Figure 1. -/
def fig1Path : List (GridVertex 7 3) :=
  [v73 0 0, v73 7 0, v73 4 3, v73 4 0, v73 1 3, v73 1 0, v73 0 1, v73 7 1, v73 5 3, v73 5 0]

/-- `fig1Path` is a simple directed path from `(0, 0)` to `(5, 0)` in `jugGraph fig1Puzzle.quad`. -/
theorem fig1Path_isDirectedPathFromTo :
    (jugGraph fig1Puzzle.quad).IsDirectedPathFromTo fig1Path
      (fig1Puzzle.initCoord fig1Puzzle_isGeneric)
      (fig1Puzzle.targetCoord fig1Puzzle_isGeneric) := by
  change (jugGraph ⟨10, 7, 3, 10⟩).IsDirectedPathFromTo fig1Path (v73 0 0) (v73 5 0)
  rw [Digraph.isDirectedPathFromTo_iff, Digraph.isDirectedPath_iff]
  decide

/-- The minimum number of measurable pours to solve the `(10, 7, 3)` puzzle is `9`, matching the
9-edge directed path of Figure 1. -/
theorem fig1Puzzle_edist_eq_nine :
    (jugGraph fig1Puzzle.quad).edist
      (fig1Puzzle.initCoord fig1Puzzle_isGeneric)
      (fig1Puzzle.targetCoord fig1Puzzle_isGeneric) = 9 := by
  have hsol : (solvePuzzle fig1Puzzle fig1Puzzle_isGeneric).isSome = true := by decide
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hsol
  have hspec := solvePuzzle_eq_some hL
  have hlen : L.length = 10 := by
    have : (solvePuzzle fig1Puzzle fig1Puzzle_isGeneric).map List.length = some 10 := by decide
    simpa [hL] using this
  rw [← hspec.2, hlen]
  rfl

/-- The `(10, 7, 3)` puzzle has an equal-halves solution. -/
theorem fig1Puzzle_hasEqualHalvesSolution : fig1Puzzle.HasEqualHalvesSolution :=
  (hasEqualHalvesSolution_iff_isDirectedPathFromTo fig1Puzzle fig1Puzzle_isGeneric).mpr
    ⟨fig1Path, fig1Path_isDirectedPathFromTo⟩

/-! ### 2. Figure 2: The Model Graph `G_Q` for `Q = (7, 4, 2, 6)` -/

/-- The ordered quadruple `Q = (7, 4, 2, 6)` from Section 2. -/
def fig2Quad : JugQuadruple := ⟨7, 4, 2, 6⟩

/-- `fig2Quad` is admissible. -/
theorem fig2Quad_isAdmissible : fig2Quad.IsAdmissible := by
  rw [JugQuadruple.isAdmissible_iff]
  decide

/-- Helper constructor for vertices in `GridVertex 4 2`. -/
def v42 (i j : ℕ) (hi : i ≤ 4 := by omega) (hj : j ≤ 2 := by omega) : GridVertex 4 2 :=
  GridVertex.mkNat i j hi hj

/-- The exact list of 60 directed edges depicted in Figure 2 for
`Q = (7, 4, 2, 6)`. -/
def fig2Edges : List (GridVertex 4 2 × GridVertex 4 2) :=
  [ (v42 0 0, v42 0 2), (v42 0 2, v42 0 0),
    (v42 0 0, v42 4 0), (v42 4 0, v42 0 0),
    (v42 0 1, v42 0 0),
    (v42 0 1, v42 0 2),
    (v42 0 1, v42 4 1), (v42 4 1, v42 0 1),
    (v42 0 2, v42 4 2), (v42 4 2, v42 0 2),
    (v42 1 0, v42 0 0),
    (v42 1 0, v42 0 1), (v42 0 1, v42 1 0),
    (v42 1 0, v42 4 0),
    (v42 1 0, v42 1 2), (v42 1 2, v42 1 0),
    (v42 1 1, v42 0 1),
    (v42 1 1, v42 0 2),
    (v42 1 1, v42 1 0),
    (v42 1 1, v42 1 2),
    (v42 1 1, v42 2 0),
    (v42 1 1, v42 4 1),
    (v42 1 2, v42 0 2),
    (v42 1 2, v42 4 2),
    (v42 2 0, v42 0 0),
    (v42 2 0, v42 0 2), (v42 0 2, v42 2 0),
    (v42 2 0, v42 4 0),
    (v42 2 0, v42 2 2), (v42 2 2, v42 2 0),
    (v42 2 1, v42 0 1),
    (v42 2 1, v42 1 2),
    (v42 2 1, v42 2 0),
    (v42 2 1, v42 2 2),
    (v42 2 1, v42 3 0),
    (v42 2 1, v42 4 1),
    (v42 2 2, v42 0 2),
    (v42 2 2, v42 4 2),
    (v42 3 0, v42 0 0),
    (v42 3 0, v42 1 2), (v42 1 2, v42 3 0),
    (v42 3 0, v42 4 0),
    (v42 3 0, v42 3 2), (v42 3 2, v42 3 0),
    (v42 3 1, v42 0 1),
    (v42 3 1, v42 2 2),
    (v42 3 1, v42 3 0),
    (v42 3 1, v42 3 2),
    (v42 3 1, v42 4 0),
    (v42 3 1, v42 4 1),
    (v42 3 2, v42 0 2),
    (v42 3 2, v42 4 2),
    (v42 4 0, v42 2 2), (v42 2 2, v42 4 0),
    (v42 4 0, v42 4 2), (v42 4 2, v42 4 0),
    (v42 4 1, v42 3 2), (v42 3 2, v42 4 1),
    (v42 4 1, v42 4 0),
    (v42 4 1, v42 4 2) ]

/-- `fig2Edges` has no duplicate edges. -/
theorem fig2Edges_nodup : fig2Edges.Nodup := by decide

/-- `fig2Edges` contains `60` directed edges. -/
theorem fig2Edges_length : fig2Edges.length = 60 := by decide

/-- The directed edge relation of `jugGraph fig2Quad` coincides identically with `fig2Edges`. -/
theorem fig2_jugGraph_adj_iff_mem_edges (u v : GridVertex 4 2) :
    (jugGraph fig2Quad).Adj u v ↔ (u, v) ∈ fig2Edges := by
  change (jugGraph ⟨7, 4, 2, 6⟩).Adj u v ↔ (u, v) ∈ fig2Edges
  revert u v
  decide

/-- Generic puzzle with capacities `(7, 4, 2)` and initial distribution `(5, 0, 1)` (`(0, 1)` in
Figure 2), which is solvable in 4 pours via `(0,1) → (4,1) → (3,2) → (1,2) → (3,0)`. -/
def fig2PuzzleSolvable : ThreeJugPuzzle := ⟨7, 4, 2, 6, 5, 0, 1⟩

/-- `fig2PuzzleSolvable` is a valid generic three-jug puzzle. -/
theorem fig2PuzzleSolvable_isGeneric : fig2PuzzleSolvable.IsGeneric := by
  rw [ThreeJugPuzzle.isGeneric_iff, JugQuadruple.isAdmissible_iff, JugQuadruple.isDistribution_iff]
  decide

/-- `fig2PuzzleSolvable` has an equal-halves solution. -/
theorem fig2PuzzleSolvable_hasEqualHalvesSolution :
    fig2PuzzleSolvable.HasEqualHalvesSolution := by
  rw [← solvePuzzle_isSome_iff fig2PuzzleSolvable fig2PuzzleSolvable_isGeneric]
  decide

/-- Generic puzzle with capacities `(7, 4, 2)` and initial distribution `(6, 0, 0)` (`(0, 0)` in
Figure 2), from which `(3, 0)` is unreachable. -/
def fig2PuzzleUnsolvable : ThreeJugPuzzle := ⟨7, 4, 2, 6, 6, 0, 0⟩

/-- `fig2PuzzleUnsolvable` is a valid generic three-jug puzzle. -/
theorem fig2PuzzleUnsolvable_isGeneric : fig2PuzzleUnsolvable.IsGeneric := by
  rw [ThreeJugPuzzle.isGeneric_iff, JugQuadruple.isAdmissible_iff,
    JugQuadruple.isDistribution_iff]
  decide

/-- `fig2PuzzleUnsolvable` has no equal-halves solution. -/
theorem fig2PuzzleUnsolvable_not_hasEqualHalvesSolution :
    ¬ fig2PuzzleUnsolvable.HasEqualHalvesSolution := by
  rw [← solvePuzzle_eq_none_iff fig2PuzzleUnsolvable fig2PuzzleUnsolvable_isGeneric]
  decide

/-! ### 3. Unsolvable Standard Instance `(12, 8, 4, 10)` -/

/-- A generic three-jug puzzle with capacities `(12, 8, 4)` and `d = 10` gallons initially in jug
`A`, which has no solution because all capacities and the initial volume are even while `d / 2 = 5`
is odd. -/
def unsolvablePuzzle : ThreeJugPuzzle := ⟨12, 8, 4, 10, 10, 0, 0⟩

/-- `unsolvablePuzzle` satisfies all conditions of the Generic Three-Jug Puzzle. -/
theorem unsolvablePuzzle_isGeneric : unsolvablePuzzle.IsGeneric := by
  rw [ThreeJugPuzzle.isGeneric_iff, JugQuadruple.isAdmissible_iff,
    JugQuadruple.isDistribution_iff]
  decide

private lemma even_of_reachable_unsolvable {w : JugVolumes}
    (hreach : Relation.ReflTransGen (IsMeasurablePour unsolvablePuzzle.quad)
      unsolvablePuzzle.initVols w) :
    w.volA % 2 = 0 ∧ w.volB % 2 = 0 ∧ w.volC % 2 = 0 := by
  induction hreach with
  | refl => decide
  | tail _ hpour ih =>
    obtain ⟨ha, hb, hc⟩ := ih
    obtain ⟨_, X, Y, _, _, _, rfl⟩ := hpour
    cases X <;> cases Y <;>
      simp only [pourStep_def, unsolvablePuzzle, ThreeJugPuzzle.quad_def] <;> omega

/-- `unsolvablePuzzle` has no equal-halves solution. -/
theorem unsolvablePuzzle_not_hasEqualHalvesSolution :
    ¬ unsolvablePuzzle.HasEqualHalvesSolution := by
  rintro ⟨w, hreach, hhalf⟩
  obtain ⟨ha, hb, hc⟩ := even_of_reachable_unsolvable hreach
  dsimp only [unsolvablePuzzle] at hhalf
  rcases hhalf with h | h | h <;> omega

end Papers.arxiv_2308_13868
