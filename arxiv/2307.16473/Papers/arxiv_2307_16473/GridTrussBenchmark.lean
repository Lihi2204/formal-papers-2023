module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makoto Ohsaki, Saku Aoyagi, Kazuki Hayashi,
   "Multiobjective optimization approach to shape and topology optimization of plane trusses
   with various aspect ratios", arXiv:2307.16473, https://arxiv.org/abs/2307.16473v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16473.ForceDensity

import Mathlib.Tactic.Ring

/-!
# Rectangular Grid Truss Ground Structure and `3 × 2` Benchmark

This module formalizes the general `nx × ny` rectangular grid truss ground structure and the
`3 × 2` benchmark cantilever ground structure (12 nodes, 29 members, crossing diagonals unconnected
at their centers, distinct endpoints, groundedness, and positive definiteness of `Q_free`) from
Section 4 of `FDM.tex` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_16473.GridFreeNode`, `Papers.arxiv_2307_16473.GridFixNode`,
  `Papers.arxiv_2307_16473.gridNodeCol`, `Papers.arxiv_2307_16473.gridNodeRow`,
  `Papers.arxiv_2307_16473.gridNodeFromColRow`, `Papers.arxiv_2307_16473.gridNodeEquiv`,
  `Papers.arxiv_2307_16473.card_gridNodes`, `Papers.arxiv_2307_16473.card_grid32_nodes`:
  partition of the `(nx + 1) * (ny + 1)` grid nodes into `nx * (ny + 1)` free nodes in columns
  `1, ..., nx` and `ny + 1` fixed support nodes along column `0`.
- `Papers.arxiv_2307_16473.GridMember`, `Papers.arxiv_2307_16473.gridMemberEquiv`,
  `Papers.arxiv_2307_16473.instFintypeGridMember`,
  `Papers.arxiv_2307_16473.card_gridMembers`, `Papers.arxiv_2307_16473.card_grid32_members`:
  horizontal, vertical, and unconnected crossing diagonal members totaling
  `4 * nx * ny + nx + ny` members (`29` for `3 × 2`).
- `Papers.arxiv_2307_16473.gridStartNode`, `Papers.arxiv_2307_16473.gridEndNode`,
  `Papers.arxiv_2307_16473.gridTruss`, `Papers.arxiv_2307_16473.gridX`,
  `Papers.arxiv_2307_16473.gridY`, `Papers.arxiv_2307_16473.hasDistinctEndpoints_gridTruss`,
  `Papers.arxiv_2307_16473.isPhysical_gridTruss`,
  `Papers.arxiv_2307_16473.isGrounded_gridTruss`,
  `Papers.arxiv_2307_16473.posDef_Q_free_gridTruss`,
  `Papers.arxiv_2307_16473.isUnit_Q_free_gridTruss`:
  directed grid truss topology, uniform nodal coordinates, endpoint distinctness, physicality,
  groundedness along horizontal paths to the left support column, and positive definiteness and
  invertibility of `Q_free`.
- `Papers.arxiv_2307_16473.gridTruss32`, `Papers.arxiv_2307_16473.grid32LoadedNode`,
  `Papers.arxiv_2307_16473.grid32UnitDownLoad`,
  `Papers.arxiv_2307_16473.gridTruss32_benchmark_summary`:
  the `3 × 2` ground structure benchmark with bottom-right loaded tip node and unit downward load.

## Source correspondence

Formalizes the `3 × 2` 12-node, 29-member rectangular grid truss ground structure and its
generalization to `nx × ny` bays in Section 4 (`model32`) of
`FDM.tex` (`arXiv:2307.16473`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_16473

/-! ### 1. Grid Node Types and Grid Equivalence -/

section GridNodes

/-- Free node index `(j, k)` of an `nx × ny` rectangular grid truss, representing column `j + 1`
(`1 ≤ j + 1 ≤ nx`) and row `k` (`0 ≤ k ≤ ny`). -/
abbrev GridFreeNode (nx ny : ℕ) := Fin nx × Fin (ny + 1)

/-- Fixed left-support node index `k` along column `0` (`0 ≤ k ≤ ny`) of an `nx × ny`
rectangular grid truss. -/
abbrev GridFixNode (ny : ℕ) := Fin (ny + 1)

/-- Column index in `Fin (nx + 1)` of a node in `GridFreeNode nx ny ⊕ GridFixNode ny`, mapping
free nodes `(j, k)` to `j.succ` and fixed support nodes `k` to `0`. -/
def gridNodeCol {nx ny : ℕ} : GridFreeNode nx ny ⊕ GridFixNode ny → Fin (nx + 1)
  | Sum.inl (j, _) => j.succ
  | Sum.inr _ => 0

/-- Definitional equation for `gridNodeCol`. -/
theorem gridNodeCol_def {nx ny : ℕ} (v : GridFreeNode nx ny ⊕ GridFixNode ny) :
    gridNodeCol v = match v with
      | Sum.inl (j, _) => j.succ
      | Sum.inr _ => 0 := rfl

/-- Column index of a free grid node `Sum.inl (j, k)`. -/
@[simp, grind =]
theorem gridNodeCol_inl {nx ny : ℕ} (j : Fin nx) (k : Fin (ny + 1)) :
    gridNodeCol (Sum.inl (j, k) : GridFreeNode nx ny ⊕ GridFixNode ny) = j.succ := rfl

/-- Column index of a fixed support node `Sum.inr k`. -/
@[simp, grind =]
theorem gridNodeCol_inr {nx ny : ℕ} (k : Fin (ny + 1)) :
    gridNodeCol (Sum.inr k : GridFreeNode nx ny ⊕ GridFixNode ny) = 0 := rfl

/-- Row index in `Fin (ny + 1)` of a node in `GridFreeNode nx ny ⊕ GridFixNode ny`. -/
def gridNodeRow {nx ny : ℕ} : GridFreeNode nx ny ⊕ GridFixNode ny → Fin (ny + 1)
  | Sum.inl (_, k) => k
  | Sum.inr k => k

/-- Definitional equation for `gridNodeRow`. -/
theorem gridNodeRow_def {nx ny : ℕ} (v : GridFreeNode nx ny ⊕ GridFixNode ny) :
    gridNodeRow v = match v with
      | Sum.inl (_, k) => k
      | Sum.inr k => k := rfl

/-- Row index of a free grid node `Sum.inl (j, k)`. -/
@[simp, grind =]
theorem gridNodeRow_inl {nx ny : ℕ} (j : Fin nx) (k : Fin (ny + 1)) :
    gridNodeRow (Sum.inl (j, k) : GridFreeNode nx ny ⊕ GridFixNode ny) = k := rfl

/-- Row index of a fixed support node `Sum.inr k`. -/
@[simp, grind =]
theorem gridNodeRow_inr {nx ny : ℕ} (k : Fin (ny + 1)) :
    gridNodeRow (Sum.inr k : GridFreeNode nx ny ⊕ GridFixNode ny) = k := rfl

/-- Construct a node in `GridFreeNode nx ny ⊕ GridFixNode ny` from a column-row pair `(c, k)` via
`Fin.cases` on the column coordinate `c`. -/
def gridNodeFromColRow {nx ny : ℕ} :
    Fin (nx + 1) × Fin (ny + 1) → GridFreeNode nx ny ⊕ GridFixNode ny
  | (c, k) =>
    Fin.cases (motive := fun _ ↦ GridFreeNode nx ny ⊕ GridFixNode ny)
      (Sum.inr k) (fun j ↦ Sum.inl (j, k)) c

/-- Definitional equation for `gridNodeFromColRow`. -/
theorem gridNodeFromColRow_def {nx ny : ℕ} (c : Fin (nx + 1)) (k : Fin (ny + 1)) :
    gridNodeFromColRow (c, k) =
      Fin.cases (motive := fun _ ↦ GridFreeNode nx ny ⊕ GridFixNode ny)
        (Sum.inr k) (fun j ↦ Sum.inl (j, k)) c := rfl

/-- Evaluating `gridNodeFromColRow` at column `0` yields the fixed support node `Sum.inr k`. -/
@[simp, grind =]
theorem gridNodeFromColRow_zero {nx ny : ℕ} (k : Fin (ny + 1)) :
    gridNodeFromColRow (nx := nx) (0, k) = Sum.inr k := rfl

/-- Evaluating `gridNodeFromColRow` at column `j.succ` yields the free node `Sum.inl (j, k)`. -/
@[simp, grind =]
theorem gridNodeFromColRow_succ {nx ny : ℕ} (j : Fin nx) (k : Fin (ny + 1)) :
    gridNodeFromColRow (j.succ, k) = Sum.inl (j, k) := rfl

/-- Extracting the column index of `gridNodeFromColRow p` recovers `p.1`. -/
@[simp, grind =]
theorem gridNodeCol_gridNodeFromColRow {nx ny : ℕ} (p : Fin (nx + 1) × Fin (ny + 1)) :
    gridNodeCol (gridNodeFromColRow p) = p.1 := by
  rcases p with ⟨c, k⟩
  cases c using Fin.cases <;> rfl

/-- Extracting the row index of `gridNodeFromColRow p` recovers `p.2`. -/
@[simp, grind =]
theorem gridNodeRow_gridNodeFromColRow {nx ny : ℕ} (p : Fin (nx + 1) × Fin (ny + 1)) :
    gridNodeRow (gridNodeFromColRow p) = p.2 := by
  rcases p with ⟨c, k⟩
  cases c using Fin.cases <;> rfl

/-- Reconstructing a grid node from `(gridNodeCol v, gridNodeRow v)` recovers `v`. -/
@[simp, grind =]
theorem gridNodeFromColRow_col_row {nx ny : ℕ} (v : GridFreeNode nx ny ⊕ GridFixNode ny) :
    gridNodeFromColRow (gridNodeCol v, gridNodeRow v) = v := by
  rcases v with ⟨j, k⟩ | k <;> rfl

/-- Equivalence between partitioned grid truss nodes `GridFreeNode nx ny ⊕ GridFixNode ny` and
column-row pairs `Fin (nx + 1) × Fin (ny + 1)`. -/
def gridNodeEquiv (nx ny : ℕ) :
    (GridFreeNode nx ny ⊕ GridFixNode ny) ≃ Fin (nx + 1) × Fin (ny + 1) where
  toFun v := (gridNodeCol v, gridNodeRow v)
  invFun := gridNodeFromColRow
  left_inv := gridNodeFromColRow_col_row
  right_inv p := Prod.ext (gridNodeCol_gridNodeFromColRow p) (gridNodeRow_gridNodeFromColRow p)

/-- Definitional equation for `gridNodeEquiv`. -/
theorem gridNodeEquiv_def (nx ny : ℕ) :
    gridNodeEquiv nx ny =
      { toFun := fun v ↦ (gridNodeCol v, gridNodeRow v)
        invFun := gridNodeFromColRow
        left_inv := gridNodeFromColRow_col_row
        right_inv := fun p ↦
          Prod.ext (gridNodeCol_gridNodeFromColRow p) (gridNodeRow_gridNodeFromColRow p) } := rfl

/-- Forward evaluation of `gridNodeEquiv`. -/
@[simp, grind =]
theorem gridNodeEquiv_apply (nx ny : ℕ) (v : GridFreeNode nx ny ⊕ GridFixNode ny) :
    gridNodeEquiv nx ny v = (gridNodeCol v, gridNodeRow v) := rfl

/-- Inverse evaluation of `gridNodeEquiv`. -/
@[simp, grind =]
theorem gridNodeEquiv_symm_apply (nx ny : ℕ) (p : Fin (nx + 1) × Fin (ny + 1)) :
    (gridNodeEquiv nx ny).symm p = gridNodeFromColRow p := rfl

/-- Total number of nodes `(nx + 1) * (ny + 1)` in an `nx × ny` rectangular grid truss. -/
theorem card_gridNodes (nx ny : ℕ) :
    Fintype.card (GridFreeNode nx ny ⊕ GridFixNode ny) = (nx + 1) * (ny + 1) := by
  rw [Fintype.card_congr (gridNodeEquiv nx ny), Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

/-- The `3 × 2` benchmark grid truss has `12` nodes (`9` free nodes and `3` fixed support nodes). -/
theorem card_grid32_nodes : Fintype.card (GridFreeNode 3 2 ⊕ GridFixNode 2) = 12 := by
  rw [card_gridNodes]

end GridNodes

/-! ### 2. Grid Member Index Type -/

section GridMembers

/-- Member index of an `nx × ny` rectangular grid truss ground structure with horizontal,
vertical, and crossing diagonal members (unconnected at cell centers). -/
inductive GridMember (nx ny : ℕ) : Type
  /-- Horizontal member connecting column `j` to column `j + 1` along row `k`. -/
  | horiz (j : Fin nx) (k : Fin (ny + 1))
  /-- Vertical member connecting row `k` to row `k + 1` along column `j`. -/
  | vert (j : Fin (nx + 1)) (k : Fin ny)
  /-- Upward-sloping diagonal member connecting `(j, k)` to `(j + 1, k + 1)`. -/
  | diagUp (j : Fin nx) (k : Fin ny)
  /-- Downward-sloping diagonal member connecting `(j, k + 1)` to `(j + 1, k)`. -/
  | diagDown (j : Fin nx) (k : Fin ny)
  deriving DecidableEq

/-- Equivalence decomposing `GridMember nx ny` into the disjoint union of horizontal, vertical,
upward-diagonal, and downward-diagonal member index sets. -/
def gridMemberEquiv (nx ny : ℕ) :
    GridMember nx ny ≃
      (Fin nx × Fin (ny + 1)) ⊕ (Fin (nx + 1) × Fin ny) ⊕
        (Fin nx × Fin ny) ⊕ (Fin nx × Fin ny) where
  toFun
    | .horiz j k => Sum.inl (j, k)
    | .vert j k => Sum.inr (Sum.inl (j, k))
    | .diagUp j k => Sum.inr (Sum.inr (Sum.inl (j, k)))
    | .diagDown j k => Sum.inr (Sum.inr (Sum.inr (j, k)))
  invFun
    | Sum.inl (j, k) => .horiz j k
    | Sum.inr (Sum.inl (j, k)) => .vert j k
    | Sum.inr (Sum.inr (Sum.inl (j, k))) => .diagUp j k
    | Sum.inr (Sum.inr (Sum.inr (j, k))) => .diagDown j k
  left_inv e := by cases e <;> rfl
  right_inv x := by rcases x with ⟨j, k⟩ | ⟨j, k⟩ | ⟨j, k⟩ | ⟨j, k⟩ <;> rfl

/-- Evaluation of `gridMemberEquiv` on horizontal members. -/
@[simp, grind =]
theorem gridMemberEquiv_horiz (nx ny : ℕ) (j : Fin nx) (k : Fin (ny + 1)) :
    gridMemberEquiv nx ny (.horiz j k) = Sum.inl (j, k) := rfl

/-- Evaluation of `gridMemberEquiv` on vertical members. -/
@[simp, grind =]
theorem gridMemberEquiv_vert (nx ny : ℕ) (j : Fin (nx + 1)) (k : Fin ny) :
    gridMemberEquiv nx ny (.vert j k) = Sum.inr (Sum.inl (j, k)) := rfl

/-- Evaluation of `gridMemberEquiv` on upward-diagonal members. -/
@[simp, grind =]
theorem gridMemberEquiv_diagUp (nx ny : ℕ) (j : Fin nx) (k : Fin ny) :
    gridMemberEquiv nx ny (.diagUp j k) = Sum.inr (Sum.inr (Sum.inl (j, k))) := rfl

/-- Evaluation of `gridMemberEquiv` on downward-diagonal members. -/
@[simp, grind =]
theorem gridMemberEquiv_diagDown (nx ny : ℕ) (j : Fin nx) (k : Fin ny) :
    gridMemberEquiv nx ny (.diagDown j k) = Sum.inr (Sum.inr (Sum.inr (j, k))) := rfl

/-- Finite enumeration of `GridMember nx ny` induced by `gridMemberEquiv`. -/
instance instFintypeGridMember (nx ny : ℕ) : Fintype (GridMember nx ny) :=
  Fintype.ofEquiv _ (gridMemberEquiv nx ny).symm

/-- Total number of members `4 * nx * ny + nx + ny` in an `nx × ny` rectangular grid truss with
unconnected crossing diagonals. -/
theorem card_gridMembers (nx ny : ℕ) :
    Fintype.card (GridMember nx ny) = 4 * nx * ny + nx + ny := by
  rw [Fintype.card_congr (gridMemberEquiv nx ny)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The `3 × 2` benchmark grid truss has `29` members (`9` horizontal, `8` vertical, `6` upward
diagonals, and `6` downward diagonals). -/
theorem card_grid32_members : Fintype.card (GridMember 3 2) = 29 := by
  rw [card_gridMembers]

end GridMembers

/-! ### 3. Grid Truss Topology, Coordinates, Groundedness, and Positive Definiteness -/

section GridTopology

/-- Starting node of member `e` in the `nx × ny` rectangular grid truss. -/
def gridStartNode (nx ny : ℕ) (e : GridMember nx ny) :
    GridFreeNode nx ny ⊕ GridFixNode ny :=
  match e with
  | .horiz j k => gridNodeFromColRow (j.castSucc, k)
  | .vert j k => gridNodeFromColRow (j, k.castSucc)
  | .diagUp j k => gridNodeFromColRow (j.castSucc, k.castSucc)
  | .diagDown j k => gridNodeFromColRow (j.castSucc, k.succ)

/-- Definitional equation for `gridStartNode`. -/
theorem gridStartNode_def (nx ny : ℕ) (e : GridMember nx ny) :
    gridStartNode nx ny e = match e with
      | .horiz j k => gridNodeFromColRow (j.castSucc, k)
      | .vert j k => gridNodeFromColRow (j, k.castSucc)
      | .diagUp j k => gridNodeFromColRow (j.castSucc, k.castSucc)
      | .diagDown j k => gridNodeFromColRow (j.castSucc, k.succ) := rfl

/-- Starting node of a horizontal member `GridMember.horiz j k`. -/
@[simp, grind =]
theorem gridStartNode_horiz (nx ny : ℕ) (j : Fin nx) (k : Fin (ny + 1)) :
    gridStartNode nx ny (.horiz j k) = gridNodeFromColRow (j.castSucc, k) := rfl

/-- Starting node of a vertical member `GridMember.vert j k`. -/
@[simp, grind =]
theorem gridStartNode_vert (nx ny : ℕ) (j : Fin (nx + 1)) (k : Fin ny) :
    gridStartNode nx ny (.vert j k) = gridNodeFromColRow (j, k.castSucc) := rfl

/-- Starting node of an upward-diagonal member `GridMember.diagUp j k`. -/
@[simp, grind =]
theorem gridStartNode_diagUp (nx ny : ℕ) (j : Fin nx) (k : Fin ny) :
    gridStartNode nx ny (.diagUp j k) = gridNodeFromColRow (j.castSucc, k.castSucc) := rfl

/-- Starting node of a downward-diagonal member `GridMember.diagDown j k`. -/
@[simp, grind =]
theorem gridStartNode_diagDown (nx ny : ℕ) (j : Fin nx) (k : Fin ny) :
    gridStartNode nx ny (.diagDown j k) = gridNodeFromColRow (j.castSucc, k.succ) := rfl

/-- Ending node of member `e` in the `nx × ny` rectangular grid truss. -/
def gridEndNode (nx ny : ℕ) (e : GridMember nx ny) :
    GridFreeNode nx ny ⊕ GridFixNode ny :=
  match e with
  | .horiz j k => gridNodeFromColRow (j.succ, k)
  | .vert j k => gridNodeFromColRow (j, k.succ)
  | .diagUp j k => gridNodeFromColRow (j.succ, k.succ)
  | .diagDown j k => gridNodeFromColRow (j.succ, k.castSucc)

/-- Definitional equation for `gridEndNode`. -/
theorem gridEndNode_def (nx ny : ℕ) (e : GridMember nx ny) :
    gridEndNode nx ny e = match e with
      | .horiz j k => gridNodeFromColRow (j.succ, k)
      | .vert j k => gridNodeFromColRow (j, k.succ)
      | .diagUp j k => gridNodeFromColRow (j.succ, k.succ)
      | .diagDown j k => gridNodeFromColRow (j.succ, k.castSucc) := rfl

/-- Ending node of a horizontal member `GridMember.horiz j k`. -/
@[simp, grind =]
theorem gridEndNode_horiz (nx ny : ℕ) (j : Fin nx) (k : Fin (ny + 1)) :
    gridEndNode nx ny (.horiz j k) = gridNodeFromColRow (j.succ, k) := rfl

/-- Ending node of a vertical member `GridMember.vert j k`. -/
@[simp, grind =]
theorem gridEndNode_vert (nx ny : ℕ) (j : Fin (nx + 1)) (k : Fin ny) :
    gridEndNode nx ny (.vert j k) = gridNodeFromColRow (j, k.succ) := rfl

/-- Ending node of an upward-diagonal member `GridMember.diagUp j k`. -/
@[simp, grind =]
theorem gridEndNode_diagUp (nx ny : ℕ) (j : Fin nx) (k : Fin ny) :
    gridEndNode nx ny (.diagUp j k) = gridNodeFromColRow (j.succ, k.succ) := rfl

/-- Ending node of a downward-diagonal member `GridMember.diagDown j k`. -/
@[simp, grind =]
theorem gridEndNode_diagDown (nx ny : ℕ) (j : Fin nx) (k : Fin ny) :
    gridEndNode nx ny (.diagDown j k) = gridNodeFromColRow (j.succ, k.castSucc) := rfl

/-- Rectangular `nx × ny` grid truss ground structure with left support column `0` fixed,
remaining `(nx + 1) * (ny + 1) - (ny + 1)` nodes free, Young's modulus `E_mod`, and reference
stress `σ`. -/
def gridTruss (nx ny : ℕ) (E_mod σ : ℝ) :
    TrussTopology (GridFreeNode nx ny) (GridFixNode ny) (GridMember nx ny) where
  startNode := gridStartNode nx ny
  endNode := gridEndNode nx ny
  youngModulus := E_mod
  refStress := σ

/-- Definitional equation for `gridTruss`. -/
theorem gridTruss_def (nx ny : ℕ) (E_mod σ : ℝ) :
    gridTruss nx ny E_mod σ =
      { startNode := gridStartNode nx ny
        endNode := gridEndNode nx ny
        youngModulus := E_mod
        refStress := σ } := rfl

/-- Starting-node map of `gridTruss nx ny E_mod σ`. -/
@[simp, grind =]
theorem gridTruss_startNode (nx ny : ℕ) (E_mod σ : ℝ) :
    (gridTruss nx ny E_mod σ).startNode = gridStartNode nx ny := rfl

/-- Ending-node map of `gridTruss nx ny E_mod σ`. -/
@[simp, grind =]
theorem gridTruss_endNode (nx ny : ℕ) (E_mod σ : ℝ) :
    (gridTruss nx ny E_mod σ).endNode = gridEndNode nx ny := rfl

/-- Young's modulus of `gridTruss nx ny E_mod σ`. -/
@[simp, grind =]
theorem gridTruss_youngModulus (nx ny : ℕ) (E_mod σ : ℝ) :
    (gridTruss nx ny E_mod σ).youngModulus = E_mod := rfl

/-- Reference stress level of `gridTruss nx ny E_mod σ`. -/
@[simp, grind =]
theorem gridTruss_refStress (nx ny : ℕ) (E_mod σ : ℝ) :
    (gridTruss nx ny E_mod σ).refStress = σ := rfl

/-- Horizontal `x`-coordinate of node `v` in an `nx × ny` grid truss of total width `W`. -/
noncomputable def gridX (nx ny : ℕ) (W : ℝ) (v : GridFreeNode nx ny ⊕ GridFixNode ny) : ℝ :=
  ((gridNodeCol v : ℕ) : ℝ) * W / (nx : ℝ)

/-- Definitional equation for `gridX`. -/
theorem gridX_def (nx ny : ℕ) (W : ℝ) (v : GridFreeNode nx ny ⊕ GridFixNode ny) :
    gridX nx ny W v = ((gridNodeCol v : ℕ) : ℝ) * W / (nx : ℝ) := rfl

/-- Evaluation of the nodal `x`-coordinate `gridX nx ny W v`. -/
@[simp, grind =]
theorem gridX_apply (nx ny : ℕ) (W : ℝ) (v : GridFreeNode nx ny ⊕ GridFixNode ny) :
    gridX nx ny W v = ((gridNodeCol v : ℕ) : ℝ) * W / (nx : ℝ) := rfl

/-- Vertical `y`-coordinate of node `v` in an `nx × ny` grid truss of total height `H`. -/
noncomputable def gridY (nx ny : ℕ) (H : ℝ) (v : GridFreeNode nx ny ⊕ GridFixNode ny) : ℝ :=
  ((gridNodeRow v : ℕ) : ℝ) * H / (ny : ℝ)

/-- Definitional equation for `gridY`. -/
theorem gridY_def (nx ny : ℕ) (H : ℝ) (v : GridFreeNode nx ny ⊕ GridFixNode ny) :
    gridY nx ny H v = ((gridNodeRow v : ℕ) : ℝ) * H / (ny : ℝ) := rfl

/-- Evaluation of the nodal `y`-coordinate `gridY nx ny H v`. -/
@[simp, grind =]
theorem gridY_apply (nx ny : ℕ) (H : ℝ) (v : GridFreeNode nx ny ⊕ GridFixNode ny) :
    gridY nx ny H v = ((gridNodeRow v : ℕ) : ℝ) * H / (ny : ℝ) := rfl

private lemma ne_of_gridNodeCol_ne {nx ny : ℕ} {u v : GridFreeNode nx ny ⊕ GridFixNode ny}
    (h : (gridNodeCol u : ℕ) ≠ (gridNodeCol v : ℕ)) : u ≠ v :=
  fun huv ↦ h (congrArg (fun x ↦ (gridNodeCol x : ℕ)) huv)

private lemma ne_of_gridNodeRow_ne {nx ny : ℕ} {u v : GridFreeNode nx ny ⊕ GridFixNode ny}
    (h : (gridNodeRow u : ℕ) ≠ (gridNodeRow v : ℕ)) : u ≠ v :=
  fun huv ↦ h (congrArg (fun x ↦ (gridNodeRow x : ℕ)) huv)

/-- Every member of `gridTruss nx ny E_mod σ` connects two distinct grid nodes. -/
theorem hasDistinctEndpoints_gridTruss (nx ny : ℕ) (E_mod σ : ℝ) :
    (gridTruss nx ny E_mod σ).HasDistinctEndpoints := by
  rw [TrussTopology.hasDistinctEndpoints_iff]
  intro e
  cases e with
  | horiz j k => exact ne_of_gridNodeCol_ne (by simp)
  | vert j k => exact ne_of_gridNodeRow_ne (by simp)
  | diagUp j k => exact ne_of_gridNodeCol_ne (by simp)
  | diagDown j k => exact ne_of_gridNodeCol_ne (by simp)

/-- Crossing diagonal members `diagUp j k` and `diagDown j k` in cell `(j, k)` share no
endpoints (they are unconnected at the cell center). -/
theorem crossingDiagonals_disjoint_endpoints (nx ny : ℕ) (j : Fin nx) (k : Fin ny) :
    gridStartNode nx ny (.diagUp j k) ≠ gridStartNode nx ny (.diagDown j k) ∧
      gridStartNode nx ny (.diagUp j k) ≠ gridEndNode nx ny (.diagDown j k) ∧
      gridEndNode nx ny (.diagUp j k) ≠ gridStartNode nx ny (.diagDown j k) ∧
      gridEndNode nx ny (.diagUp j k) ≠ gridEndNode nx ny (.diagDown j k) :=
  ⟨ne_of_gridNodeRow_ne (by simp), ne_of_gridNodeCol_ne (by simp),
    ne_of_gridNodeCol_ne (by simp), ne_of_gridNodeRow_ne (by simp)⟩

/-- When `0 < E_mod` and `0 < σ`, `gridTruss nx ny E_mod σ` has physical material parameters. -/
theorem isPhysical_gridTruss (nx ny : ℕ) {E_mod σ : ℝ} (hE : 0 < E_mod) (hσ : 0 < σ) :
    (gridTruss nx ny E_mod σ).IsPhysical := by
  rw [TrussTopology.isPhysical_iff]
  exact ⟨hE, hσ⟩

/-- When every member carries strictly positive force density `0 < q e`, every free node of
`gridTruss nx ny E_mod σ` reaches the left support column along horizontal members, so
`gridTruss nx ny E_mod σ` is grounded. -/
theorem isGrounded_gridTruss (nx ny : ℕ) (E_mod σ : ℝ) {q : GridMember nx ny → ℝ}
    (hq : ∀ e, 0 < q e) :
    IsGrounded (gridTruss nx ny E_mod σ) q := by
  rw [isGrounded_iff]
  set T := gridTruss nx ny E_mod σ
  have hreach : ∀ (c : ℕ) (hc : c < nx) (k : Fin (ny + 1)),
      (activeMemberGraph T q).Reachable (Sum.inl (⟨c, hc⟩, k)) (Sum.inr k) := by
    intro c
    induction c with
    | zero =>
      intro hc k
      refine SimpleGraph.Adj.reachable ?_
      rw [activeMemberGraph_adj]
      refine ⟨Sum.inl_ne_inr, .horiz ⟨0, hc⟩ k, hq _, Or.inr ⟨?_, ?_⟩⟩
      · rw [gridTruss_startNode, gridStartNode_horiz]
        exact gridNodeFromColRow_zero k
      · rw [gridTruss_endNode, gridEndNode_horiz, gridNodeFromColRow_succ]
    | succ c ih =>
      intro hc k
      have hc' : c < nx := Nat.lt_of_succ_lt hc
      have hadj : (activeMemberGraph T q).Adj
          (Sum.inl (⟨c + 1, hc⟩, k)) (Sum.inl (⟨c, hc'⟩, k)) := by
        rw [activeMemberGraph_adj]
        refine ⟨ne_of_gridNodeCol_ne (by simp), .horiz ⟨c + 1, hc⟩ k, hq _, Or.inr ⟨?_, ?_⟩⟩
        · have hcs : (⟨c + 1, hc⟩ : Fin nx).castSucc = (⟨c, hc'⟩ : Fin nx).succ := rfl
          rw [gridTruss_startNode, gridStartNode_horiz, hcs, gridNodeFromColRow_succ]
        · rw [gridTruss_endNode, gridEndNode_horiz, gridNodeFromColRow_succ]
      exact hadj.reachable.trans (ih hc' k)
  rintro ⟨⟨c, hc⟩, k⟩
  exact ⟨k, hreach c hc k⟩

/-- When every member carries strictly positive force density `0 < q e`, the free-node force
density matrix `Q_free (gridTruss nx ny E_mod σ) q` is positive definite. -/
theorem posDef_Q_free_gridTruss (nx ny : ℕ) (E_mod σ : ℝ) {q : GridMember nx ny → ℝ}
    (hq : ∀ e, 0 < q e) :
    (Q_free (gridTruss nx ny E_mod σ) q).PosDef :=
  posDef_Q_free_of_isGrounded (fun e ↦ (hq e).le) (isGrounded_gridTruss nx ny E_mod σ hq)

/-- When every member carries strictly positive force density `0 < q e`, the free-node force
density matrix `Q_free (gridTruss nx ny E_mod σ) q` is invertible. -/
theorem isUnit_Q_free_gridTruss (nx ny : ℕ) (E_mod σ : ℝ) {q : GridMember nx ny → ℝ}
    (hq : ∀ e, 0 < q e) :
    IsUnit (Q_free (gridTruss nx ny E_mod σ) q) :=
  isUnit_Q_free_of_isGrounded (fun e ↦ (hq e).le) (isGrounded_gridTruss nx ny E_mod σ hq)

end GridTopology

/-! ### 4. `3 × 2` Ground Structure Benchmark -/

section Benchmark32

/-- Benchmark `3 × 2` rectangular grid truss ground structure with `E = 1` and `σ = 1`. -/
abbrev gridTruss32 : TrussTopology (GridFreeNode 3 2) (GridFixNode 2) (GridMember 3 2) :=
  gridTruss 3 2 1 1

/-- Bottom-right tip node (`x = W, y = 0`, column `3`, row `0`, 10th node in 1-based column-major
numbering) of the `3 × 2` grid truss benchmark. -/
def grid32LoadedNode : GridFreeNode 3 2 := (⟨2, by omega⟩, ⟨0, by omega⟩)

/-- Definitional equation for `grid32LoadedNode`. -/
theorem grid32LoadedNode_def : grid32LoadedNode = (⟨2, by omega⟩, ⟨0, by omega⟩) := rfl

/-- Column offset of `grid32LoadedNode` among the free columns `0, 1, 2`. -/
@[simp, grind =]
theorem grid32LoadedNode_fst : grid32LoadedNode.1 = ⟨2, by omega⟩ := rfl

/-- Row index of `grid32LoadedNode`. -/
@[simp, grind =]
theorem grid32LoadedNode_snd : grid32LoadedNode.2 = ⟨0, by omega⟩ := rfl

/-- Column index in `Fin 4` of `Sum.inl grid32LoadedNode`. -/
@[simp, grind =]
theorem gridNodeCol_inl_grid32LoadedNode :
    gridNodeCol (nx := 3) (ny := 2) (Sum.inl grid32LoadedNode) = ⟨3, by omega⟩ := rfl

/-- Row index in `Fin 3` of `Sum.inl grid32LoadedNode`. -/
@[simp, grind =]
theorem gridNodeRow_inl_grid32LoadedNode :
    gridNodeRow (nx := 3) (ny := 2) (Sum.inl grid32LoadedNode) = ⟨0, by omega⟩ := rfl

/-- Horizontal coordinate of `grid32LoadedNode` in a `3 × 2` grid truss of width `W`. -/
theorem gridX_grid32LoadedNode (W : ℝ) :
    gridX 3 2 W (Sum.inl grid32LoadedNode) = W := by
  simp

/-- Vertical coordinate of `grid32LoadedNode` in a `3 × 2` grid truss of height `H`. -/
theorem gridY_grid32LoadedNode (H : ℝ) :
    gridY 3 2 H (Sum.inl grid32LoadedNode) = 0 := by
  simp

/-- Vertical nodal load vector applying a unit downward load `-1` at `grid32LoadedNode` and `0`
elsewhere. -/
def grid32UnitDownLoad (v : GridFreeNode 3 2 ⊕ GridFixNode 2) : ℝ :=
  if v = Sum.inl grid32LoadedNode then -1 else 0

/-- Definitional equation for `grid32UnitDownLoad`. -/
theorem grid32UnitDownLoad_def (v : GridFreeNode 3 2 ⊕ GridFixNode 2) :
    grid32UnitDownLoad v = if v = Sum.inl grid32LoadedNode then -1 else 0 := rfl

/-- Entrywise evaluation of `grid32UnitDownLoad`. -/
@[simp, grind =]
theorem grid32UnitDownLoad_apply (v : GridFreeNode 3 2 ⊕ GridFixNode 2) :
    grid32UnitDownLoad v = if v = Sum.inl grid32LoadedNode then -1 else 0 := rfl

/-- Value of `grid32UnitDownLoad` at the loaded bottom-right tip node. -/
theorem grid32UnitDownLoad_loaded :
    grid32UnitDownLoad (Sum.inl grid32LoadedNode) = -1 := by
  simp

/-- Value of `grid32UnitDownLoad` away from the loaded bottom-right tip node. -/
theorem grid32UnitDownLoad_of_ne {v : GridFreeNode 3 2 ⊕ GridFixNode 2}
    (hv : v ≠ Sum.inl grid32LoadedNode) :
    grid32UnitDownLoad v = 0 := by
  simp [hv]

/-- Summary theorem for the `3 × 2` rectangular grid truss ground structure benchmark: physicality,
distinct member endpoints, `12` nodes, `29` members, groundedness and positive definiteness of
`Q_free` under unit force densities, and tip coordinates `(W, 0)` at `grid32LoadedNode`. -/
theorem gridTruss32_benchmark_summary (W H : ℝ) :
    gridTruss32.IsPhysical ∧
      gridTruss32.HasDistinctEndpoints ∧
      Fintype.card (GridFreeNode 3 2 ⊕ GridFixNode 2) = 12 ∧
      Fintype.card (GridMember 3 2) = 29 ∧
      IsGrounded gridTruss32 (fun _ ↦ (1 : ℝ)) ∧
      (Q_free gridTruss32 (fun _ ↦ (1 : ℝ))).PosDef ∧
      gridX 3 2 W (Sum.inl grid32LoadedNode) = W ∧
      gridY 3 2 H (Sum.inl grid32LoadedNode) = 0 :=
  ⟨isPhysical_gridTruss 3 2 zero_lt_one zero_lt_one,
    hasDistinctEndpoints_gridTruss 3 2 1 1,
    card_grid32_nodes,
    card_grid32_members,
    isGrounded_gridTruss 3 2 1 1 (fun _ ↦ zero_lt_one),
    posDef_Q_free_gridTruss 3 2 1 1 (fun _ ↦ zero_lt_one),
    gridX_grid32LoadedNode W,
    gridY_grid32LoadedNode H⟩

end Benchmark32

end Papers.arxiv_2307_16473
