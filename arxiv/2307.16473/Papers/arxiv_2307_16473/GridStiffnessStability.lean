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

public import Papers.arxiv_2307_16473.GridTrussBenchmark
public import Papers.arxiv_2307_16473.StiffnessMatrix

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kinematic Stability, Stiffness Positive Definiteness, and Static Indeterminacy of Grid Trusses

Connects the rectangular `nx × ny` and `3 × 2` benchmark grid truss ground structures from
`Papers.arxiv_2307_16473.GridTrussBenchmark` to the three-way partition and 2D linear-elastic
stiffness framework of `Papers.arxiv_2307_16473.StiffnessMatrix`.

## Main declarations

- `Papers.arxiv_2307_16473.gridLoadedTip`,
  `Papers.arxiv_2307_16473.GridFreeUnloadedNode`,
  `Papers.arxiv_2307_16473.gridThreeWayNodeEquiv`,
  `Papers.arxiv_2307_16473.gridThreeWayTruss`,
  `Papers.arxiv_2307_16473.gridThreeWayX`,
  `Papers.arxiv_2307_16473.gridThreeWayY`: three-way node partition of the `nx × ny` rectangular
  grid truss separating unloaded free nodes, the bottom-right loaded tip node `(nx, 0)` (node 10
  for `3 × 2`), and the `ny + 1` fixed left-column supports.
- `Papers.arxiv_2307_16473.memberLength_gridTruss_pos`,
  `Papers.arxiv_2307_16473.injective_compatMatrix_mulVec_gridThreeWayTruss`,
  `Papers.arxiv_2307_16473.posDef_stiffnessMatrix_gridThreeWayTruss`,
  `Papers.arxiv_2307_16473.isUnit_stiffnessMatrix_gridThreeWayTruss`: strict positivity of all
  member lengths, triviality of the compatibility kernel (kinematic stability) proved by columnwise
  induction from the left support column, and positive definiteness and invertibility of the global
  stiffness matrix for all `nx ≥ 1, ny ≥ 1, W > 0, H > 0, E > 0, σ > 0` and nowhere-vanishing
  force densities `q`.
- `Papers.arxiv_2307_16473.gridThreeWayTruss32`,
  `Papers.arxiv_2307_16473.grid32ThreeWayLoad`,
  `Papers.arxiv_2307_16473.posDef_stiffnessMatrix_gridThreeWayTruss32`,
  `Papers.arxiv_2307_16473.not_injective_transpose_compatMatrix_gridThreeWayTruss32`:
  specialization to the `3 × 2` benchmark ground structure (18 kinematic DOFs, 29 members),
  proving both stiffness positive definiteness and static indeterminacy (`18 < 29`).

## Source correspondence

Formalizes the displacement boundary conditions, stiffness matrix well-posedness, and `3 × 2`
benchmark model in Sections 3–4 (`model32`) of `FDM.tex`
(`arXiv:2307.16473`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_16473

open Matrix

/-! ### 1. Three-Way Partition of `nx × ny` Rectangular Grid Trusses -/

section GridThreeWay

/-- Bottom-right tip node `(nx, 0)` (free column `nx - 1`, row `0`) where external load is
applied in the `nx × ny` rectangular grid truss (`1 ≤ nx`). -/
def gridLoadedTip (nx ny : ℕ) (hnx : 1 ≤ nx) : GridFreeNode nx ny :=
  (⟨nx - 1, by omega⟩, ⟨0, by omega⟩)

/-- Definitional equation for `gridLoadedTip`. -/
theorem gridLoadedTip_def (nx ny : ℕ) (hnx : 1 ≤ nx) :
    gridLoadedTip nx ny hnx = (⟨nx - 1, by omega⟩, ⟨0, by omega⟩) := rfl

/-- Free-column offset of `gridLoadedTip`. -/
@[simp, grind =]
theorem gridLoadedTip_fst (nx ny : ℕ) (hnx : 1 ≤ nx) :
    (gridLoadedTip nx ny hnx).1 = ⟨nx - 1, by omega⟩ := rfl

/-- Row index of `gridLoadedTip`. -/
@[simp, grind =]
theorem gridLoadedTip_snd (nx ny : ℕ) (hnx : 1 ≤ nx) :
    (gridLoadedTip nx ny hnx).2 = ⟨0, by omega⟩ := rfl

/-- For `nx = 3` and `ny = 2`, `gridLoadedTip` coincides with `grid32LoadedNode`. -/
theorem gridLoadedTip_three_two :
    gridLoadedTip 3 2 (by omega) = grid32LoadedNode := rfl

/-- Unloaded free nodes of an `nx × ny` rectangular grid truss (`1 ≤ nx`), consisting of all free
nodes other than `gridLoadedTip nx ny hnx`. -/
abbrev GridFreeUnloadedNode (nx ny : ℕ) (hnx : 1 ≤ nx) :=
  { p : GridFreeNode nx ny // p ≠ gridLoadedTip nx ny hnx }

/-- Equivalence identifying the three-way node partition
`GridFreeUnloadedNode nx ny hnx ⊕ (Unit ⊕ GridFixNode ny)` with
`GridFreeNode nx ny ⊕ GridFixNode ny`. -/
def gridThreeWayNodeEquiv (nx ny : ℕ) (hnx : 1 ≤ nx) :
    (GridFreeUnloadedNode nx ny hnx ⊕ (Unit ⊕ GridFixNode ny)) ≃
      (GridFreeNode nx ny ⊕ GridFixNode ny) where
  toFun
    | Sum.inl ⟨p, _⟩ => Sum.inl p
    | Sum.inr (Sum.inl ()) => Sum.inl (gridLoadedTip nx ny hnx)
    | Sum.inr (Sum.inr s) => Sum.inr s
  invFun
    | Sum.inl p =>
      if hp : p = gridLoadedTip nx ny hnx then Sum.inr (Sum.inl ()) else Sum.inl ⟨p, hp⟩
    | Sum.inr s => Sum.inr (Sum.inr s)
  left_inv x := by
    rcases x with ⟨p, hp⟩ | (⟨⟩ | s)
    · simp [hp]
    · simp
    · rfl
  right_inv x := by
    rcases x with p | s
    · by_cases hp : p = gridLoadedTip nx ny hnx <;> simp [hp]
    · rfl

/-- Forward evaluation of `gridThreeWayNodeEquiv` on unloaded free nodes. -/
@[simp, grind =]
theorem gridThreeWayNodeEquiv_inl (nx ny : ℕ) (hnx : 1 ≤ nx)
    (p : GridFreeUnloadedNode nx ny hnx) :
    gridThreeWayNodeEquiv nx ny hnx (Sum.inl p) = Sum.inl p.1 := rfl

/-- Forward evaluation of `gridThreeWayNodeEquiv` on the loaded tip node. -/
@[simp, grind =]
theorem gridThreeWayNodeEquiv_inr_inl (nx ny : ℕ) (hnx : 1 ≤ nx) :
    gridThreeWayNodeEquiv nx ny hnx (Sum.inr (Sum.inl ())) = Sum.inl (gridLoadedTip nx ny hnx) :=
  rfl

/-- Forward evaluation of `gridThreeWayNodeEquiv` on fixed support nodes. -/
@[simp, grind =]
theorem gridThreeWayNodeEquiv_inr_inr (nx ny : ℕ) (hnx : 1 ≤ nx) (s : GridFixNode ny) :
    gridThreeWayNodeEquiv nx ny hnx (Sum.inr (Sum.inr s)) = Sum.inr s := rfl

/-- Inverse evaluation of `gridThreeWayNodeEquiv` on fixed support nodes. -/
@[simp, grind =]
theorem gridThreeWayNodeEquiv_symm_inr (nx ny : ℕ) (hnx : 1 ≤ nx) (s : GridFixNode ny) :
    (gridThreeWayNodeEquiv nx ny hnx).symm (Sum.inr s) = Sum.inr (Sum.inr s) := rfl

/-- Number of unloaded free nodes in an `nx × ny` rectangular grid truss (`1 ≤ nx`). -/
theorem card_gridFreeUnloadedNode (nx ny : ℕ) (hnx : 1 ≤ nx) :
    Fintype.card (GridFreeUnloadedNode nx ny hnx) = nx * (ny + 1) - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

/-- The `3 × 2` benchmark truss has `8` unloaded free nodes, `1` loaded node, and `3` fixed
support nodes. -/
theorem card_grid32FreeUnloadedNode :
    Fintype.card (GridFreeUnloadedNode 3 2 (by omega)) = 8 := by
  rw [card_gridFreeUnloadedNode]

/-- The `3 × 2` benchmark truss has `18` unconstrained planar displacement degrees of freedom. -/
theorem card_grid32KinematicDOF :
    Fintype.card ((GridFreeUnloadedNode 3 2 (by omega) ⊕ Unit) × Fin 2) = 18 := by
  simp only [Fintype.card_prod, Fintype.card_sum, card_grid32FreeUnloadedNode, Fintype.card_unit,
    Fintype.card_fin]

/-- Three-way partitioned `nx × ny` grid truss topology separating unloaded free nodes, the
bottom-right loaded tip node, and the fixed left-column supports. -/
def gridThreeWayTruss (nx ny : ℕ) (hnx : 1 ≤ nx) (E_mod σ : ℝ) :
    TrussTopology (GridFreeUnloadedNode nx ny hnx) (Unit ⊕ GridFixNode ny) (GridMember nx ny) where
  startNode e := (gridThreeWayNodeEquiv nx ny hnx).symm (gridStartNode nx ny e)
  endNode e := (gridThreeWayNodeEquiv nx ny hnx).symm (gridEndNode nx ny e)
  youngModulus := E_mod
  refStress := σ

/-- Definitional equation for `gridThreeWayTruss`. -/
theorem gridThreeWayTruss_def (nx ny : ℕ) (hnx : 1 ≤ nx) (E_mod σ : ℝ) :
    gridThreeWayTruss nx ny hnx E_mod σ =
      { startNode := fun e ↦ (gridThreeWayNodeEquiv nx ny hnx).symm (gridStartNode nx ny e)
        endNode := fun e ↦ (gridThreeWayNodeEquiv nx ny hnx).symm (gridEndNode nx ny e)
        youngModulus := E_mod
        refStress := σ } := rfl

/-- Starting-node map of `gridThreeWayTruss`. -/
@[simp, grind =]
theorem gridThreeWayTruss_startNode (nx ny : ℕ) (hnx : 1 ≤ nx) (E_mod σ : ℝ)
    (e : GridMember nx ny) :
    (gridThreeWayTruss nx ny hnx E_mod σ).startNode e =
      (gridThreeWayNodeEquiv nx ny hnx).symm (gridStartNode nx ny e) := rfl

/-- Ending-node map of `gridThreeWayTruss`. -/
@[simp, grind =]
theorem gridThreeWayTruss_endNode (nx ny : ℕ) (hnx : 1 ≤ nx) (E_mod σ : ℝ)
    (e : GridMember nx ny) :
    (gridThreeWayTruss nx ny hnx E_mod σ).endNode e =
      (gridThreeWayNodeEquiv nx ny hnx).symm (gridEndNode nx ny e) := rfl

/-- Young's modulus of `gridThreeWayTruss`. -/
@[simp, grind =]
theorem gridThreeWayTruss_youngModulus (nx ny : ℕ) (hnx : 1 ≤ nx) (E_mod σ : ℝ) :
    (gridThreeWayTruss nx ny hnx E_mod σ).youngModulus = E_mod := rfl

/-- Reference stress of `gridThreeWayTruss`. -/
@[simp, grind =]
theorem gridThreeWayTruss_refStress (nx ny : ℕ) (hnx : 1 ≤ nx) (E_mod σ : ℝ) :
    (gridThreeWayTruss nx ny hnx E_mod σ).refStress = σ := rfl

/-- Horizontal `x`-coordinate on the three-way partitioned `nx × ny` grid truss. -/
noncomputable def gridThreeWayX (nx ny : ℕ) (hnx : 1 ≤ nx) (W : ℝ)
    (v : GridFreeUnloadedNode nx ny hnx ⊕ (Unit ⊕ GridFixNode ny)) : ℝ :=
  gridX nx ny W (gridThreeWayNodeEquiv nx ny hnx v)

/-- Vertical `y`-coordinate on the three-way partitioned `nx × ny` grid truss. -/
noncomputable def gridThreeWayY (nx ny : ℕ) (hnx : 1 ≤ nx) (H : ℝ)
    (v : GridFreeUnloadedNode nx ny hnx ⊕ (Unit ⊕ GridFixNode ny)) : ℝ :=
  gridY nx ny H (gridThreeWayNodeEquiv nx ny hnx v)

/-- Evaluation of `gridThreeWayX`. -/
@[simp, grind =]
theorem gridThreeWayX_apply (nx ny : ℕ) (hnx : 1 ≤ nx) (W : ℝ)
    (v : GridFreeUnloadedNode nx ny hnx ⊕ (Unit ⊕ GridFixNode ny)) :
    gridThreeWayX nx ny hnx W v = gridX nx ny W (gridThreeWayNodeEquiv nx ny hnx v) := rfl

/-- Evaluation of `gridThreeWayY`. -/
@[simp, grind =]
theorem gridThreeWayY_apply (nx ny : ℕ) (hnx : 1 ≤ nx) (H : ℝ)
    (v : GridFreeUnloadedNode nx ny hnx ⊕ (Unit ⊕ GridFixNode ny)) :
    gridThreeWayY nx ny hnx H v = gridY nx ny H (gridThreeWayNodeEquiv nx ny hnx v) := rfl

/-- `gridThreeWayTruss` has distinct endpoints for all `nx ≥ 1`. -/
theorem hasDistinctEndpoints_gridThreeWayTruss (nx ny : ℕ) (hnx : 1 ≤ nx) (E_mod σ : ℝ) :
    (gridThreeWayTruss nx ny hnx E_mod σ).HasDistinctEndpoints := by
  rw [TrussTopology.hasDistinctEndpoints_iff]
  intro e
  exact (gridThreeWayNodeEquiv nx ny hnx).symm.injective.ne
    (hasDistinctEndpoints_gridTruss nx ny E_mod σ e)

/-- `gridThreeWayTruss` has physical material parameters whenever `0 < E_mod` and `0 < σ`. -/
theorem isPhysical_gridThreeWayTruss (nx ny : ℕ) (hnx : 1 ≤ nx) {E_mod σ : ℝ}
    (hE : 0 < E_mod) (hσ : 0 < σ) :
    (gridThreeWayTruss nx ny hnx E_mod σ).IsPhysical := by
  rw [TrussTopology.isPhysical_iff]
  exact ⟨hE, hσ⟩

end GridThreeWay

/-! ### 2. Member Lengths, Kinematic Stability, and Stiffness Positive Definiteness -/

section Stability

private lemma memberDx_gridX_horiz (nx ny : ℕ) (E_mod σ W : ℝ)
    (j : Fin nx) (k : Fin (ny + 1)) :
    memberDx (gridTruss nx ny E_mod σ) (gridX nx ny W) (.horiz j k) = W / (nx : ℝ) := by
  simp only [memberDx_apply, gridTruss_endNode, gridEndNode_horiz, gridTruss_startNode,
    gridStartNode_horiz, gridX_apply, gridNodeCol_gridNodeFromColRow, Fin.val_succ,
    Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

private lemma memberDy_gridY_horiz (nx ny : ℕ) (E_mod σ H : ℝ)
    (j : Fin nx) (k : Fin (ny + 1)) :
    memberDy (gridTruss nx ny E_mod σ) (gridY nx ny H) (.horiz j k) = 0 := by
  simp only [memberDy_apply, gridTruss_endNode, gridEndNode_horiz, gridTruss_startNode,
    gridStartNode_horiz, gridY_apply, gridNodeRow_gridNodeFromColRow, sub_self]

private lemma memberDx_gridX_vert (nx ny : ℕ) (E_mod σ W : ℝ)
    (j : Fin (nx + 1)) (k : Fin ny) :
    memberDx (gridTruss nx ny E_mod σ) (gridX nx ny W) (.vert j k) = 0 := by
  simp only [memberDx_apply, gridTruss_endNode, gridEndNode_vert, gridTruss_startNode,
    gridStartNode_vert, gridX_apply, gridNodeCol_gridNodeFromColRow, sub_self]

private lemma memberDy_gridY_vert (nx ny : ℕ) (E_mod σ H : ℝ)
    (j : Fin (nx + 1)) (k : Fin ny) :
    memberDy (gridTruss nx ny E_mod σ) (gridY nx ny H) (.vert j k) = H / (ny : ℝ) := by
  simp only [memberDy_apply, gridTruss_endNode, gridEndNode_vert, gridTruss_startNode,
    gridStartNode_vert, gridY_apply, gridNodeRow_gridNodeFromColRow, Fin.val_succ,
    Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

private lemma memberDx_gridX_diagUp (nx ny : ℕ) (E_mod σ W : ℝ) (j : Fin nx) (k : Fin ny) :
    memberDx (gridTruss nx ny E_mod σ) (gridX nx ny W) (.diagUp j k) = W / (nx : ℝ) := by
  simp only [memberDx_apply, gridTruss_endNode, gridEndNode_diagUp, gridTruss_startNode,
    gridStartNode_diagUp, gridX_apply, gridNodeCol_gridNodeFromColRow, Fin.val_succ,
    Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

private lemma memberDy_gridY_diagUp (nx ny : ℕ) (E_mod σ H : ℝ) (j : Fin nx) (k : Fin ny) :
    memberDy (gridTruss nx ny E_mod σ) (gridY nx ny H) (.diagUp j k) = H / (ny : ℝ) := by
  simp only [memberDy_apply, gridTruss_endNode, gridEndNode_diagUp, gridTruss_startNode,
    gridStartNode_diagUp, gridY_apply, gridNodeRow_gridNodeFromColRow, Fin.val_succ,
    Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

private lemma memberDx_gridX_diagDown (nx ny : ℕ) (E_mod σ W : ℝ) (j : Fin nx) (k : Fin ny) :
    memberDx (gridTruss nx ny E_mod σ) (gridX nx ny W) (.diagDown j k) = W / (nx : ℝ) := by
  simp only [memberDx_apply, gridTruss_endNode, gridEndNode_diagDown, gridTruss_startNode,
    gridStartNode_diagDown, gridX_apply, gridNodeCol_gridNodeFromColRow, Fin.val_succ,
    Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

private lemma memberDy_gridY_diagDown (nx ny : ℕ) (E_mod σ H : ℝ) (j : Fin nx) (k : Fin ny) :
    memberDy (gridTruss nx ny E_mod σ) (gridY nx ny H) (.diagDown j k) = -(H / (ny : ℝ)) := by
  simp only [memberDy_apply, gridTruss_endNode, gridEndNode_diagDown, gridTruss_startNode,
    gridStartNode_diagDown, gridY_apply, gridNodeRow_gridNodeFromColRow, Fin.val_castSucc,
    Fin.val_succ, Nat.cast_add, Nat.cast_one]
  ring

private lemma memberDx_gridThreeWayX (nx ny : ℕ) (hnx : 1 ≤ nx) (E_mod σ W : ℝ)
    (e : GridMember nx ny) :
    memberDx (gridThreeWayTruss nx ny hnx E_mod σ) (gridThreeWayX nx ny hnx W) e =
      memberDx (gridTruss nx ny E_mod σ) (gridX nx ny W) e := by
  simp [memberDx_apply]

private lemma memberDy_gridThreeWayY (nx ny : ℕ) (hnx : 1 ≤ nx) (E_mod σ H : ℝ)
    (e : GridMember nx ny) :
    memberDy (gridThreeWayTruss nx ny hnx E_mod σ) (gridThreeWayY nx ny hnx H) e =
      memberDy (gridTruss nx ny E_mod σ) (gridY nx ny H) e := by
  simp [memberDy_apply]

/-- Every member of an `nx × ny` grid truss (`nx ≥ 1, ny ≥ 1, W > 0, H > 0`) has strictly
positive Euclidean length. -/
theorem memberLength_gridTruss_pos {nx ny : ℕ} (hnx : 1 ≤ nx) (hny : 1 ≤ ny)
    (E_mod σ : ℝ) {W H : ℝ} (hW : 0 < W) (hH : 0 < H) (e : GridMember nx ny) :
    0 < memberLength (gridTruss nx ny E_mod σ) (gridX nx ny W) (gridY nx ny H) e := by
  rw [memberLength_apply, Real.sqrt_pos, memberLengthSq_apply]
  have hnx_pos : (0 : ℝ) < nx := Nat.cast_pos.mpr (by omega)
  have hny_pos : (0 : ℝ) < ny := Nat.cast_pos.mpr (by omega)
  cases e with
  | horiz j k => rw [memberDx_gridX_horiz, memberDy_gridY_horiz]; positivity
  | vert j k => rw [memberDx_gridX_vert, memberDy_gridY_vert]; positivity
  | diagUp j k => rw [memberDx_gridX_diagUp, memberDy_gridY_diagUp]; positivity
  | diagDown j k => rw [memberDx_gridX_diagDown, memberDy_gridY_diagDown]; positivity

/-- Every member of `gridThreeWayTruss nx ny hnx E_mod σ` has strictly positive Euclidean length
when `nx ≥ 1, ny ≥ 1, W > 0, H > 0`. -/
theorem memberLength_gridThreeWayTruss_pos {nx ny : ℕ} (hnx : 1 ≤ nx) (hny : 1 ≤ ny)
    (E_mod σ : ℝ) {W H : ℝ} (hW : 0 < W) (hH : 0 < H) (e : GridMember nx ny) :
    0 < memberLength (gridThreeWayTruss nx ny hnx E_mod σ)
      (gridThreeWayX nx ny hnx W) (gridThreeWayY nx ny hnx H) e := by
  have hlen :
      memberLength (gridThreeWayTruss nx ny hnx E_mod σ)
          (gridThreeWayX nx ny hnx W) (gridThreeWayY nx ny hnx H) e =
        memberLength (gridTruss nx ny E_mod σ) (gridX nx ny W) (gridY nx ny H) e := by
    rw [memberLength_apply, memberLength_apply, memberLengthSq_apply, memberLengthSq_apply,
      memberDx_gridThreeWayX, memberDy_gridThreeWayY]
  rw [hlen]
  exact memberLength_gridTruss_pos hnx hny E_mod σ hW hH e

/-- **Kinematic stability of `nx × ny` rectangular grid trusses**: for any `nx ≥ 1`, `ny ≥ 1`,
`W > 0`, `H > 0`, the compatibility matrix `compatMatrix (gridThreeWayTruss nx ny hnx E_mod σ)`
has trivial kernel (`Function.Injective compatMatrix.mulVec`). -/
theorem injective_compatMatrix_mulVec_gridThreeWayTruss {nx ny : ℕ} (hnx : 1 ≤ nx) (hny : 1 ≤ ny)
    (E_mod σ : ℝ) {W H : ℝ} (hW : 0 < W) (hH : 0 < H) :
    Function.Injective (compatMatrix (gridThreeWayTruss nx ny hnx E_mod σ)
      (gridThreeWayX nx ny hnx W) (gridThreeWayY nx ny hnx H)).mulVec := by
  set T3 := gridThreeWayTruss nx ny hnx E_mod σ
  set x3 := gridThreeWayX nx ny hnx W
  set y3 := gridThreeWayY nx ny hnx H
  have hnx_pos : (0 : ℝ) < nx := Nat.cast_pos.mpr (by omega)
  have hny_pos : (0 : ℝ) < ny := Nat.cast_pos.mpr (by omega)
  have hL : ∀ e : GridMember nx ny, 0 < memberLength T3 x3 y3 e :=
    memberLength_gridThreeWayTruss_pos hnx hny E_mod σ hW hH
  intro u₁ u₂ hu12
  set u := u₁ - u₂
  have hu : compatMatrix T3 x3 y3 *ᵥ u = 0 := by
    rw [Matrix.mulVec_sub, hu12, sub_self]
  let dispGrid : Fin (nx + 1) → Fin (ny + 1) → Fin 2 → ℝ := fun c k d ↦
    extendDisp u ((gridThreeWayNodeEquiv nx ny hnx).symm (gridNodeFromColRow (c, k)), d)
  have hcol0 : ∀ (k : Fin (ny + 1)) (d : Fin 2), dispGrid 0 k d = 0 := fun k d ↦ by
    simp [dispGrid]
  have hhoriz : ∀ (j : Fin nx) (k : Fin (ny + 1)),
      dispGrid j.succ k 0 = dispGrid j.castSucc k 0 := fun j k ↦ by
    have hrow := congrFun hu (.horiz j k)
    rw [Pi.zero_apply, compatMatrix_mulVec_apply, memberDirCos_zero, memberDirCos_one,
      memberDx_gridThreeWayX, memberDy_gridThreeWayY, memberDx_gridX_horiz,
      memberDy_gridY_horiz, zero_div, zero_mul, add_zero] at hrow
    have hcos : 0 < (W / (nx : ℝ)) / memberLength T3 x3 y3 (.horiz j k) :=
      div_pos (div_pos hW hnx_pos) (hL (.horiz j k))
    have hsub := (mul_eq_zero.mp hrow).resolve_left hcos.ne'
    exact sub_eq_zero.mp hsub
  have hdiag : ∀ (j : Fin nx) (k : Fin ny),
      dispGrid j.succ k.succ 0 = 0 →
      dispGrid j.castSucc k.castSucc 0 = 0 →
      dispGrid j.castSucc k.castSucc 1 = 0 →
      dispGrid j.succ k.succ 1 = 0 := fun j k hx1 hx0 hy0 ↦ by
    have hsin : 0 < memberDirCos T3 x3 y3 (.diagUp j k) 1 := by
      rw [memberDirCos_one, memberDy_gridThreeWayY, memberDy_gridY_diagUp]
      exact div_pos (div_pos hH hny_pos) (hL (.diagUp j k))
    have hrow := congrFun hu (.diagUp j k)
    rw [Pi.zero_apply, compatMatrix_mulVec_apply] at hrow
    change memberDirCos T3 x3 y3 (.diagUp j k) 0 *
        (dispGrid j.succ k.succ 0 - dispGrid j.castSucc k.castSucc 0) +
      memberDirCos T3 x3 y3 (.diagUp j k) 1 *
        (dispGrid j.succ k.succ 1 - dispGrid j.castSucc k.castSucc 1) = 0 at hrow
    rw [hx1, hx0, hy0, sub_zero, sub_zero, mul_zero, zero_add] at hrow
    exact (mul_eq_zero.mp hrow).resolve_left hsin.ne'
  have hvert : ∀ (j : Fin (nx + 1)) (k : Fin ny),
      dispGrid j k.succ 1 = 0 → dispGrid j k.castSucc 1 = 0 := fun j k hy1 ↦ by
    have hsin : 0 < memberDirCos T3 x3 y3 (.vert j k) 1 := by
      rw [memberDirCos_one, memberDy_gridThreeWayY, memberDy_gridY_vert]
      exact div_pos (div_pos hH hny_pos) (hL (.vert j k))
    have hcos0 : memberDirCos T3 x3 y3 (.vert j k) 0 = 0 := by
      rw [memberDirCos_zero, memberDx_gridThreeWayX, memberDx_gridX_vert, zero_div]
    have hrow := congrFun hu (.vert j k)
    rw [Pi.zero_apply, compatMatrix_mulVec_apply, hcos0, zero_mul, zero_add] at hrow
    change memberDirCos T3 x3 y3 (.vert j k) 1 *
        (dispGrid j k.succ 1 - dispGrid j k.castSucc 1) = 0 at hrow
    have hsub := (mul_eq_zero.mp hrow).resolve_left hsin.ne'
    rw [hy1, zero_sub, neg_eq_zero] at hsub
    exact hsub
  have hgrid : ∀ (c : ℕ) (hc : c ≤ nx) (k : Fin (ny + 1)) (d : Fin 2),
      dispGrid ⟨c, by omega⟩ k d = 0 := by
    intro c
    induction c with
    | zero =>
      intro _ k d
      exact hcol0 k d
    | succ c ih =>
      intro hc k d
      let j : Fin nx := ⟨c, by omega⟩
      have hj_succ : (⟨c + 1, Nat.lt_succ_of_le hc⟩ : Fin (nx + 1)) = j.succ := rfl
      have hj_cast : (⟨c, by omega⟩ : Fin (nx + 1)) = j.castSucc := rfl
      have hx_next : ∀ r : Fin (ny + 1), dispGrid j.succ r 0 = 0 := fun r ↦ by
        rw [hhoriz j r, ← hj_cast]
        exact ih (by omega) r 0
      have hy_succ : ∀ r : Fin ny, dispGrid j.succ r.succ 1 = 0 := fun r ↦ by
        refine hdiag j r (hx_next r.succ) ?_ ?_
        · rw [← hj_cast]
          exact ih (by omega) r.castSucc 0
        · rw [← hj_cast]
          exact ih (by omega) r.castSucc 1
      have hy_zero : dispGrid j.succ 0 1 = 0 := by
        let k0 : Fin ny := ⟨0, by omega⟩
        have hk0 : (0 : Fin (ny + 1)) = k0.castSucc := rfl
        rw [hk0]
        exact hvert j.succ k0 (hy_succ k0)
      rw [hj_succ]
      fin_cases d
      · exact hx_next k
      · cases k using Fin.cases with
        | zero => exact hy_zero
        | succ r => exact hy_succ r
  have hu0 : u = 0 := by
    ext ⟨vk, d⟩
    let p := gridThreeWayNodeEquiv nx ny hnx (kinToNode vk)
    have hp : (gridThreeWayNodeEquiv nx ny hnx).symm
        (gridNodeFromColRow (gridNodeCol p, gridNodeRow p)) = kinToNode vk := by
      rw [gridNodeFromColRow_col_row]
      exact (gridThreeWayNodeEquiv nx ny hnx).symm_apply_apply (kinToNode vk)
    have hval : (extendDisp (V_supp := GridFixNode ny) u) (kinToNode vk, d) = 0 := by
      simpa only [dispGrid, hp] using
        hgrid (gridNodeCol p).1 (Nat.lt_succ_iff.mp (gridNodeCol p).2) (gridNodeRow p) d
    simpa using hval
  exact sub_eq_zero.mp hu0

/-- **Positive definiteness of the `nx × ny` grid truss stiffness matrix**: for any `nx ≥ 1`,
`ny ≥ 1`, `W > 0`, `H > 0`, `E_mod > 0`, `σ > 0`, and nowhere-vanishing member force densities
`q e ≠ 0`, `stiffnessMatrix (gridThreeWayTruss nx ny hnx E_mod σ) x3 y3 q` is positive definite.
-/
theorem posDef_stiffnessMatrix_gridThreeWayTruss {nx ny : ℕ} (hnx : 1 ≤ nx) (hny : 1 ≤ ny)
    {E_mod σ W H : ℝ} (hE : 0 < E_mod) (hσ : 0 < σ) (hW : 0 < W) (hH : 0 < H)
    {q : GridMember nx ny → ℝ} (hq : ∀ e, q e ≠ 0) :
    (stiffnessMatrix (gridThreeWayTruss nx ny hnx E_mod σ)
      (gridThreeWayX nx ny hnx W) (gridThreeWayY nx ny hnx H) q).PosDef :=
  posDef_stiffnessMatrix (isPhysical_gridThreeWayTruss nx ny hnx hE hσ) hq
    (memberLength_gridThreeWayTruss_pos hnx hny E_mod σ hW hH)
    (injective_compatMatrix_mulVec_gridThreeWayTruss hnx hny E_mod σ hW hH)

/-- Invertibility of the `nx × ny` grid truss stiffness matrix under physical parameters,
positive grid dimensions, and nowhere-vanishing force densities. -/
theorem isUnit_stiffnessMatrix_gridThreeWayTruss {nx ny : ℕ} (hnx : 1 ≤ nx) (hny : 1 ≤ ny)
    {E_mod σ W H : ℝ} (hE : 0 < E_mod) (hσ : 0 < σ) (hW : 0 < W) (hH : 0 < H)
    {q : GridMember nx ny → ℝ} (hq : ∀ e, q e ≠ 0) :
    IsUnit (stiffnessMatrix (gridThreeWayTruss nx ny hnx E_mod σ)
      (gridThreeWayX nx ny hnx W) (gridThreeWayY nx ny hnx H) q) :=
  (posDef_stiffnessMatrix_gridThreeWayTruss hnx hny hE hσ hW hH hq).isUnit

end Stability

/-! ### 3. `3 × 2` Benchmark Stiffness Stability and Static Indeterminacy -/

section Benchmark32Stiffness

/-- Three-way partitioned `3 × 2` benchmark grid truss with `E = 1` and `σ = 1`. -/
abbrev gridThreeWayTruss32 :
    TrussTopology (GridFreeUnloadedNode 3 2 (by omega)) (Unit ⊕ GridFixNode 2)
      (GridMember 3 2) :=
  gridThreeWayTruss 3 2 (by omega) 1 1

/-- Unit downward vertical load vector on the three-way partitioned `3 × 2` benchmark truss,
applying `-1` in the vertical (`d = 1`) direction at the loaded tip node `Sum.inr ()` and `0`
elsewhere. -/
def grid32ThreeWayLoad :
    (GridFreeUnloadedNode 3 2 (by omega) ⊕ Unit) × Fin 2 → ℝ
  | (Sum.inr (), 1) => -1
  | _ => 0

/-- Evaluation of `grid32ThreeWayLoad` at the loaded tip node in the vertical direction. -/
@[simp, grind =]
theorem grid32ThreeWayLoad_tip_one :
    grid32ThreeWayLoad (Sum.inr (), 1) = -1 := rfl

/-- `grid32ThreeWayLoad` applies zero horizontal load at every kinematic node. -/
@[simp, grind =]
theorem grid32ThreeWayLoad_zero_coord
    (vk : GridFreeUnloadedNode 3 2 (by omega) ⊕ Unit) :
    grid32ThreeWayLoad (vk, 0) = 0 := by
  rcases vk with v | ⟨⟩ <;> rfl

/-- Positive definiteness of the global stiffness matrix of the `3 × 2` benchmark grid truss under
unit force densities `q = fun _ ↦ 1` for all `W > 0` and `H > 0`. -/
theorem posDef_stiffnessMatrix_gridThreeWayTruss32 {W H : ℝ} (hW : 0 < W) (hH : 0 < H) :
    (stiffnessMatrix gridThreeWayTruss32
      (gridThreeWayX 3 2 (by omega) W) (gridThreeWayY 3 2 (by omega) H)
      (fun _ ↦ (1 : ℝ))).PosDef :=
  posDef_stiffnessMatrix_gridThreeWayTruss (by omega) (by omega)
    zero_lt_one zero_lt_one hW hH (fun _ ↦ one_ne_zero)

/-- **Static indeterminacy of the `3 × 2` benchmark ground structure**: because `(compatMatrix
gridThreeWayTruss32 x3 y3)ᵀ` maps the `29`-dimensional member force space into the `18`-dimensional
kinematic equilibrium space (`18 < 29`), its multiplication map is not injective (having at least
an `11`-dimensional space of self-stress states). -/
theorem not_injective_transpose_compatMatrix_gridThreeWayTruss32 (W H : ℝ) :
    ¬ Function.Injective (compatMatrix gridThreeWayTruss32
      (gridThreeWayX 3 2 (by omega) W) (gridThreeWayY 3 2 (by omega) H))ᵀ.mulVec := by
  intro hinj
  let B := compatMatrix gridThreeWayTruss32
    (gridThreeWayX 3 2 (by omega) W) (gridThreeWayY 3 2 (by omega) H)
  have hker : LinearMap.ker Bᵀ.mulVecLin = ⊥ :=
    LinearMap.ker_eq_bot.mpr hinj
  have hrk := LinearMap.finrank_range_add_finrank_ker Bᵀ.mulVecLin
  rw [hker, finrank_bot, add_zero] at hrk
  have hdom : Module.finrank ℝ (GridMember 3 2 → ℝ) = 29 := by
    rw [Module.finrank_fintype_fun_eq_card, card_grid32_members]
  have hcod :
      Module.finrank ℝ ((GridFreeUnloadedNode 3 2 (by omega) ⊕ Unit) × Fin 2 → ℝ) = 18 := by
    rw [Module.finrank_fintype_fun_eq_card, card_grid32KinematicDOF]
  have hle :
      Module.finrank ℝ (LinearMap.range Bᵀ.mulVecLin) ≤
        Module.finrank ℝ ((GridFreeUnloadedNode 3 2 (by omega) ⊕ Unit) × Fin 2 → ℝ) :=
    Submodule.finrank_le _
  omega

end Benchmark32Stiffness

end Papers.arxiv_2307_16473
