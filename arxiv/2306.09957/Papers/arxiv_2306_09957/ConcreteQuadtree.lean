module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Blomquist, Scott R. West, Adam L.
   Binswanger, Maxime Theillard, "Stable nodal projection method on octree grids",
   arXiv:2306.09957 (v1), https://arxiv.org/abs/2306.09957v1, DOI:
   https://doi.org/10.1016/j.jcp.2023.112695. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2306_09957.AdaptiveQuadtree

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Periodic Adaptive Quadtree Instantiation on `[0, 3) × [0, 2)`

Formalization of the concrete non-graded periodic adaptive quadtree witness (`concreteAdaptiveGrid`)
and its exact Min–Gibou ghost evaluation, matrix factorizations, hanging-node quadratic exactness,
and negative-transpose symmetry failure from Matthew Blomquist, Scott R. West, Adam L. Binswanger,
and Maxime Theillard, *Stable nodal projection method on octree grids* (`arXiv:2306.09957`,
`main.tex`, Section 3.3).

## Main declarations

* `Papers.arxiv_2306_09957.concreteNodeX`, `Papers.arxiv_2306_09957.concreteNodeY`,
  `Papers.arxiv_2306_09957.concreteAdaptiveGrid`.
* `Papers.arxiv_2306_09957.concreteAdaptiveGrid_ghostL_eq`,
  `Papers.arxiv_2306_09957.concreteAdaptiveGrid_ghostR_eq`,
  `Papers.arxiv_2306_09957.concreteAdaptiveGrid_ghostWeight_sum`.
* `Papers.arxiv_2306_09957.concreteAdaptiveGrid_laplacian_eq`,
  `Papers.arxiv_2306_09957.concreteAdaptiveGrid_div_eq`,
  `Papers.arxiv_2306_09957.concreteAdaptiveGrid_grad_eq`.
* `Papers.arxiv_2306_09957.concreteAdaptiveGrid_hanging_laplacian_quadratic`,
  `Papers.arxiv_2306_09957.concreteAdaptiveGrid_hanging_gradX_quadratic`,
  `Papers.arxiv_2306_09957.concreteAdaptiveGrid_hanging_gradY_quadratic`.
* `Papers.arxiv_2306_09957.concreteAdaptiveGrid_staggeredDiv_transpose_ne_neg_grad`,
  `Papers.arxiv_2306_09957.concreteAdaptiveGrid_staggeredDiv_transpose_ne_neg_ghost`.
-/

public section

namespace Papers.arxiv_2306_09957

noncomputable section

open scoped Matrix

/-! ### 4. Concrete Periodic Adaptive Quadtree on `[0, 3) × [0, 2)` -/

section ConcreteQuadtree

/-- The $x$-coordinate of real node `i : Fin 11` in `concreteAdaptiveGrid`. -/
@[expose] def concreteNodeX (i : Fin 11) : ℝ :=
  match i.1 with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 1 | 5 => 2
  | 6 => 1 / 2 | 7 => 1 / 2 | 8 => 0 | 9 => 1 | _ => 1 / 2

/-- Definitional unfolding of `concreteNodeX`. -/
theorem concreteNodeX_def :
    concreteNodeX = fun i : Fin 11 ↦
      match i.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 1 | 5 => 2
      | 6 => 1 / 2 | 7 => 1 / 2 | 8 => 0 | 9 => 1 | _ => 1 / 2 := by
  rfl

/-- Pointwise evaluation of `concreteNodeX`. -/
@[simp, grind =]
theorem concreteNodeX_apply (i : Fin 11) :
    concreteNodeX i =
      match i.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 1 | 5 => 2
      | 6 => 1 / 2 | 7 => 1 / 2 | 8 => 0 | 9 => 1 | _ => 1 / 2 := by
  rfl

/-- The $y$-coordinate of real node `i : Fin 11` in `concreteAdaptiveGrid`. -/
@[expose] def concreteNodeY (i : Fin 11) : ℝ :=
  match i.1 with
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 1
  | 6 => 0 | 7 => 1 | 8 => 1 / 2 | 9 => 1 / 2 | _ => 1 / 2

/-- Definitional unfolding of `concreteNodeY`. -/
theorem concreteNodeY_def :
    concreteNodeY = fun i : Fin 11 ↦
      match i.1 with
      | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 1
      | 6 => 0 | 7 => 1 | 8 => 1 / 2 | 9 => 1 / 2 | _ => 1 / 2 := by
  rfl

/-- Pointwise evaluation of `concreteNodeY`. -/
@[simp, grind =]
theorem concreteNodeY_apply (i : Fin 11) :
    concreteNodeY i =
      match i.1 with
      | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 1
      | 6 => 0 | 7 => 1 | 8 => 1 / 2 | 9 => 1 / 2 | _ => 1 / 2 := by
  rfl

/-- Axis orientation (`0` horizontal, `1` vertical) of ghosted edge `e : Fin 23`. -/
def concreteEdgeAxis (e : Fin 23) : Fin 2 := if e.1 < 10 ∨ 21 ≤ e.1 then 0 else 1

/-- Negative (left/bottom) endpoint of ghosted edge `e : Fin 23`. -/
def concreteNegEndpoint (e : Fin 23) : Fin 13 :=
  match e.1 with
  | 0 => 2 | 1 => 0 | 2 => 6 | 3 => 1 | 4 => 5 | 5 => 3 | 6 => 7 | 7 => 4 | 8 => 8 | 9 => 10
  | 10 => 0 | 11 => 8 | 12 => 3 | 13 => 1 | 14 => 9 | 15 => 4 | 16 => 2 | 17 => 5 | 18 => 6
  | 19 => 10 | 20 => 7 | 21 => 11 | _ => 9

/-- Positive (right/top) endpoint of ghosted edge `e : Fin 23`. -/
def concretePosEndpoint (e : Fin 23) : Fin 13 :=
  match e.1 with
  | 0 => 0 | 1 => 6 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 7 | 6 => 4 | 7 => 5 | 8 => 10 | 9 => 9
  | 10 => 8 | 11 => 3 | 12 => 0 | 13 => 9 | 14 => 4 | 15 => 1 | 16 => 5 | 17 => 2 | 18 => 10
  | 19 => 7 | 20 => 6 | 21 => 8 | _ => 12

/-- Length (`1 / 2` on fine edges, `1` on coarse/ghost edges) of ghosted edge `e : Fin 23`. -/
def concreteEdgeLen (e : Fin 23) : ℝ :=
  if e.1 = 1 ∨ e.1 = 2 ∨ e.1 = 5 ∨ e.1 = 6 ∨ e.1 = 8 ∨ e.1 = 9 ∨
      e.1 = 10 ∨ e.1 = 11 ∨ e.1 = 13 ∨ e.1 = 14 ∨ e.1 = 18 ∨ e.1 = 19 then 1 / 2 else 1

/-- Left incident edge of real node `i : Fin 11`. -/
def concreteLeftEdge (i : Fin 11) : Fin 23 :=
  match i.1 with
  | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 6 | 5 => 7
  | 6 => 1 | 7 => 5 | 8 => 21 | 9 => 9 | _ => 8

/-- Right incident edge of real node `i : Fin 11`. -/
def concreteRightEdge (i : Fin 11) : Fin 23 :=
  match i.1 with
  | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 5 | 4 => 7 | 5 => 4
  | 6 => 2 | 7 => 6 | 8 => 8 | 9 => 22 | _ => 9

/-- Bottom incident edge of real node `i : Fin 11`. -/
def concreteBottomEdge (i : Fin 11) : Fin 23 :=
  match i.1 with
  | 0 => 12 | 1 => 15 | 2 => 17 | 3 => 11 | 4 => 14 | 5 => 16
  | 6 => 20 | 7 => 19 | 8 => 10 | 9 => 13 | _ => 18

/-- Top incident edge of real node `i : Fin 11`. -/
def concreteTopEdge (i : Fin 11) : Fin 23 :=
  match i.1 with
  | 0 => 10 | 1 => 13 | 2 => 16 | 3 => 12 | 4 => 15 | 5 => 17
  | 6 => 18 | 7 => 20 | 8 => 11 | 9 => 14 | _ => 19

/-- Ghost-node interpolation weights on `Fin 13 × Fin 11`, using the exact Min–Gibou formula at
the two ghost nodes `11` and `12` at `(2, 1/2)`. -/
def concreteGhostWeight (ng : Fin 13) (m : Fin 11) : ℝ :=
  if ng.1 < 11 then if ng.1 = m.1 then 1 else 0
  else if ng.1 = 11 then
    match m.1 with
    | 5 => 1 / 2 | 2 => 1 / 2 | 3 => -(1 / 2) | 8 => 1 | 0 => -(1 / 2) | _ => 0
  else
    match m.1 with
    | 5 => 1 / 2 | 2 => 1 / 2 | 4 => -(1 / 2) | 9 => 1 | 1 => -(1 / 2) | _ => 0

/-- Concrete non-degenerate periodic adaptive quadtree grid on `[0, 3) × [0, 2)` with coarse
spacing `1` and cell `[0, 1) × [0, 1)` refined into four `1/2 × 1/2` cells: `11` real nodes
(`Fin 11`), `2` Min–Gibou ghost nodes at `(2, 1/2)` (`Fin 13`), `21` real edges (`Fin 21`, the `20`
cell-boundary edges together with the cross-cell vertical stencil edge `(1/2, 1) → (1/2, 0)` across
`[0, 1) × [1, 2)`), and `2` ghost edges (`Fin 23`). -/
def concreteAdaptiveGrid : AdaptiveGrid2D (Fin 11) (Fin 13) (Fin 21) (Fin 23) where
  embedNode i := i.castAdd 2
  embedEdge e := e.castAdd 2
  embedEdge_injective _ _ h := by simpa [Fin.ext_iff] using h
  ghostNodeWeight := concreteGhostWeight
  ghostNodeWeight_embedNode_self n := by simp [concreteGhostWeight]
  ghostNodeWeight_embedNode_ne n m hne := by
    have hval : n.1 ≠ m.1 := fun h ↦ hne (Fin.ext h)
    simp [concreteGhostWeight, hval]
  edgeAxis := concreteEdgeAxis
  negEndpoint := concreteNegEndpoint
  posEndpoint := concretePosEndpoint
  edgeLen := concreteEdgeLen
  edgeLen_pos e := by simp only [concreteEdgeLen]; split_ifs <;> norm_num
  endpoints_ne e := by fin_cases e <;> decide
  leftEdge := concreteLeftEdge
  rightEdge := concreteRightEdge
  bottomEdge := concreteBottomEdge
  topEdge := concreteTopEdge
  leftEdge_axis i := by fin_cases i <;> decide
  rightEdge_axis i := by fin_cases i <;> decide
  bottomEdge_axis i := by fin_cases i <;> decide
  topEdge_axis i := by fin_cases i <;> decide
  leftEdge_pos i := by fin_cases i <;> decide
  rightEdge_neg i := by fin_cases i <;> decide
  bottomEdge_pos i := by fin_cases i <;> decide
  topEdge_neg i := by fin_cases i <;> decide

/-- Definitional unfolding of `concreteAdaptiveGrid`. -/
theorem concreteAdaptiveGrid_def :
    concreteAdaptiveGrid =
      { embedNode := fun i ↦ i.castAdd 2
        embedEdge := fun e ↦ e.castAdd 2
        embedEdge_injective := fun _ _ h ↦ by simpa [Fin.ext_iff] using h
        ghostNodeWeight := concreteGhostWeight
        ghostNodeWeight_embedNode_self := fun n ↦ by simp [concreteGhostWeight]
        ghostNodeWeight_embedNode_ne := fun n m hne ↦ by
          have hval : n.1 ≠ m.1 := fun h ↦ hne (Fin.ext h)
          simp [concreteGhostWeight, hval]
        edgeAxis := concreteEdgeAxis
        negEndpoint := concreteNegEndpoint
        posEndpoint := concretePosEndpoint
        edgeLen := concreteEdgeLen
        edgeLen_pos := fun e ↦ by simp only [concreteEdgeLen]; split_ifs <;> norm_num
        endpoints_ne := fun e ↦ by fin_cases e <;> decide
        leftEdge := concreteLeftEdge
        rightEdge := concreteRightEdge
        bottomEdge := concreteBottomEdge
        topEdge := concreteTopEdge
        leftEdge_axis := fun i ↦ by fin_cases i <;> decide
        rightEdge_axis := fun i ↦ by fin_cases i <;> decide
        bottomEdge_axis := fun i ↦ by fin_cases i <;> decide
        topEdge_axis := fun i ↦ by fin_cases i <;> decide
        leftEdge_pos := fun i ↦ by fin_cases i <;> decide
        rightEdge_neg := fun i ↦ by fin_cases i <;> decide
        bottomEdge_pos := fun i ↦ by fin_cases i <;> decide
        topEdge_neg := fun i ↦ by fin_cases i <;> decide } := by
  rfl

private lemma sum_fin11 (f : Fin 11 → ℝ) :
    (∑ m : Fin 11, f m) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp [Fin.sum_univ_succ, add_assoc]

/-- The left ghost node `11` of `(0, 1/2)` in `concreteAdaptiveGrid` agrees with the exact
Min–Gibou third-order interpolation `ghostNodeInterp (1 / 2) (1 / 2) (1 / 2) (1 / 2)`. -/
theorem concreteAdaptiveGrid_ghostL_eq (φ : Fin 11 → ℝ) :
    (concreteAdaptiveGrid.ghostNodeOp *ᵥ φ) 11 =
      ghostNodeInterp (1 / 2) (1 / 2) (1 / 2) (1 / 2) (φ 5) (φ 2) (φ 3) (φ 8) (φ 0) := by
  simp only [Matrix.mulVec, dotProduct, AdaptiveGrid2D.ghostNodeOp_apply, concreteAdaptiveGrid,
    concreteGhostWeight, sum_fin11]
  norm_num [ghostNodeInterp_def]
  ring

/-- The right ghost node `12` of `(1, 1/2)` in `concreteAdaptiveGrid` agrees with the exact
Min–Gibou third-order interpolation `ghostNodeInterp (1 / 2) (1 / 2) (1 / 2) (1 / 2)`. -/
theorem concreteAdaptiveGrid_ghostR_eq (φ : Fin 11 → ℝ) :
    (concreteAdaptiveGrid.ghostNodeOp *ᵥ φ) 12 =
      ghostNodeInterp (1 / 2) (1 / 2) (1 / 2) (1 / 2) (φ 5) (φ 2) (φ 4) (φ 9) (φ 1) := by
  simp only [Matrix.mulVec, dotProduct, AdaptiveGrid2D.ghostNodeOp_apply, concreteAdaptiveGrid,
    concreteGhostWeight, sum_fin11]
  norm_num [ghostNodeInterp_def]
  ring

/-- Every ghosted node weight row in `concreteAdaptiveGrid` sums to `1`. -/
theorem concreteAdaptiveGrid_ghostWeight_sum (ng : Fin 13) :
    (∑ m : Fin 11, concreteAdaptiveGrid.ghostNodeWeight ng m) = 1 := by
  fin_cases ng <;>
    simp only [concreteAdaptiveGrid, concreteGhostWeight, sum_fin11] <;>
    norm_num

/-- `nodalLaplacianMat = staggeredDivMat * staggeredGradMat * ghostNodeOp` on
`concreteAdaptiveGrid`. -/
theorem concreteAdaptiveGrid_laplacian_eq :
    concreteAdaptiveGrid.nodalLaplacianMat =
      concreteAdaptiveGrid.staggeredDivMat * concreteAdaptiveGrid.staggeredGradMat *
        concreteAdaptiveGrid.ghostNodeOp :=
  concreteAdaptiveGrid.nodalLaplacianMat_eq

/-- `nodalDivMat = staggeredDivMat * interpGhostedNodeToEdge * ghostNodeVecOp` on
`concreteAdaptiveGrid`. -/
theorem concreteAdaptiveGrid_div_eq :
    concreteAdaptiveGrid.nodalDivMat =
      concreteAdaptiveGrid.staggeredDivMat * concreteAdaptiveGrid.interpGhostedNodeToEdge *
        concreteAdaptiveGrid.ghostNodeVecOp :=
  concreteAdaptiveGrid.nodalDivMat_eq

/-- `nodalGradMat = interpGhostedEdgeToNode * staggeredGradMat * ghostNodeOp` on
`concreteAdaptiveGrid`. -/
theorem concreteAdaptiveGrid_grad_eq :
    concreteAdaptiveGrid.nodalGradMat =
      concreteAdaptiveGrid.interpGhostedEdgeToNode * concreteAdaptiveGrid.staggeredGradMat *
        concreteAdaptiveGrid.ghostNodeOp :=
  concreteAdaptiveGrid.nodalGradMat_eq

private lemma concreteAdaptiveGrid_hanging9_nodes :
    concreteAdaptiveGrid.leftNode 9 = concreteAdaptiveGrid.embedNode 10 ∧
      concreteAdaptiveGrid.rightNode 9 = 12 ∧
      concreteAdaptiveGrid.bottomNode 9 = concreteAdaptiveGrid.embedNode 1 ∧
      concreteAdaptiveGrid.topNode 9 = concreteAdaptiveGrid.embedNode 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [AdaptiveGrid2D.leftNode_def, AdaptiveGrid2D.rightNode_def,
      AdaptiveGrid2D.bottomNode_def, AdaptiveGrid2D.topNode_def, concreteAdaptiveGrid,
      concreteLeftEdge, concreteRightEdge, concreteBottomEdge, concreteTopEdge,
      concreteNegEndpoint, concretePosEndpoint]

private lemma concreteAdaptiveGrid_hanging9_dists :
    concreteAdaptiveGrid.leftDist 9 = 1 / 2 ∧
      concreteAdaptiveGrid.rightDist 9 = 1 ∧
      concreteAdaptiveGrid.bottomDist 9 = 1 / 2 ∧
      concreteAdaptiveGrid.topDist 9 = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [AdaptiveGrid2D.leftDist_def, AdaptiveGrid2D.rightDist_def,
      AdaptiveGrid2D.bottomDist_def, AdaptiveGrid2D.topDist_def, concreteAdaptiveGrid,
      concreteLeftEdge, concreteRightEdge, concreteBottomEdge, concreteTopEdge, concreteEdgeLen]

private lemma concreteAdaptiveGrid_hanging9_samples (p : ℝ → ℝ → ℝ) :
    p (concreteNodeX 5) (concreteNodeY 5) = p (1 + 1) (1 / 2 + 1 / 2) ∧
      p (concreteNodeX 2) (concreteNodeY 2) = p (1 + 1) (1 / 2 - 1 / 2) ∧
      p (concreteNodeX 4) (concreteNodeY 4) = p 1 (1 / 2 + 1 / 2) ∧
      p (concreteNodeX 9) (concreteNodeY 9) = p 1 (1 / 2) ∧
      p (concreteNodeX 1) (concreteNodeY 1) = p 1 (1 / 2 - 1 / 2) ∧
      p (concreteNodeX 10) (concreteNodeY 10) = p (1 - 1 / 2) (1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [concreteNodeX_apply, concreteNodeY_apply] <;>
    norm_num

/-- At the hanging node `9 = (1, 1/2)` of `concreteAdaptiveGrid`, applying `nodalLaplacianMat` to
any bivariate quadratic polynomial sampled at the `11` real nodes reproduces `2 * a₁₁ + 2 * a₂₂`
exactly via the Min–Gibou ghost node `12`. -/
theorem concreteAdaptiveGrid_hanging_laplacian_quadratic (a₀ a₁ a₂ a₁₁ a₁₂ a₂₂ : ℝ) :
    let p : ℝ → ℝ → ℝ :=
      fun x y ↦ a₀ + a₁ * x + a₂ * y + a₁₁ * x ^ 2 + a₁₂ * x * y + a₂₂ * y ^ 2
    let φ : Fin 11 → ℝ := fun i ↦ p (concreteNodeX i) (concreteNodeY i)
    (concreteAdaptiveGrid.nodalLaplacianMat *ᵥ φ) 9 = 2 * a₁₁ + 2 * a₂₂ := by
  intro p φ
  rw [concreteAdaptiveGrid.nodalLaplacianMat_mulVec]
  obtain ⟨hln, hrn, hbn, htn⟩ := concreteAdaptiveGrid_hanging9_nodes
  obtain ⟨hld, hrd, hbd, htd⟩ := concreteAdaptiveGrid_hanging9_dists
  obtain ⟨h5, h2, h4, h9, h1, h10⟩ := concreteAdaptiveGrid_hanging9_samples p
  rw [hln, hrn, hbn, htn, hld, hrd, hbd, htd, concreteAdaptiveGrid_ghostR_eq,
    concreteAdaptiveGrid.ghostNodeOp_mulVec_embedNode,
    concreteAdaptiveGrid.ghostNodeOp_mulVec_embedNode,
    concreteAdaptiveGrid.ghostNodeOp_mulVec_embedNode]
  dsimp only [φ]
  rw [h5, h2, h4, h9, h1, h10]
  exact stencilLaplacian_ghostRight_quadratic (x₀ := 1) (y₀ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- At the hanging node `9 = (1, 1/2)` of `concreteAdaptiveGrid`, applying `nodalGradMat` to any
bivariate quadratic polynomial sampled at the `11` real nodes reproduces `∂ₓ p(1, 1/2)` exactly. -/
theorem concreteAdaptiveGrid_hanging_gradX_quadratic (a₀ a₁ a₂ a₁₁ a₁₂ a₂₂ : ℝ) :
    let p : ℝ → ℝ → ℝ :=
      fun x y ↦ a₀ + a₁ * x + a₂ * y + a₁₁ * x ^ 2 + a₁₂ * x * y + a₂₂ * y ^ 2
    let φ : Fin 11 → ℝ := fun i ↦ p (concreteNodeX i) (concreteNodeY i)
    (concreteAdaptiveGrid.nodalGradMat *ᵥ φ) (0, 9) = a₁ + 2 * a₁₁ * 1 + a₁₂ * (1 / 2) := by
  intro p φ
  rw [concreteAdaptiveGrid.nodalGradMat_mulVec_x]
  obtain ⟨hln, hrn, _, _⟩ := concreteAdaptiveGrid_hanging9_nodes
  obtain ⟨hld, hrd, _, _⟩ := concreteAdaptiveGrid_hanging9_dists
  obtain ⟨h5, h2, h4, h9, h1, h10⟩ := concreteAdaptiveGrid_hanging9_samples p
  rw [hln, hrn, hld, hrd, concreteAdaptiveGrid_ghostR_eq,
    concreteAdaptiveGrid.ghostNodeOp_mulVec_embedNode]
  dsimp only [φ]
  rw [h5, h2, h4, h9, h1, h10]
  exact stencilGradX_ghostRight_quadratic (x₀ := 1) (y₀ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- At the hanging node `9 = (1, 1/2)` of `concreteAdaptiveGrid`, applying `nodalGradMat` to any
bivariate quadratic polynomial sampled at the `11` real nodes reproduces `∂ᵧ p(1, 1/2)` exactly. -/
theorem concreteAdaptiveGrid_hanging_gradY_quadratic (a₀ a₁ a₂ a₁₁ a₁₂ a₂₂ : ℝ) :
    let p : ℝ → ℝ → ℝ :=
      fun x y ↦ a₀ + a₁ * x + a₂ * y + a₁₁ * x ^ 2 + a₁₂ * x * y + a₂₂ * y ^ 2
    let φ : Fin 11 → ℝ := fun i ↦ p (concreteNodeX i) (concreteNodeY i)
    (concreteAdaptiveGrid.nodalGradMat *ᵥ φ) (1, 9) = a₂ + a₁₂ * 1 + 2 * a₂₂ * (1 / 2) := by
  intro p φ
  rw [concreteAdaptiveGrid.nodalGradMat_mulVec_y]
  obtain ⟨_, _, hbn, htn⟩ := concreteAdaptiveGrid_hanging9_nodes
  obtain ⟨_, _, hbd, htd⟩ := concreteAdaptiveGrid_hanging9_dists
  obtain ⟨_, _, h4, h9, h1, _⟩ := concreteAdaptiveGrid_hanging9_samples p
  rw [hbn, htn, hbd, htd, concreteAdaptiveGrid.ghostNodeOp_mulVec_embedNode,
    concreteAdaptiveGrid.ghostNodeOp_mulVec_embedNode]
  dsimp only [φ]
  rw [h4, h9, h1]
  exact stencilGradY_quadratic (x₀ := 1) (y₀ := 1 / 2) (by norm_num) (by norm_num)

/-- The negative-transpose property fails on `concreteAdaptiveGrid` restricted to real nodes:
`staggeredDivMatᵀ ≠ -(staggeredGradMat.submatrix id embedNode)`. -/
theorem concreteAdaptiveGrid_staggeredDiv_transpose_ne_neg_grad :
    concreteAdaptiveGrid.staggeredDivMatᵀ ≠
      -(concreteAdaptiveGrid.staggeredGradMat.submatrix id concreteAdaptiveGrid.embedNode) := by
  apply concreteAdaptiveGrid.staggeredDivMat_transpose_ne_neg_grad_of_ne (i := 0)
  simp [AdaptiveGrid2D.leftDist_def, AdaptiveGrid2D.rightDist_def, concreteAdaptiveGrid,
    concreteLeftEdge, concreteRightEdge, concreteEdgeLen]

/-- The negative-transpose property also fails on `concreteAdaptiveGrid` after composing
`staggeredGradMat` with `ghostNodeOp`: `staggeredDivMatᵀ ≠ -(staggeredGradMat * ghostNodeOp)`. -/
theorem concreteAdaptiveGrid_staggeredDiv_transpose_ne_neg_ghost :
    concreteAdaptiveGrid.staggeredDivMatᵀ ≠
      -(concreteAdaptiveGrid.staggeredGradMat * concreteAdaptiveGrid.ghostNodeOp) := by
  intro heq
  have hcol := congrFun (congrFun heq 1) 0
  have hdiv : concreteAdaptiveGrid.staggeredDivMatᵀ 1 0 = (4 / 3 : ℝ) := by
    simp [Matrix.transpose_apply, AdaptiveGrid2D.staggeredDivMat_apply, concreteAdaptiveGrid,
      AdaptiveGrid2D.leftDist_def, AdaptiveGrid2D.rightDist_def, concreteLeftEdge,
      concreteRightEdge, concreteBottomEdge, concreteTopEdge, concreteEdgeLen]
    norm_num
  have hgrad : (-(concreteAdaptiveGrid.staggeredGradMat * concreteAdaptiveGrid.ghostNodeOp)) 1 0 =
      (2 : ℝ) := by
    simp only [Matrix.neg_apply, Matrix.mul_apply, AdaptiveGrid2D.staggeredGradMat_apply,
      AdaptiveGrid2D.ghostNodeOp_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hp : concreteAdaptiveGrid.posEndpoint 1 = 6 := by decide
    have hn : concreteAdaptiveGrid.negEndpoint 1 = 0 := by decide
    have h60 : concreteAdaptiveGrid.ghostNodeWeight 6 0 = 0 := by
      simp [concreteAdaptiveGrid, concreteGhostWeight]
    have h00 : concreteAdaptiveGrid.ghostNodeWeight 0 0 = 1 := by
      simp [concreteAdaptiveGrid, concreteGhostWeight]
    have hlen : concreteAdaptiveGrid.edgeLen 1 = 1 / 2 := by
      simp [concreteAdaptiveGrid, concreteEdgeLen]
    rw [hp, hn, h60, h00, hlen]
    norm_num
  rw [hdiv, hgrad] at hcol
  norm_num at hcol

end ConcreteQuadtree

end

end Papers.arxiv_2306_09957
