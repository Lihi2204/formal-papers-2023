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
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.NormNum

/-!
# Definitions for Non-Graded 2D Adaptive Quadtree Stencils and Operators

Core definitions and pointwise operator APIs for Sections 3.3.1–3.3.4 (Eqs. 469–532) of
Matthew Blomquist, Scott R. West, Adam L. Binswanger, and Maxime Theillard,
*Stable nodal projection method on octree grids* (`arXiv:2306.09957`,
`main.tex`):

1. **Min–Gibou third-order ghost-node interpolation (`GhostNodeInterp`)**:
   `ghostNodeInterp` and `ghostNodeInterp_def`.
2. **Pointwise nodal differential stencils (`NodalStencils`)**:
   `stencilLaplacian`, `stencilDiv`, `stencilGradX`, and `stencilGradY`, together with their
   `_def` unfolding lemmas.
3. **Adaptive 2D quadtree grid and operator matrices (`AdaptiveGrid2D`)**:
   finite ghosted quadtree grid structure `AdaptiveGrid2D`, neighbor and distance accessors
   (`leftNode`, `rightNode`, `bottomNode`, `topNode`, `leftDist`, `rightDist`, `bottomDist`,
   `topDist`) with `_def` and positivity lemmas, and induced operator matrices (`ghostNodeOp`,
   `ghostNodeVecOp`, `staggeredGradMat`, `staggeredDivMat`, `interpGhostedNodeToEdge`,
   `interpGhostedEdgeToNode`, `restrictEdgeOp`, `nodalLaplacianMat`, `nodalDivMat`, and
   `nodalGradMat`) with `_def` and `@[simp, grind =] *_apply` lemmas.

## Main declarations

* `Papers.arxiv_2306_09957.ghostNodeInterp`, `Papers.arxiv_2306_09957.ghostNodeInterp_def`.
* `Papers.arxiv_2306_09957.stencilLaplacian`, `Papers.arxiv_2306_09957.stencilDiv`,
  `Papers.arxiv_2306_09957.stencilGradX`, `Papers.arxiv_2306_09957.stencilGradY`.
* `Papers.arxiv_2306_09957.AdaptiveGrid2D`,
  `Papers.arxiv_2306_09957.AdaptiveGrid2D.ghostNodeOp`,
  `Papers.arxiv_2306_09957.AdaptiveGrid2D.ghostNodeVecOp`,
  `Papers.arxiv_2306_09957.AdaptiveGrid2D.staggeredGradMat`,
  `Papers.arxiv_2306_09957.AdaptiveGrid2D.staggeredDivMat`,
  `Papers.arxiv_2306_09957.AdaptiveGrid2D.interpGhostedNodeToEdge`,
  `Papers.arxiv_2306_09957.AdaptiveGrid2D.interpGhostedEdgeToNode`,
  `Papers.arxiv_2306_09957.AdaptiveGrid2D.restrictEdgeOp`,
  `Papers.arxiv_2306_09957.AdaptiveGrid2D.nodalLaplacianMat`,
  `Papers.arxiv_2306_09957.AdaptiveGrid2D.nodalDivMat`,
  `Papers.arxiv_2306_09957.AdaptiveGrid2D.nodalGradMat`.

## Formalization Notes

* In `main.tex`, line 470, the printed
  term `\phi_{t_b}` is a subscript typo for `\phi_{r_b}`, as confirmed by the preceding sentence
  naming the face nodes $n_{rt}$ and $n_{rb}$ and by Figure `laplaciannodes.pdf`.
-/

public section

namespace Papers.arxiv_2306_09957

noncomputable section

open scoped Matrix

/-! ### 1. Min–Gibou Third-Order Ghost-Node Interpolation -/

section GhostNodeInterp

/-- Min–Gibou third-order ghost-node interpolation formula on a horizontal T-junction face:
given vertical offsets `r_t`, `r_b` from the ghost node `n_r` to face endpoints `n_{rt}`, `n_{rb}`
and vertical offsets `t`, `b` from the hanging node `n_0` to its vertical neighbors `n_t`, `n_b`,
evaluates the quadratic-exact ghost value from nodal samples `φ_rt`, `φ_rb`, `φ_t`, `φ_0`, `φ_b`.
(In `main.tex`, the printed subscript `\phi_{t_b}` stands for `\phi_{r_b}`, matching `n_{rb}`.) -/
def ghostNodeInterp (r_t r_b t b : ℝ) (φ_rt φ_rb φ_t φ_0 φ_b : ℝ) : ℝ :=
  (r_b * φ_rt + r_t * φ_rb) / (r_t + r_b) -
    (r_t * r_b) / (t + b) * ((φ_t - φ_0) / t - (φ_0 - φ_b) / b)

/-- Definitional unfolding of `ghostNodeInterp`. -/
theorem ghostNodeInterp_def (r_t r_b t b : ℝ) (φ_rt φ_rb φ_t φ_0 φ_b : ℝ) :
    ghostNodeInterp r_t r_b t b φ_rt φ_rb φ_t φ_0 φ_b =
      (r_b * φ_rt + r_t * φ_rb) / (r_t + r_b) -
        (r_t * r_b) / (t + b) * ((φ_t - φ_0) / t - (φ_0 - φ_b) / b) := by rfl

end GhostNodeInterp

/-! ### 2. Pointwise Nodal Differential Stencils -/

section NodalStencils

/-- Adaptive five-point nodal Laplacian stencil at `n_0` with neighbor distances `l`, `r`, `b`, `t`,
neighbor values `φ_l`, `φ_r`, `φ_b`, `φ_t`, and center value `φ_0`. -/
def stencilLaplacian (l r b t : ℝ) (φ_l φ_r φ_b φ_t φ_0 : ℝ) : ℝ :=
  2 / (r + l) * ((φ_r - φ_0) / r - (φ_0 - φ_l) / l) +
    2 / (t + b) * ((φ_t - φ_0) / t - (φ_0 - φ_b) / b)

/-- Definitional unfolding of `stencilLaplacian`. -/
theorem stencilLaplacian_def (l r b t : ℝ) (φ_l φ_r φ_b φ_t φ_0 : ℝ) :
    stencilLaplacian l r b t φ_l φ_r φ_b φ_t φ_0 =
      2 / (r + l) * ((φ_r - φ_0) / r - (φ_0 - φ_l) / l) +
        2 / (t + b) * ((φ_t - φ_0) / t - (φ_0 - φ_b) / b) := by rfl

/-- Central-difference nodal divergence stencil `(u_r - u_l) / (r + l) + (v_t - v_b) / (t + b)`. -/
def stencilDiv (l r b t : ℝ) (u_l u_r v_b v_t : ℝ) : ℝ :=
  (u_r - u_l) / (r + l) + (v_t - v_b) / (t + b)

/-- Definitional unfolding of `stencilDiv`. -/
theorem stencilDiv_def (l r b t : ℝ) (u_l u_r v_b v_t : ℝ) :
    stencilDiv l r b t u_l u_r v_b v_t = (u_r - u_l) / (r + l) + (v_t - v_b) / (t + b) := by rfl

/-- Second-order weighted $x$-gradient stencil at `n_0` with distances `l`, `r` and nodal values
`φ_l`, `φ_r`, `φ_0`. -/
def stencilGradX (l r : ℝ) (φ_l φ_r φ_0 : ℝ) : ℝ :=
  l / (r + l) * ((φ_r - φ_0) / r) + r / (r + l) * ((φ_0 - φ_l) / l)

/-- Definitional unfolding of `stencilGradX`. -/
theorem stencilGradX_def (l r : ℝ) (φ_l φ_r φ_0 : ℝ) :
    stencilGradX l r φ_l φ_r φ_0 =
      l / (r + l) * ((φ_r - φ_0) / r) + r / (r + l) * ((φ_0 - φ_l) / l) := by rfl

/-- Second-order weighted $y$-gradient stencil at `n_0` with distances `b`, `t` and nodal values
`φ_b`, `φ_t`, `φ_0`. -/
def stencilGradY (b t : ℝ) (φ_b φ_t φ_0 : ℝ) : ℝ :=
  b / (t + b) * ((φ_t - φ_0) / t) + t / (t + b) * ((φ_0 - φ_b) / b)

/-- Definitional unfolding of `stencilGradY`. -/
theorem stencilGradY_def (b t : ℝ) (φ_b φ_t φ_0 : ℝ) :
    stencilGradY b t φ_b φ_t φ_0 =
      b / (t + b) * ((φ_t - φ_0) / t) + t / (t + b) * ((φ_0 - φ_b) / b) := by rfl

end NodalStencils

/-! ### 3. 2D Adaptive Quadtree Grid Structure and Operator Matrices -/

section AdaptiveGrid

/-- A finite 2D ghosted adaptive quadtree grid connecting real nodes `Node`, ghosted nodes
`GhostedNode`, real edges `Edge`, and ghosted edges `GhostedEdge`. Every real node has four
axis-aligned incident edges (`leftEdge`, `rightEdge`, `bottomEdge`, `topEdge`) of strictly positive
length, and `ghostNodeWeight` specifies the linear ghost-node extension `I_N^{\tilde{N}}`
preserving values at real nodes. -/
@[ext]
structure AdaptiveGrid2D (Node GhostedNode Edge GhostedEdge : Type*) where
  /-- Canonical inclusion of real nodes into ghosted nodes. -/
  embedNode : Node → GhostedNode
  /-- Canonical inclusion of real edges into ghosted edges. -/
  embedEdge : Edge → GhostedEdge
  /-- Injectivity of the real-edge inclusion into ghosted edges. -/
  embedEdge_injective : Function.Injective embedEdge
  /-- Linear ghost-node interpolation weights defining `I_N^{\tilde{N}}`. -/
  ghostNodeWeight : GhostedNode → Node → ℝ
  /-- Diagonal unit weight on real nodes. -/
  ghostNodeWeight_embedNode_self : ∀ n, ghostNodeWeight (embedNode n) n = 1
  /-- Off-diagonal vanishing of `ghostNodeWeight` on distinct real nodes. -/
  ghostNodeWeight_embedNode_ne : ∀ n m, n ≠ m → ghostNodeWeight (embedNode n) m = 0
  /-- Orientation axis of each ghosted edge (`0` horizontal, `1` vertical). -/
  edgeAxis : GhostedEdge → Fin 2
  /-- Negative (left/bottom) endpoint of each ghosted edge. -/
  negEndpoint : GhostedEdge → GhostedNode
  /-- Positive (right/top) endpoint of each ghosted edge. -/
  posEndpoint : GhostedEdge → GhostedNode
  /-- Strictly positive length of each ghosted edge. -/
  edgeLen : GhostedEdge → ℝ
  /-- Positivity of every ghosted edge length. -/
  edgeLen_pos : ∀ e, 0 < edgeLen e
  /-- Every ghosted edge connects two distinct ghosted nodes. -/
  endpoints_ne : ∀ e, negEndpoint e ≠ posEndpoint e
  /-- Left incident horizontal edge at each real node. -/
  leftEdge : Node → GhostedEdge
  /-- Right incident horizontal edge at each real node. -/
  rightEdge : Node → GhostedEdge
  /-- Bottom incident vertical edge at each real node. -/
  bottomEdge : Node → GhostedEdge
  /-- Top incident vertical edge at each real node. -/
  topEdge : Node → GhostedEdge
  /-- Left incident edges are horizontal (`edgeAxis = 0`). -/
  leftEdge_axis : ∀ i, edgeAxis (leftEdge i) = 0
  /-- Right incident edges are horizontal (`edgeAxis = 0`). -/
  rightEdge_axis : ∀ i, edgeAxis (rightEdge i) = 0
  /-- Bottom incident edges are vertical (`edgeAxis = 1`). -/
  bottomEdge_axis : ∀ i, edgeAxis (bottomEdge i) = 1
  /-- Top incident edges are vertical (`edgeAxis = 1`). -/
  topEdge_axis : ∀ i, edgeAxis (topEdge i) = 1
  /-- Each real node is the positive endpoint of its left incident edge. -/
  leftEdge_pos : ∀ i, posEndpoint (leftEdge i) = embedNode i
  /-- Each real node is the negative endpoint of its right incident edge. -/
  rightEdge_neg : ∀ i, negEndpoint (rightEdge i) = embedNode i
  /-- Each real node is the positive endpoint of its bottom incident edge. -/
  bottomEdge_pos : ∀ i, posEndpoint (bottomEdge i) = embedNode i
  /-- Each real node is the negative endpoint of its top incident edge. -/
  topEdge_neg : ∀ i, negEndpoint (topEdge i) = embedNode i

namespace AdaptiveGrid2D

section Accessors

variable {Node GhostedNode Edge GhostedEdge : Type*}
  (G : AdaptiveGrid2D Node GhostedNode Edge GhostedEdge)

/-- Left (possibly ghosted) neighbor node of real node `i`. -/
@[expose] def leftNode (i : Node) : GhostedNode := G.negEndpoint (G.leftEdge i)

/-- Definitional unfolding of `leftNode`. -/
theorem leftNode_def (i : Node) : G.leftNode i = G.negEndpoint (G.leftEdge i) := by rfl

/-- Right (possibly ghosted) neighbor node of real node `i`. -/
@[expose] def rightNode (i : Node) : GhostedNode := G.posEndpoint (G.rightEdge i)

/-- Definitional unfolding of `rightNode`. -/
theorem rightNode_def (i : Node) : G.rightNode i = G.posEndpoint (G.rightEdge i) := by rfl

/-- Bottom (possibly ghosted) neighbor node of real node `i`. -/
@[expose] def bottomNode (i : Node) : GhostedNode := G.negEndpoint (G.bottomEdge i)

/-- Definitional unfolding of `bottomNode`. -/
theorem bottomNode_def (i : Node) : G.bottomNode i = G.negEndpoint (G.bottomEdge i) := by rfl

/-- Top (possibly ghosted) neighbor node of real node `i`. -/
@[expose] def topNode (i : Node) : GhostedNode := G.posEndpoint (G.topEdge i)

/-- Definitional unfolding of `topNode`. -/
theorem topNode_def (i : Node) : G.topNode i = G.posEndpoint (G.topEdge i) := by rfl

/-- Left neighbor distance `ℓ_i` of real node `i`. -/
@[expose] def leftDist (i : Node) : ℝ := G.edgeLen (G.leftEdge i)

/-- Definitional unfolding of `leftDist`. -/
theorem leftDist_def (i : Node) : G.leftDist i = G.edgeLen (G.leftEdge i) := by rfl

/-- Right neighbor distance `r_i` of real node `i`. -/
@[expose] def rightDist (i : Node) : ℝ := G.edgeLen (G.rightEdge i)

/-- Definitional unfolding of `rightDist`. -/
theorem rightDist_def (i : Node) : G.rightDist i = G.edgeLen (G.rightEdge i) := by rfl

/-- Bottom neighbor distance `b_i` of real node `i`. -/
@[expose] def bottomDist (i : Node) : ℝ := G.edgeLen (G.bottomEdge i)

/-- Definitional unfolding of `bottomDist`. -/
theorem bottomDist_def (i : Node) : G.bottomDist i = G.edgeLen (G.bottomEdge i) := by rfl

/-- Top neighbor distance `t_i` of real node `i`. -/
@[expose] def topDist (i : Node) : ℝ := G.edgeLen (G.topEdge i)

/-- Definitional unfolding of `topDist`. -/
theorem topDist_def (i : Node) : G.topDist i = G.edgeLen (G.topEdge i) := by rfl

/-- Left neighbor distance `leftDist i` is strictly positive. -/
theorem leftDist_pos (i : Node) : 0 < G.leftDist i := G.edgeLen_pos (G.leftEdge i)

/-- Right neighbor distance `rightDist i` is strictly positive. -/
theorem rightDist_pos (i : Node) : 0 < G.rightDist i := G.edgeLen_pos (G.rightEdge i)

/-- Bottom neighbor distance `bottomDist i` is strictly positive. -/
theorem bottomDist_pos (i : Node) : 0 < G.bottomDist i := G.edgeLen_pos (G.bottomEdge i)

/-- Top neighbor distance `topDist i` is strictly positive. -/
theorem topDist_pos (i : Node) : 0 < G.topDist i := G.edgeLen_pos (G.topEdge i)

/-- The real-node inclusion `embedNode` is injective. -/
theorem embedNode_injective : Function.Injective G.embedNode := by
  intro n₁ n₂ heq
  by_contra hne
  have h1 := G.ghostNodeWeight_embedNode_self n₁
  have h0 := G.ghostNodeWeight_embedNode_ne n₂ n₁ (Ne.symm hne)
  rw [heq, h0] at h1
  norm_num at h1

/-- Kronecker-delta evaluation of `ghostNodeWeight` on real nodes. -/
@[simp, grind =]
theorem ghostNodeWeight_embedNode [DecidableEq Node] (n m : Node) :
    G.ghostNodeWeight (G.embedNode n) m = if n = m then 1 else 0 := by
  split_ifs with h
  · subst h; exact G.ghostNodeWeight_embedNode_self n
  · exact G.ghostNodeWeight_embedNode_ne n m h

/-- Left and right incident edges at any node `i` are distinct. -/
theorem leftEdge_ne_rightEdge (i : Node) : G.leftEdge i ≠ G.rightEdge i := by
  intro h
  have hnp := G.endpoints_ne (G.leftEdge i)
  have hp := G.leftEdge_pos i
  have hn := G.rightEdge_neg i
  rw [← h] at hn
  exact hnp (hn.trans hp.symm)

/-- Bottom and top incident edges at any node `i` are distinct. -/
theorem bottomEdge_ne_topEdge (i : Node) : G.bottomEdge i ≠ G.topEdge i := by
  intro h
  have hnp := G.endpoints_ne (G.bottomEdge i)
  have hp := G.bottomEdge_pos i
  have hn := G.topEdge_neg i
  rw [← h] at hn
  exact hnp (hn.trans hp.symm)

/-- Left and bottom incident edges at any node `i` have distinct axes (`0 ≠ 1`). -/
theorem leftEdge_ne_bottomEdge (i : Node) : G.leftEdge i ≠ G.bottomEdge i := by
  intro h
  have h0 := G.leftEdge_axis i
  have h1 := G.bottomEdge_axis i
  rw [h, h1] at h0
  exact absurd h0 (by decide)

end Accessors

section Operators

variable {Node GhostedNode Edge GhostedEdge : Type*}
  (G : AdaptiveGrid2D Node GhostedNode Edge GhostedEdge)

/-- Scalar ghost-node interpolation matrix `I_N^{\tilde{N}} : ℝ^N → ℝ^{\tilde{N}}`. -/
def ghostNodeOp : Matrix GhostedNode Node ℝ :=
  Matrix.of fun ng m ↦ G.ghostNodeWeight ng m

theorem ghostNodeOp_def : G.ghostNodeOp = Matrix.of fun ng m ↦ G.ghostNodeWeight ng m := by rfl

@[simp, grind =]
theorem ghostNodeOp_apply (ng : GhostedNode) (m : Node) :
    G.ghostNodeOp ng m = G.ghostNodeWeight ng m := by rfl

/-- Vector ghost-node interpolation matrix `I_{N,\mathrm{vec}}^{\tilde{N}}` applying
`ghostNodeOp` componentwise to `(u, v)`. -/
def ghostNodeVecOp : Matrix (Fin 2 × GhostedNode) (Fin 2 × Node) ℝ :=
  Matrix.of fun ⟨c₁, ng⟩ ⟨c₂, m⟩ ↦ if c₁ = c₂ then G.ghostNodeWeight ng m else 0

theorem ghostNodeVecOp_def :
    G.ghostNodeVecOp = Matrix.of fun ⟨c₁, ng⟩ ⟨c₂, m⟩ ↦
      if c₁ = c₂ then G.ghostNodeWeight ng m else 0 := by rfl

@[simp, grind =]
theorem ghostNodeVecOp_apply (c₁ c₂ : Fin 2) (ng : GhostedNode) (m : Node) :
    G.ghostNodeVecOp (c₁, ng) (c₂, m) = if c₁ = c₂ then G.ghostNodeWeight ng m else 0 := by rfl

/-- Staggered gradient matrix `G : ℝ^{\tilde{N}} → ℝ^{\tilde{E}}` evaluating
`(φ(n_+) - φ(n_-)) / h_e` on each ghosted edge `e`. -/
def staggeredGradMat [DecidableEq GhostedNode] : Matrix GhostedEdge GhostedNode ℝ :=
  Matrix.of fun e ng ↦
    (if ng = G.posEndpoint e then 1 / G.edgeLen e else 0) -
      (if ng = G.negEndpoint e then 1 / G.edgeLen e else 0)

theorem staggeredGradMat_def [DecidableEq GhostedNode] :
    G.staggeredGradMat = Matrix.of fun e ng ↦
      (if ng = G.posEndpoint e then 1 / G.edgeLen e else 0) -
        (if ng = G.negEndpoint e then 1 / G.edgeLen e else 0) := by rfl

@[simp, grind =]
theorem staggeredGradMat_apply [DecidableEq GhostedNode] (e : GhostedEdge) (ng : GhostedNode) :
    G.staggeredGradMat e ng =
      (if ng = G.posEndpoint e then 1 / G.edgeLen e else 0) -
        (if ng = G.negEndpoint e then 1 / G.edgeLen e else 0) := by rfl

/-- Weighted first-order staggered divergence matrix `D : ℝ^{\tilde{E}} → ℝ^N`. -/
def staggeredDivMat [DecidableEq GhostedEdge] : Matrix Node GhostedEdge ℝ :=
  Matrix.of fun i e ↦
    (if e = G.rightEdge i then 2 / (G.rightDist i + G.leftDist i) else 0) -
      (if e = G.leftEdge i then 2 / (G.rightDist i + G.leftDist i) else 0) +
      (if e = G.topEdge i then 2 / (G.topDist i + G.bottomDist i) else 0) -
      (if e = G.bottomEdge i then 2 / (G.topDist i + G.bottomDist i) else 0)

theorem staggeredDivMat_def [DecidableEq GhostedEdge] :
    G.staggeredDivMat = Matrix.of fun i e ↦
      (if e = G.rightEdge i then 2 / (G.rightDist i + G.leftDist i) else 0) -
        (if e = G.leftEdge i then 2 / (G.rightDist i + G.leftDist i) else 0) +
        (if e = G.topEdge i then 2 / (G.topDist i + G.bottomDist i) else 0) -
        (if e = G.bottomEdge i then 2 / (G.topDist i + G.bottomDist i) else 0) := by rfl

@[simp, grind =]
theorem staggeredDivMat_apply [DecidableEq GhostedEdge] (i : Node) (e : GhostedEdge) :
    G.staggeredDivMat i e =
      (if e = G.rightEdge i then 2 / (G.rightDist i + G.leftDist i) else 0) -
        (if e = G.leftEdge i then 2 / (G.rightDist i + G.leftDist i) else 0) +
        (if e = G.topEdge i then 2 / (G.topDist i + G.bottomDist i) else 0) -
        (if e = G.bottomEdge i then 2 / (G.topDist i + G.bottomDist i) else 0) := by rfl

/-- Symmetric midpoint interpolation `I_{\tilde{N}}^{\tilde{E}}` from ghosted nodal vector fields
`(u, v)` to ghosted staggered edges. -/
def interpGhostedNodeToEdge [DecidableEq GhostedNode] :
    Matrix GhostedEdge (Fin 2 × GhostedNode) ℝ :=
  Matrix.of fun e ⟨c, ng⟩ ↦
    if c = G.edgeAxis e then
      (if ng = G.negEndpoint e then (1 / 2 : ℝ) else 0) +
        (if ng = G.posEndpoint e then (1 / 2 : ℝ) else 0)
    else 0

theorem interpGhostedNodeToEdge_def [DecidableEq GhostedNode] :
    G.interpGhostedNodeToEdge = Matrix.of fun e ⟨c, ng⟩ ↦
      if c = G.edgeAxis e then
        (if ng = G.negEndpoint e then (1 / 2 : ℝ) else 0) +
          (if ng = G.posEndpoint e then (1 / 2 : ℝ) else 0)
      else 0 := by rfl

@[simp, grind =]
theorem interpGhostedNodeToEdge_apply [DecidableEq GhostedNode]
    (e : GhostedEdge) (c : Fin 2) (ng : GhostedNode) :
    G.interpGhostedNodeToEdge e (c, ng) =
      if c = G.edgeAxis e then
        (if ng = G.negEndpoint e then (1 / 2 : ℝ) else 0) +
          (if ng = G.posEndpoint e then (1 / 2 : ℝ) else 0)
      else 0 := by rfl

/-- Distance-weighted linear interpolation `I_{\tilde{E}}^N` from ghosted edges to real nodal
vectors `(g_x, g_y)`. -/
def interpGhostedEdgeToNode [DecidableEq GhostedEdge] :
    Matrix (Fin 2 × Node) GhostedEdge ℝ :=
  Matrix.of fun ⟨c, i⟩ e ↦
    if c = 0 then
      (if e = G.leftEdge i then G.rightDist i / (G.rightDist i + G.leftDist i) else 0) +
        (if e = G.rightEdge i then G.leftDist i / (G.rightDist i + G.leftDist i) else 0)
    else
      (if e = G.bottomEdge i then G.topDist i / (G.topDist i + G.bottomDist i) else 0) +
        (if e = G.topEdge i then G.bottomDist i / (G.topDist i + G.bottomDist i) else 0)

theorem interpGhostedEdgeToNode_def [DecidableEq GhostedEdge] :
    G.interpGhostedEdgeToNode = Matrix.of fun ⟨c, i⟩ e ↦
      if c = 0 then
        (if e = G.leftEdge i then G.rightDist i / (G.rightDist i + G.leftDist i) else 0) +
          (if e = G.rightEdge i then G.leftDist i / (G.rightDist i + G.leftDist i) else 0)
      else
        (if e = G.bottomEdge i then G.topDist i / (G.topDist i + G.bottomDist i) else 0) +
          (if e = G.topEdge i then G.bottomDist i / (G.topDist i + G.bottomDist i) else 0) := by
  rfl

@[simp, grind =]
theorem interpGhostedEdgeToNode_apply [DecidableEq GhostedEdge]
    (c : Fin 2) (i : Node) (e : GhostedEdge) :
    G.interpGhostedEdgeToNode (c, i) e =
      if c = 0 then
        (if e = G.leftEdge i then G.rightDist i / (G.rightDist i + G.leftDist i) else 0) +
          (if e = G.rightEdge i then G.leftDist i / (G.rightDist i + G.leftDist i) else 0)
      else
        (if e = G.bottomEdge i then G.topDist i / (G.topDist i + G.bottomDist i) else 0) +
          (if e = G.topEdge i then G.bottomDist i / (G.topDist i + G.bottomDist i) else 0) := by
  rfl

/-- Canonical restriction operator `I_{\tilde{E}}^E` from ghosted edges to real edges. -/
def restrictEdgeOp [DecidableEq GhostedEdge] : Matrix Edge GhostedEdge ℝ :=
  Matrix.of fun e eg ↦ if eg = G.embedEdge e then 1 else 0

theorem restrictEdgeOp_def [DecidableEq GhostedEdge] :
    G.restrictEdgeOp = Matrix.of fun e eg ↦ if eg = G.embedEdge e then 1 else 0 := by rfl

@[simp, grind =]
theorem restrictEdgeOp_apply [DecidableEq GhostedEdge] (e : Edge) (eg : GhostedEdge) :
    G.restrictEdgeOp e eg = if eg = G.embedEdge e then 1 else 0 := by rfl

/-- Direct pointwise nodal Laplacian matrix `L_N` matching the five-point ghosted stencil. -/
def nodalLaplacianMat [DecidableEq Node] : Matrix Node Node ℝ :=
  Matrix.of fun i m ↦
    2 / (G.rightDist i + G.leftDist i) *
      ((G.ghostNodeWeight (G.rightNode i) m - (if i = m then 1 else 0)) / G.rightDist i -
        ((if i = m then 1 else 0) - G.ghostNodeWeight (G.leftNode i) m) / G.leftDist i) +
      2 / (G.topDist i + G.bottomDist i) *
        ((G.ghostNodeWeight (G.topNode i) m - (if i = m then 1 else 0)) / G.topDist i -
          ((if i = m then 1 else 0) - G.ghostNodeWeight (G.bottomNode i) m) / G.bottomDist i)

theorem nodalLaplacianMat_def [DecidableEq Node] :
    G.nodalLaplacianMat = Matrix.of fun i m ↦
      2 / (G.rightDist i + G.leftDist i) *
        ((G.ghostNodeWeight (G.rightNode i) m - (if i = m then 1 else 0)) / G.rightDist i -
          ((if i = m then 1 else 0) - G.ghostNodeWeight (G.leftNode i) m) / G.leftDist i) +
        2 / (G.topDist i + G.bottomDist i) *
          ((G.ghostNodeWeight (G.topNode i) m - (if i = m then 1 else 0)) / G.topDist i -
            ((if i = m then 1 else 0) -
              G.ghostNodeWeight (G.bottomNode i) m) / G.bottomDist i) := by
  rfl

@[simp, grind =]
theorem nodalLaplacianMat_apply [DecidableEq Node] (i m : Node) :
    G.nodalLaplacianMat i m =
      2 / (G.rightDist i + G.leftDist i) *
        ((G.ghostNodeWeight (G.rightNode i) m - (if i = m then 1 else 0)) / G.rightDist i -
          ((if i = m then 1 else 0) - G.ghostNodeWeight (G.leftNode i) m) / G.leftDist i) +
        2 / (G.topDist i + G.bottomDist i) *
          ((G.ghostNodeWeight (G.topNode i) m - (if i = m then 1 else 0)) / G.topDist i -
            ((if i = m then 1 else 0) -
              G.ghostNodeWeight (G.bottomNode i) m) / G.bottomDist i) := by
  rfl

/-- Direct pointwise nodal divergence matrix `D_N` matching the central-difference stencil. -/
def nodalDivMat : Matrix Node (Fin 2 × Node) ℝ :=
  Matrix.of fun i ⟨c, m⟩ ↦
    if c = 0 then
      (G.ghostNodeWeight (G.rightNode i) m - G.ghostNodeWeight (G.leftNode i) m) /
        (G.rightDist i + G.leftDist i)
    else
      (G.ghostNodeWeight (G.topNode i) m - G.ghostNodeWeight (G.bottomNode i) m) /
        (G.topDist i + G.bottomDist i)

theorem nodalDivMat_def :
    G.nodalDivMat = Matrix.of fun i ⟨c, m⟩ ↦
      if c = 0 then
        (G.ghostNodeWeight (G.rightNode i) m - G.ghostNodeWeight (G.leftNode i) m) /
          (G.rightDist i + G.leftDist i)
      else
        (G.ghostNodeWeight (G.topNode i) m - G.ghostNodeWeight (G.bottomNode i) m) /
          (G.topDist i + G.bottomDist i) := by rfl

@[simp, grind =]
theorem nodalDivMat_apply (i : Node) (c : Fin 2) (m : Node) :
    G.nodalDivMat i (c, m) =
      if c = 0 then
        (G.ghostNodeWeight (G.rightNode i) m - G.ghostNodeWeight (G.leftNode i) m) /
          (G.rightDist i + G.leftDist i)
      else
        (G.ghostNodeWeight (G.topNode i) m - G.ghostNodeWeight (G.bottomNode i) m) /
          (G.topDist i + G.bottomDist i) := by rfl

/-- Direct pointwise nodal gradient matrix `G_N` matching the weighted central-difference
stencil. -/
def nodalGradMat [DecidableEq Node] : Matrix (Fin 2 × Node) Node ℝ :=
  Matrix.of fun ⟨c, i⟩ m ↦
    if c = 0 then
      G.leftDist i / (G.rightDist i + G.leftDist i) *
        ((G.ghostNodeWeight (G.rightNode i) m - (if i = m then 1 else 0)) / G.rightDist i) +
        G.rightDist i / (G.rightDist i + G.leftDist i) *
          (((if i = m then 1 else 0) - G.ghostNodeWeight (G.leftNode i) m) / G.leftDist i)
    else
      G.bottomDist i / (G.topDist i + G.bottomDist i) *
        ((G.ghostNodeWeight (G.topNode i) m - (if i = m then 1 else 0)) / G.topDist i) +
        G.topDist i / (G.topDist i + G.bottomDist i) *
          (((if i = m then 1 else 0) - G.ghostNodeWeight (G.bottomNode i) m) / G.bottomDist i)

theorem nodalGradMat_def [DecidableEq Node] :
    G.nodalGradMat = Matrix.of fun ⟨c, i⟩ m ↦
      if c = 0 then
        G.leftDist i / (G.rightDist i + G.leftDist i) *
          ((G.ghostNodeWeight (G.rightNode i) m - (if i = m then 1 else 0)) / G.rightDist i) +
          G.rightDist i / (G.rightDist i + G.leftDist i) *
            (((if i = m then 1 else 0) - G.ghostNodeWeight (G.leftNode i) m) / G.leftDist i)
      else
        G.bottomDist i / (G.topDist i + G.bottomDist i) *
          ((G.ghostNodeWeight (G.topNode i) m - (if i = m then 1 else 0)) / G.topDist i) +
          G.topDist i / (G.topDist i + G.bottomDist i) *
            (((if i = m then 1 else 0) -
              G.ghostNodeWeight (G.bottomNode i) m) / G.bottomDist i) := by
  rfl

@[simp, grind =]
theorem nodalGradMat_apply [DecidableEq Node] (c : Fin 2) (i m : Node) :
    G.nodalGradMat (c, i) m =
      if c = 0 then
        G.leftDist i / (G.rightDist i + G.leftDist i) *
          ((G.ghostNodeWeight (G.rightNode i) m - (if i = m then 1 else 0)) / G.rightDist i) +
          G.rightDist i / (G.rightDist i + G.leftDist i) *
            (((if i = m then 1 else 0) - G.ghostNodeWeight (G.leftNode i) m) / G.leftDist i)
      else
        G.bottomDist i / (G.topDist i + G.bottomDist i) *
          ((G.ghostNodeWeight (G.topNode i) m - (if i = m then 1 else 0)) / G.topDist i) +
          G.topDist i / (G.topDist i + G.bottomDist i) *
            (((if i = m then 1 else 0) -
              G.ghostNodeWeight (G.bottomNode i) m) / G.bottomDist i) := by
  rfl

end Operators

end AdaptiveGrid2D

end AdaptiveGrid

end

end Papers.arxiv_2306_09957
