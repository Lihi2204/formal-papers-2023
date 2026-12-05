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
public import Papers.arxiv_2306_09957.AdaptiveStability
public import Papers.arxiv_2306_09957.ProjectionOperators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Concrete Non-Uniform Periodic and Dirichlet Stencil Witnesses

Concrete non-uniform grid witnesses accompanying the adaptive projection and stability theory for
Matthew Blomquist, Scott R. West, Adam L. Binswanger, and Maxime Theillard, *Stable nodal
projection method on octree grids* (`arXiv:2306.09957`, `main.tex`),
formalized under standard Lean axioms:

1. **Joint non-vacuity on a non-uniform periodic `AdaptiveGrid2D`**:
   `nonUniformPeriodicGrid2D`, `nonUniformPeriodicSolver`, `nonUniformPeriodicSolver_def`,
   `nonUniformPeriodicGrid2D_not_neg_transpose`, `nonUniformPeriodicGrid2D_solver_eq`,
   `nonUniformPeriodicGrid2D_spectralRadius_eq`, and `nonUniformPeriodicGrid2D_stability`.
2. **Non-uniform Dirichlet stencil counterexample to limit orthogonality**:
   `nonUniformDirichletStagGrad`, `nonUniformDirichletStagDiv`, `nonUniformDirichletInterpNE`,
   `nonUniformDirichletInterpEN`, `nonUniformDirichletLaplacian`, `nonUniformDirichletDiv`,
   `nonUniformDirichletGrad`, `nonUniformDirichletProj`, `nonUniformDirichletProjLimit`,
   `nonUniformDirichlet_stencil_matches`, `nonUniformDirichlet_factorizations`, and
   `nonUniformDirichlet_oblique_limit_counterexample`.

## Source correspondence

In `main.tex` (`arXiv:2306.09957`):

* Section `\label{sec:pres_and_gen_prop}` (`lines 329–357`):
  `nonUniformDirichlet_stencil_matches`, `nonUniformDirichlet_factorizations`, and
  `nonUniformDirichlet_oblique_limit_counterexample`.
* Section 3.3.4 (`lines 515–596`):
  `nonUniformPeriodicGrid2D_not_neg_transpose`, `nonUniformPeriodicGrid2D_solver_eq`,
  `nonUniformPeriodicGrid2D_spectralRadius_eq`, and `nonUniformPeriodicGrid2D_stability`.

## Formalization notes

* Statement discrepancy in Section `\label{sec:pres_and_gen_prop}` (`lines 342–356`): the text
  claims that whenever the iterated nodal projection converges, its limit is the canonical
  orthogonal projection onto the incompressible subspace. On the non-uniform Dirichlet stencil grid
  with spacings `[1, 1, 2, 1]` built from the paper's own nodal Laplacian, divergence, and gradient
  stencils (`nonUniformDirichlet_oblique_limit_counterexample`), $L_N$ is invertible,
  $\ker G_N = \{0\}$, and $P_N^k$ converges to a rank-1 projection $P_\infty$ onto $\ker D_N$, yet
  $P_\infty$ is oblique (`¬ P_inf.IsSymm`, with inner product $-81 / 128 \neq 0$ on `![0, 1, 0]`).
  See `Papers/arxiv_2306_09957/README.md` for full details.
-/

public section

namespace Papers.arxiv_2306_09957

noncomputable section

open Filter
open scoped BigOperators Matrix NNReal ENNReal Topology

/-! ### 1. Joint Intended-Domain Non-Vacuity on a Non-Uniform `AdaptiveGrid2D` -/

section NonUniformPeriodicWitness

/-- Non-uniform periodic 2D grid on `3` nodes and `6` edges with spacing jump `1 : 1 : 2` along
both coordinate axes, modeling a sheared periodic torus where negative-transpose symmetry fails
while the spectral-radius stability condition holds strictly with `ρ(ε Q) = 5 / 6 < 1`. -/
def nonUniformPeriodicGrid2D : AdaptiveGrid2D (Fin 3) (Fin 3) (Fin 6) (Fin 6) where
  embedNode := id
  embedEdge := id
  embedEdge_injective := Function.injective_id
  ghostNodeWeight n m := if n = m then 1 else 0
  ghostNodeWeight_embedNode_self n := by simp
  ghostNodeWeight_embedNode_ne n m h := by simp [h]
  edgeAxis e := if e.1 < 3 then 0 else 1
  negEndpoint e := match e.1 with | 0 | 3 => 0 | 1 | 4 => 1 | _ => 2
  posEndpoint e := match e.1 with | 0 | 3 => 1 | 1 | 4 => 2 | _ => 0
  edgeLen e := if e.1 = 2 ∨ e.1 = 5 then 2 else 1
  edgeLen_pos e := by split_ifs <;> norm_num
  endpoints_ne e := by fin_cases e <;> decide
  leftEdge i := match i.1 with | 0 => 2 | 1 => 0 | _ => 1
  rightEdge i := match i.1 with | 0 => 0 | 1 => 1 | _ => 2
  bottomEdge i := match i.1 with | 0 => 5 | 1 => 3 | _ => 4
  topEdge i := match i.1 with | 0 => 3 | 1 => 4 | _ => 5
  leftEdge_axis i := by fin_cases i <;> decide
  rightEdge_axis i := by fin_cases i <;> decide
  bottomEdge_axis i := by fin_cases i <;> decide
  topEdge_axis i := by fin_cases i <;> decide
  leftEdge_pos i := by fin_cases i <;> decide
  rightEdge_neg i := by fin_cases i <;> decide
  bottomEdge_pos i := by fin_cases i <;> decide
  topEdge_neg i := by fin_cases i <;> decide

/-- Pinned discrete Poisson solver (`φ 0 = 0`) for `nonUniformPeriodicGrid2D`. -/
def nonUniformPeriodicSolver : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 1 | 1, 2 => -(3 / 8) | 2, 1 => -(1 / 4) | 2, 2 => -(3 / 4) | _, _ => 0

/-- Definitional expansion of `nonUniformPeriodicSolver`. -/
theorem nonUniformPeriodicSolver_def :
    nonUniformPeriodicSolver = Matrix.of fun i j ↦ match i.1, j.1 with
      | 1, 1 | 1, 2 => -(3 / 8 : ℝ) | 2, 1 => -(1 / 4) | 2, 2 => -(3 / 4) | _, _ => 0 := by rfl

private lemma map_ofReal_mul {m n p : Type*} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma nonUniformPeriodicGrid2D_dists :
    (nonUniformPeriodicGrid2D.leftDist 0 = 2 ∧ nonUniformPeriodicGrid2D.rightDist 0 = 1 ∧
      nonUniformPeriodicGrid2D.bottomDist 0 = 2 ∧ nonUniformPeriodicGrid2D.topDist 0 = 1) ∧
    (nonUniformPeriodicGrid2D.leftDist 1 = 1 ∧ nonUniformPeriodicGrid2D.rightDist 1 = 1 ∧
      nonUniformPeriodicGrid2D.bottomDist 1 = 1 ∧ nonUniformPeriodicGrid2D.topDist 1 = 1) ∧
    (nonUniformPeriodicGrid2D.leftDist 2 = 1 ∧ nonUniformPeriodicGrid2D.rightDist 2 = 2 ∧
      nonUniformPeriodicGrid2D.bottomDist 2 = 1 ∧ nonUniformPeriodicGrid2D.topDist 2 = 2) := by
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

private lemma nonUniformPeriodicGrid2D_nodes :
    (nonUniformPeriodicGrid2D.leftNode 0 = 2 ∧ nonUniformPeriodicGrid2D.rightNode 0 = 1 ∧
      nonUniformPeriodicGrid2D.bottomNode 0 = 2 ∧ nonUniformPeriodicGrid2D.topNode 0 = 1) ∧
    (nonUniformPeriodicGrid2D.leftNode 1 = 0 ∧ nonUniformPeriodicGrid2D.rightNode 1 = 2 ∧
      nonUniformPeriodicGrid2D.bottomNode 1 = 0 ∧ nonUniformPeriodicGrid2D.topNode 1 = 2) ∧
    (nonUniformPeriodicGrid2D.leftNode 2 = 1 ∧ nonUniformPeriodicGrid2D.rightNode 2 = 0 ∧
      nonUniformPeriodicGrid2D.bottomNode 2 = 1 ∧ nonUniformPeriodicGrid2D.topNode 2 = 0) := by
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

private lemma nonUniformPeriodicGrid2D_ghostNodeOp_eq :
    nonUniformPeriodicGrid2D.ghostNodeOp = 1 := by
  ext i j; rw [AdaptiveGrid2D.ghostNodeOp_apply, Matrix.one_apply]; rfl

private lemma nonUniformPeriodicGrid2D_ghostNodeVecOp_eq :
    nonUniformPeriodicGrid2D.ghostNodeVecOp = 1 := by
  ext ⟨c₁, i⟩ ⟨c₂, j⟩; rw [AdaptiveGrid2D.ghostNodeVecOp_apply, Matrix.one_apply]
  by_cases hc : c₁ = c₂ <;> simp [hc, nonUniformPeriodicGrid2D]

/-- Negative-transpose symmetry fails on `nonUniformPeriodicGrid2D` because of the `1 : 2`
spacing jump at node `0`. -/
theorem nonUniformPeriodicGrid2D_not_neg_transpose :
    nonUniformPeriodicGrid2D.staggeredDivMatᵀ ≠
      -(nonUniformPeriodicGrid2D.staggeredGradMat.submatrix id
        nonUniformPeriodicGrid2D.embedNode) := by
  apply nonUniformPeriodicGrid2D.staggeredDivMat_transpose_ne_neg_grad_of_ne (i := 0)
  rw [nonUniformPeriodicGrid2D_dists.1.1, nonUniformPeriodicGrid2D_dists.1.2.1]
  norm_num

private def fin6Mod3 (i : Fin 6) : Fin 3 := ⟨i.1 % 3, Nat.mod_lt _ (by decide)⟩

private def blockRepeat (B : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ B (fin6Mod3 i) (fin6Mod3 j)

private def blockDiagRepeat (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ if (i.1 < 3 ↔ j.1 < 3) then A (fin6Mod3 i) (fin6Mod3 j) else 0

private def rowRepeat (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ A (fin6Mod3 i) j

private def colRepeat (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ A i (fin6Mod3 j)

private lemma rowRepeat_mul_colRepeat (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    rowRepeat A * colRepeat B = blockRepeat (A * B) := by
  ext i j
  simp [Matrix.mul_apply, rowRepeat, colRepeat, blockRepeat]

private lemma rowRepeat_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    rowRepeat A * B = rowRepeat (A * B) := by
  ext i j
  simp [Matrix.mul_apply, rowRepeat]

private lemma fin6Mod3_vals :
    fin6Mod3 0 = 0 ∧ fin6Mod3 1 = 1 ∧ fin6Mod3 2 = 2 ∧
      fin6Mod3 3 = 0 ∧ fin6Mod3 4 = 1 ∧ fin6Mod3 5 = 2 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma blockRepeat_mul_blockRepeat (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    blockRepeat A * blockRepeat B = (2 : ℝ) • blockRepeat (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, blockRepeat, Matrix.of_apply,
    Fin.sum_univ_six, Fin.sum_univ_three, fin6Mod3_vals]
  ring

private lemma blockDiagRepeat_mul_blockRepeat (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    blockDiagRepeat A * blockRepeat B = blockRepeat (A * B) := by
  ext i j
  by_cases hi : i.1 < 3
  · simp [Matrix.mul_apply, blockDiagRepeat, blockRepeat, Fin.sum_univ_six, Fin.sum_univ_three,
      fin6Mod3_vals, hi]
  · simp [Matrix.mul_apply, blockDiagRepeat, blockRepeat, Fin.sum_univ_six, Fin.sum_univ_three,
      fin6Mod3_vals, hi]

private def nonUniformPeriodicDivBlock : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 | 2, 2 => 2 / 3 | 0, 2 | 2, 1 => -(2 / 3) | 1, 1 => 1 | 1, 0 => -1 | _, _ => 0

private def nonUniformPeriodicGradBlock : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 | 1, 1 => -1 | 0, 1 | 1, 2 => 1 | 2, 0 => 1 / 2 | 2, 2 => -(1 / 2) | _, _ => 0

private def nonUniformPeriodicCompBlock : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 | 1, 1 => 3 / 8 | 0, 1 | 1, 0 | 2, 0 | 2, 1 => -(1 / 8)
    | 0, 2 | 1, 2 => -(1 / 4) | _, _ => 1 / 4

private def nonUniformPeriodicInterpBlock : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 | 1, 1 => 7 / 12 | 0, 1 | 1, 0 => 1 / 4 | 0, 2 | 1, 2 => 1 / 6 | _, _ => 1 / 3

private def nonUniformPeriodicErrBlock : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 | 1, 1 => 5 / 24 | 0, 1 | 1, 0 => -(1 / 8) | 0, 2 | 1, 2 => -(1 / 12)
    | 2, 0 | 2, 1 => -(1 / 6) | _, _ => 1 / 3

private def nonUniformPeriodicErrMat : Matrix (Fin 6) (Fin 6) ℝ :=
  blockRepeat nonUniformPeriodicErrBlock

private lemma nonUniformPeriodicGrid2D_staggeredDiv_eq :
    nonUniformPeriodicGrid2D.staggeredDivMat = colRepeat nonUniformPeriodicDivBlock := by
  obtain ⟨⟨hl0, hr0, hb0, ht0⟩, ⟨hl1, hr1, hb1, ht1⟩, ⟨hl2, hr2, hb2, ht2⟩⟩ :=
    nonUniformPeriodicGrid2D_dists
  ext i e
  fin_cases i
  · change nonUniformPeriodicGrid2D.staggeredDivMat 0 e = colRepeat nonUniformPeriodicDivBlock 0 e
    rw [AdaptiveGrid2D.staggeredDivMat_apply, hl0, hr0, hb0, ht0]
    fin_cases e <;> simp [nonUniformPeriodicGrid2D, colRepeat, fin6Mod3,
      nonUniformPeriodicDivBlock] <;> norm_num
  · change nonUniformPeriodicGrid2D.staggeredDivMat 1 e = colRepeat nonUniformPeriodicDivBlock 1 e
    rw [AdaptiveGrid2D.staggeredDivMat_apply, hl1, hr1, hb1, ht1]
    fin_cases e <;> simp [nonUniformPeriodicGrid2D, colRepeat, fin6Mod3,
      nonUniformPeriodicDivBlock] <;> norm_num
  · change nonUniformPeriodicGrid2D.staggeredDivMat 2 e = colRepeat nonUniformPeriodicDivBlock 2 e
    rw [AdaptiveGrid2D.staggeredDivMat_apply, hl2, hr2, hb2, ht2]
    fin_cases e <;> simp [nonUniformPeriodicGrid2D, colRepeat, fin6Mod3,
      nonUniformPeriodicDivBlock] <;> norm_num

private lemma nonUniformPeriodicGrid2D_staggeredGrad_eq :
    nonUniformPeriodicGrid2D.staggeredGradMat = rowRepeat nonUniformPeriodicGradBlock := by
  ext e j
  rw [AdaptiveGrid2D.staggeredGradMat_apply]
  fin_cases e <;> fin_cases j <;>
    simp [nonUniformPeriodicGrid2D, rowRepeat, fin6Mod3, nonUniformPeriodicGradBlock]

private lemma colRepeat_mul_rowRepeat (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    colRepeat A * rowRepeat B = (2 : ℝ) • (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, colRepeat, rowRepeat,
    Matrix.of_apply, Fin.sum_univ_six, Fin.sum_univ_three, fin6Mod3_vals]
  ring

private lemma nonUniformPeriodicGrid2D_laplacian_eq :
    nonUniformPeriodicGrid2D.nodalLaplacianMat = Matrix.of fun (i j : Fin 3) ↦
      match i.1, j.1 with
      | 0, 0 => (-2 : ℝ) | 0, 1 => 4 / 3 | 0, 2 => 2 / 3
      | 1, 0 => 2        | 1, 1 => -4    | 1, 2 => 2
      | 2, 0 => 2 / 3    | 2, 1 => 4 / 3 | _, _ => -2 := by
  rw [nonUniformPeriodicGrid2D.nodalLaplacianMat_eq, nonUniformPeriodicGrid2D_ghostNodeOp_eq,
    Matrix.mul_one, nonUniformPeriodicGrid2D_staggeredDiv_eq,
    nonUniformPeriodicGrid2D_staggeredGrad_eq, colRepeat_mul_rowRepeat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nonUniformPeriodicDivBlock, nonUniformPeriodicGradBlock, Matrix.mul_apply,
      Fin.sum_univ_three] <;> norm_num

/-- Exact pinned Poisson solver identity `L_N * S * D = D` on `nonUniformPeriodicGrid2D`. -/
theorem nonUniformPeriodicGrid2D_solver_eq :
    nonUniformPeriodicGrid2D.nodalLaplacianMat * nonUniformPeriodicSolver *
        nonUniformPeriodicGrid2D.staggeredDivMat =
      nonUniformPeriodicGrid2D.staggeredDivMat := by
  have hblk : nonUniformPeriodicGrid2D.nodalLaplacianMat * nonUniformPeriodicSolver *
      nonUniformPeriodicDivBlock = nonUniformPeriodicDivBlock := by
    rw [nonUniformPeriodicGrid2D_laplacian_eq, nonUniformPeriodicSolver_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nonUniformPeriodicDivBlock, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  rw [nonUniformPeriodicGrid2D_staggeredDiv_eq]
  ext i e
  simpa [Matrix.mul_apply, colRepeat] using congrFun (congrFun hblk i) (fin6Mod3 e)

private lemma nonUniformPeriodicGrid2D_comp_eq :
    nonUniformPeriodicGrid2D.ghostEdgeComp nonUniformPeriodicSolver =
      blockRepeat nonUniformPeriodicCompBlock := by
  have hblk : nonUniformPeriodicGradBlock * nonUniformPeriodicSolver *
      nonUniformPeriodicDivBlock = nonUniformPeriodicCompBlock := by
    rw [nonUniformPeriodicSolver_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nonUniformPeriodicGradBlock, nonUniformPeriodicDivBlock, nonUniformPeriodicCompBlock,
        Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  rw [AdaptiveGrid2D.ghostEdgeComp_def, ghostEdgeComplement_def,
    nonUniformPeriodicGrid2D_ghostNodeOp_eq, Matrix.mul_one,
    nonUniformPeriodicGrid2D_staggeredGrad_eq, nonUniformPeriodicGrid2D_staggeredDiv_eq,
    rowRepeat_mul, rowRepeat_mul_colRepeat, hblk]

private lemma nonUniformPeriodicGrid2D_interpRoundTrip_eq :
    nonUniformPeriodicGrid2D.interpRoundTrip = blockDiagRepeat nonUniformPeriodicInterpBlock := by
  obtain ⟨⟨hl0, hr0, hb0, ht0⟩, ⟨hl1, hr1, hb1, ht1⟩, ⟨hl2, hr2, hb2, ht2⟩⟩ :=
    nonUniformPeriodicGrid2D_dists
  rw [AdaptiveGrid2D.interpRoundTrip_def, nonUniformPeriodicGrid2D_ghostNodeVecOp_eq,
    Matrix.mul_one]
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp only [AdaptiveGrid2D.interpGhostedNodeToEdge_apply,
    AdaptiveGrid2D.interpGhostedEdgeToNode_apply, hl0, hr0, hb0, ht0, hl1, hr1, hb1, ht1,
    hl2, hr2, hb2, ht2]
  fin_cases i <;> fin_cases j <;>
    simp [nonUniformPeriodicGrid2D, blockDiagRepeat, fin6Mod3,
      nonUniformPeriodicInterpBlock] <;> norm_num

private lemma nonUniformPeriodicGrid2D_err_mul_comp_eq :
    nonUniformPeriodicGrid2D.interpErr *
        nonUniformPeriodicGrid2D.ghostEdgeComp nonUniformPeriodicSolver =
      nonUniformPeriodicErrMat := by
  have hblk : nonUniformPeriodicCompBlock -
      nonUniformPeriodicInterpBlock * nonUniformPeriodicCompBlock =
      nonUniformPeriodicErrBlock := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nonUniformPeriodicCompBlock, nonUniformPeriodicInterpBlock, nonUniformPeriodicErrBlock,
        Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  rw [AdaptiveGrid2D.interpErr_def, nonUniformPeriodicGrid2D_interpRoundTrip_eq,
    nonUniformPeriodicGrid2D_comp_eq, Matrix.sub_mul, Matrix.one_mul,
    blockDiagRepeat_mul_blockRepeat, nonUniformPeriodicErrMat, ← hblk]
  ext i j
  rfl

private lemma nonUniformPeriodicErrMat_poly :
    nonUniformPeriodicErrMat *
        (nonUniformPeriodicErrMat - (2 / 3 : ℝ) • 1) *
        (nonUniformPeriodicErrMat - (5 / 6 : ℝ) • 1) = 0 := by
  have hB3 : (4 : ℝ) • (nonUniformPeriodicErrBlock * nonUniformPeriodicErrBlock *
      nonUniformPeriodicErrBlock) -
      (3 : ℝ) • (nonUniformPeriodicErrBlock * nonUniformPeriodicErrBlock) +
      (5 / 9 : ℝ) • nonUniformPeriodicErrBlock = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nonUniformPeriodicErrBlock, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hT2 : nonUniformPeriodicErrMat * nonUniformPeriodicErrMat =
      (2 : ℝ) • blockRepeat (nonUniformPeriodicErrBlock * nonUniformPeriodicErrBlock) :=
    blockRepeat_mul_blockRepeat nonUniformPeriodicErrBlock nonUniformPeriodicErrBlock
  have hT3 : nonUniformPeriodicErrMat * nonUniformPeriodicErrMat * nonUniformPeriodicErrMat =
      (4 : ℝ) • blockRepeat
        (nonUniformPeriodicErrBlock * nonUniformPeriodicErrBlock * nonUniformPeriodicErrBlock) := by
    rw [hT2, Matrix.smul_mul, nonUniformPeriodicErrMat, blockRepeat_mul_blockRepeat, smul_smul]
    norm_num
  have hexpand : nonUniformPeriodicErrMat * (nonUniformPeriodicErrMat - (2 / 3 : ℝ) • 1) *
      (nonUniformPeriodicErrMat - (5 / 6 : ℝ) • 1) =
      nonUniformPeriodicErrMat * nonUniformPeriodicErrMat * nonUniformPeriodicErrMat -
        (3 / 2 : ℝ) • (nonUniformPeriodicErrMat * nonUniformPeriodicErrMat) +
        (5 / 9 : ℝ) • nonUniformPeriodicErrMat := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hexpand, hT3, hT2, smul_smul]
  have hcoeff : (3 / 2 : ℝ) * 2 = 3 := by norm_num
  rw [hcoeff]
  ext i j
  have hij := congrFun (congrFun hB3 (fin6Mod3 i)) (fin6Mod3 j)
  simpa [nonUniformPeriodicErrMat, blockRepeat] using hij

/-- Exact spectral radius `5 / 6 < 1` of the error operator `ε * Q_{\tilde{E}}` on
`nonUniformPeriodicGrid2D`. -/
theorem nonUniformPeriodicGrid2D_spectralRadius_eq :
    spectralRadius ℂ
        ((nonUniformPeriodicGrid2D.interpErr *
          nonUniformPeriodicGrid2D.ghostEdgeComp nonUniformPeriodicSolver).map Complex.ofReal) =
        ((5 / 6 : ℝ≥0) : ℝ≥0∞) ∧
      spectralRadius ℂ
        ((nonUniformPeriodicGrid2D.interpErr *
          nonUniformPeriodicGrid2D.ghostEdgeComp nonUniformPeriodicSolver).map Complex.ofReal) <
        1 := by
  rw [nonUniformPeriodicGrid2D_err_mul_comp_eq]
  set T : Matrix (Fin 6) (Fin 6) ℝ := nonUniformPeriodicErrMat
  set TC : Matrix (Fin 6) (Fin 6) ℂ := T.map Complex.ofReal
  have hmap_sub : ∀ c : ℝ,
      (T - c • (1 : Matrix (Fin 6) (Fin 6) ℝ)).map Complex.ofReal =
        TC - (c : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := fun c ↦ by
    ext i j
    by_cases hij : i = j <;> simp [TC, hij]
  have hpolyC : TC * (TC - (2 / 3 : ℂ) • 1) * (TC - (5 / 6 : ℂ) • 1) = 0 := by
    have hmap := congrArg (Matrix.map · Complex.ofReal) nonUniformPeriodicErrMat_poly
    rw [map_ofReal_mul, map_ofReal_mul, hmap_sub, hmap_sub] at hmap
    simpa [TC] using hmap
  have hle : spectralRadius ℂ TC ≤ ((5 / 6 : ℝ≥0) : ℝ≥0∞) := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    obtain ⟨v, hv, hTv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    have hpoly_v : (μ * (μ - 2 / 3) * (μ - 5 / 6)) • v = 0 := by
      have h1 : (TC - (5 / 6 : ℂ) • 1) *ᵥ v = (μ - 5 / 6) • v := by
        rw [Matrix.sub_mulVec, hTv, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
      have h2 : (TC - (2 / 3 : ℂ) • 1) *ᵥ ((TC - (5 / 6 : ℂ) • 1) *ᵥ v) =
          ((μ - 2 / 3) * (μ - 5 / 6)) • v := by
        rw [h1, Matrix.mulVec_smul, Matrix.sub_mulVec, hTv, Matrix.smul_mulVec,
          Matrix.one_mulVec, ← sub_smul, smul_smul, mul_comm]
      have h3 : (TC * (TC - (2 / 3 : ℂ) • 1) * (TC - (5 / 6 : ℂ) • 1)) *ᵥ v =
          (μ * (μ - 2 / 3) * (μ - 5 / 6)) • v := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h2,
          Matrix.mulVec_smul, hTv, smul_smul, mul_comm, mul_assoc]
      rw [hpolyC, Matrix.zero_mulVec] at h3
      exact h3.symm
    have hroot : μ * (μ - 2 / 3) * (μ - 5 / 6) = 0 :=
      (smul_eq_zero.mp hpoly_v).resolve_right hv
    rcases mul_eq_zero.mp hroot with h12 | h3
    · rcases mul_eq_zero.mp h12 with rfl | h2
      · simp
      · have hμ2 : μ = 2 / 3 := sub_eq_zero.mp h2
        rw [hμ2]
        have hnn : (‖(2 / 3 : ℂ)‖₊ : ℝ≥0) ≤ (5 / 6 : ℝ≥0) := by
          rw [← NNReal.coe_le_coe]
          norm_num
        exact_mod_cast hnn
    · have hμ3 : μ = 5 / 6 := sub_eq_zero.mp h3
      rw [hμ3]
      have hnn : (‖(5 / 6 : ℂ)‖₊ : ℝ≥0) = (5 / 6 : ℝ≥0) := by
        apply NNReal.eq
        norm_num
      exact_mod_cast hnn.le
  let v : Fin 6 → ℂ := fun i ↦ if i.1 % 3 = 2 then 4 else -1
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h2 := congrFun h0 2
    norm_num [v] at h2
  have hTv : TC *ᵥ v = (5 / 6 : ℂ) • v := by
    ext i
    fin_cases i <;>
      simp [TC, T, v, Matrix.mulVec, dotProduct, Fin.sum_univ_six, nonUniformPeriodicErrMat,
        blockRepeat, fin6Mod3, nonUniformPeriodicErrBlock] <;> norm_num
  have hmem : (5 / 6 : ℂ) ∈ spectrum ℂ TC :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hTv⟩
  have hge : ((5 / 6 : ℝ≥0) : ℝ≥0∞) ≤ spectralRadius ℂ TC := by
    rw [spectralRadius_eq_of_unital]
    have hnn : (‖(5 / 6 : ℂ)‖₊ : ℝ≥0) = (5 / 6 : ℝ≥0) := by
      apply NNReal.eq
      norm_num
    calc
      ((5 / 6 : ℝ≥0) : ℝ≥0∞) = (‖(5 / 6 : ℂ)‖₊ : ℝ≥0∞) := by exact_mod_cast hnn.symm
      _ ≤ ⨆ k ∈ spectrum ℂ TC, (‖k‖₊ : ℝ≥0∞) :=
        le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ TC) ↦ (‖k‖₊ : ℝ≥0∞)) (5 / 6 : ℂ) hmem
  have heq : spectralRadius ℂ TC = ((5 / 6 : ℝ≥0) : ℝ≥0∞) := le_antisymm hle hge
  refine ⟨heq, ?_⟩
  rw [heq]
  have hlt : ((5 / 6 : ℝ≥0) : ℝ≥0) < 1 := by
    rw [← NNReal.coe_lt_coe]
    norm_num
  exact_mod_cast hlt

/-- Joint intended-domain non-vacuity of the adaptive stability theorem on
`nonUniformPeriodicGrid2D` with `nonUniformPeriodicSolver`: the ghosted-edge projection is
idempotent, `M ^ k` converges to `P_{\tilde{E}} * (1 - ε * Q_{\tilde{E}})⁻¹`, every complex
compressible eigenpair `(μ, X)` of `collocatedProj` with `μ ≠ 1` satisfies `‖μ‖ < 1`, and there
exists a concrete nontrivial compressible eigenpair `(2 / 3, X)` of `collocatedProj`. -/
theorem nonUniformPeriodicGrid2D_stability :
    let G := nonUniformPeriodicGrid2D
    let S := nonUniformPeriodicSolver
    G.ghostEdgeProj S * G.ghostEdgeProj S = G.ghostEdgeProj S ∧
      Tendsto (fun k : ℕ ↦ (G.adaptiveIterOp S) ^ k) atTop
        (nhds (G.ghostEdgeProj S * (1 - G.interpErr * G.ghostEdgeComp S)⁻¹)) ∧
      (∀ (X : Fin 2 × Fin 3 → ℂ) (μ : ℂ),
        (G.collocatedProj S).map Complex.ofReal *ᵥ X = μ • X →
        G.nodalDivMat.map Complex.ofReal *ᵥ X ≠ 0 →
        μ ≠ 1 → ‖μ‖ < 1) ∧
      ∃ X : Fin 2 × Fin 3 → ℝ,
        G.nodalDivMat *ᵥ X ≠ 0 ∧ G.collocatedProj S *ᵥ X = (2 / 3 : ℝ) • X := by
  dsimp only
  have hS := nonUniformPeriodicGrid2D_solver_eq
  have hrho := nonUniformPeriodicGrid2D_spectralRadius_eq.2
  obtain ⟨hlim, heig⟩ := nonUniformPeriodicGrid2D.stability_of_spectralRadius_lt_one hS hrho
  refine ⟨nonUniformPeriodicGrid2D.ghostEdgeProj_mul_self hS, hlim, heig, ?_⟩
  obtain ⟨⟨hl0, hr0, hb0, ht0⟩, ⟨hl1, hr1, hb1, ht1⟩, ⟨hl2, hr2, hb2, ht2⟩⟩ :=
    nonUniformPeriodicGrid2D_dists
  obtain ⟨⟨nl0, nr0, nb0, nt0⟩, ⟨nl1, nr1, nb1, nt1⟩, ⟨nl2, nr2, nb2, nt2⟩⟩ :=
    nonUniformPeriodicGrid2D_nodes
  let X : Fin 2 × Fin 3 → ℝ := fun p ↦ if p.2 = 0 then 1 else if p.2 = 2 then -1 else 0
  have hDvec : nonUniformPeriodicGrid2D.nodalDivMat *ᵥ X = ![2 / 3, -2, 2 / 3] := by
    ext i
    fin_cases i
    · change (nonUniformPeriodicGrid2D.nodalDivMat *ᵥ X) 0 = 2 / 3
      rw [AdaptiveGrid2D.nodalDivMat_mulVec, nonUniformPeriodicGrid2D_ghostNodeOp_eq,
        Matrix.one_mulVec, hl0, hr0, hb0, ht0, nl0, nr0, nb0, nt0]
      simp [stencilDiv_def, X]; norm_num
    · change (nonUniformPeriodicGrid2D.nodalDivMat *ᵥ X) 1 = -2
      rw [AdaptiveGrid2D.nodalDivMat_mulVec, nonUniformPeriodicGrid2D_ghostNodeOp_eq,
        Matrix.one_mulVec, hl1, hr1, hb1, ht1, nl1, nr1, nb1, nt1]
      simp [stencilDiv_def, X]; norm_num
    · change (nonUniformPeriodicGrid2D.nodalDivMat *ᵥ X) 2 = 2 / 3
      rw [AdaptiveGrid2D.nodalDivMat_mulVec, nonUniformPeriodicGrid2D_ghostNodeOp_eq,
        Matrix.one_mulVec, hl2, hr2, hb2, ht2, nl2, nr2, nb2, nt2]
      simp [stencilDiv_def, X]; norm_num
  have hDX : nonUniformPeriodicGrid2D.nodalDivMat *ᵥ X ≠ 0 := fun h0 ↦ by
    have hpt := congrFun (hDvec.symm.trans h0) 1
    norm_num at hpt
  have hSDvec : nonUniformPeriodicSolver *ᵥ (nonUniformPeriodicGrid2D.nodalDivMat *ᵥ X) =
      ![0, 1 / 2, 0] := by
    rw [hDvec]
    ext i
    fin_cases i <;>
      simp [nonUniformPeriodicSolver_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      norm_num
  have hPX : nonUniformPeriodicGrid2D.collocatedProj nonUniformPeriodicSolver *ᵥ X =
      (2 / 3 : ℝ) • X := by
    rw [AdaptiveGrid2D.collocatedProj_def, nodalProjection_mulVec, hSDvec]
    ext ⟨c, i⟩
    fin_cases c <;> fin_cases i
    · change X (0, 0) - (nonUniformPeriodicGrid2D.nodalGradMat *ᵥ ![0, 1 / 2, 0]) (0, 0) = _
      rw [AdaptiveGrid2D.nodalGradMat_mulVec_x, nonUniformPeriodicGrid2D_ghostNodeOp_eq,
        Matrix.one_mulVec, hl0, hr0, nl0, nr0]
      simp [stencilGradX_def, X]; norm_num
    · change X (0, 1) - (nonUniformPeriodicGrid2D.nodalGradMat *ᵥ ![0, 1 / 2, 0]) (0, 1) = _
      rw [AdaptiveGrid2D.nodalGradMat_mulVec_x, nonUniformPeriodicGrid2D_ghostNodeOp_eq,
        Matrix.one_mulVec, hl1, hr1, nl1, nr1]
      simp [stencilGradX_def, X]
    · change X (0, 2) - (nonUniformPeriodicGrid2D.nodalGradMat *ᵥ ![0, 1 / 2, 0]) (0, 2) = _
      rw [AdaptiveGrid2D.nodalGradMat_mulVec_x, nonUniformPeriodicGrid2D_ghostNodeOp_eq,
        Matrix.one_mulVec, hl2, hr2, nl2, nr2]
      simp [stencilGradX_def, X]; norm_num
    · change X (1, 0) - (nonUniformPeriodicGrid2D.nodalGradMat *ᵥ ![0, 1 / 2, 0]) (1, 0) = _
      rw [AdaptiveGrid2D.nodalGradMat_mulVec_y, nonUniformPeriodicGrid2D_ghostNodeOp_eq,
        Matrix.one_mulVec, hb0, ht0, nb0, nt0]
      simp [stencilGradY_def, X]; norm_num
    · change X (1, 1) - (nonUniformPeriodicGrid2D.nodalGradMat *ᵥ ![0, 1 / 2, 0]) (1, 1) = _
      rw [AdaptiveGrid2D.nodalGradMat_mulVec_y, nonUniformPeriodicGrid2D_ghostNodeOp_eq,
        Matrix.one_mulVec, hb1, ht1, nb1, nt1]
      simp [stencilGradY_def, X]
    · change X (1, 2) - (nonUniformPeriodicGrid2D.nodalGradMat *ᵥ ![0, 1 / 2, 0]) (1, 2) = _
      rw [AdaptiveGrid2D.nodalGradMat_mulVec_y, nonUniformPeriodicGrid2D_ghostNodeOp_eq,
        Matrix.one_mulVec, hb2, ht2, nb2, nt2]
      simp [stencilGradY_def, X]; norm_num
  exact ⟨X, hDX, hPX⟩

end NonUniformPeriodicWitness

/-! ### 2. Non-Uniform Dirichlet Stencil Grid Counterexample to Limit Orthogonality -/

section NonUniformDirichletCounterexample

/-- Staggered gradient matrix `G : ℝ^3 → ℝ^4` on the non-uniform Dirichlet grid `[0, 5]` with
interior nodes at `x = 1, 2, 4`, cell spacings `[1, 1, 2, 1]`, and `φ(0) = φ(5) = 0`. -/
def nonUniformDirichletStagGrad : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun e j ↦ match e.1, j.1 with
    | 0, 0 => 1 | 1, 0 => -1 | 1, 1 => 1 | 2, 1 => -(1 / 2) | 2, 2 => 1 / 2 | 3, 2 => -1
    | _, _ => 0

/-- Definitional expansion of `nonUniformDirichletStagGrad`. -/
theorem nonUniformDirichletStagGrad_def :
    nonUniformDirichletStagGrad = Matrix.of fun e j ↦ match e.1, j.1 with
      | 0, 0 => (1 : ℝ) | 1, 0 => -1 | 1, 1 => 1 | 2, 1 => -(1 / 2) | 2, 2 => 1 / 2 | 3, 2 => -1
      | _, _ => 0 := by rfl

/-- Weighted staggered divergence matrix `D : ℝ^4 → ℝ^3` on the non-uniform Dirichlet grid
`[0, 5]` with cell spacings `[1, 1, 2, 1]`. -/
def nonUniformDirichletStagDiv : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i e ↦ match i.1, e.1 with
    | 0, 0 => -1 | 0, 1 => 1 | 1, 1 => -(2 / 3) | 1, 2 => 2 / 3 | 2, 2 => -(2 / 3) | 2, 3 => 2 / 3
    | _, _ => 0

/-- Definitional expansion of `nonUniformDirichletStagDiv`. -/
theorem nonUniformDirichletStagDiv_def :
    nonUniformDirichletStagDiv = Matrix.of fun i e ↦ match i.1, e.1 with
      | 0, 0 => (-1 : ℝ) | 0, 1 => 1 | 1, 1 => -(2 / 3) | 1, 2 => 2 / 3
      | 2, 2 => -(2 / 3) | 2, 3 => 2 / 3 | _, _ => 0 := by rfl

/-- Midpoint node-to-edge interpolation matrix `I_N^E : ℝ^3 → ℝ^4` on the non-uniform Dirichlet
grid `[0, 5]` with `u(0) = u(5) = 0`. -/
def nonUniformDirichletInterpNE : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun e j ↦ match e.1, j.1 with
    | 0, 0 | 1, 0 | 1, 1 | 2, 1 | 2, 2 | 3, 2 => 1 / 2
    | _, _ => 0

/-- Definitional expansion of `nonUniformDirichletInterpNE`. -/
theorem nonUniformDirichletInterpNE_def :
    nonUniformDirichletInterpNE = Matrix.of fun e j ↦ match e.1, j.1 with
      | 0, 0 | 1, 0 | 1, 1 | 2, 1 | 2, 2 | 3, 2 => (1 / 2 : ℝ) | _, _ => 0 := by rfl

/-- Distance-weighted edge-to-node interpolation matrix `I_E^N : ℝ^4 → ℝ^3` on the non-uniform
Dirichlet grid `[0, 5]` with cell spacings `[1, 1, 2, 1]`. -/
def nonUniformDirichletInterpEN : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i e ↦ match i.1, e.1 with
    | 0, 0 | 0, 1 => 1 / 2 | 1, 1 | 2, 3 => 2 / 3 | 1, 2 | 2, 2 => 1 / 3 | _, _ => 0

/-- Definitional expansion of `nonUniformDirichletInterpEN`. -/
theorem nonUniformDirichletInterpEN_def :
    nonUniformDirichletInterpEN = Matrix.of fun i e ↦ match i.1, e.1 with
      | 0, 0 | 0, 1 => (1 / 2 : ℝ) | 1, 1 | 2, 3 => 2 / 3 | 1, 2 | 2, 2 => 1 / 3 | _, _ => 0 := by
  rfl

/-- Nodal Laplacian matrix `L_N` on `[0, 5]` with interior nodes `x = 1, 2, 4` and homogeneous
Dirichlet boundary conditions `φ(0) = φ(5) = 0`. -/
def nonUniformDirichletLaplacian : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => -2 | 0, 1 => 1 | 1, 0 => 2 / 3 | 1, 1 | 2, 2 => -1 | 1, 2 | 2, 1 => 1 / 3 | _, _ => 0

/-- Definitional expansion of `nonUniformDirichletLaplacian`. -/
theorem nonUniformDirichletLaplacian_def :
    nonUniformDirichletLaplacian = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => (-2 : ℝ) | 0, 1 => 1 | 1, 0 => 2 / 3 | 1, 1 | 2, 2 => -1 | 1, 2 | 2, 1 => 1 / 3
      | _, _ => 0 := by rfl

/-- Central-difference nodal divergence matrix `D_N` on `[0, 5]` with interior nodes `x = 1, 2, 4`
and `u(0) = u(5) = 0`. -/
def nonUniformDirichletDiv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 1 => 1 / 2 | 1, 0 | 2, 1 => -(1 / 3) | 1, 2 => 1 / 3 | _, _ => 0

/-- Definitional expansion of `nonUniformDirichletDiv`. -/
theorem nonUniformDirichletDiv_def :
    nonUniformDirichletDiv = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 1 => (1 / 2 : ℝ) | 1, 0 | 2, 1 => -(1 / 3) | 1, 2 => 1 / 3 | _, _ => 0 := by rfl

/-- Distance-weighted second-order nodal gradient matrix `G_N` on `[0, 5]` with interior nodes
`x = 1, 2, 4` and `φ(0) = φ(5) = 0`. -/
def nonUniformDirichletGrad : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 1 | 1, 1 => 1 / 2 | 1, 0 => -(2 / 3) | 1, 2 => 1 / 6
    | 2, 1 => -(1 / 6) | 2, 2 => -(1 / 2) | _, _ => 0

/-- Definitional expansion of `nonUniformDirichletGrad`. -/
theorem nonUniformDirichletGrad_def :
    nonUniformDirichletGrad = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 1 | 1, 1 => (1 / 2 : ℝ) | 1, 0 => -(2 / 3) | 1, 2 => 1 / 6
      | 2, 1 => -(1 / 6) | 2, 2 => -(1 / 2) | _, _ => 0 := by rfl

/-- Collocated nodal projection operator `P_N = 1 - G_N * L_N⁻¹ * D_N` on the non-uniform
Dirichlet stencil grid `[0, 5]`. -/
def nonUniformDirichletProj : Matrix (Fin 3) (Fin 3) ℝ :=
  nodalProjection nonUniformDirichletGrad nonUniformDirichletLaplacian⁻¹ nonUniformDirichletDiv

/-- Definitional expansion of `nonUniformDirichletProj`. -/
theorem nonUniformDirichletProj_def :
    nonUniformDirichletProj =
      nodalProjection nonUniformDirichletGrad nonUniformDirichletLaplacian⁻¹
        nonUniformDirichletDiv := by rfl

/-- Explicit rank-1 oblique limit projection `P_∞ = lim_{k → ∞} P_N^k` onto `ker D_N = span
{![1, 0, 1]}` for the non-uniform Dirichlet stencil grid `[0, 5]`. -/
def nonUniformDirichletProjLimit : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 | 2, 0 => 1 / 4 | 0, 1 | 2, 1 => 9 / 16 | 0, 2 | 2, 2 => 3 / 4 | _, _ => 0

/-- Definitional expansion of `nonUniformDirichletProjLimit`. -/
theorem nonUniformDirichletProjLimit_def :
    nonUniformDirichletProjLimit = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 | 2, 0 => (1 / 4 : ℝ) | 0, 1 | 2, 1 => 9 / 16 | 0, 2 | 2, 2 => 3 / 4
      | _, _ => 0 := by rfl

/-- Pointwise agreement of `nonUniformDirichletLaplacian`, `nonUniformDirichletDiv`, and
`nonUniformDirichletGrad` with the paper's adaptive stencils `stencilLaplacian`, `stencilDiv`, and
`stencilGradX` on the non-uniform Dirichlet grid `[0, 5]` with spacings `[1, 1, 2, 1]` and
homogeneous boundary values `0`. -/
theorem nonUniformDirichlet_stencil_matches (φ u : Fin 3 → ℝ) :
    ((nonUniformDirichletLaplacian *ᵥ φ) 0 =
        stencilLaplacian 1 1 1 1 0 (φ 1) (φ 0) (φ 0) (φ 0) ∧
      (nonUniformDirichletLaplacian *ᵥ φ) 1 =
        stencilLaplacian 1 2 1 1 (φ 0) (φ 2) (φ 1) (φ 1) (φ 1) ∧
      (nonUniformDirichletLaplacian *ᵥ φ) 2 =
        stencilLaplacian 2 1 1 1 (φ 1) 0 (φ 2) (φ 2) (φ 2)) ∧
    ((nonUniformDirichletDiv *ᵥ u) 0 = stencilDiv 1 1 1 1 0 (u 1) 0 0 ∧
      (nonUniformDirichletDiv *ᵥ u) 1 = stencilDiv 1 2 1 1 (u 0) (u 2) 0 0 ∧
      (nonUniformDirichletDiv *ᵥ u) 2 = stencilDiv 2 1 1 1 (u 1) 0 0 0) ∧
    ((nonUniformDirichletGrad *ᵥ φ) 0 = stencilGradX 1 1 0 (φ 1) (φ 0) ∧
      (nonUniformDirichletGrad *ᵥ φ) 1 = stencilGradX 1 2 (φ 0) (φ 2) (φ 1) ∧
      (nonUniformDirichletGrad *ᵥ φ) 2 = stencilGradX 2 1 (φ 1) 0 (φ 2)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    (simp [nonUniformDirichletLaplacian_def, nonUniformDirichletDiv_def,
      nonUniformDirichletGrad_def, stencilLaplacian_def, stencilDiv_def, stencilGradX_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring)

/-- Exact staggered operator factorizations `L_N = D * G`, `D_N = D * I_N^E`, `G_N = I_E^N * G`,
and failure of negative-transpose symmetry `Dᵀ ≠ -G` on the non-uniform Dirichlet stencil grid. -/
theorem nonUniformDirichlet_factorizations :
    nonUniformDirichletLaplacian = nonUniformDirichletStagDiv * nonUniformDirichletStagGrad ∧
      nonUniformDirichletDiv = nonUniformDirichletStagDiv * nonUniformDirichletInterpNE ∧
      nonUniformDirichletGrad = nonUniformDirichletInterpEN * nonUniformDirichletStagGrad ∧
      nonUniformDirichletStagDivᵀ ≠ -nonUniformDirichletStagGrad := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [nonUniformDirichletLaplacian_def, nonUniformDirichletStagDiv_def,
        nonUniformDirichletStagGrad_def, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [nonUniformDirichletDiv_def, nonUniformDirichletStagDiv_def,
        nonUniformDirichletInterpNE_def, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [nonUniformDirichletGrad_def, nonUniformDirichletInterpEN_def,
        nonUniformDirichletStagGrad_def, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  · intro heq; have h11 := congrFun (congrFun heq 1) 1
    simp [nonUniformDirichletStagDiv_def, nonUniformDirichletStagGrad_def] at h11; norm_num at h11

private def nonUniformDirichletLaplacianInv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => -(4 / 5) | 0, 1 => -(9 / 10) | 0, 2 => -(3 / 10) | 1, 0 | 1, 2 | 2, 1 => -(3 / 5)
    | 1, 1 => -(9 / 5) | 2, 0 => -(1 / 5) | _, _ => -(6 / 5)

private def nonUniformDirichletEigU : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 | 2, 0 => 1 | 0, 1 => 3 | 0, 2 => -21 | 1, 0 => 0 | 1, 1 => -4 | 1, 2 => -16
    | 2, 1 => 2 | _, _ => 19

private def nonUniformDirichletEigUInv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1 / 4 | 0, 1 => 9 / 16 | 0, 2 => 3 / 4 | 1, 0 => 1 / 11 | 1, 1 => -(5 / 22)
    | 1, 2 => -(1 / 11) | 2, 0 => -(1 / 44) | 2, 1 => -(1 / 176) | _, _ => 1 / 44

private lemma nonUniformDirichletLaplacian_mul_inv :
    nonUniformDirichletLaplacian * nonUniformDirichletLaplacianInv = 1 ∧
      nonUniformDirichletLaplacianInv * nonUniformDirichletLaplacian = 1 := by
  refine ⟨?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [nonUniformDirichletLaplacian_def, nonUniformDirichletLaplacianInv, Matrix.mul_apply,
      Fin.sum_univ_three] <;> norm_num)

private lemma nonUniformDirichletProj_eq_explicit :
    nonUniformDirichletProj = Matrix.of fun (i j : Fin 3) ↦ match i.1, j.1 with
      | 0, 0 => (7 / 10 : ℝ) | 0, 1 => 1 / 20 | 0, 2 => 3 / 10 | 1, 0 => -(2 / 15)
      | 1, 1 | 2, 2 => 4 / 5 | 1, 2 | 2, 1 => 2 / 15 | _, _ => 1 / 5 := by
  have hinv := Matrix.inv_eq_right_inv nonUniformDirichletLaplacian_mul_inv.1
  rw [nonUniformDirichletProj_def, nodalProjection_def, hinv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [nonUniformDirichletGrad_def, nonUniformDirichletLaplacianInv,
      nonUniformDirichletDiv_def, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private lemma nonUniformDirichlet_eigU_mul_inv :
    nonUniformDirichletEigU * nonUniformDirichletEigUInv = 1 ∧
      nonUniformDirichletEigUInv * nonUniformDirichletEigU = 1 := by
  refine ⟨?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [nonUniformDirichletEigU, nonUniformDirichletEigUInv, Matrix.mul_apply,
      Fin.sum_univ_three] <;> norm_num)

private def nonUniformDirichletDiagPow (k : ℕ) : Fin 3 → ℝ
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => (5 / 6 : ℝ) ^ k | ⟨2, _⟩ => (7 / 15 : ℝ) ^ k

private lemma nonUniformDirichletProj_diag :
    nonUniformDirichletProj =
      nonUniformDirichletEigU * Matrix.diagonal (nonUniformDirichletDiagPow 1) *
        nonUniformDirichletEigUInv := by
  rw [nonUniformDirichletProj_eq_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nonUniformDirichletEigU, nonUniformDirichletEigUInv, nonUniformDirichletDiagPow,
      Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private lemma nonUniformDirichletProj_pow (k : ℕ) :
    nonUniformDirichletProj ^ k =
      nonUniformDirichletEigU * Matrix.diagonal (nonUniformDirichletDiagPow k) *
        nonUniformDirichletEigUInv := by
  induction k with
  | zero =>
    have hdiag : Matrix.diagonal (nonUniformDirichletDiagPow 0) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [nonUniformDirichletDiagPow]
    rw [pow_zero, hdiag, Matrix.mul_one, nonUniformDirichlet_eigU_mul_inv.1]
  | succ k ih =>
    rw [pow_succ, ih, nonUniformDirichletProj_diag]
    calc
      nonUniformDirichletEigU * Matrix.diagonal (nonUniformDirichletDiagPow k) *
          nonUniformDirichletEigUInv *
          (nonUniformDirichletEigU * Matrix.diagonal (nonUniformDirichletDiagPow 1) *
            nonUniformDirichletEigUInv)
          = nonUniformDirichletEigU *
              (Matrix.diagonal (nonUniformDirichletDiagPow k) *
                ((nonUniformDirichletEigUInv * nonUniformDirichletEigU) *
                  Matrix.diagonal (nonUniformDirichletDiagPow 1))) *
              nonUniformDirichletEigUInv := by
            simp only [Matrix.mul_assoc]
      _ = nonUniformDirichletEigU * Matrix.diagonal (nonUniformDirichletDiagPow (k + 1)) *
            nonUniformDirichletEigUInv := by
            rw [nonUniformDirichlet_eigU_mul_inv.2, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
            have hd : (fun i ↦ nonUniformDirichletDiagPow k i * nonUniformDirichletDiagPow 1 i) =
                nonUniformDirichletDiagPow (k + 1) := by
              ext i; fin_cases i <;> simp [nonUniformDirichletDiagPow, pow_succ]
            rw [hd]

private lemma nonUniformDirichletProjLimit_diag :
    nonUniformDirichletProjLimit =
      nonUniformDirichletEigU * Matrix.diagonal (fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else 0) *
        nonUniformDirichletEigUInv := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nonUniformDirichletProjLimit_def, nonUniformDirichletEigU, nonUniformDirichletEigUInv,
      Matrix.mul_apply, Fin.sum_univ_three]

/-- Genuine non-uniform Dirichlet stencil counterexample to limit orthogonality: on the
3-interior-node grid `[0, 5]` with spacings `[1, 1, 2, 1]`, the nodal Laplacian `L_N` is
invertible, `ker G_N = {0}`, `P_N ^ k` converges to the rank-1 idempotent `P_∞` onto `ker D_N`,
yet `P_∞` is oblique (`¬ P_∞.IsSymm`) and fails orthogonality on `![0, 1, 0]` with inner product
`-81 / 128 ≠ 0`. -/
theorem nonUniformDirichlet_oblique_limit_counterexample :
    IsUnit nonUniformDirichletLaplacian ∧
      (∀ φ : Fin 3 → ℝ, nonUniformDirichletGrad *ᵥ φ = 0 → φ = 0) ∧
      nonUniformDirichletProjLimit * nonUniformDirichletProjLimit = nonUniformDirichletProjLimit ∧
      Tendsto (fun k : ℕ ↦ nonUniformDirichletProj ^ k) atTop (nhds nonUniformDirichletProjLimit) ∧
      (∀ u : Fin 3 → ℝ, nonUniformDirichletProjLimit *ᵥ u = u ↔ nonUniformDirichletDiv *ᵥ u = 0) ∧
      (∀ u : Fin 3 → ℝ, nonUniformDirichletDiv *ᵥ (nonUniformDirichletProjLimit *ᵥ u) = 0) ∧
      ¬ nonUniformDirichletProjLimit.IsSymm ∧
      (nonUniformDirichletProjLimit *ᵥ ![0, 1, 0]) ⬝ᵥ
          (![0, 1, 0] - nonUniformDirichletProjLimit *ᵥ ![0, 1, 0]) = -(81 / 128) ∧
      (nonUniformDirichletProjLimit *ᵥ ![0, 1, 0]) ⬝ᵥ
          (![0, 1, 0] - nonUniformDirichletProjLimit *ᵥ ![0, 1, 0]) ≠ 0 := by
  have hunit : IsUnit nonUniformDirichletLaplacian :=
    isUnit_iff_exists.mpr ⟨nonUniformDirichletLaplacianInv,
      nonUniformDirichletLaplacian_mul_inv.1, nonUniformDirichletLaplacian_mul_inv.2⟩
  have hker : ∀ φ : Fin 3 → ℝ, nonUniformDirichletGrad *ᵥ φ = 0 → φ = 0 := fun φ hφ ↦ by
    have h0 := congrFun hφ 0; have h1 := congrFun hφ 1; have h2 := congrFun hφ 2
    simp [nonUniformDirichletGrad_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
    ext i; fin_cases i <;> dsimp <;> linarith
  have hlim : Tendsto (fun k : ℕ ↦ nonUniformDirichletProj ^ k) atTop
      (nhds nonUniformDirichletProjLimit) := by
    have hdiag_lim : Tendsto (fun k : ℕ ↦ Matrix.diagonal (nonUniformDirichletDiagPow k)) atTop
        (nhds (Matrix.diagonal (fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else 0))) := by
      refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.diagonal_apply, nonUniformDirichletDiagPow]
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (5 / 6 : ℝ))
          (by norm_num) (by norm_num)
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (7 / 15 : ℝ))
          (by norm_num) (by norm_num)
    have hcont : Continuous (fun D : Matrix (Fin 3) (Fin 3) ℝ ↦
        nonUniformDirichletEigU * D * nonUniformDirichletEigUInv) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ by simp only [Matrix.mul_apply]; fun_prop
    have hcomp := (hcont.tendsto _).comp hdiag_lim
    rw [← nonUniformDirichletProjLimit_diag] at hcomp
    simpa only [Function.comp_def, ← nonUniformDirichletProj_pow] using hcomp
  have hidem := (nodalProjection_limit_idempotent hlim).1
  have hLSD : nonUniformDirichletLaplacian * nonUniformDirichletLaplacian⁻¹ *
      nonUniformDirichletDiv = nonUniformDirichletDiv := by
    rw [Matrix.mul_nonsing_inv nonUniformDirichletLaplacian
      (nonUniformDirichletLaplacian.isUnit_iff_isUnit_det.mp hunit), Matrix.one_mul]
  have hfix := nodalProjection_mulVec_eq_self_iff_of_ker hker hLSD
  obtain ⟨hinf_fix, hinf_div⟩ := nodalProjection_limit_fixed_iff_and_div_eq_zero hlim hfix
  have hnot_symm : ¬ nonUniformDirichletProjLimit.IsSymm := fun hsymm ↦ by
    have h10 := congrFun (congrFun hsymm.eq 1) 0
    simp [nonUniformDirichletProjLimit_def] at h10
  have hPv : nonUniformDirichletProjLimit *ᵥ ![0, 1, 0] = ![9 / 16, 0, 9 / 16] := by
    ext i; fin_cases i <;>
      simp [nonUniformDirichletProjLimit_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hdot : (nonUniformDirichletProjLimit *ᵥ ![0, 1, 0]) ⬝ᵥ
      (![0, 1, 0] - nonUniformDirichletProjLimit *ᵥ ![0, 1, 0]) = -(81 / 128) := by
    rw [hPv]; simp [dotProduct, Fin.sum_univ_three]; norm_num
  exact ⟨hunit, hker, hidem, hlim, hinf_fix, hinf_div, hnot_symm, hdot, by rw [hdot]; norm_num⟩

end NonUniformDirichletCounterexample

end

end Papers.arxiv_2306_09957
