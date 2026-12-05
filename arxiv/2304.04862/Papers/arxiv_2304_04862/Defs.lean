/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orazio Pinti, Assad A. Oberai, "A few-shot
   graph Laplacian-based approach for improving the accuracy of low-fidelity data",
   arXiv:2304.04862 (v1), https://arxiv.org/abs/2304.04862. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph Laplacian-Based Bi-Fidelity Model Definitions and Spectral Identities

Core definitions and algebraic identities for the graph Laplacian-based bi-fidelity method of
Pinti and Oberai (`arXiv:2304.04862v1`): Gaussian affinity kernel, weighted graph adjacency and
degree matrices, parameterized graph Laplacians, Dirichlet quadratic form, constant zero-mode
eigenfunction, softmax influence functions, bi-fidelity transformation, parameter-coordinate
invariance, and the spectral expansion of the Laplacian regularization functional.

## Main declarations

- `Papers.arxiv_2304_04862.gaussianKernel`: Gaussian distance kernel
  $d(r) = \exp(-r^2 / \sigma^2)$.
- `Papers.arxiv_2304_04862.adjacencyMatrix`, `Papers.arxiv_2304_04862.gaussianAdjacencyMatrix`:
  weighted graph adjacency matrix $W_{ij} = d(\|\bar{\bm{u}}^i - \bar{\bm{u}}^j\|_2)$.
- `Papers.arxiv_2304_04862.degreeVec`, `Papers.arxiv_2304_04862.degreeMatrix`:
  vertex degrees $D_{ii} = \sum_j W_{ij}$ and diagonal degree matrix $\bm{D}$.
- `Papers.arxiv_2304_04862.normalizedGraphLaplacian`,
  `Papers.arxiv_2304_04862.unnormalizedGraphLaplacian`,
  `Papers.arxiv_2304_04862.symNormalizedGraphLaplacian`:
  the two-parameter family $\bm{L} = \bm{D}^{-p}(\bm{D} - \bm{W})\bm{D}^{-q}$ and its unnormalized
  ($p = q = 0$) and symmetric normalized ($p = q = 1/2$) specializations.
- `Papers.arxiv_2304_04862.toResistorNetwork`,
  `Papers.arxiv_2304_04862.dotProduct_unnormalizedGraphLaplacian_mulVec`,
  `Papers.arxiv_2304_04862.unnormalizedGraphLaplacian_posSemidef`,
  `Papers.arxiv_2304_04862.eigenvalue_eq_half_sum_sq`,
  `Papers.arxiv_2304_04862.unnormalizedGraphLaplacian_mulVec_const_unit`:
  bridge to `ElectricalNetwork.ResistorNetwork`, Dirichlet quadratic form identity, positive
  semidefiniteness, eigenvalue energy formula, and unit constant zero-mode eigenvector.
- `Papers.arxiv_2304_04862.auxFunction`, `Papers.arxiv_2304_04862.influenceFunction`,
  `Papers.arxiv_2304_04862.biFidelityPoint`,
  `Papers.arxiv_2304_04862.biFidelityPoint_coord_eq_of_anchor_coord_eq`:
  auxiliary spectral combinations $v_i^{(j)}$, softmax partition-of-unity influence functions
  $\psi_i^{(j)}$, bi-fidelity point transformation $\bm{w}^i$, and parameter-coordinate invariance.
- `Papers.arxiv_2304_04862.dataMisfitLoss`, `Papers.arxiv_2304_04862.regLoss`,
  `Papers.arxiv_2304_04862.totalObjective`, `Papers.arxiv_2304_04862.spectralRegLoss`,
  `Papers.arxiv_2304_04862.regLoss_eq_spectralRegLoss`:
  data misfit loss $\mathsf{J}_{\mathrm{data}}$, Laplacian regularization loss
  $\mathsf{J}_{\mathrm{reg}}$, total objective $\mathsf{J}$, and its diagonal spectral form.

## Source correspondence

Compiled `templateArxiv.tex` (`arXiv:2304.04862v1`):
- `eq:adj`, `eq:degree_mat`, `eq:GL` (Section 2, lines 110--123): `adjacencyMatrix`,
  `degreeVec`, `degreeMatrix`, `normalizedGraphLaplacian`.
- `eq:eigenprob`, `eq:quad_form` (Section 2, lines 126--140):
  `dotProduct_unnormalizedGraphLaplacian_mulVec`, `eigenvalue_eq_half_sum_sq`,
  `unnormalizedGraphLaplacian_mulVec_const_unit`.
- `eq:distance` (Section 3, lines 156--159): `gaussianKernel`, `gaussianAdjacencyMatrix`.
- `eq:mftransf`, `eq:defpsi`, `eq:defv` (Section 3, lines 177--188): `biFidelityPoint`,
  `influenceFunction`, `auxFunction`, `sum_influenceFunction_eq_one`.
- `eq:defpi`, `eq:piterm-data`, `eq:piterm-reg`, `eq:piterm-reg2` (Section 3, lines 192--208):
  `totalObjective`, `dataMisfitLoss`, `regLoss`, `spectralRegLoss`, `regLoss_eq_spectralRegLoss`.
- Appendix H (`appx_dataspace`, line 819): `biFidelityPoint_coord_eq_of_anchor_coord_eq`.

## Formalization Notes

None for the definitions and identities in this module.
-/

public section

namespace Papers.arxiv_2304_04862

/-! ### 1. Gaussian Kernel, Weighted Graph Adjacency, Degree, and Graph Laplacians -/

/-- Gaussian affinity kernel $d(r) = \exp(-r^2 / \sigma^2)$ with length scale $\sigma$. -/
noncomputable def gaussianKernel (σ r : ℝ) : ℝ :=
  Real.exp (-r ^ 2 / σ ^ 2)

/-- Definitional expansion of `gaussianKernel`. -/
lemma gaussianKernel_def (σ r : ℝ) :
    gaussianKernel σ r = Real.exp (-r ^ 2 / σ ^ 2) := by
  rw [gaussianKernel]

/-- The Gaussian kernel is strictly positive for all $\sigma$ and $r$. -/
theorem gaussianKernel_pos (σ r : ℝ) : 0 < gaussianKernel σ r := by
  rw [gaussianKernel_def]
  exact Real.exp_pos _

/-- The Gaussian kernel evaluates to $1$ at $r = 0$. -/
@[simp, grind =]
theorem gaussianKernel_zero (σ : ℝ) : gaussianKernel σ 0 = 1 := by
  simp [gaussianKernel_def]

/-- The Gaussian kernel is symmetric in $r$. -/
@[simp, grind =]
theorem gaussianKernel_neg (σ r : ℝ) : gaussianKernel σ (-r) = gaussianKernel σ r := by
  simp [gaussianKernel_def]

/-- The Gaussian kernel is bounded above by $1$. -/
theorem gaussianKernel_le_one (σ r : ℝ) : gaussianKernel σ r ≤ 1 := by
  rw [gaussianKernel_def, Real.exp_le_one_iff]
  have hnum : -r ^ 2 ≤ 0 := neg_nonpos.mpr (sq_nonneg r)
  exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg σ)

/-- The Gaussian kernel is monotonically decreasing on $[0, \infty)$. -/
theorem gaussianKernel_antitoneOn (σ : ℝ) :
    AntitoneOn (gaussianKernel σ) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  rw [gaussianKernel_def, gaussianKernel_def, Real.exp_le_exp]
  have hsq : r₁ ^ 2 ≤ r₂ ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg hr₁, abs_of_nonneg hr₂]
    exact hle)
  exact div_le_div_of_nonneg_right (neg_le_neg hsq) (sq_nonneg σ)

/-- Weighted graph adjacency matrix $W_{ij} = d(\|\bar{\bm{u}}^i - \bar{\bm{u}}^j\|_2)$ on a
point cloud $\{\bar{\bm{u}}^i\}_{i=1}^{\bar{N}} \subset \mathbb{R}^D$. -/
noncomputable def adjacencyMatrix {NBar D : ℕ} (d : ℝ → ℝ)
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) : Matrix (Fin NBar) (Fin NBar) ℝ :=
  Matrix.of fun i j ↦ d ‖uBar i - uBar j‖

/-- Definitional expansion of `adjacencyMatrix`. -/
lemma adjacencyMatrix_def {NBar D : ℕ} (d : ℝ → ℝ)
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) :
    adjacencyMatrix d uBar = Matrix.of fun i j ↦ d ‖uBar i - uBar j‖ := by
  rw [adjacencyMatrix]

/-- Entrywise evaluation of `adjacencyMatrix`. -/
@[simp, grind =]
lemma adjacencyMatrix_apply {NBar D : ℕ} (d : ℝ → ℝ)
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (i j : Fin NBar) :
    adjacencyMatrix d uBar i j = d ‖uBar i - uBar j‖ := by
  rw [adjacencyMatrix_def, Matrix.of_apply]

/-- Any distance-based adjacency matrix is symmetric. -/
theorem adjacencyMatrix_isSymm {NBar D : ℕ} (d : ℝ → ℝ)
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) :
    (adjacencyMatrix d uBar).IsSymm := by
  ext i j
  simp [norm_sub_rev]

/-- Gaussian-kernel weighted adjacency matrix on $\{\bar{\bm{u}}^i\}_{i=1}^{\bar{N}}$. -/
noncomputable def gaussianAdjacencyMatrix {NBar D : ℕ} (σ : ℝ)
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) : Matrix (Fin NBar) (Fin NBar) ℝ :=
  adjacencyMatrix (gaussianKernel σ) uBar

/-- Definitional expansion of `gaussianAdjacencyMatrix`. -/
lemma gaussianAdjacencyMatrix_def {NBar D : ℕ} (σ : ℝ)
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) :
    gaussianAdjacencyMatrix σ uBar = adjacencyMatrix (gaussianKernel σ) uBar := by
  rw [gaussianAdjacencyMatrix]

/-- Entrywise evaluation of `gaussianAdjacencyMatrix`. -/
@[simp, grind =]
lemma gaussianAdjacencyMatrix_apply {NBar D : ℕ} (σ : ℝ)
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (i j : Fin NBar) :
    gaussianAdjacencyMatrix σ uBar i j = gaussianKernel σ ‖uBar i - uBar j‖ := by
  rw [gaussianAdjacencyMatrix_def, adjacencyMatrix_apply]

/-- Every entry of `gaussianAdjacencyMatrix` is strictly positive. -/
theorem gaussianAdjacencyMatrix_pos {NBar D : ℕ} (σ : ℝ)
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (i j : Fin NBar) :
    0 < gaussianAdjacencyMatrix σ uBar i j :=
  gaussianKernel_pos σ _

/-- Vertex degree vector $D_{ii} = \sum_{j=1}^{\bar{N}} W_{ij}$. -/
def degreeVec {NBar : ℕ} (W : Matrix (Fin NBar) (Fin NBar) ℝ) : Fin NBar → ℝ :=
  fun i ↦ ∑ j : Fin NBar, W i j

/-- Definitional expansion of `degreeVec`. -/
lemma degreeVec_def {NBar : ℕ} (W : Matrix (Fin NBar) (Fin NBar) ℝ) :
    degreeVec W = fun i ↦ ∑ j : Fin NBar, W i j := by
  ext i
  rw [degreeVec]

/-- Pointwise evaluation of `degreeVec`. -/
@[simp, grind =]
lemma degreeVec_apply {NBar : ℕ} (W : Matrix (Fin NBar) (Fin NBar) ℝ) (i : Fin NBar) :
    degreeVec W i = ∑ j : Fin NBar, W i j := by
  rw [degreeVec]

/-- Diagonal degree matrix $\bm{D} = \mathrm{diag}(D_{11}, \dots, D_{\bar{N}\bar{N}})$. -/
def degreeMatrix {NBar : ℕ} (W : Matrix (Fin NBar) (Fin NBar) ℝ) :
    Matrix (Fin NBar) (Fin NBar) ℝ :=
  Matrix.diagonal (degreeVec W)

/-- Definitional expansion of `degreeMatrix`. -/
lemma degreeMatrix_def {NBar : ℕ} (W : Matrix (Fin NBar) (Fin NBar) ℝ) :
    degreeMatrix W = Matrix.diagonal (degreeVec W) := by
  rw [degreeMatrix]

/-- Entrywise evaluation of `degreeMatrix`. -/
@[simp, grind =]
lemma degreeMatrix_apply {NBar : ℕ} (W : Matrix (Fin NBar) (Fin NBar) ℝ) (i j : Fin NBar) :
    degreeMatrix W i j = if i = j then degreeVec W i else 0 := by
  simp [degreeMatrix_def, Matrix.diagonal_apply]

/-- Vertex degrees are strictly positive when diagonal entries are positive and all entries are
nonnegative. -/
theorem degreeVec_pos {NBar : ℕ} {W : Matrix (Fin NBar) (Fin NBar) ℝ}
    (hnonneg : ∀ i j, 0 ≤ W i j) (hdiag : ∀ i, 0 < W i i) (i : Fin NBar) :
    0 < degreeVec W i :=
  Finset.sum_pos' (fun j _ ↦ hnonneg i j) ⟨i, Finset.mem_univ i, hdiag i⟩

/-- Two-parameter family of graph Laplacians
$\bm{L} = \bm{D}^{-p} (\bm{D} - \bm{W}) \bm{D}^{-q}$. -/
noncomputable def normalizedGraphLaplacian {NBar : ℕ} (W : Matrix (Fin NBar) (Fin NBar) ℝ)
    (p q : ℝ) : Matrix (Fin NBar) (Fin NBar) ℝ :=
  Matrix.diagonal (fun i ↦ (degreeVec W i) ^ (-p)) * (degreeMatrix W - W) *
    Matrix.diagonal (fun i ↦ (degreeVec W i) ^ (-q))

/-- Definitional expansion of `normalizedGraphLaplacian`. -/
lemma normalizedGraphLaplacian_def {NBar : ℕ} (W : Matrix (Fin NBar) (Fin NBar) ℝ)
    (p q : ℝ) :
    normalizedGraphLaplacian W p q =
      Matrix.diagonal (fun i ↦ (degreeVec W i) ^ (-p)) * (degreeMatrix W - W) *
        Matrix.diagonal (fun i ↦ (degreeVec W i) ^ (-q)) := by
  rw [normalizedGraphLaplacian]

/-- Entrywise evaluation of `normalizedGraphLaplacian`. -/
@[simp, grind =]
lemma normalizedGraphLaplacian_apply {NBar : ℕ} (W : Matrix (Fin NBar) (Fin NBar) ℝ)
    (p q : ℝ) (i j : Fin NBar) :
    normalizedGraphLaplacian W p q i j =
      (degreeVec W i) ^ (-p) * ((if i = j then degreeVec W i else 0) - W i j) *
        (degreeVec W j) ^ (-q) := by
  simp [normalizedGraphLaplacian_def, Matrix.mul_apply, Matrix.diagonal_apply]

/-- Unnormalized graph Laplacian $\bm{L}_0 = \bm{D} - \bm{W}$ ($p = q = 0$). -/
noncomputable def unnormalizedGraphLaplacian {NBar : ℕ}
    (W : Matrix (Fin NBar) (Fin NBar) ℝ) : Matrix (Fin NBar) (Fin NBar) ℝ :=
  normalizedGraphLaplacian W 0 0

/-- Definitional expansion of `unnormalizedGraphLaplacian`. -/
lemma unnormalizedGraphLaplacian_def {NBar : ℕ} (W : Matrix (Fin NBar) (Fin NBar) ℝ) :
    unnormalizedGraphLaplacian W = normalizedGraphLaplacian W 0 0 := by
  rw [unnormalizedGraphLaplacian]

/-- Entrywise evaluation of `unnormalizedGraphLaplacian`. -/
@[simp, grind =]
lemma unnormalizedGraphLaplacian_apply {NBar : ℕ}
    (W : Matrix (Fin NBar) (Fin NBar) ℝ) (i j : Fin NBar) :
    unnormalizedGraphLaplacian W i j = (if i = j then degreeVec W i else 0) - W i j := by
  simp [unnormalizedGraphLaplacian_def]

/-- Symmetric normalized graph Laplacian
$\bm{L}_{\mathrm{sym}} = \bm{D}^{-1/2} (\bm{D} - \bm{W}) \bm{D}^{-1/2}$ ($p = q = 1/2$). -/
noncomputable def symNormalizedGraphLaplacian {NBar : ℕ}
    (W : Matrix (Fin NBar) (Fin NBar) ℝ) : Matrix (Fin NBar) (Fin NBar) ℝ :=
  normalizedGraphLaplacian W (1 / 2) (1 / 2)

/-- Definitional expansion of `symNormalizedGraphLaplacian`. -/
lemma symNormalizedGraphLaplacian_def {NBar : ℕ} (W : Matrix (Fin NBar) (Fin NBar) ℝ) :
    symNormalizedGraphLaplacian W = normalizedGraphLaplacian W (1 / 2) (1 / 2) := by
  rw [symNormalizedGraphLaplacian]

/-- When $p = q$ and $\bm{W}$ is symmetric, $\bm{L} = \bm{D}^{-p}(\bm{D}-\bm{W})\bm{D}^{-p}$ is
symmetric. -/
theorem normalizedGraphLaplacian_isSymm {NBar : ℕ} {W : Matrix (Fin NBar) (Fin NBar) ℝ}
    (hsymm : W.IsSymm) (p : ℝ) :
    (normalizedGraphLaplacian W p p).IsSymm := by
  ext i j
  have hW : W j i = W i j := congrFun (congrFun hsymm i) j
  by_cases hij : i = j
  · subst hij
    rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [Matrix.transpose_apply, normalizedGraphLaplacian_apply, hij, hji, ↓reduceIte,
      zero_sub, hW]
    ring

/-! ### 2. Resistor-Network Bridge, Quadratic Form, and Zero-Mode Eigenfunction -/

/-- Induced `ElectricalNetwork.ResistorNetwork` obtained by setting off-diagonal conductances to
$W_{ij}$ and diagonal conductances to $0$. -/
def toResistorNetwork {NBar : ℕ} (W : Matrix (Fin NBar) (Fin NBar) ℝ)
    (hnonneg : ∀ i j, 0 ≤ W i j) (hsymm : W.IsSymm) :
    ElectricalNetwork.ResistorNetwork (Fin NBar) where
  conductance i j := if i = j then 0 else W i j
  conductance_nonneg i j := by
    split_ifs
    · exact le_rfl
    · exact hnonneg i j
  conductance_symm i j := by
    by_cases hij : i = j
    · subst hij
      rfl
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      exact congrFun (congrFun hsymm j) i
  conductance_self i := by simp

/-- The resistor network Laplacian matrix coincides with `unnormalizedGraphLaplacian W`. -/
theorem toResistorNetwork_laplacianMatrix {NBar : ℕ} (W : Matrix (Fin NBar) (Fin NBar) ℝ)
    (hnonneg : ∀ i j, 0 ≤ W i j) (hsymm : W.IsSymm) :
    (toResistorNetwork W hnonneg hsymm).laplacianMatrix = unnormalizedGraphLaplacian W := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply_diag, toResistorNetwork,
      unnormalizedGraphLaplacian_apply, ↓reduceIte, degreeVec_apply]
    have hsplit : ∑ k : Fin NBar, W i k =
        W i i + ∑ k ∈ Finset.univ.erase i, W i k :=
      (Finset.add_sum_erase Finset.univ (fun k ↦ W i k) (Finset.mem_univ i)).symm
    have herase : (∑ k : Fin NBar, if i = k then (0 : ℝ) else W i k) =
        ∑ k ∈ Finset.univ.erase i, W i k := by
      rw [← Finset.sum_erase_add Finset.univ (fun k ↦ if i = k then (0 : ℝ) else W i k)
        (Finset.mem_univ i)]
      simp only [↓reduceIte, add_zero]
      exact Finset.sum_congr rfl fun k hk ↦ by
        simp [Ne.symm (Finset.ne_of_mem_erase hk)]
    linarith
  · rw [ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply_ne _ hij]
    simp [toResistorNetwork, hij]

/-- Quadratic form identity for the unnormalized graph Laplacian ($p = q = 0$):
$\bm{\phi} \cdot \bm{L}_0 \bm{\phi} = \frac{1}{2} \sum_{i,j} W_{ij} (\phi_i - \phi_j)^2$. -/
theorem dotProduct_unnormalizedGraphLaplacian_mulVec {NBar : ℕ}
    {W : Matrix (Fin NBar) (Fin NBar) ℝ} (hsymm : W.IsSymm) (φ : Fin NBar → ℝ) :
    φ ⬝ᵥ (unnormalizedGraphLaplacian W).mulVec φ =
      (1 / 2 : ℝ) * ∑ i : Fin NBar, ∑ j : Fin NBar, W i j * (φ i - φ j) ^ 2 := by
  have h1 : φ ⬝ᵥ (unnormalizedGraphLaplacian W).mulVec φ =
      ∑ i : Fin NBar, ∑ j : Fin NBar, W i j * (φ i ^ 2 - φ i * φ j) := by
    simp only [dotProduct, Matrix.mulVec, unnormalizedGraphLaplacian_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, zero_mul, degreeVec_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiag : (∑ x : Fin NBar, if i = x then (∑ j : Fin NBar, W i j) * φ x else 0) =
        (∑ j : Fin NBar, W i j) * φ i := by
      simp
    rw [hdiag, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ i : Fin NBar, ∑ j : Fin NBar, W i j * (φ j ^ 2 - φ j * φ i) =
      ∑ i : Fin NBar, ∑ j : Fin NBar, W i j * (φ i ^ 2 - φ i * φ j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hW : W j i = W i j := congrFun (congrFun hsymm i) j
    rw [hW]
  have hsum : (∑ i : Fin NBar, ∑ j : Fin NBar, W i j * (φ i - φ j) ^ 2) =
      2 * (φ ⬝ᵥ (unnormalizedGraphLaplacian W).mulVec φ) := by
    calc
      (∑ i : Fin NBar, ∑ j : Fin NBar, W i j * (φ i - φ j) ^ 2)
          = ∑ i : Fin NBar, ∑ j : Fin NBar,
              (W i j * (φ i ^ 2 - φ i * φ j) + W i j * (φ j ^ 2 - φ j * φ i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ i : Fin NBar, ∑ j : Fin NBar, W i j * (φ i ^ 2 - φ i * φ j)) +
            (∑ i : Fin NBar, ∑ j : Fin NBar, W i j * (φ j ^ 2 - φ j * φ i)) := by
            simp only [Finset.sum_add_distrib]
      _ = 2 * (φ ⬝ᵥ (unnormalizedGraphLaplacian W).mulVec φ) := by
            rw [h2, ← h1]
            ring
  linarith

/-- For symmetric entrywise-nonnegative weights $\bm{W}$, the unnormalized graph Laplacian
$\bm{L}_0 = \bm{D} - \bm{W}$ is positive semidefinite. -/
theorem unnormalizedGraphLaplacian_posSemidef {NBar : ℕ}
    {W : Matrix (Fin NBar) (Fin NBar) ℝ} (hnonneg : ∀ i j, 0 ≤ W i j) (hsymm : W.IsSymm) :
    (unnormalizedGraphLaplacian W).PosSemidef := by
  rw [← toResistorNetwork_laplacianMatrix W hnonneg hsymm]
  exact (toResistorNetwork W hnonneg hsymm).posSemidef_laplacianMatrix

/-- Eigenvalue energy identity for a unit eigenvector $\bm{\phi}^{(m)}$ of the unnormalized graph
Laplacian $\bm{L}_0$:
$\lambda_m = \frac{1}{2} \sum_{i,j} W_{ij} (\phi_i^{(m)} - \phi_j^{(m)})^2$. -/
theorem eigenvalue_eq_half_sum_sq {NBar : ℕ} {W : Matrix (Fin NBar) (Fin NBar) ℝ}
    (hsymm : W.IsSymm) {φ : Fin NBar → ℝ} {lam : ℝ}
    (heig : (unnormalizedGraphLaplacian W).mulVec φ = lam • φ) (hnorm : φ ⬝ᵥ φ = 1) :
    lam = (1 / 2 : ℝ) * ∑ i : Fin NBar, ∑ j : Fin NBar, W i j * (φ i - φ j) ^ 2 := by
  have hlhs : φ ⬝ᵥ (unnormalizedGraphLaplacian W).mulVec φ = lam := by
    rw [heig, dotProduct_smul, smul_eq_mul, hnorm, mul_one]
  rw [← hlhs]
  exact dotProduct_unnormalizedGraphLaplacian_mulVec hsymm φ

/-- For any exponents $p, q \in \mathbb{R}$ and strictly positive degrees, the vector
$i \mapsto D_{ii}^q$ lies in the kernel of $\bm{L} = \bm{D}^{-p}(\bm{D} - \bm{W})\bm{D}^{-q}$. -/
theorem normalizedGraphLaplacian_mulVec_rpow_degree {NBar : ℕ}
    {W : Matrix (Fin NBar) (Fin NBar) ℝ} (hdeg : ∀ i, 0 < degreeVec W i) (p q : ℝ) :
    (normalizedGraphLaplacian W p q).mulVec (fun i ↦ (degreeVec W i) ^ q) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, normalizedGraphLaplacian_apply, Pi.zero_apply]
  have hterm : ∀ j : Fin NBar,
      (degreeVec W i) ^ (-p) * ((if i = j then degreeVec W i else 0) - W i j) *
        (degreeVec W j) ^ (-q) * (degreeVec W j) ^ q =
      (degreeVec W i) ^ (-p) * ((if i = j then degreeVec W i else 0) - W i j) := by
    intro j
    have hq : (degreeVec W j) ^ (-q) * (degreeVec W j) ^ q = 1 := by
      rw [← Real.rpow_add (hdeg j), neg_add_cancel, Real.rpow_zero]
    calc
      (degreeVec W i) ^ (-p) * ((if i = j then degreeVec W i else 0) - W i j) *
          (degreeVec W j) ^ (-q) * (degreeVec W j) ^ q
        = (degreeVec W i) ^ (-p) * ((if i = j then degreeVec W i else 0) - W i j) *
            ((degreeVec W j) ^ (-q) * (degreeVec W j) ^ q) := by ring
      _ = (degreeVec W i) ^ (-p) * ((if i = j then degreeVec W i else 0) - W i j) := by
            rw [hq, mul_one]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp [degreeVec_apply]

/-- For $\bar{N} \ge 1$, the normalized constant vector
$\bm{\phi}^{(1)} = \bar{N}^{-1/2} [1, \dots, 1]^T$ has unit $\ell_2$ norm and satisfies
$\bm{L}_0 \bm{\phi}^{(1)} = \bm{0}$. -/
theorem unnormalizedGraphLaplacian_mulVec_const_unit {NBar : ℕ} [NeZero NBar]
    (W : Matrix (Fin NBar) (Fin NBar) ℝ) :
    let φ₁ : Fin NBar → ℝ := fun _ ↦ (NBar : ℝ) ^ (-(1 / 2 : ℝ))
    φ₁ ⬝ᵥ φ₁ = 1 ∧ (unnormalizedGraphLaplacian W).mulVec φ₁ = 0 := by
  intro φ₁
  have hNpos : (0 : ℝ) < (NBar : ℝ) := Nat.cast_pos.mpr (NeZero.pos NBar)
  refine ⟨?_, ?_⟩
  · simp only [φ₁, dotProduct, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Real.rpow_add hNpos]
    norm_num
    rw [Real.rpow_neg_one, mul_inv_cancel₀ hNpos.ne']
  · ext i
    simp only [φ₁, Matrix.mulVec, dotProduct, unnormalizedGraphLaplacian_apply, Pi.zero_apply,
      sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, degreeVec_apply, ← Finset.sum_mul]
    simp

/-! ### 3. Auxiliary Functions, Softmax Influence Functions, and Bi-Fidelity Map -/

/-- Linear spectral combination $v_i^{(j)}(\bm{\alpha}) = \sum_{m=1}^{K} \alpha_{jm} \phi_i^{(m)}$
for anchor $j \in \{1, \dots, N\}$ at low-fidelity node $i \in \{1, \dots, \bar{N}\}$. -/
def auxFunction {NBar N K : ℕ} (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) (j : Fin N) (i : Fin NBar) : ℝ :=
  ∑ m : Fin K, α j m * Φ m i

/-- Definitional expansion of `auxFunction`. -/
lemma auxFunction_def {NBar N K : ℕ} (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) (j : Fin N) (i : Fin NBar) :
    auxFunction Φ α j i = ∑ m : Fin K, α j m * Φ m i := by
  rw [auxFunction]

/-- Softmax influence function
$\psi_i^{(j)}(\bm{\alpha}) =
  \frac{\exp(v_i^{(j)}(\bm{\alpha}))}{\sum_{k=1}^{N} \exp(v_i^{(k)}(\bm{\alpha}))}$
built directly from `Finset.softmax`. -/
noncomputable def influenceFunction {NBar N K : ℕ} (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) (j : Fin N) (i : Fin NBar) : ℝ :=
  Finset.univ.softmax (fun k ↦ auxFunction Φ α k i) j

/-- Definitional expansion of `influenceFunction` via `Finset.softmax`. -/
lemma influenceFunction_def {NBar N K : ℕ} (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) (j : Fin N) (i : Fin NBar) :
    influenceFunction Φ α j i = Finset.univ.softmax (fun k ↦ auxFunction Φ α k i) j := by
  rw [influenceFunction]

/-- Explicit exponential-ratio form of `influenceFunction`. -/
theorem influenceFunction_eq_exp_div {NBar N K : ℕ} (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) (j : Fin N) (i : Fin NBar) :
    influenceFunction Φ α j i =
      Real.exp (auxFunction Φ α j i) / ∑ k : Fin N, Real.exp (auxFunction Φ α k i) := by
  rw [influenceFunction_def]
  exact Finset.softmax_apply Finset.univ (fun k ↦ auxFunction Φ α k i) j

/-- For $N \ge 1$, every influence function value $\psi_i^{(j)}(\bm{\alpha})$ is strictly
positive. -/
theorem influenceFunction_pos {NBar N K : ℕ} [NeZero N] (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) (j : Fin N) (i : Fin NBar) :
    0 < influenceFunction Φ α j i := by
  rw [influenceFunction_def]
  exact Finset.softmax_pos Finset.univ_nonempty (fun k ↦ auxFunction Φ α k i) j

/-- Partition of unity: for $N \ge 1$, $\sum_{j=1}^{N} \psi_i^{(j)}(\bm{\alpha}) = 1$ at every
node $i$. -/
theorem sum_influenceFunction_eq_one {NBar N K : ℕ} [NeZero N] (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) (i : Fin NBar) :
    ∑ j : Fin N, influenceFunction Φ α j i = 1 := by
  simp_rw [influenceFunction_def]
  exact Finset.sum_softmax Finset.univ_nonempty (fun k ↦ auxFunction Φ α k i)

/-- Bi-fidelity point transformation
$\bm{w}^i(\bm{\alpha}) =
  \bar{\bm{u}}^i + \sum_{j=1}^{N} (\bm{u}^j - \bar{\bm{u}}^j) \psi_i^{(j)}(\bm{\alpha})$. -/
noncomputable def biFidelityPoint {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D))
    (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar)
    (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ)
    (i : Fin NBar) : EuclideanSpace ℝ (Fin D) :=
  uBar i + ∑ j : Fin N, influenceFunction Φ α j i • (uHigh j - uBar (Fin.castLE hN j))

/-- Definitional expansion of `biFidelityPoint`. -/
lemma biFidelityPoint_def {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D))
    (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar)
    (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ)
    (i : Fin NBar) :
    biFidelityPoint uBar uHigh hN Φ α i =
      uBar i + ∑ j : Fin N, influenceFunction Φ α j i • (uHigh j - uBar (Fin.castLE hN j)) := by
  rw [biFidelityPoint]

/-- Convex-combination rewrite of `biFidelityPoint`:
$\bm{w}^i(\bm{\alpha}) =
  \sum_{j=1}^{N} \psi_i^{(j)}(\bm{\alpha}) (\bar{\bm{u}}^i + \bm{u}^j - \bar{\bm{u}}^j)$. -/
theorem biFidelityPoint_eq_sum_smul_add {NBar N K D : ℕ} [NeZero N]
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D))
    (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar)
    (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ)
    (i : Fin NBar) :
    biFidelityPoint uBar uHigh hN Φ α i =
      ∑ j : Fin N, influenceFunction Φ α j i •
        (uBar i + uHigh j - uBar (Fin.castLE hN j)) := by
  rw [biFidelityPoint_def]
  have h1 : uBar i = ∑ j : Fin N, influenceFunction Φ α j i • uBar i := by
    rw [← Finset.sum_smul, sum_influenceFunction_eq_one, one_smul]
  conv_lhs => rw [h1]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← smul_add]
  congr 1
  abel

/-- Parameter-coordinate invariance (Appendix H): if coordinate $r$ represents an input parameter
whose values agree on every anchor pair ($u^j_r = \bar{u}^j_r$ for $j = 1, \dots, N$), then the
bi-fidelity transformation leaves coordinate $r$ invariant for every point $i$ and every
$\bm{\alpha}$. -/
theorem biFidelityPoint_coord_eq_of_anchor_coord_eq {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D))
    (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar)
    (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ)
    {r : Fin D}
    (hparam : ∀ j : Fin N, uHigh j r = uBar (Fin.castLE hN j) r)
    (i : Fin NBar) :
    biFidelityPoint uBar uHigh hN Φ α i r = uBar i r := by
  simp [biFidelityPoint_def, hparam]

/-! ### 4. Data Misfit Loss, Laplacian Regularization Loss, and Spectral Expansion -/

/-- Data misfit loss
$\mathsf{J}_{\mathrm{data}}(\bm{\alpha}) =
  \frac{1}{N} \sum_{i=1}^{N} \|\bm{w}^i(\bm{\alpha}) - \bm{u}^i\|_2^2$. -/
noncomputable def dataMisfitLoss {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D))
    (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar)
    (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ i : Fin N, ‖biFidelityPoint uBar uHigh hN Φ α (Fin.castLE hN i) - uHigh i‖ ^ 2

/-- Definitional expansion of `dataMisfitLoss`. -/
lemma dataMisfitLoss_def {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D))
    (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar)
    (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) :
    dataMisfitLoss uBar uHigh hN Φ α =
      (1 / (N : ℝ)) *
        ∑ i : Fin N, ‖biFidelityPoint uBar uHigh hN Φ α (Fin.castLE hN i) - uHigh i‖ ^ 2 := by
  rw [dataMisfitLoss]

/-- Graph Laplacian regularization loss
$\mathsf{J}_{\mathrm{reg}}(\bm{\alpha}) =
  \frac{1}{\tau^2 K N} \sum_{j=1}^{N}
    \bm{v}^{(j)}(\bm{\alpha}) \cdot (\bm{L} + \tau \bm{I})^2 \bm{v}^{(j)}(\bm{\alpha})$. -/
noncomputable def regLoss {NBar N K : ℕ}
    (L : Matrix (Fin NBar) (Fin NBar) ℝ)
    (τ : ℝ)
    (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) : ℝ :=
  (1 / (τ ^ 2 * (K : ℝ) * (N : ℝ))) *
    ∑ j : Fin N, (auxFunction Φ α j) ⬝ᵥ
      (((L + τ • (1 : Matrix (Fin NBar) (Fin NBar) ℝ)) ^ 2).mulVec (auxFunction Φ α j))

/-- Definitional expansion of `regLoss`. -/
lemma regLoss_def {NBar N K : ℕ}
    (L : Matrix (Fin NBar) (Fin NBar) ℝ)
    (τ : ℝ)
    (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) :
    regLoss L τ Φ α =
      (1 / (τ ^ 2 * (K : ℝ) * (N : ℝ))) *
        ∑ j : Fin N, (auxFunction Φ α j) ⬝ᵥ
          (((L + τ • (1 : Matrix (Fin NBar) (Fin NBar) ℝ)) ^ 2).mulVec (auxFunction Φ α j)) := by
  rw [regLoss]

/-- Total regularized objective functional
$\mathsf{J}(\bm{\alpha}) =
  \mathsf{J}_{\mathrm{data}}(\bm{\alpha}) + \omega \mathsf{J}_{\mathrm{reg}}(\bm{\alpha})$. -/
noncomputable def totalObjective {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D))
    (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar)
    (L : Matrix (Fin NBar) (Fin NBar) ℝ)
    (τ ω : ℝ)
    (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) : ℝ :=
  dataMisfitLoss uBar uHigh hN Φ α + ω * regLoss L τ Φ α

/-- Definitional expansion of `totalObjective`. -/
lemma totalObjective_def {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D))
    (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar)
    (L : Matrix (Fin NBar) (Fin NBar) ℝ)
    (τ ω : ℝ)
    (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) :
    totalObjective uBar uHigh hN L τ ω Φ α =
      dataMisfitLoss uBar uHigh hN Φ α + ω * regLoss L τ Φ α := by
  rw [totalObjective]

/-- Diagonal spectral form of the regularization loss:
$\frac{1}{K N} \sum_{j=1}^{N} \sum_{m=1}^{K}
  \alpha_{jm}^2 \left(1 + \frac{\lambda_m}{\tau}\right)^2$. -/
noncomputable def spectralRegLoss {N K : ℕ} (τ : ℝ) (lam : Fin K → ℝ)
    (α : Fin N → Fin K → ℝ) : ℝ :=
  (1 / ((K : ℝ) * (N : ℝ))) *
    ∑ j : Fin N, ∑ m : Fin K, α j m ^ 2 * (1 + lam m / τ) ^ 2

/-- Definitional expansion of `spectralRegLoss`. -/
lemma spectralRegLoss_def {N K : ℕ} (τ : ℝ) (lam : Fin K → ℝ)
    (α : Fin N → Fin K → ℝ) :
    spectralRegLoss τ lam α =
      (1 / ((K : ℝ) * (N : ℝ))) *
        ∑ j : Fin N, ∑ m : Fin K, α j m ^ 2 * (1 + lam m / τ) ^ 2 := by
  rw [spectralRegLoss]

private lemma shifted_mulVec_eigenvec {NBar : ℕ}
    (L : Matrix (Fin NBar) (Fin NBar) ℝ) (τ : ℝ) {φ : Fin NBar → ℝ} {lam : ℝ}
    (heig : L.mulVec φ = lam • φ) :
    (L + τ • (1 : Matrix (Fin NBar) (Fin NBar) ℝ)).mulVec φ = (lam + τ) • φ := by
  rw [Matrix.add_mulVec, heig, Matrix.smul_mulVec, Matrix.one_mulVec, add_smul]

private lemma shifted_mulVec_auxFunction {NBar N K : ℕ}
    (L : Matrix (Fin NBar) (Fin NBar) ℝ) (τ : ℝ)
    (Φ : Fin K → Fin NBar → ℝ) (lam : Fin K → ℝ)
    (heig : ∀ m : Fin K, L.mulVec (Φ m) = lam m • Φ m)
    (α : Fin N → Fin K → ℝ) (j : Fin N) :
    (L + τ • (1 : Matrix (Fin NBar) (Fin NBar) ℝ)).mulVec (auxFunction Φ α j) =
      fun i ↦ ∑ m : Fin K, α j m * (lam m + τ) * Φ m i := by
  ext i
  have haux : auxFunction Φ α j = ∑ m : Fin K, α j m • Φ m := by
    ext k
    simp [auxFunction_def]
  rw [haux, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, shifted_mulVec_eigenvec L τ (heig _), Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

private lemma dotProduct_shifted_sq_auxFunction {NBar N K : ℕ}
    (L : Matrix (Fin NBar) (Fin NBar) ℝ) (hsymm : L.IsSymm) (τ : ℝ)
    (Φ : Fin K → Fin NBar → ℝ) (lam : Fin K → ℝ)
    (heig : ∀ m : Fin K, L.mulVec (Φ m) = lam m • Φ m)
    (horth : ∀ m₁ m₂ : Fin K, m₁ ≠ m₂ → Φ m₁ ⬝ᵥ Φ m₂ = 0)
    (hnorm : ∀ m : Fin K, Φ m ⬝ᵥ Φ m = 1)
    (α : Fin N → Fin K → ℝ) (j : Fin N) :
    (auxFunction Φ α j) ⬝ᵥ
      (((L + τ • (1 : Matrix (Fin NBar) (Fin NBar) ℝ)) ^ 2).mulVec (auxFunction Φ α j)) =
      ∑ m : Fin K, α j m ^ 2 * (lam m + τ) ^ 2 := by
  set B : Matrix (Fin NBar) (Fin NBar) ℝ :=
    L + τ • (1 : Matrix (Fin NBar) (Fin NBar) ℝ)
  have hBsymm : B.IsSymm := by
    ext a b
    have hLab : L b a = L a b := congrFun (congrFun hsymm a) b
    simp [B, hLab, Matrix.one_apply, eq_comm]
  have hquad : (auxFunction Φ α j) ⬝ᵥ ((B ^ 2).mulVec (auxFunction Φ α j)) =
      (B.mulVec (auxFunction Φ α j)) ⬝ᵥ (B.mulVec (auxFunction Φ α j)) := by
    rw [sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    congr 1
    ext k
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hBik : B i k = B k i := congrFun (congrFun hBsymm k) i
    rw [hBik, mul_comm]
  rw [hquad, shifted_mulVec_auxFunction L τ Φ lam heig α j]
  simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ m₂ : Fin K,
      (∑ i : Fin NBar, α j m₂ * (lam m₂ + τ) * Φ m₂ i * (α j m₁ * (lam m₁ + τ) * Φ m₁ i)) =
      if m₁ = m₂ then α j m₁ ^ 2 * (lam m₁ + τ) ^ 2 else 0 := by
    intro m₂
    have hfac :
        (∑ i : Fin NBar, α j m₂ * (lam m₂ + τ) * Φ m₂ i * (α j m₁ * (lam m₁ + τ) * Φ m₁ i)) =
        (α j m₁ * (lam m₁ + τ)) * (α j m₂ * (lam m₂ + τ)) * (Φ m₁ ⬝ᵥ Φ m₂) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfac]
    by_cases hm : m₁ = m₂
    · subst hm
      simp only [hnorm m₁, mul_one, ↓reduceIte]
      ring
    · rw [horth m₁ m₂ hm, mul_zero]
      exact (ite_eq_right_iff.mpr fun h ↦ False.elim (hm h)).symm
  rw [Finset.sum_congr rfl fun m₂ _ ↦ hinner m₂]
  simp

/-- Spectral diagonalization of the regularization functional (eq. (17)): when
$\bm{\phi}^{(1)}, \dots, \bm{\phi}^{(K)}$ are orthonormal eigenvectors of a symmetric graph
Laplacian $\bm{L}$ with eigenvalues $\lambda_1, \dots, \lambda_K$ and $\tau \ne 0$,
$$\mathsf{J}_{\mathrm{reg}}(\bm{\alpha}) = \frac{1}{K N} \sum_{j=1}^{N} \sum_{m=1}^{K}
  \alpha_{jm}^2 \left(1 + \frac{\lambda_m}{\tau}\right)^2.$$ -/
theorem regLoss_eq_spectralRegLoss {NBar N K : ℕ}
    {L : Matrix (Fin NBar) (Fin NBar) ℝ} (hsymm : L.IsSymm)
    {τ : ℝ} (hτ : τ ≠ 0)
    {Φ : Fin K → Fin NBar → ℝ} {lam : Fin K → ℝ}
    (heig : ∀ m : Fin K, L.mulVec (Φ m) = lam m • Φ m)
    (horth : ∀ m₁ m₂ : Fin K, m₁ ≠ m₂ → Φ m₁ ⬝ᵥ Φ m₂ = 0)
    (hnorm : ∀ m : Fin K, Φ m ⬝ᵥ Φ m = 1)
    (α : Fin N → Fin K → ℝ) :
    regLoss L τ Φ α = spectralRegLoss τ lam α := by
  rw [regLoss_def, spectralRegLoss_def]
  simp_rw [dotProduct_shifted_sq_auxFunction L hsymm τ Φ lam heig horth hnorm α]
  have hdiv : ∀ j : Fin N, ∀ m : Fin K,
      (1 / (τ ^ 2 * (K : ℝ) * (N : ℝ))) * (α j m ^ 2 * (lam m + τ) ^ 2) =
      (1 / ((K : ℝ) * (N : ℝ))) * (α j m ^ 2 * (1 + lam m / τ) ^ 2) := by
    intro j m
    have h1 : (lam m + τ) / τ = 1 + lam m / τ := by
      rw [add_div, div_self hτ, add_comm]
    calc
      (1 / (τ ^ 2 * (K : ℝ) * (N : ℝ))) * (α j m ^ 2 * (lam m + τ) ^ 2)
          = (1 / ((K : ℝ) * (N : ℝ))) * (α j m ^ 2 * ((lam m + τ) / τ) ^ 2) := by
            field_simp [hτ]
      _ = (1 / ((K : ℝ) * (N : ℝ))) * (α j m ^ 2 * (1 + lam m / τ) ^ 2) := by
            rw [h1]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ hdiv j m

end Papers.arxiv_2304_04862
