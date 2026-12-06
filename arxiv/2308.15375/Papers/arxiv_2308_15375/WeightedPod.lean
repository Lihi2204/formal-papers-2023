module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph M. Coale, Dmitriy Y. Anistratov, "A
   Reduced-Order Model for Nonlinear Radiative Transfer Problems Based on Moment Equations and
   POD-Petrov-Galerkin Projection of the Normalized Boltzmann Transport Equation",
   arXiv:2308.15375, https://arxiv.org/abs/2308.15375, DOI:
   https://doi.org/10.1016/j.jcp.2024.113044. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj
public import PaperLib.NumericalAnalysis.ModelReduction.Snapshots
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.NumericalAnalysis.ModelReduction.WeightedLowRank.Tangent
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# Discrete Phase-Space Weighted Inner Products and Proper Orthogonal Decomposition

This module formalizes in Lean with standard Lean axioms the discrete phase-space weighted inner
product, squared-norm Fréchet calculus and convexity analysis, and time-weighted proper orthogonal
decomposition (POD) basis construction and singular-value truncation theory for the simple corner
balance (SCB) discretization of the normalized Boltzmann transport equation in Coale and Anistratov
(`arXiv:2308.15375v1`, Section 6, Algorithm 3, and Appendix A Lemma 1).

## Main declarations

- **Discrete SCB phase-space weights and inner product**:
  `Papers.arxiv_2308_15375.phaseFinEquiv`, `Papers.arxiv_2308_15375.scbWeightDiag`,
  `Papers.arxiv_2308_15375.scbWeightMatrix`, `Papers.arxiv_2308_15375.scbWeightDiagFlat`,
  `Papers.arxiv_2308_15375.scbWeightMatrixFlat`,
  `Papers.arxiv_2308_15375.qInner_scbWeightMatrixFlat_comp`,
  `Papers.arxiv_2308_15375.qNormSq_scbWeightMatrixFlat_comp`,
  `Papers.arxiv_2308_15375.qNorm_scbWeightMatrixFlat_comp`,
  `Papers.arxiv_2308_15375.qInner_scbWeightMatrix_eq_sum`,
  `Papers.arxiv_2308_15375.rectScbWeightDiag_eq`,
  `Papers.arxiv_2308_15375.rectScbWeightMatrix_eq`,
  `Papers.arxiv_2308_15375.posDef_scbWeightMatrix`,
  `Papers.arxiv_2308_15375.posDef_scbWeightMatrixFlat`.
- **Squared-norm Fréchet derivatives, strict convexity, and unit-ball geometry**:
  `Papers.arxiv_2308_15375.qNormSqHessian`, `Papers.arxiv_2308_15375.qNormSqFDeriv`,
  `Papers.arxiv_2308_15375.hasFDerivAt_qNormSq`, `Papers.arxiv_2308_15375.fderiv_qNormSq`,
  `Papers.arxiv_2308_15375.hasFDerivAt_qNormSqFDeriv`,
  `Papers.arxiv_2308_15375.hasFDerivAt_fderiv_qNormSq`,
  `Papers.arxiv_2308_15375.fderiv_fderiv_qNormSq`,
  `Papers.arxiv_2308_15375.convexOn_qNormSq_of_posSemidef`,
  `Papers.arxiv_2308_15375.strictConvexOn_qNormSq_of_posDef`,
  `Papers.arxiv_2308_15375.convexOn_qNorm_of_posSemidef`,
  `Papers.arxiv_2308_15375.strictConvex_closedUnitBall_qNorm_of_posDef`,
  `Papers.arxiv_2308_15375.not_strictConvexOn_qNorm`,
  `Papers.arxiv_2308_15375.erratum2_scbWeight_qNorm_not_strictConvexOn`.
- **Weighted snapshot POD, SVD truncation identities, optimality, and rank selection**:
  `Papers.arxiv_2308_15375.weightedSnapshotMatrix`, `Papers.arxiv_2308_15375.podBasisMatrix`,
  `Papers.arxiv_2308_15375.paperInvertedSnapshotMatrix`,
  `Papers.arxiv_2308_15375.paperInvertedPodBasisMatrix`, `Papers.arxiv_2308_15375.podRankKProj`,
  `Papers.arxiv_2308_15375.podExpansion`, `Papers.arxiv_2308_15375.podRelFrobErrorSq`,
  `Papers.arxiv_2308_15375.minimalPodRank`,
  `Papers.arxiv_2308_15375.rank_eq_of_isCompactSVD_pos`,
  `Papers.arxiv_2308_15375.isQOrthonormal_podBasisMatrix`,
  `Papers.arxiv_2308_15375.isQOrthonormal_podBasisMatrix_trunc`,
  `Papers.arxiv_2308_15375.frobenius_norm_sub_podRankKProj_sq`,
  `Papers.arxiv_2308_15375.frobenius_norm_sub_podRankKProj_div_sq`,
  `Papers.arxiv_2308_15375.l2_opNorm_sub_podRankKProj`,
  `Papers.arxiv_2308_15375.l2_opNorm_sub_podRankKProj_sq`,
  `Papers.arxiv_2308_15375.podSnapshotResidual_eq_sum_sq_tail`,
  `Papers.arxiv_2308_15375.podSnapshotOptimality`,
  `Papers.arxiv_2308_15375.minimalPodRank_le_rank`,
  `Papers.arxiv_2308_15375.podRelFrobErrorSq_minimalPodRank_le`,
  `Papers.arxiv_2308_15375.sqrt_podRelFrobErrorSq_minimalPodRank_le`,
  `Papers.arxiv_2308_15375.sum_tail_sq_minimalPodRank_le`,
  `Papers.arxiv_2308_15375.lt_podRelFrobErrorSq_of_lt_minimalPodRank`,
  `Papers.arxiv_2308_15375.minimalPodRank_anti`,
  `Papers.arxiv_2308_15375.podRelFrobErrorSq_eq_podResidualEnergy_div`,
  `Papers.arxiv_2308_15375.podRelFrobErrorSq_eq_one_sub_podEnergyRatio`,
  `Papers.arxiv_2308_15375.one_sub_sq_le_podEnergyRatio_minimalPodRank`.
- **Inverted-exponent POD counterexample**:
  `Papers.arxiv_2308_15375.erratum1_inverted_pod_not_orthonormal_and_suboptimal`.

## Source correspondence

- `jmc-dya-nbte-podpg-Arxiv.tex` (`arXiv:2308.15375v1`):
  - Section 6, Eq. (79):
    `phaseFinEquiv`, `scbWeightDiag`, `scbWeightMatrix`, `scbWeightDiagFlat`,
    `scbWeightMatrixFlat`, `qInner_scbWeightMatrix_eq_sum`, `rectScbWeightDiag_eq`,
    `rectScbWeightMatrix_eq`, `posDef_scbWeightMatrix`, `posDef_scbWeightMatrixFlat`.
  - Section 6, Eqs. (80), (82)–(87), and Algorithm 3:
    `weightedSnapshotMatrix`, `podBasisMatrix`, `paperInvertedSnapshotMatrix`,
    `paperInvertedPodBasisMatrix`, `podRankKProj`, `podExpansion`, `podRelFrobErrorSq`,
    `minimalPodRank`, `isQOrthonormal_podBasisMatrix`, `frobenius_norm_sub_podRankKProj_sq`,
    `l2_opNorm_sub_podRankKProj_sq`, `podSnapshotResidual_eq_sum_sq_tail`,
    `podSnapshotOptimality`, `minimalPodRank_le_rank`, `podRelFrobErrorSq_minimalPodRank_le`,
    `lt_podRelFrobErrorSq_of_lt_minimalPodRank`, `minimalPodRank_anti`.
  - Appendix A, Lemma 1: `hasFDerivAt_qNormSq`, `hasFDerivAt_fderiv_qNormSq`,
    `strictConvexOn_qNormSq_of_posDef`, `convexOn_qNorm_of_posSemidef`,
    `strictConvex_closedUnitBall_qNorm_of_posDef`, `erratum2_scbWeight_qNorm_not_strictConvexOn`.

## Source notes

Two statement discrepancies in `arXiv:2308.15375v1` are documented and resolved alongside explicit
counterexamples satisfying all standing assumptions of the paper:

1. **Weight exponents in the weighted snapshot matrix and POD basis** (Eqs. (80) and (82), and
   Algorithm 3 Steps 4 and 8): the source writes
   $\hat{\mathbf{A}} = \mathbf{W}^{-1/2}\mathbf{A}\mathbf{H}^{-1/2}$ and
   $\boldsymbol{u}_\ell = \mathbf{W}^{1/2}\hat{\boldsymbol{u}}_\ell$, giving
   $\mathbf{U}^\top \mathbf{W} \mathbf{U} = \hat{\mathbf{U}}^\top \mathbf{W}^2 \hat{\mathbf{U}}$
   rather than $\mathbf{I}_r$ for non-uniform weights. Following Volkwein (2013),
   `weightedSnapshotMatrix` ($\mathbf{W}^{1/2}\mathbf{A}\mathbf{H}^{1/2}$) and `podBasisMatrix`
   ($\mathbf{W}^{-1/2}\hat{\boldsymbol{u}}_\ell$) yield a $\mathbf{W}$-orthonormal POD basis
   (`isQOrthonormal_podBasisMatrix`) minimizing the time-weighted $\mathbf{W}$-norm snapshot
   residual (`podSnapshotOptimality`), whereas
   `erratum1_inverted_pod_not_orthonormal_and_suboptimal` shows that the inverted-exponent basis is
   neither $\mathbf{W}$-orthonormal nor optimal at rank $2$.
2. **Squared-norm versus norm strict convexity**: Appendix A states that
   the norm $\|\cdot\|_W$ is strictly convex when $\mathbf{W}$ is symmetric positive definite,
   whereas its proof differentiates $f(\boldsymbol{x}) = \|\boldsymbol{x}\|_W^2$ to obtain
   $df/d\boldsymbol{x} = 2\boldsymbol{x}^\top\mathbf{W}$ and $d^2f/d\boldsymbol{x}^2 = 2\mathbf{W}$.
   Because $\|\cdot\|_W$ is positively homogeneous of degree $1$, it is convex
   (`convexOn_qNorm_of_posSemidef`) with strictly convex closed unit ball
   (`strictConvex_closedUnitBall_qNorm_of_posDef`), while `strictConvexOn_qNormSq_of_posDef` holds
   for $\|\cdot\|_W^2$ and `erratum2_scbWeight_qNorm_not_strictConvexOn` witnesses affine linearity
   of $\|\cdot\|_W$ along positive rays.
-/

public section

namespace Papers.arxiv_2308_15375

open PaperLib
open scoped Matrix

/-! ### 1. Discrete SCB Phase-Space Weight Matrix and Weighted Inner Product -/

section PhaseSpaceWeights

/-- Computable equivalence between the four-factor discrete phase-space index
`Fin G × Fin M × Fin X × Fin C` and the flattened index `Fin (G * M * X * C)`. -/
def phaseFinEquiv (G M X C : ℕ) : (Fin G × Fin M × Fin X × Fin C) ≃ Fin (G * M * X * C) :=
  ((Equiv.prodAssoc (Fin G) (Fin M) (Fin X × Fin C)).symm.trans
    (Equiv.prodAssoc (Fin G × Fin M) (Fin X) (Fin C)).symm).trans
    (((Equiv.prodCongr (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin X)))
      (Equiv.refl (Fin C))).trans
      (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin C)))).trans finProdFinEquiv)

/-- Definitional expansion of `Papers.arxiv_2308_15375.phaseFinEquiv`. -/
theorem phaseFinEquiv_def (G M X C : ℕ) :
    phaseFinEquiv G M X C =
      ((Equiv.prodAssoc (Fin G) (Fin M) (Fin X × Fin C)).symm.trans
        (Equiv.prodAssoc (Fin G × Fin M) (Fin X) (Fin C)).symm).trans
        (((Equiv.prodCongr (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin X)))
          (Equiv.refl (Fin C))).trans
          (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin C)))).trans finProdFinEquiv) := by rfl

/-- Diagonal weight vector `idx ↦ w_m S_{i, α}` of the SCB discrete phase-space inner product. -/
def scbWeightDiag (G : ℕ) {M X C : ℕ} (w : Fin M → ℝ) (S : Fin X → Fin C → ℝ) :
    (Fin G × Fin M × Fin X × Fin C) → ℝ :=
  fun idx ↦ w idx.2.1 * S idx.2.2.1 idx.2.2.2
/-- Definitional expansion of `Papers.arxiv_2308_15375.scbWeightDiag`. -/
theorem scbWeightDiag_def (G : ℕ) {M X C : ℕ} (w : Fin M → ℝ) (S : Fin X → Fin C → ℝ) :
    scbWeightDiag G w S = fun idx ↦ w idx.2.1 * S idx.2.2.1 idx.2.2.2 := by rfl
@[simp, grind =] theorem scbWeightDiag_apply (G : ℕ) {M X C : ℕ} (w : Fin M → ℝ)
    (S : Fin X → Fin C → ℝ) (idx : Fin G × Fin M × Fin X × Fin C) :
    scbWeightDiag G w S idx = w idx.2.1 * S idx.2.2.1 idx.2.2.2 := by rfl

/-- Diagonal SCB phase-space weight matrix $\mathbf{W} = \mathrm{diag}(w_m S_{i, \alpha})$ on
`Fin G × Fin M × Fin X × Fin C`. -/
def scbWeightMatrix (G : ℕ) {M X C : ℕ} (w : Fin M → ℝ) (S : Fin X → Fin C → ℝ) :
    Matrix (Fin G × Fin M × Fin X × Fin C) (Fin G × Fin M × Fin X × Fin C) ℝ :=
  Matrix.diagonal (scbWeightDiag G w S)
/-- Definitional expansion of `Papers.arxiv_2308_15375.scbWeightMatrix`. -/
theorem scbWeightMatrix_def (G : ℕ) {M X C : ℕ} (w : Fin M → ℝ) (S : Fin X → Fin C → ℝ) :
    scbWeightMatrix G w S = Matrix.diagonal (scbWeightDiag G w S) := by rfl
@[simp, grind =] theorem scbWeightMatrix_apply_same (G : ℕ) {M X C : ℕ} (w : Fin M → ℝ)
    (S : Fin X → Fin C → ℝ) (idx : Fin G × Fin M × Fin X × Fin C) :
    scbWeightMatrix G w S idx idx = w idx.2.1 * S idx.2.2.1 idx.2.2.2 := by
  simp [scbWeightMatrix_def]
/-- Off-diagonal entries of `scbWeightMatrix G w S` vanish. -/
theorem scbWeightMatrix_apply_ne (G : ℕ) {M X C : ℕ} (w : Fin M → ℝ) (S : Fin X → Fin C → ℝ)
    {idx₁ idx₂ : Fin G × Fin M × Fin X × Fin C} (h : idx₁ ≠ idx₂) :
    scbWeightMatrix G w S idx₁ idx₂ = 0 := by simp [scbWeightMatrix_def, h]

/-- Flattened SCB phase-space weight vector on `Fin (G * M * X * C)` via `phaseFinEquiv.symm`. -/
def scbWeightDiagFlat (G : ℕ) {M X C : ℕ} (w : Fin M → ℝ) (S : Fin X → Fin C → ℝ) :
    Fin (G * M * X * C) → ℝ :=
  scbWeightDiag G w S ∘ (phaseFinEquiv G M X C).symm
/-- Definitional expansion of `Papers.arxiv_2308_15375.scbWeightDiagFlat`. -/
theorem scbWeightDiagFlat_def (G : ℕ) {M X C : ℕ} (w : Fin M → ℝ) (S : Fin X → Fin C → ℝ) :
    scbWeightDiagFlat G w S = scbWeightDiag G w S ∘ (phaseFinEquiv G M X C).symm := by rfl
@[simp, grind =] theorem scbWeightDiagFlat_apply (G : ℕ) {M X C : ℕ} (w : Fin M → ℝ)
    (S : Fin X → Fin C → ℝ) (p : Fin (G * M * X * C)) :
    scbWeightDiagFlat G w S p = scbWeightDiag G w S ((phaseFinEquiv G M X C).symm p) := by rfl
/-- Evaluating `scbWeightDiagFlat` at `phaseFinEquiv G M X C idx` recovers `scbWeightDiag`. -/
@[grind =] theorem scbWeightDiagFlat_phaseFinEquiv (G : ℕ) {M X C : ℕ} (w : Fin M → ℝ)
    (S : Fin X → Fin C → ℝ) (idx : Fin G × Fin M × Fin X × Fin C) :
    scbWeightDiagFlat G w S (phaseFinEquiv G M X C idx) = scbWeightDiag G w S idx := by simp

/-- Flattened diagonal SCB phase-space weight matrix on `Fin (G * M * X * C)`. -/
def scbWeightMatrixFlat (G : ℕ) {M X C : ℕ} (w : Fin M → ℝ) (S : Fin X → Fin C → ℝ) :
    Matrix (Fin (G * M * X * C)) (Fin (G * M * X * C)) ℝ :=
  Matrix.diagonal (scbWeightDiagFlat G w S)
/-- Definitional expansion of `Papers.arxiv_2308_15375.scbWeightMatrixFlat`. -/
theorem scbWeightMatrixFlat_def (G : ℕ) {M X C : ℕ} (w : Fin M → ℝ) (S : Fin X → Fin C → ℝ) :
    scbWeightMatrixFlat G w S = Matrix.diagonal (scbWeightDiagFlat G w S) := by rfl

@[simp, grind =] theorem scbWeightMatrixFlat_submatrix_phaseFinEquiv (G : ℕ) {M X C : ℕ}
    (w : Fin M → ℝ) (S : Fin X → Fin C → ℝ) :
    (scbWeightMatrixFlat G w S).submatrix (phaseFinEquiv G M X C) (phaseFinEquiv G M X C) =
      scbWeightMatrix G w S := by
  ext idx₁ idx₂
  simp only [scbWeightMatrixFlat_def, scbWeightMatrix_def, Matrix.submatrix_apply,
    Matrix.diagonal_apply, (phaseFinEquiv G M X C).injective.eq_iff,
    scbWeightDiagFlat_phaseFinEquiv]

/-- Symmetry of `scbWeightMatrix G w S`. -/
theorem isSymm_scbWeightMatrix (G : ℕ) {M X C : ℕ} (w : Fin M → ℝ) (S : Fin X → Fin C → ℝ) :
    (scbWeightMatrix G w S).IsSymm := Matrix.isSymm_diagonal _
/-- Symmetry of `scbWeightMatrixFlat G w S`. -/
theorem isSymm_scbWeightMatrixFlat (G : ℕ) {M X C : ℕ} (w : Fin M → ℝ) (S : Fin X → Fin C → ℝ) :
    (scbWeightMatrixFlat G w S).IsSymm := Matrix.isSymm_diagonal _

/-- Isometric compatibility of `Matrix.qInner` between `scbWeightMatrixFlat` and
`scbWeightMatrix`. -/
theorem qInner_scbWeightMatrixFlat_comp (G : ℕ) {M X C : ℕ} (w : Fin M → ℝ)
    (S : Fin X → Fin C → ℝ) (u v : (Fin G × Fin M × Fin X × Fin C) → ℝ) :
    Matrix.qInner (scbWeightMatrixFlat G w S)
        (u ∘ (phaseFinEquiv G M X C).symm) (v ∘ (phaseFinEquiv G M X C).symm) =
      Matrix.qInner (scbWeightMatrix G w S) u v := by
  rw [Matrix.qInner_def, Matrix.qInner_def, scbWeightMatrixFlat_def, scbWeightMatrix_def]
  simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply]
  exact Equiv.sum_comp (phaseFinEquiv G M X C).symm
    (fun idx ↦ u idx * (scbWeightDiag G w S idx * v idx))

/-- Isometric compatibility of `Matrix.qNormSq` between `scbWeightMatrixFlat` and
`scbWeightMatrix`. -/
theorem qNormSq_scbWeightMatrixFlat_comp (G : ℕ) {M X C : ℕ} (w : Fin M → ℝ)
    (S : Fin X → Fin C → ℝ) (u : (Fin G × Fin M × Fin X × Fin C) → ℝ) :
    Matrix.qNormSq (scbWeightMatrixFlat G w S) (u ∘ (phaseFinEquiv G M X C).symm) =
      Matrix.qNormSq (scbWeightMatrix G w S) u := by
  rw [Matrix.qNormSq_def, Matrix.qNormSq_def, qInner_scbWeightMatrixFlat_comp]

/-- Isometric compatibility of `Matrix.qNorm` between `scbWeightMatrixFlat` and
`scbWeightMatrix`. -/
theorem qNorm_scbWeightMatrixFlat_comp (G : ℕ) {M X C : ℕ} (w : Fin M → ℝ)
    (S : Fin X → Fin C → ℝ) (u : (Fin G × Fin M × Fin X × Fin C) → ℝ) :
    Matrix.qNorm (scbWeightMatrixFlat G w S) (u ∘ (phaseFinEquiv G M X C).symm) =
      Matrix.qNorm (scbWeightMatrix G w S) u := by
  rw [Matrix.qNorm_def, Matrix.qNorm_def, qNormSq_scbWeightMatrixFlat_comp]

/-- Inverse isometric compatibility of `Matrix.qInner` along `phaseFinEquiv G M X C`. -/
theorem qInner_scbWeightMatrix_comp (G : ℕ) {M X C : ℕ} (w : Fin M → ℝ)
    (S : Fin X → Fin C → ℝ) (u v : Fin (G * M * X * C) → ℝ) :
    Matrix.qInner (scbWeightMatrix G w S)
        (u ∘ phaseFinEquiv G M X C) (v ∘ phaseFinEquiv G M X C) =
      Matrix.qInner (scbWeightMatrixFlat G w S) u v := by
  simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using
    (qInner_scbWeightMatrixFlat_comp G w S
      (u ∘ phaseFinEquiv G M X C) (v ∘ phaseFinEquiv G M X C)).symm

/-- Inverse isometric compatibility of `Matrix.qNormSq` along `phaseFinEquiv G M X C`. -/
theorem qNormSq_scbWeightMatrix_comp (G : ℕ) {M X C : ℕ} (w : Fin M → ℝ)
    (S : Fin X → Fin C → ℝ) (u : Fin (G * M * X * C) → ℝ) :
    Matrix.qNormSq (scbWeightMatrix G w S) (u ∘ phaseFinEquiv G M X C) =
      Matrix.qNormSq (scbWeightMatrixFlat G w S) u := by
  rw [Matrix.qNormSq_def, Matrix.qNormSq_def, qInner_scbWeightMatrix_comp]

/-- Inverse isometric compatibility of `Matrix.qNorm` along `phaseFinEquiv G M X C`. -/
theorem qNorm_scbWeightMatrix_comp (G : ℕ) {M X C : ℕ} (w : Fin M → ℝ)
    (S : Fin X → Fin C → ℝ) (u : Fin (G * M * X * C) → ℝ) :
    Matrix.qNorm (scbWeightMatrix G w S) (u ∘ phaseFinEquiv G M X C) =
      Matrix.qNorm (scbWeightMatrixFlat G w S) u := by
  rw [Matrix.qNorm_def, Matrix.qNorm_def, qNormSq_scbWeightMatrix_comp]

/-- Phase-space quadrature expansion of the SCB weighted inner product:
$\langle u, v \rangle_W = \sum_g \sum_m w_m \sum_i \sum_\alpha u_{g, m, i, \alpha}
v_{g, m, i, \alpha} S_{i, \alpha}$. -/
theorem qInner_scbWeightMatrix_eq_sum (G : ℕ) {M X C : ℕ} (w : Fin M → ℝ)
    (S : Fin X → Fin C → ℝ) (u v : (Fin G × Fin M × Fin X × Fin C) → ℝ) :
    Matrix.qInner (scbWeightMatrix G w S) u v =
      ∑ g : Fin G, ∑ m : Fin M, w m *
        ∑ i : Fin X, ∑ α : Fin C, u (g, m, i, α) * v (g, m, i, α) * S i α := by
  rw [Matrix.qInner_def, scbWeightMatrix_def]
  simp only [dotProduct, Matrix.mulVec_diagonal, scbWeightDiag_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by ring

/-- Rectangular-grid reduction of `scbWeightDiag` when $C = 4$ and
$S_{i, \alpha} = \frac{1}{4} S_{i, c}$. -/
theorem rectScbWeightDiag_eq (G : ℕ) {M X : ℕ} (w : Fin M → ℝ)
    (S : Fin X → Fin 4 → ℝ) (S_cell : Fin X → ℝ)
    (hS : ∀ i α, S i α = (1 / 4 : ℝ) * S_cell i) (idx : Fin G × Fin M × Fin X × Fin 4) :
    scbWeightDiag G w S idx = (1 / 4 : ℝ) * (w idx.2.1 * S_cell idx.2.2.1) := by
  rw [scbWeightDiag_apply, hS]; ring

/-- Rectangular-grid reduction of `scbWeightMatrix` when $C = 4$ and
$S_{i, \alpha} = \frac{1}{4} S_{i, c}$. -/
theorem rectScbWeightMatrix_eq (G : ℕ) {M X : ℕ} (w : Fin M → ℝ)
    (S : Fin X → Fin 4 → ℝ) (S_cell : Fin X → ℝ)
    (hS : ∀ i α, S i α = (1 / 4 : ℝ) * S_cell i) :
    scbWeightMatrix G w S =
      (1 / 4 : ℝ) • Matrix.diagonal
        (fun idx : Fin G × Fin M × Fin X × Fin 4 ↦ w idx.2.1 * S_cell idx.2.2.1) := by
  ext idx₁ idx₂
  by_cases h : idx₁ = idx₂
  · subst h
    rw [scbWeightMatrix_apply_same, hS]
    simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]; ring
  · simp [scbWeightMatrix_def, h]

/-- Symmetric positive definiteness of `scbWeightMatrix G w S` for positive weights `w` and areas
`S`. -/
theorem posDef_scbWeightMatrix (G : ℕ) {M X C : ℕ} {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    {S : Fin X → Fin C → ℝ} (hS : ∀ i α, 0 < S i α) :
    (scbWeightMatrix G w S).PosDef :=
  Matrix.PosDef.diagonal fun idx ↦ mul_pos (hw idx.2.1) (hS idx.2.2.1 idx.2.2.2)

/-- Symmetric positive definiteness of `scbWeightMatrixFlat G w S` for positive weights `w` and
areas `S`. -/
theorem posDef_scbWeightMatrixFlat (G : ℕ) {M X C : ℕ} {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    {S : Fin X → Fin C → ℝ} (hS : ∀ i α, 0 < S i α) :
    (scbWeightMatrixFlat G w S).PosDef :=
  Matrix.PosDef.diagonal fun p ↦ by rw [scbWeightDiagFlat_apply]; exact mul_pos (hw _) (hS _ _)

end PhaseSpaceWeights

/-! ### 2. Squared-Norm Fréchet Derivatives, Strict Convexity, and Unit-Ball Geometry -/

private lemma isSymm_of_posSemidef {ι : Type*} {W : Matrix ι ι ℝ} (hW : W.PosSemidef) :
    W.IsSymm := by
  change Wᵀ = W
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hW.1

section WeightedNormConvexity

variable {n : Type*} [Fintype n]

/-- Constant second Fréchet derivative $(h_1, h_2) \mapsto 2 h_1^\top W h_2$ of `Matrix.qNormSq W`
on `n → ℝ`. -/
noncomputable def qNormSqHessian (W : Matrix n n ℝ) : (n → ℝ) →L[ℝ] (n → ℝ) →L[ℝ] ℝ :=
  (2 : ℝ) • ∑ i : n, ∑ j : n,
    (ContinuousLinearMap.proj (R := ℝ) i).smulRight
      (W i j • ContinuousLinearMap.proj (R := ℝ) j)

/-- Definitional evaluation formula for `Papers.arxiv_2308_15375.qNormSqHessian`. -/
theorem qNormSqHessian_def (W : Matrix n n ℝ) (h₁ h₂ : n → ℝ) :
    qNormSqHessian W h₁ h₂ = 2 * dotProduct h₁ (W *ᵥ h₂) := by
  simp only [qNormSqHessian, smul_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct, Matrix.mulVec]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

@[simp, grind =] theorem qNormSqHessian_apply (W : Matrix n n ℝ) (h₁ h₂ : n → ℝ) :
    qNormSqHessian W h₁ h₂ = 2 * dotProduct h₁ (W *ᵥ h₂) := qNormSqHessian_def W h₁ h₂

/-- Strict positivity of the Hessian quadratic form `qNormSqHessian W h h = 2 hᵀ W h > 0` when
`W.PosDef` and `h ≠ 0`. -/
theorem qNormSqHessian_pos_of_posDef {W : Matrix n n ℝ} (hW : W.PosDef) {h : n → ℝ} (hh : h ≠ 0) :
    0 < qNormSqHessian W h h := by
  rw [qNormSqHessian_apply, ← Matrix.qInner_def, ← Matrix.qNormSq_def]
  exact mul_pos two_pos (Matrix.qNormSq_pos hW hh)

/-- First Fréchet derivative $h \mapsto 2 x^\top W h$ of `Matrix.qNormSq W` at `x : n → ℝ`. -/
noncomputable def qNormSqFDeriv (W : Matrix n n ℝ) (x : n → ℝ) : (n → ℝ) →L[ℝ] ℝ :=
  qNormSqHessian W x
/-- Definitional expansion of `Papers.arxiv_2308_15375.qNormSqFDeriv`. -/
theorem qNormSqFDeriv_def (W : Matrix n n ℝ) (x : n → ℝ) :
    qNormSqFDeriv W x = qNormSqHessian W x := by rfl
@[simp, grind =] theorem qNormSqFDeriv_apply (W : Matrix n n ℝ) (x h : n → ℝ) :
    qNormSqFDeriv W x h = 2 * dotProduct x (W *ᵥ h) := qNormSqHessian_apply W x h

/-- For symmetric `W`, the Fréchet derivative of $f(x) = \|x\|_W^2$ at `x` is
$h \mapsto 2 x^\top W h$. -/
theorem hasFDerivAt_qNormSq {W : Matrix n n ℝ} (hW : W.IsSymm) (x : n → ℝ) :
    HasFDerivAt (Matrix.qNormSq W) (qNormSqFDeriv W x) x := by
  let B : (n → ℝ) →L[ℝ] (n → ℝ) →L[ℝ] ℝ := (2⁻¹ : ℝ) • qNormSqHessian W
  have hB : ∀ u v : n → ℝ, B u v = dotProduct u (W *ᵥ v) := fun u v ↦ by
    simp only [B, smul_apply, qNormSqHessian_apply, smul_eq_mul]; ring
  have hfun : Matrix.qNormSq W = fun y : n → ℝ ↦ B y y := by
    funext y; rw [Matrix.qNormSq_def, Matrix.qInner_def, hB]
  have hd : (B.precompR (n → ℝ) x (ContinuousLinearMap.id ℝ (n → ℝ)) +
      B.precompL (n → ℝ) (ContinuousLinearMap.id ℝ (n → ℝ)) x) = qNormSqFDeriv W x := by
    ext h; change B x h + B h x = qNormSqFDeriv W x h
    rw [hB, hB, qNormSqFDeriv_apply]
    have hsymm : dotProduct h (W *ᵥ x) = dotProduct x (W *ᵥ h) := by
      rw [← Matrix.qInner_def, Matrix.qInner_symm hW, Matrix.qInner_def]
    linarith
  rw [hfun, ← hd]
  exact B.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)

/-- Formula for `fderiv ℝ (Matrix.qNormSq W) x` when `W` is symmetric. -/
theorem fderiv_qNormSq {W : Matrix n n ℝ} (hW : W.IsSymm) (x : n → ℝ) :
    fderiv ℝ (Matrix.qNormSq W) x = qNormSqFDeriv W x := (hasFDerivAt_qNormSq hW x).fderiv

/-- `qNormSqFDeriv W` has constant Fréchet derivative `qNormSqHessian W` (`2 W`) at every `x`. -/
theorem hasFDerivAt_qNormSqFDeriv (W : Matrix n n ℝ) (x : n → ℝ) :
    HasFDerivAt (qNormSqFDeriv W) (qNormSqHessian W) x := (qNormSqHessian W).hasFDerivAt

/-- For symmetric `W`, the second Fréchet derivative of $f(x) = \|x\|_W^2$ at `x` is the constant
continuous bilinear map `qNormSqHessian W` (`(h₁, h₂) ↦ 2 h₁ᵀ W h₂`). -/
theorem hasFDerivAt_fderiv_qNormSq {W : Matrix n n ℝ} (hW : W.IsSymm) (x : n → ℝ) :
    HasFDerivAt (fderiv ℝ (Matrix.qNormSq W)) (qNormSqHessian W) x := by
  rw [show fderiv ℝ (Matrix.qNormSq W) = qNormSqFDeriv W from funext fun y ↦ fderiv_qNormSq hW y]
  exact hasFDerivAt_qNormSqFDeriv W x

/-- Iterated Fréchet derivative `fderiv ℝ (fderiv ℝ (Matrix.qNormSq W)) x = qNormSqHessian W` for
symmetric `W`. -/
theorem fderiv_fderiv_qNormSq {W : Matrix n n ℝ} (hW : W.IsSymm) (x : n → ℝ) :
    fderiv ℝ (fderiv ℝ (Matrix.qNormSq W)) x = qNormSqHessian W :=
  (hasFDerivAt_fderiv_qNormSq hW x).fderiv

private lemma qNormSq_convex_comb_sub {W : Matrix n n ℝ} (hW : W.IsSymm)
    (x y : n → ℝ) {a b : ℝ} (hab : a + b = 1) :
    a * Matrix.qNormSq W x + b * Matrix.qNormSq W y - Matrix.qNormSq W (a • x + b • y) =
      a * b * Matrix.qNormSq W (x - y) := by
  rw [Matrix.qNormSq_add hW, Matrix.qNormSq_smul, Matrix.qNormSq_smul,
    Matrix.qInner_smul_left, Matrix.qInner_smul_right, Matrix.qNormSq_sub hW]
  have hb : b = 1 - a := by linarith
  subst hb; ring

/-- Convexity of `Matrix.qNormSq W` on `Set.univ` when `W.PosSemidef`. -/
theorem convexOn_qNormSq_of_posSemidef {W : Matrix n n ℝ} (hW : W.PosSemidef) :
    ConvexOn ℝ Set.univ (Matrix.qNormSq W) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid := qNormSq_convex_comb_sub (isSymm_of_posSemidef hW) x y hab
  linarith [mul_nonneg (mul_nonneg ha hb) (Matrix.qNormSq_nonneg hW (x - y))]

/-- **Squared-norm strict convexity**: if `W.PosDef`, then $f(x) = \|x\|_W^2$ (`Matrix.qNormSq W`)
is strictly convex on `Set.univ`. -/
theorem strictConvexOn_qNormSq_of_posDef {W : Matrix n n ℝ} (hW : W.PosDef) :
    StrictConvexOn ℝ Set.univ (Matrix.qNormSq W) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid := qNormSq_convex_comb_sub (isSymm_of_posSemidef hW.posSemidef) x y hab
  linarith [mul_pos (mul_pos ha hb) (Matrix.qNormSq_pos hW (sub_ne_zero.mpr hxy))]

/-- **Norm convexity**: if `W.PosSemidef` (in particular if `W.PosDef`), then `Matrix.qNorm W` is
convex on `Set.univ`. -/
theorem convexOn_qNorm_of_posSemidef {W : Matrix n n ℝ} (hW : W.PosSemidef) :
    ConvexOn ℝ Set.univ (Matrix.qNorm W) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  calc Matrix.qNorm W (a • x + b • y)
      ≤ Matrix.qNorm W (a • x) + Matrix.qNorm W (b • y) := Matrix.qNorm_add_le hW _ _
    _ = a * Matrix.qNorm W x + b * Matrix.qNorm W y := by
        rw [Matrix.qNorm_smul, Matrix.qNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- **Banach-space unit-ball strict convexity**: if `W.PosDef`, then the closed unit ball
`{x : n → ℝ | Matrix.qNorm W x ≤ 1}` of `Matrix.qNorm W` is strictly convex. -/
theorem strictConvex_closedUnitBall_qNorm_of_posDef {W : Matrix n n ℝ} (hW : W.PosDef) :
    StrictConvex ℝ {x : n → ℝ | Matrix.qNorm W x ≤ 1} := by
  intro x hx y hy hxy a b ha hb hab
  have hcont_sq : Continuous (Matrix.qNormSq W) :=
    continuous_iff_continuousAt.mpr fun z ↦
      (hasFDerivAt_qNormSq (isSymm_of_posSemidef hW.posSemidef) z).continuousAt
  have hcont : Continuous (Matrix.qNorm W) := by
    rw [show Matrix.qNorm W = fun z ↦ Real.sqrt (Matrix.qNormSq W z) from
      funext fun z ↦ Matrix.qNorm_def W z]
    exact Real.continuous_sqrt.comp hcont_sq
  have hx_le : Matrix.qNorm W x ≤ 1 := hx
  have hy_le : Matrix.qNorm W y ≤ 1 := hy
  have hx_sq : Matrix.qNormSq W x ≤ 1 := by
    rw [← Matrix.qNorm_sq hW.posSemidef]; nlinarith [Matrix.qNorm_nonneg W x]
  have hy_sq : Matrix.qNormSq W y ≤ 1 := by
    rw [← Matrix.qNorm_sq hW.posSemidef]; nlinarith [Matrix.qNorm_nonneg W y]
  have hstrict : Matrix.qNormSq W (a • x + b • y) < 1 := by
    have hlt := (strictConvexOn_qNormSq_of_posDef hW).2 (Set.mem_univ x) (Set.mem_univ y)
      hxy ha hb hab
    simp only [smul_eq_mul] at hlt; nlinarith
  have hnorm_lt : Matrix.qNorm W (a • x + b • y) < 1 := by
    rw [Matrix.qNorm_def]
    calc Real.sqrt (Matrix.qNormSq W (a • x + b • y))
        < Real.sqrt 1 := Real.sqrt_lt_sqrt (Matrix.qNormSq_nonneg hW.posSemidef _) hstrict
      _ = 1 := Real.sqrt_one
  exact mem_interior.mpr ⟨{z : n → ℝ | Matrix.qNorm W z < 1},
    fun z (hz : Matrix.qNorm W z < 1) ↦ hz.le, isOpen_lt hcont continuous_const, hnorm_lt⟩

/-- On any nonempty finite index type `n`, `Matrix.qNorm W` is not strictly convex as a real-valued
functional on `Set.univ` because it is positively homogeneous of degree `1`. -/
theorem not_strictConvexOn_qNorm [Nonempty n] (W : Matrix n n ℝ) :
    ¬ StrictConvexOn ℝ Set.univ (Matrix.qNorm W) := by
  intro hsc
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let x : n → ℝ := fun _ ↦ 1
  let y : n → ℝ := (2 : ℝ) • x
  have hxy : x ≠ y := fun h ↦ by have hi := congrFun h i₀; norm_num [x, y] at hi
  have hlt := hsc.2 (Set.mem_univ x) (Set.mem_univ y) hxy
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = (3 / 2 : ℝ) • x := by ext i; simp [x, y]; ring
  rw [hcomb, Matrix.qNorm_smul, show y = (2 : ℝ) • x from rfl, Matrix.qNorm_smul] at hlt
  simp only [smul_eq_mul] at hlt
  norm_num at hlt; linarith

/-- **Disproof of global functional strict convexity of `Matrix.qNorm` on SCB phase-space weights**:
for any nonempty grid dimensions (`1 ≤ G`, `1 ≤ M`, `1 ≤ X`, `1 ≤ C`), positive quadrature weights
`w` summing to `4 * Real.pi`, and positive corner areas `S`, `scbWeightMatrix G w S` is symmetric
positive definite, yet `Matrix.qNorm (scbWeightMatrix G w S)` is affine along positive
normalized-intensity rays `x` and `2 • x` and hence is not strictly convex on `Set.univ`. -/
theorem erratum2_scbWeight_qNorm_not_strictConvexOn
    {G M X C : ℕ} (hG : 1 ≤ G) (hM : 1 ≤ M) (hX : 1 ≤ X) (hC : 1 ≤ C)
    {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) (hw_sum : ∑ m, w m = 4 * Real.pi)
    {S : Fin X → Fin C → ℝ} (hS : ∀ i α, 0 < S i α) :
    (scbWeightMatrix G w S).PosDef ∧
      (∃ x : (Fin G × Fin M × Fin X × Fin C) → ℝ,
        x ≠ 0 ∧ (∀ idx, 0 < x idx) ∧
        (∀ g i α, ∑ m : Fin M, w m * x (g, m, i, α) = 1) ∧
        Matrix.qNorm (scbWeightMatrix G w S)
            ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ((2 : ℝ) • x)) =
          (1 / 2 : ℝ) * Matrix.qNorm (scbWeightMatrix G w S) x +
            (1 / 2 : ℝ) * Matrix.qNorm (scbWeightMatrix G w S) ((2 : ℝ) • x)) ∧
      ¬ StrictConvexOn ℝ Set.univ (Matrix.qNorm (scbWeightMatrix G w S)) := by
  let idx₀ : Fin G × Fin M × Fin X × Fin C := (⟨0, hG⟩, ⟨0, hM⟩, ⟨0, hX⟩, ⟨0, hC⟩)
  let _ : Nonempty (Fin G × Fin M × Fin X × Fin C) := ⟨idx₀⟩
  let x : (Fin G × Fin M × Fin X × Fin C) → ℝ := fun _ ↦ (4 * Real.pi)⁻¹
  have hpi4 : 0 < 4 * Real.pi := by positivity
  have hx_ne : x ≠ 0 := fun h ↦ (inv_pos.mpr hpi4).ne' (congrFun h idx₀)
  have hx_norm : ∀ g i α, ∑ m : Fin M, w m * x (g, m, i, α) = 1 := fun g i α ↦ by
    simp only [x, ← Finset.sum_mul, hw_sum]; exact mul_inv_cancel₀ hpi4.ne'
  have hhom : Matrix.qNorm (scbWeightMatrix G w S)
      ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ((2 : ℝ) • x)) =
      (1 / 2 : ℝ) * Matrix.qNorm (scbWeightMatrix G w S) x +
        (1 / 2 : ℝ) * Matrix.qNorm (scbWeightMatrix G w S) ((2 : ℝ) • x) := by
    have hcomb : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ((2 : ℝ) • x) = (3 / 2 : ℝ) • x := by
      ext idx; simp [x]; ring
    rw [hcomb, Matrix.qNorm_smul, Matrix.qNorm_smul]; norm_num; ring
  exact ⟨posDef_scbWeightMatrix G hw hS,
    ⟨x, hx_ne, fun _ ↦ inv_pos.mpr hpi4, hx_norm, hhom⟩,
    not_strictConvexOn_qNorm (scbWeightMatrix G w S)⟩

end WeightedNormConvexity

/-! ### 3. Weighted Snapshot POD, Thin SVD Truncation Errors, Optimality, and Rank Selection -/

section WeightedSnapshotPOD

/-- Volkwein (2013) weighted snapshot matrix
$\hat{\mathbf{A}} = \mathbf{W}^{1/2} \mathbf{A} \mathbf{H}^{1/2}$. -/
noncomputable def weightedSnapshotMatrix {d N : ℕ} (dx : Fin d → ℝ) (dt : Fin N → ℝ)
    (A : Matrix (Fin d) (Fin N) ℝ) : Matrix (Fin d) (Fin N) ℝ :=
  Matrix.diagonal (Real.sqrt ∘ dx) * A * Matrix.diagonal (Real.sqrt ∘ dt)
/-- Definitional expansion of `Papers.arxiv_2308_15375.weightedSnapshotMatrix`. -/
theorem weightedSnapshotMatrix_def {d N : ℕ} (dx : Fin d → ℝ) (dt : Fin N → ℝ)
    (A : Matrix (Fin d) (Fin N) ℝ) :
    weightedSnapshotMatrix dx dt A =
      Matrix.diagonal (Real.sqrt ∘ dx) * A * Matrix.diagonal (Real.sqrt ∘ dt) := by rfl
@[simp, grind =] theorem weightedSnapshotMatrix_apply {d N : ℕ} (dx : Fin d → ℝ) (dt : Fin N → ℝ)
    (A : Matrix (Fin d) (Fin N) ℝ) (i : Fin d) (n : Fin N) :
    weightedSnapshotMatrix dx dt A i n = Real.sqrt (dx i) * A i n * Real.sqrt (dt n) := by
  simp [weightedSnapshotMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Volkwein (2013) back-transformed POD basis matrix
$\mathbf{U} = \mathbf{W}^{-1/2} \hat{\mathbf{U}}$. -/
noncomputable def podBasisMatrix {d r : ℕ} (dx : Fin d → ℝ)
    (Uhat : Matrix (Fin d) (Fin r) ℝ) : Matrix (Fin d) (Fin r) ℝ :=
  Matrix.diagonal (fun i ↦ (Real.sqrt (dx i))⁻¹) * Uhat
/-- Definitional expansion of `Papers.arxiv_2308_15375.podBasisMatrix`. -/
theorem podBasisMatrix_def {d r : ℕ} (dx : Fin d → ℝ) (Uhat : Matrix (Fin d) (Fin r) ℝ) :
    podBasisMatrix dx Uhat = Matrix.diagonal (fun i ↦ (Real.sqrt (dx i))⁻¹) * Uhat := by rfl
@[simp, grind =] theorem podBasisMatrix_apply {d r : ℕ} (dx : Fin d → ℝ)
    (Uhat : Matrix (Fin d) (Fin r) ℝ) (i : Fin d) (l : Fin r) :
    podBasisMatrix dx Uhat i l = (Real.sqrt (dx i))⁻¹ * Uhat i l := by
  simp [podBasisMatrix_def, Matrix.diagonal_mul]

/-- Inverted-exponent snapshot matrix $\mathbf{W}^{-1/2} \mathbf{A} \mathbf{H}^{-1/2}$ as printed
in `arXiv:2308.15375v1`, Section 6 and Algorithm 3 Step 4. -/
noncomputable def paperInvertedSnapshotMatrix {d N : ℕ} (dx : Fin d → ℝ) (dt : Fin N → ℝ)
    (A : Matrix (Fin d) (Fin N) ℝ) : Matrix (Fin d) (Fin N) ℝ :=
  Matrix.diagonal (fun i ↦ (Real.sqrt (dx i))⁻¹) * A *
    Matrix.diagonal (fun j ↦ (Real.sqrt (dt j))⁻¹)
/-- Definitional expansion of `Papers.arxiv_2308_15375.paperInvertedSnapshotMatrix`. -/
theorem paperInvertedSnapshotMatrix_def {d N : ℕ} (dx : Fin d → ℝ) (dt : Fin N → ℝ)
    (A : Matrix (Fin d) (Fin N) ℝ) :
    paperInvertedSnapshotMatrix dx dt A =
      Matrix.diagonal (fun i ↦ (Real.sqrt (dx i))⁻¹) * A *
        Matrix.diagonal (fun j ↦ (Real.sqrt (dt j))⁻¹) := by rfl
@[simp, grind =] theorem paperInvertedSnapshotMatrix_apply {d N : ℕ} (dx : Fin d → ℝ)
    (dt : Fin N → ℝ) (A : Matrix (Fin d) (Fin N) ℝ) (i : Fin d) (n : Fin N) :
    paperInvertedSnapshotMatrix dx dt A i n =
      (Real.sqrt (dx i))⁻¹ * A i n * (Real.sqrt (dt n))⁻¹ := by
  simp [paperInvertedSnapshotMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Inverted-exponent POD basis matrix $\mathbf{W}^{1/2} \hat{\mathbf{U}}$ as printed in
`arXiv:2308.15375v1`, Section 6 and Algorithm 3 Step 8. -/
noncomputable def paperInvertedPodBasisMatrix {d r : ℕ} (dx : Fin d → ℝ)
    (Uhat : Matrix (Fin d) (Fin r) ℝ) : Matrix (Fin d) (Fin r) ℝ :=
  Matrix.diagonal (Real.sqrt ∘ dx) * Uhat
/-- Definitional expansion of `Papers.arxiv_2308_15375.paperInvertedPodBasisMatrix`. -/
theorem paperInvertedPodBasisMatrix_def {d r : ℕ} (dx : Fin d → ℝ)
    (Uhat : Matrix (Fin d) (Fin r) ℝ) :
    paperInvertedPodBasisMatrix dx Uhat = Matrix.diagonal (Real.sqrt ∘ dx) * Uhat := by rfl
@[simp, grind =] theorem paperInvertedPodBasisMatrix_apply {d r : ℕ} (dx : Fin d → ℝ)
    (Uhat : Matrix (Fin d) (Fin r) ℝ) (i : Fin d) (l : Fin r) :
    paperInvertedPodBasisMatrix dx Uhat i l = Real.sqrt (dx i) * Uhat i l := by
  simp [paperInvertedPodBasisMatrix_def, Matrix.diagonal_mul]

/-- Rank-`k` orthogonal projection $\hat{\mathbf{A}}_k = \hat{\mathbf{U}}_k \hat{\mathbf{U}}_k^\top
\hat{\mathbf{A}}$ of the weighted snapshot matrix onto the leading `k` left singular vectors. -/
def podRankKProj {d N k : ℕ} (Uhat_k : Matrix (Fin d) (Fin k) ℝ)
    (Ahat : Matrix (Fin d) (Fin N) ℝ) : Matrix (Fin d) (Fin N) ℝ :=
  Uhat_k * Uhat_kᵀ * Ahat
/-- Definitional expansion of `Papers.arxiv_2308_15375.podRankKProj`. -/
theorem podRankKProj_def {d N k : ℕ} (Uhat_k : Matrix (Fin d) (Fin k) ℝ)
    (Ahat : Matrix (Fin d) (Fin N) ℝ) :
    podRankKProj Uhat_k Ahat = Uhat_k * Uhat_kᵀ * Ahat := by rfl

/-- Rank-`k` POD modal expansion $\mathbf{U}_k \boldsymbol{\lambda}$ of a normalized intensity
state in generalized coordinates `lam : Fin k → ℝ`. -/
def podExpansion {d k : ℕ} (Uk : Matrix (Fin d) (Fin k) ℝ) (lam : Fin k → ℝ) : Fin d → ℝ :=
  Uk *ᵥ lam
/-- Definitional expansion of `Papers.arxiv_2308_15375.podExpansion`. -/
theorem podExpansion_def {d k : ℕ} (Uk : Matrix (Fin d) (Fin k) ℝ) (lam : Fin k → ℝ) :
    podExpansion Uk lam = Uk *ᵥ lam := by rfl
@[simp, grind =] theorem podExpansion_apply {d k : ℕ} (Uk : Matrix (Fin d) (Fin k) ℝ)
    (lam : Fin k → ℝ) (i : Fin d) :
    podExpansion Uk lam i = ∑ l : Fin k, Uk i l * lam l := by rfl
/-- Columnwise linear-combination formula $\sum_{\ell} \lambda_\ell \boldsymbol{u}_\ell$ for
`podExpansion`. -/
theorem podExpansion_eq_sum_smul {d k : ℕ} (Uk : Matrix (Fin d) (Fin k) ℝ) (lam : Fin k → ℝ) :
    podExpansion Uk lam = ∑ l : Fin k, lam l • (fun i ↦ Uk i l) := by
  ext i; simp only [podExpansion_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Squared relative Frobenius truncation error
$\frac{\sum_{\ell \ge k} \hat{\sigma}_\ell^2}{\sum_{\ell} \hat{\sigma}_\ell^2}$ for singular values
`s : Fin r → ℝ`. -/
noncomputable def podRelFrobErrorSq {r : ℕ} (s : Fin r → ℝ) (k : ℕ) : ℝ :=
  (∑ l : Fin r with k ≤ l.1, s l ^ 2) / (∑ l : Fin r, s l ^ 2)
/-- Definitional expansion of `Papers.arxiv_2308_15375.podRelFrobErrorSq`. -/
theorem podRelFrobErrorSq_def {r : ℕ} (s : Fin r → ℝ) (k : ℕ) :
    podRelFrobErrorSq s k = (∑ l : Fin r with k ≤ l.1, s l ^ 2) / (∑ l : Fin r, s l ^ 2) := by rfl

/-- Minimal POD expansion rank $k = \min \{ j \in \mathbb{N} :
\mathrm{podRelFrobErrorSq}(s, j) \le \xi^2 \}$ enforcing relative Frobenius error tolerance `ξ`. -/
noncomputable def minimalPodRank {r : ℕ} (s : Fin r → ℝ) (ξ : ℝ) : ℕ :=
  sInf {j : ℕ | podRelFrobErrorSq s j ≤ ξ ^ 2}
/-- Definitional expansion of `Papers.arxiv_2308_15375.minimalPodRank`. -/
theorem minimalPodRank_def {r : ℕ} (s : Fin r → ℝ) (ξ : ℝ) :
    minimalPodRank s ξ = sInf {j : ℕ | podRelFrobErrorSq s j ≤ ξ ^ 2} := by rfl

private lemma isOrthonormalCols_submatrix_castLE {d r k : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hk : k ≤ r) :
    (U.submatrix id (Fin.castLE hk)).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hU ⊢
  ext a b
  have hab := congrFun (congrFun hU (Fin.castLE hk a)) (Fin.castLE hk b)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply] at hab ⊢
  simpa only [(Fin.castLE_injective hk).eq_iff] using hab

/-- Any compact SVD `D : Matrix.CompactSVD d N r` of `Ahat` with `∀ l, 0 < D.s l` satisfies
`Ahat.rank = r`. -/
theorem rank_eq_of_isCompactSVD_pos {d N r : ℕ} {Ahat : Matrix (Fin d) (Fin N) ℝ}
    {D : Matrix.CompactSVD d N r} (hD : D.IsCompactSVD Ahat) (hs : ∀ l : Fin r, 0 < D.s l) :
    Ahat.rank = r := by
  rcases (Matrix.CompactSVD.isCompactSVD_def D Ahat).mp hD with ⟨hU, hV, _, hA⟩
  have hle : Ahat.rank ≤ r := by
    rw [hA, Matrix.CompactSVD.eval_def]
    exact (Matrix.rank_mul_le_left _ _).trans <| (Matrix.rank_mul_le_right _ _).trans <|
      (Matrix.rank_le_card_height _).trans_eq (Fintype.card_fin r)
  have hUrec : D.U = Ahat * D.V * Matrix.diagonal (fun l : Fin r ↦ (D.s l)⁻¹) := by
    have hVgram : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hV
    have hsinv : Matrix.diagonal D.s * Matrix.diagonal (fun l : Fin r ↦ (D.s l)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one (n := Fin r) (α := ℝ) with l
      exact mul_inv_cancel₀ (hs l).ne'
    rw [hA, Matrix.CompactSVD.eval_def]
    calc D.U = D.U * (Matrix.diagonal D.s * Matrix.diagonal (fun l : Fin r ↦ (D.s l)⁻¹)) := by
            rw [hsinv, Matrix.mul_one]
      _ = D.U * Matrix.diagonal D.s * (D.Vᵀ * D.V) *
            Matrix.diagonal (fun l : Fin r ↦ (D.s l)⁻¹) := by
            rw [hVgram, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.U * Matrix.diagonal D.s * D.Vᵀ * D.V *
            Matrix.diagonal (fun l : Fin r ↦ (D.s l)⁻¹) := by simp only [Matrix.mul_assoc]
  have hge : r ≤ Ahat.rank := by
    calc r = D.U.rank := hU.rank_eq.symm
      _ ≤ (Ahat * D.V).rank := by rw [hUrec]; exact Matrix.rank_mul_le_left _ _
      _ ≤ Ahat.rank := Matrix.rank_mul_le_left _ _
  exact le_antisymm hle hge

/-- **$\mathbf{W}$-orthonormality of the POD basis**: for positive diagonal weights `dx` and any
compact SVD `D` of `Ahat`, `podBasisMatrix dx D.U` has `(Matrix.diagonal dx)`-orthonormal
columns. -/
theorem isQOrthonormal_podBasisMatrix {d N r : ℕ} {dx : Fin d → ℝ} (hdx : ∀ i, 0 < dx i)
    {Ahat : Matrix (Fin d) (Fin N) ℝ} {D : Matrix.CompactSVD d N r} (hD : D.IsCompactSVD Ahat) :
    Matrix.IsQOrthonormal (Matrix.diagonal dx) (podBasisMatrix dx D.U) := by
  have hUunit : D.U.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact ((Matrix.CompactSVD.isCompactSVD_iff D Ahat).mp hD).1
  rw [podBasisMatrix_def]
  exact Matrix.isQOrthonormal_diagonal_inv_sqrt_mul hdx hUunit

/-- **$\mathbf{W}$-orthonormality of the rank-`k` truncated POD basis**: for positive diagonal
weights `dx`, `hk : k ≤ r`, and any compact SVD `D` of `Ahat`, the leading `k` POD modes
`podBasisMatrix dx (D.U.submatrix id (Fin.castLE hk))` are `(Matrix.diagonal dx)`-orthonormal. -/
theorem isQOrthonormal_podBasisMatrix_trunc {d N r k : ℕ} {dx : Fin d → ℝ} (hdx : ∀ i, 0 < dx i)
    {Ahat : Matrix (Fin d) (Fin N) ℝ} {D : Matrix.CompactSVD d N r} (hD : D.IsCompactSVD Ahat)
    (hk : k ≤ r) :
    Matrix.IsQOrthonormal (Matrix.diagonal dx)
      (podBasisMatrix dx (D.U.submatrix id (Fin.castLE hk))) := by
  have hUk := isOrthonormalCols_submatrix_castLE
    ((Matrix.CompactSVD.isCompactSVD_def D Ahat).mp hD).1 hk
  have hUk_unit : (D.U.submatrix id (Fin.castLE hk)).IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.isOrthonormalCols_iff.mp hUk
  rw [podBasisMatrix_def]
  exact Matrix.isQOrthonormal_diagonal_inv_sqrt_mul hdx hUk_unit

private lemma sub_podRankKProj_isCompactSVD {d N r k : ℕ} {Ahat : Matrix (Fin d) (Fin N) ℝ}
    {D : Matrix.CompactSVD d N r} (hD : D.IsCompactSVD Ahat) (hk : k ≤ r) :
    (⟨D.U, fun l : Fin r ↦ if k ≤ l.1 then D.s l else 0, D.V⟩ :
      Matrix.CompactSVD d N r).IsCompactSVD
      (Ahat - podRankKProj (D.U.submatrix id (Fin.castLE hk)) Ahat) := by
  rcases (Matrix.CompactSVD.isCompactSVD_def D Ahat).mp hD with ⟨hU, hV, hs, hA⟩
  set Uk : Matrix (Fin d) (Fin k) ℝ := D.U.submatrix id (Fin.castLE hk)
  have hUk_mul : Uk * Ukᵀ * D.U =
      D.U * Matrix.diagonal (fun l : Fin r ↦ if l.1 < k then (1 : ℝ) else 0) := by
    have hgram : ∀ (a : Fin k) (l : Fin r),
        (Ukᵀ * D.U) a l = if Fin.castLE hk a = l then 1 else 0 := fun a l ↦ by
      simpa only [Uk, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
        dotProduct] using hD.dotProduct_col_U (Fin.castLE hk a) l
    rw [Matrix.mul_assoc]; ext i l
    rw [Matrix.mul_apply, Matrix.mul_diagonal]; simp_rw [hgram]
    by_cases hlk : l.1 < k
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlk h, mul_one, Finset.sum_eq_single ⟨l.1, hlk⟩]
      · have hcast : Fin.castLE hk ⟨l.1, hlk⟩ = l := Fin.ext rfl
        simp [Uk, hcast]
      · intro a _ ha
        have hne : Fin.castLE hk a ≠ l := fun h ↦
          ha (Fin.ext (by simpa only [Fin.val_castLE] using congrArg Fin.val h))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlk, mul_zero]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hne : Fin.castLE hk a ≠ l := fun h ↦ hlk (by simp [← h])
      simp [hne]
  have hproj : podRankKProj Uk Ahat =
      D.U * Matrix.diagonal (fun l : Fin r ↦ if l.1 < k then D.s l else 0) * D.Vᵀ := by
    rw [podRankKProj_def, hA, Matrix.CompactSVD.eval_def]
    calc Uk * Ukᵀ * (D.U * Matrix.diagonal D.s * D.Vᵀ)
        = (Uk * Ukᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ := by simp only [Matrix.mul_assoc]
      _ = D.U * (Matrix.diagonal (fun l : Fin r ↦ if l.1 < k then (1 : ℝ) else 0) *
            Matrix.diagonal D.s) * D.Vᵀ := by rw [hUk_mul]; simp only [Matrix.mul_assoc]
      _ = D.U * Matrix.diagonal (fun l : Fin r ↦ if l.1 < k then D.s l else 0) * D.Vᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            exact congrArg (fun M ↦ D.U * M * D.Vᵀ)
              (congrArg Matrix.diagonal (funext fun l ↦ by split_ifs <;> ring))
  rw [Matrix.CompactSVD.isCompactSVD_def]
  refine ⟨hU, hV, fun l ↦ by dsimp only; split_ifs; exacts [hs l, le_rfl], ?_⟩
  rw [hproj, Matrix.CompactSVD.eval_def]
  conv_lhs => enter [1]; rw [hA, Matrix.CompactSVD.eval_def]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2
  ext a b
  by_cases hab : a = b
  · subst hab; simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]
    by_cases hlt : a.1 < k
    · simp [hlt, not_le.mpr hlt]
    · simp [hlt, not_lt.mp hlt]
  · simp [hab]

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius POD truncation identity**: for any compact SVD `D : Matrix.CompactSVD d N r` of
`Ahat` and `hk : k ≤ r`, `‖Ahat - podRankKProj Uhat_k Ahat‖_F ^ 2 = ∑ l with k ≤ l.1, D.s l ^ 2`. -/
theorem frobenius_norm_sub_podRankKProj_sq {d N r k : ℕ} {Ahat : Matrix (Fin d) (Fin N) ℝ}
    {D : Matrix.CompactSVD d N r} (hD : D.IsCompactSVD Ahat) (hk : k ≤ r) :
    ‖Ahat - podRankKProj (D.U.submatrix id (Fin.castLE hk)) Ahat‖ ^ 2 =
      ∑ l : Fin r with k ≤ l.1, D.s l ^ 2 := by
  open scoped RealInnerProductSpace in
  have hsum := (sub_podRankKProj_isCompactSVD hD hk).sum_sq_eq_sum_sq_entries
  have hfrob : ‖Ahat - podRankKProj (D.U.submatrix id (Fin.castLE hk)) Ahat‖ ^ 2 =
      ∑ i : Fin d, ∑ n : Fin N,
        (Ahat - podRankKProj (D.U.submatrix id (Fin.castLE hk)) Ahat) i n ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun n _ ↦ (sq _).symm
  rw [hfrob, ← hsum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp only; by_cases hkl : k ≤ l.1 <;> simp [hkl]

open scoped Matrix.Norms.Frobenius in
/-- **Relative Frobenius POD truncation identity**: for any compact SVD `D` of `Ahat` and
`hk : k ≤ r`, `‖Ahat - podRankKProj Uhat_k Ahat‖_F ^ 2 / ‖Ahat‖_F ^ 2 = podRelFrobErrorSq D.s k`. -/
theorem frobenius_norm_sub_podRankKProj_div_sq {d N r k : ℕ} {Ahat : Matrix (Fin d) (Fin N) ℝ}
    {D : Matrix.CompactSVD d N r} (hD : D.IsCompactSVD Ahat) (hk : k ≤ r) :
    ‖Ahat - podRankKProj (D.U.submatrix id (Fin.castLE hk)) Ahat‖ ^ 2 / ‖Ahat‖ ^ 2 =
      podRelFrobErrorSq D.s k := by
  open scoped RealInnerProductSpace in
  have hA_sq : ‖Ahat‖ ^ 2 = ∑ l : Fin r, D.s l ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
      hD.sum_sq_eq_sum_sq_entries]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun n _ ↦ (sq _).symm
  rw [podRelFrobErrorSq_def, frobenius_norm_sub_podRankKProj_sq hD hk, hA_sq]

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_le_one_of_isOrthonormalCols {m r : ℕ} {Q : Matrix (Fin m) (Fin r) ℝ}
    (hQ : Q.IsOrthonormalCols) : ‖Q‖ ≤ 1 := by
  open scoped RealInnerProductSpace in
  refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le zero_le_one fun x ↦ ?_
  rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hgram : Qᴴ * (1 : Matrix (Fin m) (Fin m) ℝ) * Q = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one]
    exact Matrix.isOrthonormalCols_iff.mp hQ
  have hinner := Q.inner_toEuclideanLin_toEuclideanLin 1 x
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, hgram,
    real_inner_self_eq_norm_sq] at hinner
  exact hinner.le

private lemma norm_toLp_eq_one_of_dotProduct {m : ℕ} {v : Fin m → ℝ}
    (hv : dotProduct v v = 1) : ‖WithLp.toLp 2 v‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self, WithLp.ofLp_toLp] using hv
  nlinarith [norm_nonneg (WithLp.toLp 2 v)]

open scoped Matrix.Norms.L2Operator in
/-- **Spectral 2-norm POD truncation identity**: for an ordered thin SVD `D` of `Ahat` and
`hk : k < min d N`, the Euclidean spectral operator norm of the rank-`k` POD residual equals
`D.s ⟨k, hk⟩` ($\hat{\sigma}_{k+1}$ in 1-based indexing). -/
theorem l2_opNorm_sub_podRankKProj {d N k : ℕ} {Ahat : Matrix (Fin d) (Fin N) ℝ}
    {D : Matrix.CompactSVD d N (min d N)} (hD : D.IsOrderedThinSVD Ahat) (hk : k < min d N) :
    ‖Ahat - podRankKProj (D.U.submatrix id (Fin.castLE hk.le)) Ahat‖ = D.s ⟨k, hk⟩ := by
  have hrem := sub_podRankKProj_isCompactSVD hD.1 hk.le
  rcases (Matrix.CompactSVD.isCompactSVD_def _ _).mp hrem with ⟨hU, hV, hs_rem, hR_eq⟩
  set R := Ahat - podRankKProj (D.U.submatrix id (Fin.castLE hk.le)) Ahat
  set s_rem : Fin (min d N) → ℝ := fun l ↦ if k ≤ l.1 then D.s l else 0
  have hsk_nn : 0 ≤ D.s ⟨k, hk⟩ := ((Matrix.CompactSVD.isCompactSVD_def D Ahat).mp hD.1).2.2.1 _
  refine le_antisymm ?_ ?_
  · have hdiag_le : ‖Matrix.diagonal s_rem‖ ≤ D.s ⟨k, hk⟩ := by
      rw [Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg hsk_nn).mpr fun l ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hs_rem l)]; dsimp only [s_rem]
      split_ifs with hkl
      · exact hD.2 (show (⟨k, hk⟩ : Fin (min d N)) ≤ l from hkl)
      · exact hsk_nn
    rw [hR_eq, Matrix.CompactSVD.eval_def]
    calc ‖D.U * Matrix.diagonal s_rem * D.Vᵀ‖
        ≤ ‖D.U * Matrix.diagonal s_rem‖ * ‖D.Vᵀ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖D.U‖ * ‖Matrix.diagonal s_rem‖) * ‖D.V‖ :=
          mul_le_mul (Matrix.l2_opNorm_mul _ _) (by rw [Matrix.l2_opNorm_transpose])
            (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ (1 * D.s ⟨k, hk⟩) * 1 :=
          mul_le_mul
            (mul_le_mul (l2_opNorm_le_one_of_isOrthonormalCols hU) hdiag_le
              (norm_nonneg _) zero_le_one)
            (l2_opNorm_le_one_of_isOrthonormalCols hV) (norm_nonneg _)
            (mul_nonneg zero_le_one hsk_nn)
      _ = D.s ⟨k, hk⟩ := by ring
  · let vk : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun n ↦ D.V n ⟨k, hk⟩)
    let uk : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ D.U i ⟨k, hk⟩)
    have hvk_norm : ‖vk‖ = 1 := norm_toLp_eq_one_of_dotProduct
      (by simpa only [↓reduceIte] using hD.1.dotProduct_col_V ⟨k, hk⟩ ⟨k, hk⟩)
    have huk_norm : ‖uk‖ = 1 := norm_toLp_eq_one_of_dotProduct
      (by simpa only [↓reduceIte] using hD.1.dotProduct_col_U ⟨k, hk⟩ ⟨k, hk⟩)
    have hact : R.toEuclideanLin vk = D.s ⟨k, hk⟩ • uk := by
      apply WithLp.ofLp_injective 2
      simpa only [vk, uk, s_rem, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_smul,
        WithLp.ofLp_toLp, le_refl, ↓reduceIte] using hrem.mulVec_col_V ⟨k, hk⟩
    have hle := Matrix.norm_toEuclideanLin_le R vk
    rw [hact, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsk_nn, huk_norm, hvk_norm,
      mul_one, mul_one] at hle
    exact hle

open scoped Matrix.Norms.L2Operator in
/-- **Squared spectral 2-norm POD truncation identity**: for an ordered thin SVD `D` of `Ahat` and
`hk : k < min d N`, `‖Ahat - podRankKProj Uhat_k Ahat‖_{2→2} ^ 2 = D.s ⟨k, hk⟩ ^ 2`. -/
theorem l2_opNorm_sub_podRankKProj_sq {d N k : ℕ} {Ahat : Matrix (Fin d) (Fin N) ℝ}
    {D : Matrix.CompactSVD d N (min d N)} (hD : D.IsOrderedThinSVD Ahat) (hk : k < min d N) :
    ‖Ahat - podRankKProj (D.U.submatrix id (Fin.castLE hk.le)) Ahat‖ ^ 2 =
      D.s ⟨k, hk⟩ ^ 2 := by rw [l2_opNorm_sub_podRankKProj hD hk]

open scoped Matrix.Norms.Frobenius in
private lemma sum_dt_qNormSq_eq_frobenius_weightedSnapshotMatrix {d N : ℕ}
    {dx : Fin d → ℝ} {dt : Fin N → ℝ} (hdx : ∀ i, 0 < dx i) (hdt : ∀ n, 0 < dt n)
    (E : Matrix (Fin d) (Fin N) ℝ) :
    (∑ n : Fin N, dt n * Matrix.qNormSq (Matrix.diagonal dx) (fun i ↦ E i n)) =
      ‖weightedSnapshotMatrix dx dt E‖ ^ 2 := by
  open scoped RealInnerProductSpace in
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Matrix.qNormSq_def, Matrix.qInner_def]
  simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weightedSnapshotMatrix_apply]
  have hx := Real.mul_self_sqrt (hdx i).le
  have ht := Real.mul_self_sqrt (hdt n).le
  calc dt n * (E i n * (dx i * E i n))
      = (Real.sqrt (dx i) * Real.sqrt (dx i)) * (E i n * E i n) *
          (Real.sqrt (dt n) * Real.sqrt (dt n)) := by rw [hx, ht]; ring
    _ = (Real.sqrt (dx i) * E i n * Real.sqrt (dt n)) *
          (Real.sqrt (dx i) * E i n * Real.sqrt (dt n)) := by ring

/-- **Exact time-weighted $\mathbf{W}$-norm POD snapshot residual**: for positive diagonal spatial
weights `dx`, positive temporal weights `dt`, any compact SVD `D : Matrix.CompactSVD d N r` of
`weightedSnapshotMatrix dx dt A`, and `hk : k ≤ r`, the $\mathbf{W}$-orthogonal projection onto
`Uk = podBasisMatrix dx (D.U.submatrix id (Fin.castLE hk))` attains exact time-weighted squared
$\mathbf{W}$-norm error $\sum_{\ell \ge k} \hat{\sigma}_\ell^2$. -/
theorem podSnapshotResidual_eq_sum_sq_tail {d N r k : ℕ} {dx : Fin d → ℝ} {dt : Fin N → ℝ}
    (hdx : ∀ i, 0 < dx i) (hdt : ∀ n, 0 < dt n) (A : Matrix (Fin d) (Fin N) ℝ)
    {D : Matrix.CompactSVD d N r} (hD : D.IsCompactSVD (weightedSnapshotMatrix dx dt A))
    (hk : k ≤ r) :
    let Uk := podBasisMatrix dx (D.U.submatrix id (Fin.castLE hk))
    (∑ n : Fin N, dt n * Matrix.qNormSq (Matrix.diagonal dx)
        ((fun i ↦ A i n) - Matrix.qOrthProj (Matrix.diagonal dx) Uk *ᵥ (fun i ↦ A i n))) =
      ∑ l : Fin r with k ≤ l.1, D.s l ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  intro Uk
  set Uhat_k : Matrix (Fin d) (Fin k) ℝ := D.U.submatrix id (Fin.castLE hk)
  let E : Matrix (Fin d) (Fin N) ℝ := A - Matrix.qOrthProj (Matrix.diagonal dx) Uk * A
  have hcol : ∀ n : Fin N,
      (fun i ↦ A i n) - Matrix.qOrthProj (Matrix.diagonal dx) Uk *ᵥ (fun i ↦ A i n) =
        fun i ↦ E i n := fun n ↦ by ext i; simp [E, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  simp_rw [hcol]; rw [sum_dt_qNormSq_eq_frobenius_weightedSnapshotMatrix hdx hdt E]
  have hE : weightedSnapshotMatrix dx dt E =
      weightedSnapshotMatrix dx dt A -
        podRankKProj Uhat_k (weightedSnapshotMatrix dx dt A) := by
    let Dx : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (Real.sqrt ∘ dx)
    let DxInv : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun i ↦ (Real.sqrt (dx i))⁻¹)
    let Dt : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal (Real.sqrt ∘ dt)
    have hDxCancel : Dx * DxInv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one (n := Fin d) (α := ℝ) with i
      exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hdx i)).ne'
    have hInvMulW : DxInv * Matrix.diagonal dx = Dx := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
      calc (Real.sqrt (dx i))⁻¹ * dx i
          = (Real.sqrt (dx i))⁻¹ * (Real.sqrt (dx i) * Real.sqrt (dx i)) := by
              rw [Real.mul_self_sqrt (hdx i).le]
        _ = Real.sqrt (dx i) := inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hdx i)).ne' _
    change Dx * (A - Matrix.qOrthProj (Matrix.diagonal dx) Uk * A) * Dt =
      Dx * A * Dt - podRankKProj Uhat_k (Dx * A * Dt)
    rw [Matrix.mul_sub, Matrix.sub_mul, podRankKProj_def, Matrix.qOrthProj_def]; congr 1
    rw [show Uk = DxInv * Uhat_k from rfl, Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc Dx * (DxInv * Uhat_k * (Uhat_kᵀ * DxInv) * Matrix.diagonal dx * A) * Dt
        = (Dx * DxInv) * Uhat_k * Uhat_kᵀ * (DxInv * Matrix.diagonal dx) * A * Dt := by
            simp only [Matrix.mul_assoc]
      _ = Uhat_k * Uhat_kᵀ * (Dx * A * Dt) := by
            rw [hDxCancel, hInvMulW, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  rw [hE]; exact frobenius_norm_sub_podRankKProj_sq hD hk

/-- **Volkwein (2013) weighted POD snapshot optimality**: for positive diagonal spatial weights
`dx`, positive temporal weights `dt`, and an ordered thin SVD `D` of
`weightedSnapshotMatrix dx dt A`, the rank-`k` POD basis
`Uk = podBasisMatrix dx (D.U.submatrix id (Fin.castLE hk))` (`hk : k ≤ min d N`) simultaneously
attains the exact singular-value tail residual $\sum_{\ell \ge k} \hat{\sigma}_\ell^2$ and
minimizes the time-weighted squared $\mathbf{W}$-norm snapshot error over every `B` and `Λ`. -/
theorem podSnapshotOptimality {d N k : ℕ} {dx : Fin d → ℝ} {dt : Fin N → ℝ}
    (hdx : ∀ i, 0 < dx i) (hdt : ∀ n, 0 < dt n) (A : Matrix (Fin d) (Fin N) ℝ)
    {D : Matrix.CompactSVD d N (min d N)}
    (hD : D.IsOrderedThinSVD (weightedSnapshotMatrix dx dt A)) (hk : k ≤ min d N) :
    let Uk := podBasisMatrix dx (D.U.submatrix id (Fin.castLE hk))
    (∑ n : Fin N, dt n * Matrix.qNormSq (Matrix.diagonal dx)
        ((fun i ↦ A i n) - Matrix.qOrthProj (Matrix.diagonal dx) Uk *ᵥ (fun i ↦ A i n))) =
      (∑ l : Fin (min d N) with k ≤ l.1, D.s l ^ 2) ∧
      ∀ (B : Matrix (Fin d) (Fin k) ℝ) (Λ : Fin N → Fin k → ℝ),
        (∑ l : Fin (min d N) with k ≤ l.1, D.s l ^ 2) ≤
          ∑ n : Fin N, dt n * Matrix.qNormSq (Matrix.diagonal dx)
            ((fun i ↦ A i n) - B *ᵥ Λ n) := by
  open scoped Matrix.Norms.Frobenius in
  intro Uk
  refine ⟨podSnapshotResidual_eq_sum_sq_tail hdx hdt A hD.1 hk, fun B Λ ↦ ?_⟩
  let M_cand : Matrix (Fin d) (Fin N) ℝ := B * (Matrix.of Λ)ᵀ
  let E_cand : Matrix (Fin d) (Fin N) ℝ := A - M_cand
  have hcol : ∀ n : Fin N, (fun i ↦ A i n) - B *ᵥ Λ n = fun i ↦ E_cand i n := fun n ↦ by
    ext i; simp [E_cand, M_cand, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  simp_rw [hcol]; rw [sum_dt_qNormSq_eq_frobenius_weightedSnapshotMatrix hdx hdt E_cand]
  have hdiff : weightedSnapshotMatrix dx dt E_cand =
      weightedSnapshotMatrix dx dt A - weightedSnapshotMatrix dx dt M_cand := by
    simp only [weightedSnapshotMatrix_def, E_cand, Matrix.mul_sub, Matrix.sub_mul]
  have hrank : (weightedSnapshotMatrix dx dt M_cand).rank ≤ k := by
    rw [weightedSnapshotMatrix_def]
    exact (Matrix.rank_mul_le_left _ _).trans <| (Matrix.rank_mul_le_right _ _).trans <|
      (Matrix.rank_mul_le_left B _).trans <| (Matrix.rank_le_card_width B).trans_eq
        (Fintype.card_fin k)
  have hmirsky := Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le
    (weightedSnapshotMatrix dx dt A) hrank
  have hmin : min (Fintype.card (Fin N)) (Fintype.card (Fin d)) = min d N := by
    rw [Fintype.card_fin, Fintype.card_fin, Nat.min_comm]
  have hsum_eq :
      (∑ l : Fin (min d N) with k ≤ l.1, D.s l ^ 2) =
        ∑ j ∈ Finset.univ.filter
            (fun j : Fin (min (Fintype.card (Fin N)) (Fintype.card (Fin d))) ↦ k ≤ (j : ℕ)),
          ((Matrix.toEuclideanLin (weightedSnapshotMatrix dx dt A)).singularValues j) ^ 2 := by
    refine Finset.sum_bij (fun l _ ↦ Fin.cast hmin.symm l)
      (fun l hl ↦ by simpa using hl)
      (fun l₁ _ l₂ _ h ↦ (Fin.cast_injective hmin.symm) h)
      (fun j hj ↦ ⟨Fin.cast hmin j, by simpa using hj, by ext; rfl⟩)
      (fun l _ ↦ by rw [hD.singularValues_eq l]; rfl)
  rw [hdiff, hsum_eq]; exact hmirsky

/-! ### 4. Relative Frobenius Rank Selection Properties -/

/-- At rank `0`, `podRelFrobErrorSq s 0 = 1` whenever at least one singular value is nonzero. -/
theorem podRelFrobErrorSq_zero {r : ℕ} {s : Fin r → ℝ} (hs : ∃ l : Fin r, s l ≠ 0) :
    podRelFrobErrorSq s 0 = 1 := by
  obtain ⟨l₀, hl₀⟩ := hs
  have hpos : 0 < ∑ l : Fin r, s l ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hl₀)
      (Finset.single_le_sum (fun l _ ↦ sq_nonneg (s l)) (Finset.mem_univ l₀))
  have hfilt : (Finset.univ.filter fun l : Fin r ↦ 0 ≤ l.1) = Finset.univ := by ext l; simp
  rw [podRelFrobErrorSq_def, hfilt, div_self hpos.ne']

/-- At full rank `r`, `podRelFrobErrorSq s r = 0`. -/
@[simp, grind =] theorem podRelFrobErrorSq_self {r : ℕ} (s : Fin r → ℝ) :
    podRelFrobErrorSq s r = 0 := by
  have hfilt : (Finset.univ.filter fun l : Fin r ↦ r ≤ l.1) = ∅ := by
    ext l; simp [not_le_of_gt l.2]
  rw [podRelFrobErrorSq_def, hfilt, Finset.sum_empty, zero_div]

/-- Nonnegativity of `podRelFrobErrorSq s k`. -/
theorem podRelFrobErrorSq_nonneg {r : ℕ} (s : Fin r → ℝ) (k : ℕ) :
    0 ≤ podRelFrobErrorSq s k :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Upper bound `minimalPodRank s ξ ≤ r`. -/
theorem minimalPodRank_le_rank {r : ℕ} (s : Fin r → ℝ) (ξ : ℝ) :
    minimalPodRank s ξ ≤ r := by
  let S : Set ℕ := {j : ℕ | podRelFrobErrorSq s j ≤ ξ ^ 2}
  have hr : r ∈ S := by simp [S, sq_nonneg ξ]
  rw [minimalPodRank_def]; exact Nat.sInf_le hr

/-- Attainment of the squared tolerance: `podRelFrobErrorSq s (minimalPodRank s ξ) ≤ ξ ^ 2`. -/
theorem podRelFrobErrorSq_minimalPodRank_le {r : ℕ} (s : Fin r → ℝ) (ξ : ℝ) :
    podRelFrobErrorSq s (minimalPodRank s ξ) ≤ ξ ^ 2 := by
  let S : Set ℕ := {j : ℕ | podRelFrobErrorSq s j ≤ ξ ^ 2}
  have hr : r ∈ S := by simp [S, sq_nonneg ξ]
  rw [minimalPodRank_def]; exact Nat.sInf_mem ⟨r, hr⟩

/-- Unsquared relative Frobenius tolerance bound for `0 ≤ ξ`. -/
theorem sqrt_podRelFrobErrorSq_minimalPodRank_le {r : ℕ} (s : Fin r → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    Real.sqrt (podRelFrobErrorSq s (minimalPodRank s ξ)) ≤ ξ :=
  (Real.sqrt_le_sqrt (podRelFrobErrorSq_minimalPodRank_le s ξ)).trans_eq (Real.sqrt_sq hξ)

/-- Non-vacuous relative error guarantee when `0 ≤ ξ` and `∃ l, s l ≠ 0`. -/
theorem sum_tail_sq_minimalPodRank_le {r : ℕ} {s : Fin r → ℝ} (hs : ∃ l : Fin r, s l ≠ 0)
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    0 < (∑ l : Fin r, s l ^ 2) ∧
      podRelFrobErrorSq s (minimalPodRank s ξ) ≤ ξ ^ 2 ∧
      Real.sqrt (podRelFrobErrorSq s (minimalPodRank s ξ)) ≤ ξ := by
  obtain ⟨l₀, hl₀⟩ := hs
  refine ⟨lt_of_lt_of_le (sq_pos_of_ne_zero hl₀)
    (Finset.single_le_sum (fun l _ ↦ sq_nonneg (s l)) (Finset.mem_univ l₀)),
    podRelFrobErrorSq_minimalPodRank_le s ξ, sqrt_podRelFrobErrorSq_minimalPodRank_le s hξ⟩

/-- **Minimality (sharpness) of `minimalPodRank`**: `j < minimalPodRank s ξ → ξ ^ 2 <
podRelFrobErrorSq s j`. -/
theorem lt_podRelFrobErrorSq_of_lt_minimalPodRank {r : ℕ} {s : Fin r → ℝ} {ξ : ℝ} {j : ℕ}
    (hj : j < minimalPodRank s ξ) :
    ξ ^ 2 < podRelFrobErrorSq s j := by
  by_contra hnot; exact not_le_of_gt hj (Nat.sInf_le (not_lt.mp hnot))

/-- **Antitonicity of `minimalPodRank` in the tolerance**: for `0 ≤ ξ₁ ≤ ξ₂`,
`minimalPodRank s ξ₂ ≤ minimalPodRank s ξ₁`. -/
theorem minimalPodRank_anti {r : ℕ} (s : Fin r → ℝ) {ξ₁ ξ₂ : ℝ}
    (hξ₁ : 0 ≤ ξ₁) (hξ : ξ₁ ≤ ξ₂) :
    minimalPodRank s ξ₂ ≤ minimalPodRank s ξ₁ :=
  Nat.sInf_le ((podRelFrobErrorSq_minimalPodRank_le s ξ₁).trans (pow_le_pow_left₀ hξ₁ hξ 2))

/-- Bridge between `podRelFrobErrorSq` and `ReducedOrder.podResidualEnergy` /
`ReducedOrder.podTotalEnergy`. -/
theorem podRelFrobErrorSq_eq_podResidualEnergy_div {r : ℕ} (s : Fin r → ℝ) (k : ℕ) :
    podRelFrobErrorSq s k =
      ReducedOrder.podResidualEnergy (fun l ↦ s l ^ 2) k /
        ReducedOrder.podTotalEnergy (fun l ↦ s l ^ 2) := by
  rw [podRelFrobErrorSq_def, ReducedOrder.podResidualEnergy_def, ReducedOrder.podTotalEnergy_def]

/-- Complementary energy-ratio identity relating `podRelFrobErrorSq` to
`ReducedOrder.podEnergyRatio` when at least one singular value is nonzero. -/
theorem podRelFrobErrorSq_eq_one_sub_podEnergyRatio {r : ℕ} {s : Fin r → ℝ}
    (hs : ∃ l : Fin r, s l ≠ 0) (k : ℕ) :
    podRelFrobErrorSq s k = 1 - ReducedOrder.podEnergyRatio (fun l ↦ s l ^ 2) k := by
  obtain ⟨l₀, hl₀⟩ := hs
  have hpos : 0 < ReducedOrder.podTotalEnergy (fun l ↦ s l ^ 2) := by
    rw [ReducedOrder.podTotalEnergy_def]
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hl₀)
      (Finset.single_le_sum (fun l _ ↦ sq_nonneg (s l)) (Finset.mem_univ l₀))
  rw [podRelFrobErrorSq_eq_podResidualEnergy_div, ReducedOrder.podEnergyRatio_def,
    show ReducedOrder.podCapturedEnergy (fun l ↦ s l ^ 2) k =
        ReducedOrder.podTotalEnergy (fun l ↦ s l ^ 2) -
          ReducedOrder.podResidualEnergy (fun l ↦ s l ^ 2) k by
      linarith [ReducedOrder.podCapturedEnergy_add_podResidualEnergy (fun l ↦ s l ^ 2) k],
    sub_div, div_self hpos.ne', sub_sub_cancel]

/-- Captured POD energy lower bound `1 - ξ ^ 2 ≤ podEnergyRatio (fun l ↦ s l ^ 2) (minimalPodRank
s ξ)` for the minimal rank `minimalPodRank s ξ`. -/
theorem one_sub_sq_le_podEnergyRatio_minimalPodRank {r : ℕ} {s : Fin r → ℝ}
    (hs : ∃ l : Fin r, s l ≠ 0) (ξ : ℝ) :
    1 - ξ ^ 2 ≤ ReducedOrder.podEnergyRatio (fun l ↦ s l ^ 2) (minimalPodRank s ξ) := by
  have hle := podRelFrobErrorSq_minimalPodRank_le s ξ
  rw [podRelFrobErrorSq_eq_one_sub_podEnergyRatio hs] at hle
  linarith

end WeightedSnapshotPOD

/-! ### 5. Inverted-Exponent POD Counterexample (Erratum 1) -/

section Erratum1Counterexample

private noncomputable def err1W : Fin 4 → ℝ :=
  ![2 * Real.pi / 17, 2 * Real.pi / 17, 32 * Real.pi / 17, 32 * Real.pi / 17]

private noncomputable def err1S : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 17 / (2 * Real.pi)
private def err1Dt : Fin 4 → ℝ := fun _ ↦ 1
private noncomputable def err1C : ℝ := (4 * Real.pi)⁻¹

private noncomputable def err1A : Matrix (Fin 4) (Fin 4) ℝ :=
  err1C • Matrix.of ![![(7 / 4 : ℝ), 1 / 4, 1, 1],
    ![1 / 4, 7 / 4, 1, 1], ![1, 1, 3 / 2, 1 / 2], ![1, 1, 1 / 2, 3 / 2]]

private noncomputable def err1DPaper : Matrix.CompactSVD 4 4 3 where
  U := Matrix.of ![![4 * (Real.sqrt 34)⁻¹, (Real.sqrt 2)⁻¹, 0],
    ![4 * (Real.sqrt 34)⁻¹, -(Real.sqrt 2)⁻¹, 0],
    ![(Real.sqrt 34)⁻¹, 0, (Real.sqrt 2)⁻¹], ![(Real.sqrt 34)⁻¹, 0, -(Real.sqrt 2)⁻¹]]
  s := ![(Real.sqrt 34 / 2) * err1C, (3 / 2) * err1C, (1 / 4) * err1C]
  V := Matrix.of ![![(1 / 2 : ℝ), (Real.sqrt 2)⁻¹, 0], ![1 / 2, -(Real.sqrt 2)⁻¹, 0],
    ![1 / 2, 0, (Real.sqrt 2)⁻¹], ![1 / 2, 0, -(Real.sqrt 2)⁻¹]]

private noncomputable def err1DRep : Matrix.CompactSVD 4 4 3 where
  U := Matrix.of ![![(Real.sqrt 34)⁻¹, 0, (Real.sqrt 2)⁻¹],
    ![(Real.sqrt 34)⁻¹, 0, -(Real.sqrt 2)⁻¹],
    ![4 * (Real.sqrt 34)⁻¹, (Real.sqrt 2)⁻¹, 0], ![4 * (Real.sqrt 34)⁻¹, -(Real.sqrt 2)⁻¹, 0]]
  s := ![(2 * Real.sqrt 34) * err1C, 4 * err1C, (3 / 2) * err1C]
  V := Matrix.of ![![(1 / 2 : ℝ), 0, (Real.sqrt 2)⁻¹], ![1 / 2, 0, -(Real.sqrt 2)⁻¹],
    ![1 / 2, (Real.sqrt 2)⁻¹, 0], ![1 / 2, -(Real.sqrt 2)⁻¹, 0]]

private lemma strictAnti_fin3 {f : Fin 3 → ℝ} (h01 : f 1 < f 0) (h12 : f 2 < f 1) :
    StrictAnti f := fun a b hab ↦ by
  fin_cases a <;> fin_cases b <;> dsimp at hab ⊢ <;> first | omega | linarith

private lemma err1_dx_eq : scbWeightDiagFlat 1 err1W err1S = ![(1 : ℝ), 1, 16, 16] := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  ext m
  have hm : (phaseFinEquiv 1 4 1 1).symm m = (0, m, 0, 0) := by fin_cases m <;> rfl
  rw [scbWeightDiagFlat_apply, hm, scbWeightDiag_apply]
  fin_cases m <;> dsimp [err1W, err1S] <;> field_simp [hpi] <;> ring

private lemma err1_isCompactSVD_paper :
    err1DPaper.IsCompactSVD
      (paperInvertedSnapshotMatrix (scbWeightDiagFlat 1 err1W err1S) err1Dt err1A) := by
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have h34 : (Real.sqrt 34)⁻¹ * (Real.sqrt 34)⁻¹ = (1 / 34 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h34ne : Real.sqrt 34 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Matrix.CompactSVD.isCompactSVD_def, err1_dx_eq]
  refine ⟨?_, ?_, fun l ↦ ?_, ?_⟩
  · rw [Matrix.isOrthonormalCols_iff]; ext a b
    fin_cases a <;> fin_cases b <;>
      simp [err1DPaper, Matrix.mul_apply, Fin.sum_univ_four,
        mul_assoc, mul_left_comm, h2, h34] <;>
      ring_nf
  · rw [Matrix.isOrthonormalCols_iff]; ext a b
    fin_cases a <;> fin_cases b <;>
      simp [err1DPaper, Matrix.mul_apply, Fin.sum_univ_four, h2] <;>
      norm_num
  · fin_cases l <;> dsimp [err1DPaper, err1C] <;> positivity
  · ext i n
    rw [paperInvertedSnapshotMatrix_apply, Matrix.CompactSVD.eval_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases n <;>
      simp [err1DPaper, err1Dt, err1A, h16] <;>
      field_simp [h2ne, h34ne] <;> ring_nf <;> simp [h2sq] <;> ring

private lemma err1_isCompactSVD_rep :
    err1DRep.IsCompactSVD
      (weightedSnapshotMatrix (scbWeightDiagFlat 1 err1W err1S) err1Dt err1A) := by
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have h34 : (Real.sqrt 34)⁻¹ * (Real.sqrt 34)⁻¹ = (1 / 34 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h34ne : Real.sqrt 34 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Matrix.CompactSVD.isCompactSVD_def, err1_dx_eq]
  refine ⟨?_, ?_, fun l ↦ ?_, ?_⟩
  · rw [Matrix.isOrthonormalCols_iff]; ext a b
    fin_cases a <;> fin_cases b <;>
      simp [err1DRep, Matrix.mul_apply, Fin.sum_univ_four,
        mul_assoc, mul_left_comm, h2, h34] <;>
      ring_nf
  · rw [Matrix.isOrthonormalCols_iff]; ext a b
    fin_cases a <;> fin_cases b <;>
      simp [err1DRep, Matrix.mul_apply, Fin.sum_univ_four, h2] <;>
      norm_num
  · fin_cases l <;> dsimp [err1DRep, err1C] <;> positivity
  · ext i n
    rw [weightedSnapshotMatrix_apply, Matrix.CompactSVD.eval_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases n <;>
      simp [err1DRep, err1Dt, err1A, h16] <;>
      field_simp [h2ne, h34ne] <;> ring_nf <;> simp [h2sq] <;> ring

private lemma err1_not_isQOrthonormal_paper :
    ¬ Matrix.IsQOrthonormal (Matrix.diagonal (scbWeightDiagFlat 1 err1W err1S))
      (paperInvertedPodBasisMatrix (scbWeightDiagFlat 1 err1W err1S) err1DPaper.U) := by
  intro horth
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have h16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h22 := congrFun (congrFun ((Matrix.isQOrthonormal_def _ _).mp horth) 2) 2
  rw [err1_dx_eq, Matrix.mul_apply, Fin.sum_univ_four] at h22
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, paperInvertedPodBasisMatrix_apply,
    Matrix.one_apply_eq] at h22
  dsimp [err1DPaper] at h22
  rw [h16] at h22
  norm_num [mul_assoc, mul_left_comm, h2] at h22

private lemma err1_paper_rank2_suboptimal :
    let dx := scbWeightDiagFlat 1 err1W err1S
    let U2_paper : Matrix (Fin 4) (Fin 2) ℝ :=
      (paperInvertedPodBasisMatrix dx err1DPaper.U).submatrix id (Fin.castLE (by decide : 2 ≤ 3))
    (∃ Λ_opt : Fin 4 → Fin 2 → ℝ,
      (∑ n : Fin 4, err1Dt n * Matrix.qNormSq (Matrix.diagonal dx)
        ((fun i ↦ err1A i n) - U2_paper *ᵥ Λ_opt n)) = 16 * err1C ^ 2) ∧
    (∀ Λ : Fin 4 → Fin 2 → ℝ,
      16 * err1C ^ 2 ≤ ∑ n : Fin 4, err1Dt n * Matrix.qNormSq (Matrix.diagonal dx)
        ((fun i ↦ err1A i n) - U2_paper *ᵥ Λ n)) := by
  dsimp only
  set dx := scbWeightDiagFlat 1 err1W err1S
  set U2_paper : Matrix (Fin 4) (Fin 2) ℝ :=
    (paperInvertedPodBasisMatrix dx err1DPaper.U).submatrix id (Fin.castLE (by decide : 2 ≤ 3))
  have h16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h34ne : Real.sqrt 34 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hdx_val : dx = ![(1 : ℝ), 1, 16, 16] := err1_dx_eq
  have hU2 : U2_paper = Matrix.of ![![4 * (Real.sqrt 34)⁻¹, (Real.sqrt 2)⁻¹],
      ![4 * (Real.sqrt 34)⁻¹, -(Real.sqrt 2)⁻¹],
      ![4 * (Real.sqrt 34)⁻¹, 0], ![4 * (Real.sqrt 34)⁻¹, 0]] := by
    ext i l; fin_cases i <;> fin_cases l <;>
      dsimp [U2_paper, Matrix.submatrix_apply] <;>
      rw [paperInvertedPodBasisMatrix_apply, hdx_val] <;>
      dsimp [err1DPaper] <;> simp [h16]
  have hqnorm : ∀ v : Fin 4 → ℝ,
      Matrix.qNormSq (Matrix.diagonal dx) v =
        v 0 ^ 2 + v 1 ^ 2 + 16 * v 2 ^ 2 + 16 * v 3 ^ 2 := fun v ↦ by
    rw [Matrix.qNormSq_def, Matrix.qInner_def, hdx_val]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    rw [Fin.sum_univ_four]; dsimp; ring
  have hpsd : (Matrix.diagonal dx).PosSemidef :=
    (Matrix.PosDef.diagonal fun i ↦ by rw [hdx_val]; fin_cases i <;> norm_num).posSemidef
  refine ⟨?_, fun Λ ↦ ?_⟩
  · let Λ_opt : Fin 4 → Fin 2 → ℝ := fun n ↦
      ![(Real.sqrt 34 / 4) * err1C,
        if n = 0 then (3 * Real.sqrt 2 / 4) * err1C
        else if n = 1 then -(3 * Real.sqrt 2 / 4) * err1C else 0]
    refine ⟨Λ_opt, ?_⟩
    rw [Fin.sum_univ_four]; simp only [err1Dt, one_mul, hqnorm]
    have hmul : ∀ (n : Fin 4) (i : Fin 4),
        ((fun j ↦ err1A j n) - U2_paper *ᵥ Λ_opt n) i =
          if n = 2 ∧ i = 2 then (1 / 2) * err1C
          else if n = 2 ∧ i = 3 then -(1 / 2) * err1C
          else if n = 3 ∧ i = 2 then -(1 / 2) * err1C
          else if n = 3 ∧ i = 3 then (1 / 2) * err1C else 0 := fun n i ↦ by
      rw [hU2]
      fin_cases n <;> fin_cases i <;>
        dsimp [Λ_opt, err1A, Matrix.mulVec, dotProduct] <;>
        rw [Fin.sum_univ_two] <;> dsimp <;>
        field_simp [h2ne, h34ne] <;> ring
    simp only [hmul, Fin.isValue, and_self, ↓reduceIte]
    norm_num; ring
  · rw [Fin.sum_univ_four]; dsimp only [err1Dt]; simp only [one_mul]
    have hn0 := Matrix.qNormSq_nonneg hpsd ((fun i ↦ err1A i 0) - U2_paper *ᵥ Λ 0)
    have hn1 := Matrix.qNormSq_nonneg hpsd ((fun i ↦ err1A i 1) - U2_paper *ᵥ Λ 1)
    rw [hqnorm ((fun i ↦ err1A i 2) - U2_paper *ᵥ Λ 2),
      hqnorm ((fun i ↦ err1A i 3) - U2_paper *ᵥ Λ 3)]
    have hv22 : ((fun i ↦ err1A i 2) - U2_paper *ᵥ Λ 2) 2 =
        (3 / 2) * err1C - 4 * (Real.sqrt 34)⁻¹ * Λ 2 0 := by
      rw [hU2]; dsimp [err1A, Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_two]; dsimp; ring
    have hv23 : ((fun i ↦ err1A i 2) - U2_paper *ᵥ Λ 2) 3 =
        (1 / 2) * err1C - 4 * (Real.sqrt 34)⁻¹ * Λ 2 0 := by
      rw [hU2]; dsimp [err1A, Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_two]; dsimp; ring
    have hv32 : ((fun i ↦ err1A i 3) - U2_paper *ᵥ Λ 3) 2 =
        (1 / 2) * err1C - 4 * (Real.sqrt 34)⁻¹ * Λ 3 0 := by
      rw [hU2]; dsimp [err1A, Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_two]; dsimp; ring
    have hv33 : ((fun i ↦ err1A i 3) - U2_paper *ᵥ Λ 3) 3 =
        (3 / 2) * err1C - 4 * (Real.sqrt 34)⁻¹ * Λ 3 0 := by
      rw [hU2]; dsimp [err1A, Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_two]; dsimp; ring
    rw [hv22, hv23, hv32, hv33]
    set t₂ : ℝ := 4 * (Real.sqrt 34)⁻¹ * Λ 2 0
    set t₃ : ℝ := 4 * (Real.sqrt 34)⁻¹ * Λ 3 0
    nlinarith [sq_nonneg (((fun i ↦ err1A i 2) - U2_paper *ᵥ Λ 2) 0),
      sq_nonneg (((fun i ↦ err1A i 2) - U2_paper *ᵥ Λ 2) 1),
      sq_nonneg (((fun i ↦ err1A i 3) - U2_paper *ᵥ Λ 3) 0),
      sq_nonneg (((fun i ↦ err1A i 3) - U2_paper *ᵥ Λ 3) 1),
      sq_nonneg (t₂ - err1C), sq_nonneg (t₃ - err1C)]

/-- **Counterexample to $\mathbf{W}$-orthonormality and low-rank optimality of the inverted-exponent
POD basis**: there exist discrete-ordinates quadrature weights `w : Fin 4 → ℝ` (`∀ m, 0 < w m` and
`∑ m, w m = 4 * Real.pi`), cell area `S : Fin 1 → Fin 1 → ℝ` (`∀ i α, 0 < S i α`), positive time
steps `dt : Fin 4 → ℝ`, strictly positive normalized-intensity snapshots
`A : Matrix (Fin 4) (Fin 4) ℝ` (`∀ i n, 0 < A i n` and `∀ n, ∑ m, w m * A m n = 1`), and ordered
rank-3 compact SVDs `D_paper` of `paperInvertedSnapshotMatrix dx dt A` and `D_rep` of
`weightedSnapshotMatrix dx dt A` (where `dx = scbWeightDiagFlat 1 w S = ![1, 1, 16, 16]`) such
that:
1. `paperInvertedPodBasisMatrix dx D_paper.U` is **not** `(Matrix.diagonal dx)`-orthonormal;
2. For the rank-2 truncation `U2_paper` of `paperInvertedPodBasisMatrix dx D_paper.U`, the minimum
   time-weighted squared $\mathbf{W}$-norm snapshot error over all generalized coordinates
   `Λ : Fin 4 → Fin 2 → ℝ` equals `16 * (4 * Real.pi)⁻¹ ^ 2`, which is **strictly greater** than the
   exact error `(9 / 4) * (4 * Real.pi)⁻¹ ^ 2` achieved by the repaired rank-2 POD basis
   `U2_rep = podBasisMatrix dx (D_rep.U.submatrix id (Fin.castLE _))`. -/
theorem erratum1_inverted_pod_not_orthonormal_and_suboptimal :
    let c : ℝ := (4 * Real.pi)⁻¹
    ∃ (w : Fin 4 → ℝ) (S : Fin 1 → Fin 1 → ℝ) (dt : Fin 4 → ℝ)
      (A : Matrix (Fin 4) (Fin 4) ℝ) (D_paper D_rep : Matrix.CompactSVD 4 4 3),
      let dx : Fin 4 → ℝ := scbWeightDiagFlat 1 w S
      let hk : 2 ≤ 3 := Nat.le_succ 2
      let U2_paper : Matrix (Fin 4) (Fin 2) ℝ :=
        (paperInvertedPodBasisMatrix dx D_paper.U).submatrix id (Fin.castLE hk)
      let U2_rep : Matrix (Fin 4) (Fin 2) ℝ :=
        podBasisMatrix dx (D_rep.U.submatrix id (Fin.castLE hk))
      (∀ m, 0 < w m) ∧ (∑ m, w m = 4 * Real.pi) ∧ (∀ i α, 0 < S i α) ∧
      dx = ![1, 1, 16, 16] ∧ (∀ n, 0 < dt n) ∧
      (∀ i n, 0 < A i n) ∧ (∀ n, ∑ m, w m * A m n = 1) ∧
      D_paper.IsCompactSVD (paperInvertedSnapshotMatrix dx dt A) ∧
      D_paper.s = ![Real.sqrt (17 / 2) * c, (3 / 2) * c, (1 / 4) * c] ∧
      StrictAnti D_paper.s ∧ (paperInvertedSnapshotMatrix dx dt A).rank = 3 ∧
      D_rep.IsCompactSVD (weightedSnapshotMatrix dx dt A) ∧
      D_rep.s = ![Real.sqrt 136 * c, 4 * c, (3 / 2) * c] ∧
      StrictAnti D_rep.s ∧ (weightedSnapshotMatrix dx dt A).rank = 3 ∧
      ¬ Matrix.IsQOrthonormal (Matrix.diagonal dx) (paperInvertedPodBasisMatrix dx D_paper.U) ∧
      (∃ Λ_opt : Fin 4 → Fin 2 → ℝ,
        (∑ n : Fin 4, dt n * Matrix.qNormSq (Matrix.diagonal dx)
          ((fun i ↦ A i n) - U2_paper *ᵥ Λ_opt n)) = 16 * c ^ 2) ∧
      (∀ Λ : Fin 4 → Fin 2 → ℝ,
        16 * c ^ 2 ≤ ∑ n : Fin 4, dt n * Matrix.qNormSq (Matrix.diagonal dx)
          ((fun i ↦ A i n) - U2_paper *ᵥ Λ n)) ∧
      (∑ n : Fin 4, dt n * Matrix.qNormSq (Matrix.diagonal dx)
        ((fun i ↦ A i n) - Matrix.qOrthProj (Matrix.diagonal dx) U2_rep *ᵥ (fun i ↦ A i n))) =
        (9 / 4) * c ^ 2 ∧
      (9 / 4) * c ^ 2 < 16 * c ^ 2 := by
  dsimp only
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hc_pos : 0 < err1C := inv_pos.mpr (by positivity)
  refine ⟨err1W, err1S, err1Dt, err1A, err1DPaper, err1DRep, ?_⟩
  have hdx : scbWeightDiagFlat 1 err1W err1S = ![(1 : ℝ), 1, 16, 16] := err1_dx_eq
  have hdx_pos : ∀ i : Fin 4, 0 < scbWeightDiagFlat 1 err1W err1S i := fun i ↦ by
    rw [hdx]; fin_cases i <;> norm_num
  have hdt_pos : ∀ n : Fin 4, 0 < err1Dt n := fun _ ↦ zero_lt_one
  have hw_pos : ∀ m : Fin 4, 0 < err1W m := fun m ↦ by
    fin_cases m <;> dsimp [err1W] <;> positivity
  have hw_sum : ∑ m : Fin 4, err1W m = 4 * Real.pi := by
    rw [Fin.sum_univ_four]; dsimp [err1W]; ring
  have hS_pos : ∀ (i : Fin 1) (α : Fin 1), 0 < err1S i α := fun _ _ ↦ by
    dsimp [err1S]; positivity
  have hA_pos : ∀ i n : Fin 4, 0 < err1A i n := fun i n ↦ by
    fin_cases i <;> fin_cases n <;> dsimp [err1A, err1C] <;> positivity
  have hA_norm : ∀ n : Fin 4, ∑ m : Fin 4, err1W m * err1A m n = 1 := fun n ↦ by
    have hpi_ne : Real.pi ≠ 0 := hpi_pos.ne'
    fin_cases n <;> rw [Fin.sum_univ_four] <;> dsimp [err1W, err1A, err1C] <;>
      field_simp [hpi_ne] <;> ring
  have hs_pap_eq : err1DPaper.s =
      ![Real.sqrt (17 / 2) * (4 * Real.pi)⁻¹, (3 / 2) * (4 * Real.pi)⁻¹,
        (1 / 4) * (4 * Real.pi)⁻¹] := by
    have h17 : Real.sqrt (17 / 2) = Real.sqrt 34 / 2 := by
      rw [show (17 / 2 : ℝ) = 34 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]
    ext l; fin_cases l
    · dsimp [err1DPaper, err1C]; rw [h17]
    · rfl
    · rfl
  have hs_rep_eq : err1DRep.s =
      ![Real.sqrt 136 * (4 * Real.pi)⁻¹, 4 * (4 * Real.pi)⁻¹, (3 / 2) * (4 * Real.pi)⁻¹] := by
    have h136 : Real.sqrt 136 = 2 * Real.sqrt 34 := by
      rw [show (136 : ℝ) = 2 ^ 2 * 34 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    ext l; fin_cases l
    · dsimp [err1DRep, err1C]; rw [h136]
    · rfl
    · rfl
  have hsqrt34_gt3 : (3 : ℝ) < Real.sqrt 34 := by
    have h3 : (3 : ℝ) = Real.sqrt 9 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h3]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs_pap_anti : StrictAnti err1DPaper.s :=
    strictAnti_fin3 (by dsimp [err1DPaper]; exact mul_lt_mul_of_pos_right (by linarith) hc_pos)
      (by dsimp [err1DPaper]; exact mul_lt_mul_of_pos_right (by norm_num) hc_pos)
  have hs_rep_anti : StrictAnti err1DRep.s :=
    strictAnti_fin3 (by dsimp [err1DRep]; exact mul_lt_mul_of_pos_right (by linarith) hc_pos)
      (by dsimp [err1DRep]; exact mul_lt_mul_of_pos_right (by norm_num) hc_pos)
  have hs_pap_pos : ∀ l : Fin 3, 0 < err1DPaper.s l := fun l ↦ by
    fin_cases l <;> dsimp [err1DPaper, err1C] <;> positivity
  have hs_rep_pos : ∀ l : Fin 3, 0 < err1DRep.s l := fun l ↦ by
    fin_cases l <;> dsimp [err1DRep, err1C] <;> positivity
  have hres_rep : (∑ n : Fin 4, err1Dt n * Matrix.qNormSq
      (Matrix.diagonal (scbWeightDiagFlat 1 err1W err1S))
      ((fun i ↦ err1A i n) - Matrix.qOrthProj (Matrix.diagonal (scbWeightDiagFlat 1 err1W err1S))
        (podBasisMatrix (scbWeightDiagFlat 1 err1W err1S)
          (err1DRep.U.submatrix id (Fin.castLE (by decide : 2 ≤ 3)))) *ᵥ
        (fun i ↦ err1A i n))) = (9 / 4) * (4 * Real.pi)⁻¹ ^ 2 := by
    rw [podSnapshotResidual_eq_sum_sq_tail hdx_pos hdt_pos err1A err1_isCompactSVD_rep
      (by decide : 2 ≤ 3), Finset.sum_filter, Fin.sum_univ_three]
    dsimp [err1DRep, err1C]; norm_num; ring
  obtain ⟨hopt_att, hopt_lb⟩ := err1_paper_rank2_suboptimal
  exact ⟨hw_pos, hw_sum, hS_pos, hdx, hdt_pos, hA_pos, hA_norm,
    err1_isCompactSVD_paper, hs_pap_eq, hs_pap_anti,
    rank_eq_of_isCompactSVD_pos err1_isCompactSVD_paper hs_pap_pos,
    err1_isCompactSVD_rep, hs_rep_eq, hs_rep_anti,
    rank_eq_of_isCompactSVD_pos err1_isCompactSVD_rep hs_rep_pos,
    err1_not_isQOrthonormal_paper, hopt_att, hopt_lb, hres_rep,
    by change (9 / 4) * err1C ^ 2 < 16 * err1C ^ 2; nlinarith [sq_pos_of_pos hc_pos]⟩

end Erratum1Counterexample

attribute [nolint defsWithUnderscore] phaseFinEquiv scbWeightDiag scbWeightMatrix scbWeightDiagFlat
  scbWeightMatrixFlat qNormSqHessian qNormSqFDeriv weightedSnapshotMatrix podBasisMatrix
  paperInvertedSnapshotMatrix paperInvertedPodBasisMatrix podRankKProj podExpansion
  podRelFrobErrorSq minimalPodRank

end Papers.arxiv_2308_15375
