module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cassidy K. Buhler, Hande Y. Benson,
   "Efficient Solution of Portfolio Optimization Problems via Dimension Reduction and
   Sparsification", arXiv:2306.12639 (v1), https://arxiv.org/abs/2306.12639v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12639.PortfolioModel
public import PaperLib.Statistics.Whitening.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces

import Mathlib.Algebra.Order.Star.Real

/-!
# Correlation Thresholding, Partial Matrix Completion, and Sparsity Preservation

This module formalizes Sections 2.3 and 4.2 of Buhler and Benson, *"Efficient Solution of
Portfolio Optimization Problems via Dimension Reduction and Sparsification"* (`arXiv:2306.12639v1`),
under standard Lean axioms:

1. **Correlation symmetry and thresholding**: symmetry of `Matrix.covToCorr S`
   for any symmetric matrix `S`, unit diagonal entries when `0 < S i i`, the thresholded matrix
   `thresholdMatrix cov θ tau` and its correlation specialization `corrThresholdMatrix`, and its
   exact identification with `Matrix.sparsityProj (retainedPattern θ tau) cov`.
2. **Partial matrix completion and positive semidefiniteness (Theorem 1)**:
   the active off-diagonal column set `activeOffDiagCols`, the partially completed matrices
   `partialCompleteMatrix` and `corrPartialCompleteMatrix`, block quadratic-form decomposition
   `dotProduct_partialCompleteMatrix_mulVec`, the explicit block square-root factorizations
   `partialCompleteSqrtFactor` (`partialCompleteSqrtFactor_transpose_mul_self`) and empirical
   deviation factorization `partialCompleteDevFactor`
   (`partialCompleteDevFactor_transpose_mul_self`), Theorem 1 (`posSemidef_partialCompleteMatrix`
   and its specializations to arbitrary positive-semidefinite covariance matrices,
   `sampleCovMatrix`, and `popCovMatrix`), positive definiteness preservation
   (`posDef_partialCompleteMatrix`, `posDef_corrPartialCompleteMatrix`), and Markowitz QP concavity
   preservation.
3. **Sparsity metrics and completion trade-offs**: `zeroEntryCount`,
   `matrixSparsity`, exact complementarity with `Matrix.nnz`, monotonicity in the threshold `tau`,
   the completion trade-off inequalities between `cov`, `partialCompleteMatrix`, and
   `thresholdMatrix`, and the explicit `4 × 4` witness
   `exists_indefinite_threshold_restored_posDef`.

## Main declarations

- `isSymm_covToCorr_of_isSymm`, `isSymm_covToCorr_of_posSemidef`, `covToCorr_apply_self_eq_one`.
- `thresholdMatrix`, `corrThresholdMatrix`, `retainedPattern`, `thresholdMatrix_eq_sparsityProj`,
  `thresholdMatrix_apply_self_of_diag_one`, `supportPattern_thresholdMatrix_subset_cov`.
- `activeOffDiagCols`, `partialCompleteMatrix`, `corrPartialCompleteMatrix`,
  `dotProduct_partialCompleteMatrix_mulVec`, `partialCompleteSqrtFactor`,
  `isSymm_partialCompleteSqrtFactor`, `partialCompleteSqrtFactor_transpose_mul_self`,
  `partialCompleteDevFactor`, `partialCompleteDevFactor_transpose_mul_self`.
- `posSemidef_partialCompleteMatrix`, `posSemidef_corrPartialCompleteMatrix`,
  `posSemidef_corrPartialCompleteMatrix_sampleCov`, `posSemidef_corrPartialCompleteMatrix_popCov`,
  `posSemidef_corrPartialCompleteMatrix_deviationGram`,
  `posDef_partialCompleteMatrix`, `posDef_corrPartialCompleteMatrix`,
  `concaveOn_markowitzObj_corrPartialComplete`.
- `zeroEntryCount`, `zeroEntryCount_add_nnz_eq`, `zeroEntryCount_eq_card_sq_sub_nnz`,
  `matrixSparsity`, `matrixSparsity_nonneg`, `matrixSparsity_le_one`,
  `matrixSparsity_eq_one_sub_nnz_div`, `matrixSparsity_antitone_of_support_subset`,
  `retainedPattern_antitone`, `matrixSparsity_thresholdMatrix_mono`,
  `supportPattern_partialCompleteMatrix_subset_cov`,
  `supportPattern_thresholdMatrix_subset_partialCompleteMatrix`,
  `matrixSparsity_partialCompleteMatrix_le_thresholdMatrix`,
  `matrixSparsity_cov_le_partialCompleteMatrix`,
  `exists_indefinite_threshold_restored_posDef`.

## Source correspondence

- `main.tex` (`arXiv:2306.12639v1`):
  - Section 2.3: Equation (7) (lines 373–381), star-pattern
    illustration (lines 384–401), Algorithm 1 (lines 405–414), and Theorem 1
    (lines 418–445).
  - Section 4.2: Equation (9) (lines 651–654) and sparsity–semidefiniteness
    trade-off analysis (lines 656–663).

## Source notes

None.
-/

public section

namespace Papers.arxiv_2306_12639

open Matrix Optimization

/-! ### 1. Correlation Matrix Symmetry and Thresholding -/

section Thresholding

/-- The correlation matrix `Matrix.covToCorr S` is symmetric whenever `S` is symmetric. -/
theorem isSymm_covToCorr_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) : (Matrix.covToCorr S).IsSymm := by
  ext i j
  rw [transpose_apply, Matrix.covToCorr_apply, Matrix.covToCorr_apply, hS.apply j i]
  ring

/-- The correlation matrix of any positive semidefinite matrix is symmetric. -/
theorem isSymm_covToCorr_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) : (Matrix.covToCorr S).IsSymm := by
      exact isSymm_covToCorr_of_isSymm hS.isHermitian

/-- Any index `i` with positive diagonal variance `0 < S i i` has unit diagonal entry `1` in
`Matrix.covToCorr S`. -/
theorem covToCorr_apply_self_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} {i : ι} (hS : 0 < S i i) :
    Matrix.covToCorr S i i = 1 := by
  rw [Matrix.covToCorr_apply]
  have hsq : Real.sqrt (S i i) ≠ 0 := (Real.sqrt_pos.mpr hS).ne'
  calc (Real.sqrt (S i i))⁻¹ * S i i * (Real.sqrt (S i i))⁻¹
      = (Real.sqrt (S i i))⁻¹ * (Real.sqrt (S i i) * Real.sqrt (S i i)) *
          (Real.sqrt (S i i))⁻¹ := by rw [Real.mul_self_sqrt hS.le]
    _ = ((Real.sqrt (S i i))⁻¹ * Real.sqrt (S i i)) *
          (Real.sqrt (S i i) * (Real.sqrt (S i i))⁻¹) := by ring
    _ = 1 := by simp [hsq]

/-- Entrywise thresholding of `cov` against a reference matrix `θ` at threshold `tau`: entries with
`-tau ≤ θ i j ≤ tau` are set to `0`, and all other entries retain `cov i j`. -/
noncomputable def thresholdMatrix {ι : Type*} (cov θ : Matrix ι ι ℝ) (tau : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ by
    classical
    exact if -tau ≤ θ i j ∧ θ i j ≤ tau then 0 else cov i j

lemma thresholdMatrix_def {ι : Type*} (cov θ : Matrix ι ι ℝ) (tau : ℝ) :
    thresholdMatrix cov θ tau = Matrix.of fun i j ↦ by
      classical
      exact if -tau ≤ θ i j ∧ θ i j ≤ tau then 0 else cov i j := by rfl

/-- Entrywise characterization of `thresholdMatrix cov θ tau` for any decidable instance on the
threshold condition. -/
@[simp, grind =]
lemma thresholdMatrix_apply {ι : Type*} (cov θ : Matrix ι ι ℝ) (tau : ℝ) (i j : ι)
    [Decidable (-tau ≤ θ i j ∧ θ i j ≤ tau)] :
    thresholdMatrix cov θ tau i j =
      if -tau ≤ θ i j ∧ θ i j ≤ tau then 0 else cov i j := by
  rw [thresholdMatrix_def, Matrix.of_apply]
  by_cases h : -tau ≤ θ i j ∧ θ i j ≤ tau <;> simp [h]

/-- When `-tau ≤ θ i j ≤ tau`, the thresholded matrix entry is `0`. -/
theorem thresholdMatrix_apply_eq_zero {ι : Type*} (cov θ : Matrix ι ι ℝ) (tau : ℝ) {i j : ι}
    (h : -tau ≤ θ i j ∧ θ i j ≤ tau) :
    thresholdMatrix cov θ tau i j = 0 := by
  classical
  rw [thresholdMatrix_apply, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h))]

/-- When `¬(-tau ≤ θ i j ∧ θ i j ≤ tau)`, the thresholded matrix entry equals `cov i j`. -/
theorem thresholdMatrix_apply_eq_cov {ι : Type*} (cov θ : Matrix ι ι ℝ) (tau : ℝ) {i j : ι}
    (h : ¬(-tau ≤ θ i j ∧ θ i j ≤ tau)) :
    thresholdMatrix cov θ tau i j = cov i j := by
  classical
  rw [thresholdMatrix_apply, ite_eq_right_iff.mpr (fun hy ↦ False.elim (h hy))]

/-- Thresholding preserves symmetry whenever both `cov` and `θ` are symmetric. -/
theorem isSymm_thresholdMatrix {ι : Type*} {cov θ : Matrix ι ι ℝ} (hcov : cov.IsSymm)
    (hθ : θ.IsSymm) (tau : ℝ) :
    (thresholdMatrix cov θ tau).IsSymm := by
  ext i j
  classical
  rw [transpose_apply, thresholdMatrix_apply, thresholdMatrix_apply, hcov.apply j i, hθ.apply j i]

/-- Correlation-based thresholding of a covariance matrix `cov` at threshold `tau`. -/
noncomputable def corrThresholdMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cov : Matrix ι ι ℝ) (tau : ℝ) : Matrix ι ι ℝ :=
  thresholdMatrix cov (Matrix.covToCorr cov) tau

lemma corrThresholdMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cov : Matrix ι ι ℝ) (tau : ℝ) :
    corrThresholdMatrix cov tau = thresholdMatrix cov (Matrix.covToCorr cov) tau := by rfl

/-- Entrywise unfolding of `corrThresholdMatrix cov tau`. -/
@[simp, grind =]
lemma corrThresholdMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cov : Matrix ι ι ℝ) (tau : ℝ) (i j : ι)
    [Decidable (-tau ≤ Matrix.covToCorr cov i j ∧ Matrix.covToCorr cov i j ≤ tau)] :
    corrThresholdMatrix cov tau i j =
      if -tau ≤ Matrix.covToCorr cov i j ∧ Matrix.covToCorr cov i j ≤ tau then 0 else cov i j := by
  rw [corrThresholdMatrix_def, thresholdMatrix_apply]

/-- `corrThresholdMatrix cov tau` is symmetric whenever `cov` is symmetric. -/
theorem isSymm_corrThresholdMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {cov : Matrix ι ι ℝ} (hcov : cov.IsSymm) (tau : ℝ) :
    (corrThresholdMatrix cov tau).IsSymm := by
      exact isSymm_thresholdMatrix hcov (isSymm_covToCorr_of_isSymm hcov) tau

/-- The sparsity pattern of coordinate pairs retained under thresholding `θ` at level `tau`. -/
def retainedPattern {ι : Type*} (θ : Matrix ι ι ℝ) (tau : ℝ) : Set (ι × ι) :=
  {p | ¬(-tau ≤ θ p.1 p.2 ∧ θ p.1 p.2 ≤ tau)}

lemma retainedPattern_def {ι : Type*} (θ : Matrix ι ι ℝ) (tau : ℝ) :
    retainedPattern θ tau = {p : ι × ι | ¬(-tau ≤ θ p.1 p.2 ∧ θ p.1 p.2 ≤ tau)} := by rfl

@[simp, grind =]
lemma mem_retainedPattern_iff {ι : Type*} {θ : Matrix ι ι ℝ} {tau : ℝ} {p : ι × ι} :
    p ∈ retainedPattern θ tau ↔ ¬(-tau ≤ θ p.1 p.2 ∧ θ p.1 p.2 ≤ tau) := by exact Iff.rfl

/-- Thresholding coincides with coordinate projection `Matrix.sparsityProj` onto
`retainedPattern θ tau`. -/
theorem thresholdMatrix_eq_sparsityProj {ι : Type*} (cov θ : Matrix ι ι ℝ) (tau : ℝ)
    [DecidablePred (· ∈ retainedPattern θ tau)] :
    thresholdMatrix cov θ tau = Matrix.sparsityProj (retainedPattern θ tau) cov := by
  ext i j
  classical
  simp only [thresholdMatrix_apply, Matrix.sparsityProj_apply, mem_retainedPattern_iff]
  by_cases h : -tau ≤ θ i j ∧ θ i j ≤ tau <;> simp [h]

/-- `thresholdMatrix cov θ tau` belongs to the standard matrix subspace
`Matrix.sparsitySubmodule ℝ (retainedPattern θ tau)`. -/
theorem thresholdMatrix_mem_sparsitySubmodule {ι : Type*} (cov θ : Matrix ι ι ℝ) (tau : ℝ) :
    thresholdMatrix cov θ tau ∈ Matrix.sparsitySubmodule ℝ (retainedPattern θ tau) := by
  classical
  rw [thresholdMatrix_eq_sparsityProj]
  exact Matrix.sparsityProj_mem_sparsitySubmodule (retainedPattern θ tau) cov

/-- Whenever `θ i i = 1` and `tau < 1`, thresholding leaves diagonal entry `(i, i)` unchanged. -/
theorem thresholdMatrix_apply_self_of_diag_one {ι : Type*} (cov θ : Matrix ι ι ℝ) {tau : ℝ}
    {i : ι} (hθ : θ i i = 1) (htau : tau < 1) :
    thresholdMatrix cov θ tau i i = cov i i := by
  refine thresholdMatrix_apply_eq_cov cov θ tau ?_
  intro h
  linarith [h.2]

/-- Whenever `0 < cov i i` and `tau < 1`, correlation thresholding leaves diagonal entry `(i, i)`
unchanged. -/
theorem corrThresholdMatrix_apply_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cov : Matrix ι ι ℝ) {tau : ℝ} {i : ι} (hcov : 0 < cov i i) (htau : tau < 1) :
    corrThresholdMatrix cov tau i i = cov i i := by
  exact thresholdMatrix_apply_self_of_diag_one cov (Matrix.covToCorr cov)
    (covToCorr_apply_self_eq_one hcov) htau

/-- Every nonzero entry of `thresholdMatrix cov θ tau` is already nonzero in `cov`. -/
theorem supportPattern_thresholdMatrix_subset_cov {ι : Type*} (cov θ : Matrix ι ι ℝ) (tau : ℝ) :
    (thresholdMatrix cov θ tau).supportPattern ⊆ cov.supportPattern := by
  rintro ⟨i, j⟩ hij hcov
  rw [Matrix.mem_supportPattern_iff] at hij
  classical
  rw [thresholdMatrix_apply] at hij
  split_ifs at hij
  · exact hij rfl
  · exact hij hcov

/-- At threshold `tau = 0`, correlation thresholding preserves `cov` whenever every diagonal
variance is strictly positive. -/
theorem corrThresholdMatrix_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {cov : Matrix ι ι ℝ} (hdiag : ∀ i : ι, 0 < cov i i) :
    corrThresholdMatrix cov 0 = cov := by
  ext i j
  classical
  rw [corrThresholdMatrix_apply]
  split_ifs with h
  · have hcorr0 : Matrix.covToCorr cov i j = 0 := by linarith [h.1, h.2]
    rw [Matrix.covToCorr_apply] at hcorr0
    have hi : (Real.sqrt (cov i i))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_pos.mpr (hdiag i)).ne'
    have hj : (Real.sqrt (cov j j))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_pos.mpr (hdiag j)).ne'
    rcases mul_eq_zero.mp hcorr0 with hleft | hr
    · rcases mul_eq_zero.mp hleft with hl | hcov0
      · exact False.elim (hi hl)
      · exact hcov0.symm
    · exact False.elim (hj hr)
  · rfl

/-- When `cov` is positive definite and `1 ≤ tau`, correlation thresholding zeroes every entry. -/
theorem corrThresholdMatrix_eq_zero_of_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {cov : Matrix ι ι ℝ} (hcov : cov.PosDef) {tau : ℝ} (htau : 1 ≤ tau) :
    corrThresholdMatrix cov tau = 0 := by
  ext i j
  rw [corrThresholdMatrix_def, Matrix.zero_apply]
  refine thresholdMatrix_apply_eq_zero cov (Matrix.covToCorr cov) tau ?_
  have habs : |Matrix.covToCorr cov i j| ≤ tau :=
    (hcov.abs_covToCorr_apply_le_one i j).trans htau
  exact ⟨by linarith [neg_abs_le (Matrix.covToCorr cov i j)],
    (le_abs_self _).trans habs⟩

end Thresholding

/-! ### 2. Partial Matrix Completion and Positive (Semi)definiteness -/

section PartialCompletion

/-- The finite set of columns `j` containing at least one nonzero off-diagonal entry `M i j ≠ 0`
with `i ≠ j`. -/
noncomputable def activeOffDiagCols {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : Finset ι :=
  by classical exact Finset.univ.filter fun j ↦ ∃ i : ι, i ≠ j ∧ M i j ≠ 0

lemma activeOffDiagCols_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    activeOffDiagCols M =
      (by classical exact Finset.univ.filter fun j ↦ ∃ i : ι, i ≠ j ∧ M i j ≠ 0) := by rfl

/-- Membership characterization for `activeOffDiagCols M`. -/
@[simp, grind =]
theorem mem_activeOffDiagCols_iff {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {j : ι} :
    j ∈ activeOffDiagCols M ↔ ∃ i : ι, i ≠ j ∧ M i j ≠ 0 := by
  classical
  rw [activeOffDiagCols_def, Finset.mem_filter]
  simp

/-- Non-membership characterization for `activeOffDiagCols M`: column `j` has no nonzero
off-diagonal entries. -/
theorem notMem_activeOffDiagCols_iff {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {j : ι} :
    j ∉ activeOffDiagCols M ↔ ∀ i : ι, i ≠ j → M i j = 0 := by
  simp [mem_activeOffDiagCols_iff]

/-- Row characterization of `activeOffDiagCols M` when `M` is symmetric. -/
theorem mem_activeOffDiagCols_symm_iff {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (i : ι) :
    i ∈ activeOffDiagCols M ↔ ∃ j : ι, i ≠ j ∧ M i j ≠ 0 := by
  rw [mem_activeOffDiagCols_iff]
  constructor
  · rintro ⟨j, hji, hne⟩
    refine ⟨j, hji.symm, ?_⟩
    simpa only [hM.apply j i] using hne
  · rintro ⟨j, hij, hne⟩
    refine ⟨j, hij.symm, ?_⟩
    simpa only [hM.apply i j] using hne

/-- Monotonicity of `activeOffDiagCols` under support inclusion. -/
theorem activeOffDiagCols_subset_of_supportPattern_subset {ι : Type*} [Fintype ι]
    {M₁ M₂ : Matrix ι ι ℝ} (hsub : M₁.supportPattern ⊆ M₂.supportPattern) :
    activeOffDiagCols M₁ ⊆ activeOffDiagCols M₂ := by
  intro j hj
  rw [mem_activeOffDiagCols_iff] at hj ⊢
  obtain ⟨i, hij, hne⟩ := hj
  have hmem : (i, j) ∈ M₁.supportPattern := (Matrix.mem_supportPattern_iff).mpr hne
  exact ⟨i, hij, (Matrix.mem_supportPattern_iff).mp (hsub hmem)⟩

/-- Partial matrix completion of the thresholded matrix `thresholdMatrix cov θ tau`: entries
`(i, j)` with both `i` and `j` in `activeOffDiagCols (thresholdMatrix cov θ tau)` are restored to
`cov i j`, while all other entries retain `thresholdMatrix cov θ tau i j`. -/
noncomputable def partialCompleteMatrix {ι : Type*} [Fintype ι] (cov θ : Matrix ι ι ℝ)
    (tau : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ by
    classical
    let nhat := activeOffDiagCols (thresholdMatrix cov θ tau)
    exact if i ∈ nhat ∧ j ∈ nhat then cov i j else thresholdMatrix cov θ tau i j

lemma partialCompleteMatrix_def {ι : Type*} [Fintype ι] (cov θ : Matrix ι ι ℝ) (tau : ℝ) :
    partialCompleteMatrix cov θ tau = Matrix.of fun i j ↦ by
      classical
      let nhat := activeOffDiagCols (thresholdMatrix cov θ tau)
      exact if i ∈ nhat ∧ j ∈ nhat then cov i j else thresholdMatrix cov θ tau i j := by
  rfl

/-- On the active off-diagonal principal block, `partialCompleteMatrix cov θ tau` restores the
original entry `cov i j`. -/
theorem partialCompleteMatrix_apply_mem {ι : Type*} [Fintype ι] (cov θ : Matrix ι ι ℝ)
    (tau : ℝ) {i j : ι}
    (hi : i ∈ activeOffDiagCols (thresholdMatrix cov θ tau))
    (hj : j ∈ activeOffDiagCols (thresholdMatrix cov θ tau)) :
    partialCompleteMatrix cov θ tau i j = cov i j := by
  classical
  rw [partialCompleteMatrix_def, Matrix.of_apply]
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨hi, hj⟩)

/-- Outside the active off-diagonal principal block, `partialCompleteMatrix cov θ tau` agrees
with `thresholdMatrix cov θ tau`. -/
theorem partialCompleteMatrix_apply_notMem {ι : Type*} [Fintype ι] (cov θ : Matrix ι ι ℝ)
    (tau : ℝ) {i j : ι}
    (hnot : ¬(i ∈ activeOffDiagCols (thresholdMatrix cov θ tau) ∧
      j ∈ activeOffDiagCols (thresholdMatrix cov θ tau))) :
    partialCompleteMatrix cov θ tau i j = thresholdMatrix cov θ tau i j := by
  classical
  rw [partialCompleteMatrix_def, Matrix.of_apply]
  exact ite_eq_right_iff.mpr fun hmem ↦ False.elim (hnot hmem)

/-- Whenever `¬(-tau ≤ θ i i ∧ θ i i ≤ tau)`, the diagonal entry
`partialCompleteMatrix cov θ tau i i` equals `cov i i`. -/
theorem partialCompleteMatrix_apply_self {ι : Type*} [Fintype ι] (cov θ : Matrix ι ι ℝ)
    (tau : ℝ) {i : ι} (hdiag : ¬(-tau ≤ θ i i ∧ θ i i ≤ tau)) :
    partialCompleteMatrix cov θ tau i i = cov i i := by
  by_cases hi : i ∈ activeOffDiagCols (thresholdMatrix cov θ tau)
  · exact partialCompleteMatrix_apply_mem cov θ tau hi hi
  · rw [partialCompleteMatrix_apply_notMem cov θ tau (fun h ↦ hi h.1),
      thresholdMatrix_apply_eq_cov cov θ tau hdiag]

/-- When `thresholdMatrix cov θ tau` is symmetric, every off-diagonal entry `(i, j)` with `i ≠ j`
outside `nhat × nhat` vanishes in `partialCompleteMatrix cov θ tau`. -/
theorem partialCompleteMatrix_apply_offDiag_zero_of_notMem {ι : Type*} [Fintype ι]
    (cov θ : Matrix ι ι ℝ) (tau : ℝ) (hM₀ : (thresholdMatrix cov θ tau).IsSymm)
    {i j : ι} (hij : i ≠ j)
    (hnot : i ∉ activeOffDiagCols (thresholdMatrix cov θ tau) ∨
      j ∉ activeOffDiagCols (thresholdMatrix cov θ tau)) :
    partialCompleteMatrix cov θ tau i j = 0 := by
  have hprod : ¬(i ∈ activeOffDiagCols (thresholdMatrix cov θ tau) ∧
      j ∈ activeOffDiagCols (thresholdMatrix cov θ tau)) := by
    rintro ⟨hi, hj⟩
    rcases hnot with hi' | hj'
    · exact hi' hi
    · exact hj' hj
  rw [partialCompleteMatrix_apply_notMem cov θ tau hprod]
  rcases hnot with hi' | hj'
  · rw [hM₀.apply j i]
    exact (notMem_activeOffDiagCols_iff.mp hi') j hij.symm
  · exact (notMem_activeOffDiagCols_iff.mp hj') i hij

/-- Partial matrix completion preserves symmetry whenever `cov` and `θ` are symmetric. -/
theorem isSymm_partialCompleteMatrix {ι : Type*} [Fintype ι] {cov θ : Matrix ι ι ℝ}
    (hcov : cov.IsSymm) (hθ : θ.IsSymm) (tau : ℝ) :
    (partialCompleteMatrix cov θ tau).IsSymm := by
  ext i j
  rw [transpose_apply]
  by_cases h : i ∈ activeOffDiagCols (thresholdMatrix cov θ tau) ∧
      j ∈ activeOffDiagCols (thresholdMatrix cov θ tau)
  · rw [partialCompleteMatrix_apply_mem cov θ tau h.1 h.2,
      partialCompleteMatrix_apply_mem cov θ tau h.2 h.1, hcov.apply j i]
  · have h' : ¬(j ∈ activeOffDiagCols (thresholdMatrix cov θ tau) ∧
        i ∈ activeOffDiagCols (thresholdMatrix cov θ tau)) := fun ⟨hj, hi⟩ ↦ h ⟨hi, hj⟩
    rw [partialCompleteMatrix_apply_notMem cov θ tau h,
      partialCompleteMatrix_apply_notMem cov θ tau h',
      (isSymm_thresholdMatrix hcov hθ tau).apply j i]

/-- Partial matrix completion applied after correlation thresholding of `cov` at `tau`. -/
noncomputable def corrPartialCompleteMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cov : Matrix ι ι ℝ) (tau : ℝ) : Matrix ι ι ℝ :=
  partialCompleteMatrix cov (Matrix.covToCorr cov) tau

lemma corrPartialCompleteMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cov : Matrix ι ι ℝ) (tau : ℝ) :
    corrPartialCompleteMatrix cov tau = partialCompleteMatrix cov (Matrix.covToCorr cov) tau := by
      rfl

/-- `corrPartialCompleteMatrix cov tau` is symmetric whenever `cov` is symmetric. -/
theorem isSymm_corrPartialCompleteMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {cov : Matrix ι ι ℝ} (hcov : cov.IsSymm) (tau : ℝ) :
    (corrPartialCompleteMatrix cov tau).IsSymm := by
      exact isSymm_partialCompleteMatrix hcov (isSymm_covToCorr_of_isSymm hcov) tau

/-- Diagonal entry preservation for `corrPartialCompleteMatrix cov tau` when `0 < cov i i` and
`tau < 1`. -/
theorem corrPartialCompleteMatrix_apply_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cov : Matrix ι ι ℝ) {tau : ℝ} {i : ι} (hcov : 0 < cov i i) (htau : tau < 1) :
    corrPartialCompleteMatrix cov tau i i = cov i i := by
  rw [corrPartialCompleteMatrix_def]
  refine partialCompleteMatrix_apply_self cov (Matrix.covToCorr cov) tau ?_
  intro h
  have h1 : Matrix.covToCorr cov i i = 1 := covToCorr_apply_self_eq_one hcov
  linarith [h.2]

/-- At threshold `tau = 0`, correlation-based partial matrix completion recovers `cov` whenever
every diagonal variance is strictly positive. -/
theorem corrPartialCompleteMatrix_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {cov : Matrix ι ι ℝ} (hdiag : ∀ i : ι, 0 < cov i i) :
    corrPartialCompleteMatrix cov 0 = cov := by
  ext i j
  rw [corrPartialCompleteMatrix_def]
  by_cases h : i ∈ activeOffDiagCols (thresholdMatrix cov (Matrix.covToCorr cov) 0) ∧
      j ∈ activeOffDiagCols (thresholdMatrix cov (Matrix.covToCorr cov) 0)
  · exact partialCompleteMatrix_apply_mem cov (Matrix.covToCorr cov) 0 h.1 h.2
  · rw [partialCompleteMatrix_apply_notMem cov (Matrix.covToCorr cov) 0 h]
    change corrThresholdMatrix cov 0 i j = cov i j
    rw [corrThresholdMatrix_zero hdiag]

/-- When `cov` is positive definite and `1 ≤ tau`, correlation-based partial matrix completion
zeroes every entry. -/
theorem corrPartialCompleteMatrix_eq_zero_of_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {cov : Matrix ι ι ℝ} (hcov : cov.PosDef) {tau : ℝ} (htau : 1 ≤ tau) :
    corrPartialCompleteMatrix cov tau = 0 := by
  have hzero : thresholdMatrix cov (Matrix.covToCorr cov) tau = 0 := by
    change corrThresholdMatrix cov tau = 0
    exact corrThresholdMatrix_eq_zero_of_one_le hcov htau
  have hcols : activeOffDiagCols (thresholdMatrix cov (Matrix.covToCorr cov) tau) = ∅ := by
    rw [hzero, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    rw [mem_activeOffDiagCols_iff] at hj
    obtain ⟨i, _, hne⟩ := hj
    exact hne rfl
  ext i j
  rw [corrPartialCompleteMatrix_def, partialCompleteMatrix_apply_notMem, hzero]
  simp [hcols]

/-- Block quadratic-form decomposition of `partialCompleteMatrix cov θ tau`: the quadratic form
splits into the nonnegative-weight diagonal sum over inactive indices `Finset.univ \ nhat` plus
the reduced quadratic form over `reducedCov cov nhat` on active indices `nhat`. -/
theorem dotProduct_partialCompleteMatrix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {cov θ : Matrix ι ι ℝ} (hcov : cov.IsSymm) (hθ : θ.IsSymm) (tau : ℝ) (v : ι → ℝ) :
    let nhat := activeOffDiagCols (thresholdMatrix cov θ tau)
    v ⬝ᵥ (partialCompleteMatrix cov θ tau *ᵥ v) =
      (∑ i ∈ Finset.univ \ nhat, thresholdMatrix cov θ tau i i * v i ^ 2) +
        (fun i : nhat ↦ v i.1) ⬝ᵥ (reducedCov cov nhat *ᵥ fun i : nhat ↦ v i.1) := by
  intro nhat
  have hM₀ : (thresholdMatrix cov θ tau).IsSymm := isSymm_thresholdMatrix hcov hθ tau
  rw [dotProduct, ← Finset.sum_sdiff (Finset.subset_univ nhat)]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_not : i ∉ nhat := (Finset.mem_sdiff.mp hi).2
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
    · rw [partialCompleteMatrix_apply_notMem cov θ tau (fun h ↦ hi_not h.1)]; ring
    · intro j _ hji
      rw [partialCompleteMatrix_apply_offDiag_zero_of_notMem cov θ tau hM₀ hji.symm (Or.inl hi_not),
        zero_mul]
    · exact fun hi_abs ↦ False.elim (hi_abs (Finset.mem_univ i))
  · have hsum_act : ∑ i ∈ nhat, v i * (partialCompleteMatrix cov θ tau *ᵥ v) i =
        ∑ i ∈ nhat, v i * ∑ j ∈ nhat, cov i j * v j := by
      refine Finset.sum_congr rfl fun i hi ↦ congrArg (v i * ·) ?_
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ nhat)]
      · exact Finset.sum_congr rfl fun j hj ↦ by
          rw [partialCompleteMatrix_apply_mem cov θ tau hi hj]
      · intro j _ hj
        have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
        rw [partialCompleteMatrix_apply_offDiag_zero_of_notMem cov θ tau hM₀ hij (Or.inr hj),
          zero_mul]
    rw [hsum_act, ← Finset.sum_coe_sort nhat (fun i ↦ v i * ∑ j ∈ nhat, cov i j * v j)]
    simp only [dotProduct, Matrix.mulVec, reducedCov_apply]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (v i.1 * ·)
      (Finset.sum_coe_sort nhat (fun j ↦ cov i.1 j * v j)).symm

/-- Explicit symmetric block square-root factor `B` of `partialCompleteMatrix cov θ tau`
(Theorem 1, `main.tex` lines 432–443): places `Matrix.covSqrt (reducedCov cov nhat)` on the active
principal block `nhat × nhat`, `Real.sqrt (thresholdMatrix cov θ tau i i)` on the inactive diagonal
`(i, i)` for `i ∉ nhat`, and `0` elsewhere. -/
noncomputable def partialCompleteSqrtFactor {ι : Type*} [Fintype ι] (cov θ : Matrix ι ι ℝ)
    (tau : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ by
    classical
    let nhat := activeOffDiagCols (thresholdMatrix cov θ tau)
    exact if h : i ∈ nhat ∧ j ∈ nhat then
      Matrix.covSqrt (reducedCov cov nhat) ⟨i, h.1⟩ ⟨j, h.2⟩
    else if i = j then Real.sqrt (thresholdMatrix cov θ tau i i) else 0

lemma partialCompleteSqrtFactor_def {ι : Type*} [Fintype ι] (cov θ : Matrix ι ι ℝ) (tau : ℝ) :
    partialCompleteSqrtFactor cov θ tau = Matrix.of fun i j ↦ by
      classical
      let nhat := activeOffDiagCols (thresholdMatrix cov θ tau)
      exact if h : i ∈ nhat ∧ j ∈ nhat then
        Matrix.covSqrt (reducedCov cov nhat) ⟨i, h.1⟩ ⟨j, h.2⟩
      else if i = j then Real.sqrt (thresholdMatrix cov θ tau i i) else 0 := by
  rfl

private lemma partialCompleteSqrtFactor_apply_mem {ι : Type*} [Fintype ι] (cov θ : Matrix ι ι ℝ)
    (tau : ℝ) {i j : ι} (hi : i ∈ activeOffDiagCols (thresholdMatrix cov θ tau))
    (hj : j ∈ activeOffDiagCols (thresholdMatrix cov θ tau)) :
    partialCompleteSqrtFactor cov θ tau i j =
      Matrix.covSqrt (reducedCov cov (activeOffDiagCols (thresholdMatrix cov θ tau)))
        ⟨i, hi⟩ ⟨j, hj⟩ := by
  classical
  simp only [partialCompleteSqrtFactor_def, Matrix.of_apply, hi, hj, and_self, ↓reduceDIte]

private lemma partialCompleteSqrtFactor_apply_diag_notMem {ι : Type*} [Fintype ι]
    (cov θ : Matrix ι ι ℝ) (tau : ℝ) {i : ι}
    (hi : i ∉ activeOffDiagCols (thresholdMatrix cov θ tau)) :
    partialCompleteSqrtFactor cov θ tau i i = Real.sqrt (thresholdMatrix cov θ tau i i) := by
  classical
  simp only [partialCompleteSqrtFactor_def, Matrix.of_apply, hi, false_and, ↓reduceDIte, ↓reduceIte]

private lemma partialCompleteSqrtFactor_apply_offDiag_notMem {ι : Type*} [Fintype ι]
    (cov θ : Matrix ι ι ℝ) (tau : ℝ) {i j : ι} (hij : i ≠ j)
    (hnot : i ∉ activeOffDiagCols (thresholdMatrix cov θ tau) ∨
      j ∉ activeOffDiagCols (thresholdMatrix cov θ tau)) :
    partialCompleteSqrtFactor cov θ tau i j = 0 := by
  classical
  have hprod : ¬(i ∈ activeOffDiagCols (thresholdMatrix cov θ tau) ∧
      j ∈ activeOffDiagCols (thresholdMatrix cov θ tau)) := fun ⟨hi, hj⟩ ↦ hnot.elim (· hi) (· hj)
  simp only [partialCompleteSqrtFactor_def, Matrix.of_apply, hprod, ↓reduceDIte, hij, ↓reduceIte]

private lemma notMem_or_notMem_of_not_and {P Q : Prop} (h : ¬(P ∧ Q)) : ¬P ∨ ¬Q := by
  by_cases hP : P
  · exact Or.inr fun hQ ↦ h ⟨hP, hQ⟩
  · exact Or.inl hP

private lemma thresholdMatrix_diag_nonneg {ι : Type*} {cov : Matrix ι ι ℝ} (hcov : cov.PosSemidef)
    (θ : Matrix ι ι ℝ) (tau : ℝ) (i : ι) :
    0 ≤ thresholdMatrix cov θ tau i i := by
  rw [thresholdMatrix_apply]
  split_ifs
  · exact le_rfl
  · exact hcov.diag_nonneg

/-- `partialCompleteSqrtFactor cov θ tau` is symmetric. -/
theorem isSymm_partialCompleteSqrtFactor {ι : Type*} [Fintype ι]
    (cov θ : Matrix ι ι ℝ) (tau : ℝ) :
    (partialCompleteSqrtFactor cov θ tau).IsSymm := by
  ext i j
  rw [transpose_apply]
  set nhat := activeOffDiagCols (thresholdMatrix cov θ tau)
  by_cases h : i ∈ nhat ∧ j ∈ nhat
  · rw [partialCompleteSqrtFactor_apply_mem cov θ tau h.1 h.2,
      partialCompleteSqrtFactor_apply_mem cov θ tau h.2 h.1,
      (Matrix.isSymm_covSqrt (reducedCov cov nhat)).apply ⟨j, h.2⟩ ⟨i, h.1⟩]
  · by_cases hij : i = j
    · subst hij; rfl
    · have hnot := notMem_or_notMem_of_not_and h
      rw [partialCompleteSqrtFactor_apply_offDiag_notMem cov θ tau hij hnot,
        partialCompleteSqrtFactor_apply_offDiag_notMem cov θ tau (Ne.symm hij) hnot.symm]

/-- **Block square-root factorization of partial matrix completion** (Theorem 1, `main.tex`
lines 432–443): when `cov.PosSemidef` and `θ.IsSymm`, the symmetric block factor
`B = partialCompleteSqrtFactor cov θ tau` satisfies `Bᵀ * B = partialCompleteMatrix cov θ tau`. -/
theorem partialCompleteSqrtFactor_transpose_mul_self {ι : Type*} [Fintype ι]
    {cov : Matrix ι ι ℝ} (hcov : cov.PosSemidef) {θ : Matrix ι ι ℝ} (hθ : θ.IsSymm) (tau : ℝ) :
    (partialCompleteSqrtFactor cov θ tau)ᵀ * partialCompleteSqrtFactor cov θ tau =
      partialCompleteMatrix cov θ tau := by
  classical
  set nhat := activeOffDiagCols (thresholdMatrix cov θ tau)
  have hM₀ : (thresholdMatrix cov θ tau).IsSymm := isSymm_thresholdMatrix hcov.isHermitian hθ tau
  ext i j
  rw [Matrix.mul_apply]
  simp only [transpose_apply]
  by_cases h : i ∈ nhat ∧ j ∈ nhat
  · rw [partialCompleteMatrix_apply_mem cov θ tau h.1 h.2,
      ← Finset.sum_subset (Finset.subset_univ nhat)]
    · rw [← Finset.sum_coe_sort nhat]
      have hentry := congrFun
        (congrFun (posSemidef_reducedCov hcov nhat).covSqrt_mul_self ⟨i, h.1⟩) ⟨j, h.2⟩
      rw [Matrix.mul_apply, reducedCov_apply] at hentry
      refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) hentry
      rw [partialCompleteSqrtFactor_apply_mem cov θ tau k.2 h.1,
        partialCompleteSqrtFactor_apply_mem cov θ tau k.2 h.2,
        (Matrix.isSymm_covSqrt (reducedCov cov nhat)).apply k ⟨i, h.1⟩]
    · intro k _ hk
      rw [partialCompleteSqrtFactor_apply_offDiag_notMem cov θ tau
        (fun (heq : k = i) ↦ hk (heq ▸ h.1)) (Or.inl hk), zero_mul]
  · by_cases hij : i = j
    · subst hij
      have hi : i ∉ nhat := fun hi' ↦ h ⟨hi', hi'⟩
      rw [partialCompleteMatrix_apply_notMem cov θ tau h, Finset.sum_eq_single i]
      · rw [partialCompleteSqrtFactor_apply_diag_notMem cov θ tau hi]
        exact Real.mul_self_sqrt (thresholdMatrix_diag_nonneg hcov θ tau i)
      · intro k _ hki
        rw [partialCompleteSqrtFactor_apply_offDiag_notMem cov θ tau hki (Or.inr hi), zero_mul]
      · exact fun hi_abs ↦ False.elim (hi_abs (Finset.mem_univ i))
    · have hnot := notMem_or_notMem_of_not_and h
      rw [partialCompleteMatrix_apply_offDiag_zero_of_notMem cov θ tau hM₀ hij hnot]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k ∈ nhat
      · rcases hnot with hi | hj
        · rw [partialCompleteSqrtFactor_apply_offDiag_notMem cov θ tau
            (fun (heq : k = i) ↦ hi (heq ▸ hk)) (Or.inr hi), zero_mul]
        · rw [partialCompleteSqrtFactor_apply_offDiag_notMem cov θ tau
            (fun (heq : k = j) ↦ hj (heq ▸ hk)) (Or.inr hj), mul_zero]
      · by_cases hki : k = i
        · rw [partialCompleteSqrtFactor_apply_offDiag_notMem cov θ tau
            (fun (heq : k = j) ↦ hij (hki.symm.trans heq)) (Or.inl hk), mul_zero]
        · rw [partialCompleteSqrtFactor_apply_offDiag_notMem cov θ tau hki (Or.inl hk), zero_mul]

/-- Explicit empirical block factor `B : Matrix (ι ⊕ τ) ι ℝ` of
`partialCompleteMatrix (deviationGram X) θ tau` (`main.tex` lines 432–443): places
`Real.sqrt (thresholdMatrix (deviationGram X) θ tau i i)` on the `.inl i, i` diagonal for
`i ∉ activeOffDiagCols (thresholdMatrix (deviationGram X) θ tau)` and `deviationMatrix X t j` on
`.inr t, j` for `j ∈ activeOffDiagCols (thresholdMatrix (deviationGram X) θ tau)` (`0`
otherwise). -/
noncomputable def partialCompleteDevFactor {τ ι : Type*} [Fintype τ] [Fintype ι]
    (X : Matrix τ ι ℝ) (θ : Matrix ι ι ℝ) (tau : ℝ) : Matrix (ι ⊕ τ) ι ℝ :=
  Matrix.of fun r j ↦ by
    classical
    let nhat := activeOffDiagCols (thresholdMatrix (deviationGram X) θ tau)
    exact match r with
      | Sum.inl i =>
          if i = j ∧ i ∉ nhat then Real.sqrt (thresholdMatrix (deviationGram X) θ tau i i) else 0
      | Sum.inr t => if j ∈ nhat then deviationMatrix X t j else 0

lemma partialCompleteDevFactor_def {τ ι : Type*} [Fintype τ] [Fintype ι]
    (X : Matrix τ ι ℝ) (θ : Matrix ι ι ℝ) (tau : ℝ) :
    partialCompleteDevFactor X θ tau = Matrix.of fun r j ↦ by
      classical
      let nhat := activeOffDiagCols (thresholdMatrix (deviationGram X) θ tau)
      exact match r with
        | Sum.inl i =>
            if i = j ∧ i ∉ nhat then
              Real.sqrt (thresholdMatrix (deviationGram X) θ tau i i)
            else 0
        | Sum.inr t => if j ∈ nhat then deviationMatrix X t j else 0 := by
  rfl

private lemma partialCompleteDevFactor_apply_inl_diag {τ ι : Type*} [Fintype τ] [Fintype ι]
    (X : Matrix τ ι ℝ) (θ : Matrix ι ι ℝ) (tau : ℝ) {i : ι}
    (hi : i ∉ activeOffDiagCols (thresholdMatrix (deviationGram X) θ tau)) :
    partialCompleteDevFactor X θ tau (Sum.inl i) i =
      Real.sqrt (thresholdMatrix (deviationGram X) θ tau i i) := by
  classical
  simp only [partialCompleteDevFactor_def, Matrix.of_apply, hi, not_false_eq_true, and_self,
    ↓reduceIte]

private lemma partialCompleteDevFactor_apply_inl_eq_zero {τ ι : Type*} [Fintype τ] [Fintype ι]
    (X : Matrix τ ι ℝ) (θ : Matrix ι ι ℝ) (tau : ℝ) {i j : ι}
    (h : ¬(i = j ∧ i ∉ activeOffDiagCols (thresholdMatrix (deviationGram X) θ tau))) :
    partialCompleteDevFactor X θ tau (Sum.inl i) j = 0 := by
  classical
  simp only [partialCompleteDevFactor_def, Matrix.of_apply, h, ↓reduceIte]

private lemma partialCompleteDevFactor_apply_inr_mem {τ ι : Type*} [Fintype τ] [Fintype ι]
    (X : Matrix τ ι ℝ) (θ : Matrix ι ι ℝ) (tau : ℝ) (t : τ) {j : ι}
    (hj : j ∈ activeOffDiagCols (thresholdMatrix (deviationGram X) θ tau)) :
    partialCompleteDevFactor X θ tau (Sum.inr t) j = deviationMatrix X t j := by
  classical
  simp only [partialCompleteDevFactor_def, Matrix.of_apply, hj, ↓reduceIte]

private lemma partialCompleteDevFactor_apply_inr_notMem {τ ι : Type*} [Fintype τ] [Fintype ι]
    (X : Matrix τ ι ℝ) (θ : Matrix ι ι ℝ) (tau : ℝ) (t : τ) {j : ι}
    (hj : j ∉ activeOffDiagCols (thresholdMatrix (deviationGram X) θ tau)) :
    partialCompleteDevFactor X θ tau (Sum.inr t) j = 0 := by
  classical
  simp only [partialCompleteDevFactor_def, Matrix.of_apply, hj, ↓reduceIte]

/-- **Empirical deviation-matrix block factorization** (Theorem 1, `main.tex` lines 432–443):
for any return matrix `X : Matrix τ ι ℝ`, symmetric `θ`, and threshold `tau`,
`B = partialCompleteDevFactor X θ tau` satisfies
`Bᵀ * B = partialCompleteMatrix (deviationGram X) θ tau`. -/
theorem partialCompleteDevFactor_transpose_mul_self {τ ι : Type*} [Fintype τ] [Fintype ι]
    (X : Matrix τ ι ℝ) {θ : Matrix ι ι ℝ} (hθ : θ.IsSymm) (tau : ℝ) :
    (partialCompleteDevFactor X θ tau)ᵀ * partialCompleteDevFactor X θ tau =
      partialCompleteMatrix (deviationGram X) θ tau := by
  classical
  set nhat := activeOffDiagCols (thresholdMatrix (deviationGram X) θ tau)
  have hgram_psd : (deviationGram X).PosSemidef := posSemidef_deviationGram X
  have hM₀ : (thresholdMatrix (deviationGram X) θ tau).IsSymm :=
    isSymm_thresholdMatrix hgram_psd.isHermitian hθ tau
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [transpose_apply]
  by_cases h : i ∈ nhat ∧ j ∈ nhat
  · rw [Finset.sum_eq_zero (fun k _ ↦ by
        rw [partialCompleteDevFactor_apply_inl_eq_zero X θ tau (fun hk ↦ hk.2 (hk.1 ▸ h.1)),
          zero_mul]), zero_add,
      partialCompleteMatrix_apply_mem (deviationGram X) θ tau h.1 h.2, deviationGram_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [partialCompleteDevFactor_apply_inr_mem X θ tau t h.1,
      partialCompleteDevFactor_apply_inr_mem X θ tau t h.2]
  · by_cases hij : i = j
    · subst hij
      have hi : i ∉ nhat := fun hi' ↦ h ⟨hi', hi'⟩
      rw [Finset.sum_eq_single i,
        Finset.sum_eq_zero (fun t _ ↦ by
          rw [partialCompleteDevFactor_apply_inr_notMem X θ tau t hi, zero_mul]),
        add_zero, partialCompleteMatrix_apply_notMem (deviationGram X) θ tau h,
        partialCompleteDevFactor_apply_inl_diag X θ tau hi]
      · exact Real.mul_self_sqrt (thresholdMatrix_diag_nonneg hgram_psd θ tau i)
      · intro k _ hki
        rw [partialCompleteDevFactor_apply_inl_eq_zero X θ tau (fun hk ↦ hki hk.1), zero_mul]
      · exact fun hi_abs ↦ False.elim (hi_abs (Finset.mem_univ i))
    · have hnot := notMem_or_notMem_of_not_and h
      rw [Finset.sum_eq_zero (fun k _ ↦ by
        by_cases hki : k = i
        · rw [partialCompleteDevFactor_apply_inl_eq_zero X θ tau
            (fun hk ↦ hij (hki.symm.trans hk.1)), mul_zero]
        · rw [partialCompleteDevFactor_apply_inl_eq_zero X θ tau (fun hk ↦ hki hk.1), zero_mul]),
        Finset.sum_eq_zero (fun t _ ↦ by
          rcases hnot with hi | hj
          · rw [partialCompleteDevFactor_apply_inr_notMem X θ tau t hi, zero_mul]
          · rw [partialCompleteDevFactor_apply_inr_notMem X θ tau t hj, mul_zero]),
        add_zero,
        partialCompleteMatrix_apply_offDiag_zero_of_notMem (deviationGram X) θ tau hM₀ hij hnot]

/-- Positive semidefiniteness of partial matrix completion: for any positive semidefinite `cov`,
symmetric `θ`, and real threshold `tau`, `partialCompleteMatrix cov θ tau` is positive
semidefinite, following directly from `Bᵀ * B = partialCompleteMatrix cov θ tau`
(`partialCompleteSqrtFactor_transpose_mul_self`). -/
theorem posSemidef_partialCompleteMatrix {ι : Type*} [Fintype ι] {cov : Matrix ι ι ℝ}
    (hcov : cov.PosSemidef) {θ : Matrix ι ι ℝ} (hθ : θ.IsSymm) (tau : ℝ) :
    (partialCompleteMatrix cov θ tau).PosSemidef := by
  rw [← partialCompleteSqrtFactor_transpose_mul_self hcov hθ tau]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Correlation-based partial matrix completion preserves positive semidefiniteness for every
positive semidefinite covariance matrix `cov` and every threshold `tau : ℝ`. -/
theorem posSemidef_corrPartialCompleteMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {cov : Matrix ι ι ℝ} (hcov : cov.PosSemidef) (tau : ℝ) :
    (corrPartialCompleteMatrix cov tau).PosSemidef := by
      exact posSemidef_partialCompleteMatrix hcov (isSymm_covToCorr_of_posSemidef hcov) tau

/-- Specialization of correlation-based partial matrix completion to the Bessel-corrected sample
covariance matrix `sampleCovMatrix X`. -/
theorem posSemidef_corrPartialCompleteMatrix_sampleCov {τ ι : Type*} [Fintype τ] [Fintype ι]
    [DecidableEq ι] (X : Matrix τ ι ℝ) (tau : ℝ) :
    (corrPartialCompleteMatrix (sampleCovMatrix X) tau).PosSemidef := by
      exact posSemidef_corrPartialCompleteMatrix (posSemidef_sampleCovMatrix X) tau

/-- Specialization of correlation-based partial matrix completion to the population-normalized
covariance matrix `popCovMatrix X`. -/
theorem posSemidef_corrPartialCompleteMatrix_popCov {τ ι : Type*} [Fintype τ] [Fintype ι]
    [DecidableEq ι] (X : Matrix τ ι ℝ) (tau : ℝ) :
    (corrPartialCompleteMatrix (popCovMatrix X) tau).PosSemidef := by
      exact posSemidef_corrPartialCompleteMatrix (posSemidef_popCovMatrix X) tau

/-- Specialization of correlation-based partial matrix completion to the unnormalized centered
return Gram matrix `deviationGram X = (deviationMatrix X)ᵀ * deviationMatrix X`
(`main.tex` line 344 and Theorem 1, lines 418–420). -/
theorem posSemidef_corrPartialCompleteMatrix_deviationGram {τ ι : Type*} [Fintype τ]
    [Fintype ι] [DecidableEq ι] (X : Matrix τ ι ℝ) (tau : ℝ) :
    (corrPartialCompleteMatrix (deviationGram X) tau).PosSemidef := by
      exact posSemidef_corrPartialCompleteMatrix (posSemidef_deviationGram X) tau

/-- Strengthening to positive definiteness: if `cov.PosDef`, `θ.IsSymm`, and no diagonal entry of
`θ` lies in `[-tau, tau]`, then `partialCompleteMatrix cov θ tau` is positive definite. -/
theorem posDef_partialCompleteMatrix {ι : Type*} [Fintype ι] {cov : Matrix ι ι ℝ}
    (hcov : cov.PosDef) {θ : Matrix ι ι ℝ} (hθ : θ.IsSymm) {tau : ℝ}
    (hdiag : ∀ i : ι, ¬(-tau ≤ θ i i ∧ θ i i ≤ tau)) :
    (partialCompleteMatrix cov θ tau).PosDef := by
  classical
  have hcov_symm : cov.IsSymm := hcov.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isSymm_partialCompleteMatrix hcov_symm hθ tau) fun v hv ↦ ?_
  rw [star_trivial v, dotProduct_partialCompleteMatrix_mulVec hcov_symm hθ tau v]
  set nhat := activeOffDiagCols (thresholdMatrix cov θ tau)
  have hdiag_nonneg : ∀ i : ι, 0 ≤ thresholdMatrix cov θ tau i i * v i ^ 2 := fun i ↦ by
    rw [thresholdMatrix_apply_eq_cov cov θ tau (hdiag i)]
    exact mul_nonneg hcov.diag_pos.le (sq_nonneg _)
  have hfirst_nonneg : 0 ≤ ∑ i ∈ Finset.univ \ nhat, thresholdMatrix cov θ tau i i * v i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ hdiag_nonneg i
  have hred_nonneg :
      0 ≤ (fun i : nhat ↦ v i.1) ⬝ᵥ (reducedCov cov nhat *ᵥ fun i : nhat ↦ v i.1) := by
    simpa only [star_trivial] using
      (posSemidef_reducedCov hcov.posSemidef nhat).dotProduct_mulVec_nonneg (fun i : nhat ↦ v i.1)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, v i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  by_cases hmem : i₀ ∈ nhat
  · have hv_sub : (fun i : nhat ↦ v i.1) ≠ 0 :=
      fun hzero ↦ hi₀ (congrFun hzero ⟨i₀, hmem⟩)
    have hred_pos :
        0 < (fun i : nhat ↦ v i.1) ⬝ᵥ (reducedCov cov nhat *ᵥ fun i : nhat ↦ v i.1) := by
      simpa only [star_trivial] using (posDef_reducedCov hcov nhat).dotProduct_mulVec_pos hv_sub
    exact add_pos_of_nonneg_of_pos hfirst_nonneg hred_pos
  · have hi₀_sdiff : i₀ ∈ Finset.univ \ nhat := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₀, hmem⟩
    have hterm_pos : 0 < thresholdMatrix cov θ tau i₀ i₀ * v i₀ ^ 2 := by
      rw [thresholdMatrix_apply_eq_cov cov θ tau (hdiag i₀)]
      exact mul_pos hcov.diag_pos (sq_pos_of_ne_zero hi₀)
    exact add_pos_of_pos_of_nonneg
      (lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun i _ ↦ hdiag_nonneg i) hi₀_sdiff))
      hred_nonneg

/-- Correlation-based partial matrix completion preserves positive definiteness whenever
`cov.PosDef` and `tau < 1`. -/
theorem posDef_corrPartialCompleteMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {cov : Matrix ι ι ℝ} (hcov : cov.PosDef) {tau : ℝ} (htau : tau < 1) :
    (corrPartialCompleteMatrix cov tau).PosDef := by
  rw [corrPartialCompleteMatrix_def]
  refine posDef_partialCompleteMatrix hcov hcov.isSymm_covToCorr fun i h ↦ ?_
  have h1 : Matrix.covToCorr cov i i = 1 := hcov.covToCorr_apply_same i
  linarith [h.2]

/-- Replacing `cov` by `corrPartialCompleteMatrix cov tau` in the Markowitz problem preserves
concavity of the objective on the standard simplex when `cov.PosSemidef` and `0 ≤ λ`. -/
theorem concaveOn_markowitzObj_corrPartialComplete {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℝ) {cov : Matrix ι ι ℝ} (hcov : cov.PosSemidef) (tau : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    ConcaveOn ℝ (piStdSimplex ι)
      (markowitzObj μ (corrPartialCompleteMatrix cov tau) lam) := by
        exact concaveOn_markowitzObj μ (posSemidef_corrPartialCompleteMatrix hcov tau) hlam

/-- Replacing `cov` by `corrPartialCompleteMatrix cov tau` preserves strict concavity and unique
Markowitz optimality on the standard simplex when `cov.PosDef`, `tau < 1`, and `0 < λ`. -/
theorem strictConcaveOn_markowitzObj_corrPartialComplete {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℝ) {cov : Matrix ι ι ℝ} (hcov : cov.PosDef) {tau : ℝ} (htau : tau < 1)
    {lam : ℝ} (hlam : 0 < lam) :
    StrictConcaveOn ℝ (piStdSimplex ι)
      (markowitzObj μ (corrPartialCompleteMatrix cov tau) lam) := by
        exact strictConcaveOn_markowitzObj μ (posDef_corrPartialCompleteMatrix hcov htau) hlam

/-- Uniqueness and existence of the Markowitz-optimal portfolio under correlation-based partial
matrix completion when `cov.PosDef`, `tau < 1`, and `0 < λ`. -/
theorem existsUnique_isMarkowitzOptimal_corrPartialComplete {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (μ : ι → ℝ) {cov : Matrix ι ι ℝ} (hcov : cov.PosDef) {tau : ℝ}
    (htau : tau < 1) {lam : ℝ} (hlam : 0 < lam) :
    ∃! w, IsMarkowitzOptimal μ (corrPartialCompleteMatrix cov tau) lam w := by
      exact existsUnique_isMarkowitzOptimal μ (posDef_corrPartialCompleteMatrix hcov htau) hlam

end PartialCompletion

/-! ### 3. Sparsity Metrics, Monotonicity, and Completion Trade-off -/

section SparsityMetrics

/-- Number of zero-valued entries `(i, j)` in a square matrix `M : Matrix ι ι ℝ`. -/
noncomputable def zeroEntryCount {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : ℕ :=
  by classical exact (Finset.univ.filter fun p : ι × ι ↦ M p.1 p.2 = 0).card

lemma zeroEntryCount_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    zeroEntryCount M =
      (by classical exact (Finset.univ.filter fun p : ι × ι ↦ M p.1 p.2 = 0).card) := by rfl

private lemma zeroEntryCount_eq_card_filter {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    [DecidablePred fun p : ι × ι ↦ M p.1 p.2 = 0] :
    zeroEntryCount M = (Finset.univ.filter fun p : ι × ι ↦ M p.1 p.2 = 0).card := by
  rw [zeroEntryCount_def]
  congr 1
  ext p
  simp

/-- Complementary partition identity between zero entries and nonzero entries (`Matrix.nnz`):
`zeroEntryCount M + M.nnz = Fintype.card ι * Fintype.card ι`. -/
theorem zeroEntryCount_add_nnz_eq {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    zeroEntryCount M + M.nnz = Fintype.card ι * Fintype.card ι := by
  classical
  have hnnz : M.nnz = (Finset.univ.filter fun p : ι × ι ↦ ¬M p.1 p.2 = 0).card := by
    rw [Matrix.nnz_def]
    have hset :
        M.supportPattern = ((Finset.univ.filter fun p : ι × ι ↦ ¬M p.1 p.2 = 0) : Set (ι × ι)) := by
      ext p
      simp [Matrix.mem_supportPattern_iff]
    rw [hset, Set.ncard_coe_finset]
  have hdisj :
      Disjoint (Finset.univ.filter fun p : ι × ι ↦ M p.1 p.2 = 0)
        (Finset.univ.filter fun p : ι × ι ↦ ¬M p.1 p.2 = 0) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion :
      (Finset.univ.filter fun p : ι × ι ↦ M p.1 p.2 = 0) ∪
          (Finset.univ.filter fun p : ι × ι ↦ ¬M p.1 p.2 = 0) = Finset.univ := by
    ext p
    simp [em]
  rw [zeroEntryCount_eq_card_filter, hnnz, ← Finset.card_union_of_disjoint hdisj, hunion,
    Finset.card_univ, Fintype.card_prod]

/-- Exact formula `zeroEntryCount M = Fintype.card ι * Fintype.card ι - M.nnz`. -/
theorem zeroEntryCount_eq_card_sq_sub_nnz {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    zeroEntryCount M = Fintype.card ι * Fintype.card ι - M.nnz := by
  have h := zeroEntryCount_add_nnz_eq M
  omega

/-- Larger support implies no more zero entries. -/
theorem zeroEntryCount_antitone_of_support_subset {ι : Type*} [Fintype ι]
    {M₁ M₂ : Matrix ι ι ℝ} (hsub : M₁.supportPattern ⊆ M₂.supportPattern) :
    zeroEntryCount M₂ ≤ zeroEntryCount M₁ := by
  classical
  rw [zeroEntryCount_eq_card_filter, zeroEntryCount_eq_card_filter]
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  by_contra hne
  exact hsub ((Matrix.mem_supportPattern_iff).mpr hne) hp

/-- Fraction of zero-valued entries in `M : Matrix ι ι ℝ`. -/
noncomputable def matrixSparsity {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : ℝ :=
  (zeroEntryCount M : ℝ) / (Fintype.card ι * Fintype.card ι : ℝ)

lemma matrixSparsity_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    matrixSparsity M = (zeroEntryCount M : ℝ) / (Fintype.card ι * Fintype.card ι : ℝ) := by rfl

/-- `matrixSparsity M` is always nonnegative. -/
theorem matrixSparsity_nonneg {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    0 ≤ matrixSparsity M := by
  rw [matrixSparsity_def]
  positivity

/-- `matrixSparsity M` is always at most `1`. -/
theorem matrixSparsity_le_one {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    matrixSparsity M ≤ 1 := by
  rw [matrixSparsity_def]
  have hle : (zeroEntryCount M : ℝ) ≤ (Fintype.card ι * Fintype.card ι : ℝ) := by
    have hnat : zeroEntryCount M ≤ Fintype.card ι * Fintype.card ι := by
      have h := zeroEntryCount_add_nnz_eq M
      omega
    exact_mod_cast hnat
  exact div_le_one_of_le₀ hle (by positivity)

/-- On any nonempty finite index type `ι`, `matrixSparsity M = 1 - M.nnz / (card ι * card ι)`. -/
theorem matrixSparsity_eq_one_sub_nnz_div {ι : Type*} [Fintype ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) :
    matrixSparsity M = 1 - (M.nnz : ℝ) / (Fintype.card ι * Fintype.card ι : ℝ) := by
  have hpos : (0 : ℝ) < (Fintype.card ι * Fintype.card ι : ℝ) := by
    have hc : 0 < Fintype.card ι := Fintype.card_pos
    positivity
  have hsub :
      (zeroEntryCount M : ℝ) = (Fintype.card ι * Fintype.card ι : ℝ) - (M.nnz : ℝ) := by
    have h := zeroEntryCount_add_nnz_eq M
    have hcast :
        ((zeroEntryCount M + M.nnz : ℕ) : ℝ) = ((Fintype.card ι * Fintype.card ι : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at hcast
    linarith
  rw [matrixSparsity_def, hsub, sub_div, div_self hpos.ne']

/-- Support inclusion reverses `matrixSparsity`: if `M₁.supportPattern ⊆ M₂.supportPattern`, then
`matrixSparsity M₂ ≤ matrixSparsity M₁`. -/
theorem matrixSparsity_antitone_of_support_subset {ι : Type*} [Fintype ι]
    {M₁ M₂ : Matrix ι ι ℝ} (hsub : M₁.supportPattern ⊆ M₂.supportPattern) :
    matrixSparsity M₂ ≤ matrixSparsity M₁ := by
  rw [matrixSparsity_def, matrixSparsity_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast zeroEntryCount_antitone_of_support_subset hsub

/-- Retained entries shrink antitonely as the threshold `tau` increases. -/
theorem retainedPattern_antitone {ι : Type*} (θ : Matrix ι ι ℝ) :
    Antitone (retainedPattern θ) := by
  intro tau₁ tau₂ htau p hp h2
  exact hp ⟨by linarith [h2.1], by linarith [h2.2]⟩

/-- Support pattern of `thresholdMatrix cov θ tau` shrinks antitonely in `tau`. -/
theorem supportPattern_thresholdMatrix_antitone {ι : Type*} (cov θ : Matrix ι ι ℝ)
    {tau₁ tau₂ : ℝ} (htau : tau₁ ≤ tau₂) :
    (thresholdMatrix cov θ tau₂).supportPattern ⊆ (thresholdMatrix cov θ tau₁).supportPattern := by
  rintro ⟨i, j⟩ h2
  rw [Matrix.mem_supportPattern_iff] at h2 ⊢
  by_contra h1
  have hret2 : (i, j) ∈ retainedPattern θ tau₂ := by
    intro hle
    exact h2 (thresholdMatrix_apply_eq_zero cov θ tau₂ hle)
  have hret1 : (i, j) ∈ retainedPattern θ tau₁ := retainedPattern_antitone θ htau hret2
  rw [thresholdMatrix_apply_eq_cov cov θ tau₂ hret2] at h2
  rw [thresholdMatrix_apply_eq_cov cov θ tau₁ hret1] at h1
  exact h2 h1

/-- Monotonicity of sparsity before completion: increasing the threshold `tau` never decreases
`matrixSparsity (thresholdMatrix cov θ tau)`. -/
theorem matrixSparsity_thresholdMatrix_mono {ι : Type*} [Fintype ι] (cov θ : Matrix ι ι ℝ)
    {tau₁ tau₂ : ℝ} (htau : tau₁ ≤ tau₂) :
    matrixSparsity (thresholdMatrix cov θ tau₁) ≤ matrixSparsity (thresholdMatrix cov θ tau₂) := by
  exact matrixSparsity_antitone_of_support_subset
    (supportPattern_thresholdMatrix_antitone cov θ htau)

/-- Every nonzero entry of `partialCompleteMatrix cov θ tau` is already nonzero in `cov`. -/
theorem supportPattern_partialCompleteMatrix_subset_cov {ι : Type*} [Fintype ι]
    (cov θ : Matrix ι ι ℝ) (tau : ℝ) :
    (partialCompleteMatrix cov θ tau).supportPattern ⊆ cov.supportPattern := by
  rintro ⟨i, j⟩ hp
  rw [Matrix.mem_supportPattern_iff] at hp ⊢
  by_cases h : i ∈ activeOffDiagCols (thresholdMatrix cov θ tau) ∧
      j ∈ activeOffDiagCols (thresholdMatrix cov θ tau)
  · rwa [partialCompleteMatrix_apply_mem cov θ tau h.1 h.2] at hp
  · rw [partialCompleteMatrix_apply_notMem cov θ tau h] at hp
    exact supportPattern_thresholdMatrix_subset_cov cov θ tau hp

/-- Partial matrix completion never removes any nonzero entry produced by thresholding. -/
theorem supportPattern_thresholdMatrix_subset_partialCompleteMatrix {ι : Type*} [Fintype ι]
    (cov θ : Matrix ι ι ℝ) (tau : ℝ) :
    (thresholdMatrix cov θ tau).supportPattern ⊆
      (partialCompleteMatrix cov θ tau).supportPattern := by
  rintro ⟨i, j⟩ hp
  rw [Matrix.mem_supportPattern_iff] at hp ⊢
  by_cases h : i ∈ activeOffDiagCols (thresholdMatrix cov θ tau) ∧
      j ∈ activeOffDiagCols (thresholdMatrix cov θ tau)
  · rw [partialCompleteMatrix_apply_mem cov θ tau h.1 h.2]
    have hret : ¬(-tau ≤ θ i j ∧ θ i j ≤ tau) :=
      fun hle ↦ hp (thresholdMatrix_apply_eq_zero cov θ tau hle)
    rwa [← thresholdMatrix_apply_eq_cov cov θ tau hret]
  · rwa [partialCompleteMatrix_apply_notMem cov θ tau h]

/-- Support pattern of `partialCompleteMatrix cov θ tau` shrinks antitonely in `tau`. -/
theorem supportPattern_partialCompleteMatrix_antitone {ι : Type*} [Fintype ι]
    (cov θ : Matrix ι ι ℝ) {tau₁ tau₂ : ℝ} (htau : tau₁ ≤ tau₂) :
    (partialCompleteMatrix cov θ tau₂).supportPattern ⊆
      (partialCompleteMatrix cov θ tau₁).supportPattern := by
  have hsubM :
      (thresholdMatrix cov θ tau₂).supportPattern ⊆
        (thresholdMatrix cov θ tau₁).supportPattern :=
    supportPattern_thresholdMatrix_antitone cov θ htau
  have hsubCols :
      activeOffDiagCols (thresholdMatrix cov θ tau₂) ⊆
        activeOffDiagCols (thresholdMatrix cov θ tau₁) :=
    activeOffDiagCols_subset_of_supportPattern_subset hsubM
  rintro ⟨i, j⟩ hp
  rw [Matrix.mem_supportPattern_iff] at hp ⊢
  by_cases h2 : i ∈ activeOffDiagCols (thresholdMatrix cov θ tau₂) ∧
      j ∈ activeOffDiagCols (thresholdMatrix cov θ tau₂)
  · rw [partialCompleteMatrix_apply_mem cov θ tau₂ h2.1 h2.2] at hp
    rw [partialCompleteMatrix_apply_mem cov θ tau₁ (hsubCols h2.1) (hsubCols h2.2)]
    exact hp
  · rw [partialCompleteMatrix_apply_notMem cov θ tau₂ h2] at hp
    exact supportPattern_thresholdMatrix_subset_partialCompleteMatrix cov θ tau₁ (hsubM hp)

/-- Monotonicity of sparsity after partial matrix completion: increasing `tau` never decreases
`matrixSparsity (partialCompleteMatrix cov θ tau)`. -/
theorem matrixSparsity_partialCompleteMatrix_mono {ι : Type*} [Fintype ι]
    (cov θ : Matrix ι ι ℝ) {tau₁ tau₂ : ℝ} (htau : tau₁ ≤ tau₂) :
    matrixSparsity (partialCompleteMatrix cov θ tau₁) ≤
      matrixSparsity (partialCompleteMatrix cov θ tau₂) := by
  exact matrixSparsity_antitone_of_support_subset
    (supportPattern_partialCompleteMatrix_antitone cov θ htau)

/-- Completion trade-off bound: restoring positive semidefiniteness via partial matrix completion
can reduce sparsity relative to thresholding alone. -/
theorem matrixSparsity_partialCompleteMatrix_le_thresholdMatrix {ι : Type*} [Fintype ι]
    (cov θ : Matrix ι ι ℝ) (tau : ℝ) :
    matrixSparsity (partialCompleteMatrix cov θ tau) ≤
      matrixSparsity (thresholdMatrix cov θ tau) := by
  exact matrixSparsity_antitone_of_support_subset
    (supportPattern_thresholdMatrix_subset_partialCompleteMatrix cov θ tau)

/-- Partial matrix completion never yields lower sparsity than the original matrix `cov`. -/
theorem matrixSparsity_cov_le_partialCompleteMatrix {ι : Type*} [Fintype ι]
    (cov θ : Matrix ι ι ℝ) (tau : ℝ) :
    matrixSparsity cov ≤ matrixSparsity (partialCompleteMatrix cov θ tau) := by
  exact matrixSparsity_antitone_of_support_subset
    (supportPattern_partialCompleteMatrix_subset_cov cov θ tau)

/-- Concrete `4 × 4` symmetric positive-definite matrix `cov` and threshold `tau ∈ [0, 1)`
realizing the `4 × 4` star sparsity pattern `{1, 2, 3}` with isolated asset `0`, where
`corrThresholdMatrix cov tau` fails positive semidefiniteness while
`corrPartialCompleteMatrix cov tau` restores positive definiteness and preserves all off-diagonal
zeros in row/column `0` (including entries zeroed by thresholding). -/
theorem exists_indefinite_threshold_restored_posDef :
    ∃ (cov : Matrix (Fin 4) (Fin 4) ℝ) (tau : ℝ),
      0 ≤ tau ∧ tau < 1 ∧ cov.PosDef ∧ cov 0 1 ≠ 0 ∧
        ¬ (corrThresholdMatrix cov tau).PosSemidef ∧
        (corrPartialCompleteMatrix cov tau).PosDef ∧
        activeOffDiagCols (corrThresholdMatrix cov tau) = {1, 2, 3} ∧
        (∀ j : Fin 4, j ≠ 0 → corrPartialCompleteMatrix cov tau 0 j = 0) ∧
        (∀ i : Fin 4, i ≠ 0 → corrPartialCompleteMatrix cov tau i 0 = 0) := by
  let cov : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1 | 0, 1 => 1 / 10 | 1, 0 => 1 / 10
    | 1, 1 => 1 | 1, 2 => 4 / 5 | 2, 1 => 4 / 5
    | 1, 3 => 1 / 2 | 3, 1 => 1 / 2
    | 2, 2 => 1 | 2, 3 => 4 / 5 | 3, 2 => 4 / 5
    | 3, 3 => 1
    | _, _ => 0
  let tau : ℝ := 3 / 5
  have hcov_symm : cov.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [cov]
  have hcov_pd : cov.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hcov_symm fun x hx ↦ ?_
    have hquad :
        star x ⬝ᵥ (cov *ᵥ x) =
          (x 0 + (1 / 10) * x 1) ^ 2 + (x 2 + (4 / 5) * x 1 + (4 / 5) * x 3) ^ 2 +
            (7 / 50) * (x 1 - x 3) ^ 2 + (21 / 100) * x 1 ^ 2 + (11 / 50) * x 3 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, cov]
      ring
    have hsq : 0 ≤ (x 0 + (1 / 10) * x 1) ^ 2 ∧
        0 ≤ (x 2 + (4 / 5) * x 1 + (4 / 5) * x 3) ^ 2 ∧
        0 ≤ (x 1 - x 3) ^ 2 ∧ 0 ≤ x 1 ^ 2 ∧ 0 ≤ x 3 ^ 2 :=
      ⟨sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _⟩
    by_contra hle
    push Not at hle
    have hx1 : x 1 = 0 := by nlinarith [hsq.1, hsq.2.1, hsq.2.2.1, hsq.2.2.2.1, hsq.2.2.2.2]
    have hx3 : x 3 = 0 := by nlinarith [hsq.1, hsq.2.1, hsq.2.2.1, hsq.2.2.2.1, hsq.2.2.2.2]
    have hx0 : x 0 = 0 := by nlinarith [hsq.1]
    have hx2 : x 2 = 0 := by nlinarith [hsq.2.1]
    apply hx
    ext i
    fin_cases i <;> assumption
  have hcorr : Matrix.covToCorr cov = cov := by
    ext i j
    have hdiag : ∀ k : Fin 4, cov k k = 1 := fun k ↦ by fin_cases k <;> norm_num [cov]
    rw [Matrix.covToCorr_apply, hdiag i, hdiag j, Real.sqrt_one, inv_one, one_mul, mul_one]
  let M0 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1 | 1, 1 => 1 | 1, 2 => 4 / 5 | 2, 1 => 4 / 5
    | 2, 2 => 1 | 2, 3 => 4 / 5 | 3, 2 => 4 / 5 | 3, 3 => 1
    | _, _ => 0
  have hthresh : corrThresholdMatrix cov tau = M0 := by
    ext i j
    classical
    rw [corrThresholdMatrix_apply, hcorr]
    fin_cases i <;> fin_cases j <;> simp [cov, M0, tau] <;> norm_num
  have hnot_psd : ¬ (corrThresholdMatrix cov tau).PosSemidef := by
    intro hpsd
    have hquad := hpsd.dotProduct_mulVec_nonneg ![0, 4, -5, 4]
    rw [hthresh] at hquad
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, M0] at hquad
    norm_num at hquad
  have hcols : activeOffDiagCols (corrThresholdMatrix cov tau) = {1, 2, 3} := by
    rw [hthresh]
    ext j
    rw [mem_activeOffDiagCols_iff]
    fin_cases j
    · refine iff_of_false ?_ (by decide)
      rintro ⟨i, hi, hne⟩
      fin_cases i <;> first | exact hi rfl | simp [M0] at hne
    · exact iff_of_true ⟨2, by decide, by norm_num [M0]⟩ (by decide)
    · exact iff_of_true ⟨1, by decide, by norm_num [M0]⟩ (by decide)
    · exact iff_of_true ⟨2, by decide, by norm_num [M0]⟩ (by decide)
  have h0_notMem : 0 ∉ activeOffDiagCols (thresholdMatrix cov (Matrix.covToCorr cov) tau) := by
    change 0 ∉ activeOffDiagCols (corrThresholdMatrix cov tau)
    rw [hcols]; decide
  have hM₀_symm : (thresholdMatrix cov (Matrix.covToCorr cov) tau).IsSymm :=
    isSymm_corrThresholdMatrix hcov_symm tau
  refine ⟨cov, tau, by norm_num [tau], by norm_num [tau], hcov_pd, by norm_num [cov],
    hnot_psd, posDef_corrPartialCompleteMatrix hcov_pd (by norm_num [tau]), hcols, ?_, ?_⟩
  · intro j hj
    exact partialCompleteMatrix_apply_offDiag_zero_of_notMem cov (Matrix.covToCorr cov) tau
      hM₀_symm hj.symm (Or.inl h0_notMem)
  · intro i hi
    exact partialCompleteMatrix_apply_offDiag_zero_of_notMem cov (Matrix.covToCorr cov) tau
      hM₀_symm hi (Or.inr h0_notMem)

end SparsityMetrics

attribute [nolint defsWithUnderscore]
  thresholdMatrix corrThresholdMatrix retainedPattern activeOffDiagCols
  partialCompleteMatrix corrPartialCompleteMatrix
  partialCompleteSqrtFactor partialCompleteDevFactor
  zeroEntryCount matrixSparsity

end Papers.arxiv_2306_12639
