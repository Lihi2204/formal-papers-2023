module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanny Ramirez, Maaike Odijk, Dario
   Bauso, "Cascading failures: dynamics, stability and control", arXiv:2305.00838,
   https://arxiv.org/abs/2305.00838. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Metzler

/-!
# Cascading Failures in Financial Networks: Dynamic Model and Orthant Reformulation

This module formalizes the discrete-time financial network model of cascading failures and its
orthant-wise positive-systems reformulation from Stefanny Ramirez, Maaike Odijk, and Dario Bauso,
*Cascading failures: dynamics, stability and control* (`arXiv:2305.00838v2`), Section 2, together
with the healthy/failed index partitions, block-partition submatrices, safe subspaces, and bounded
negative-state hyperboxes used throughout the positive-invariance, equilibrium, and control
analyses.

A financial network of `n` organizations and `m` primitive assets is specified by:
- a cross-holding matrix `C : Matrix (Fin n) (Fin n) ℝ` satisfying `IsCrossHoldingMatrix C`
  (zero diagonal, off-diagonal shares in `[0, 1]`, and strictly positive external ownership shares
  `externalShare C i = 1 - ∑ j ∈ Finset.univ.erase i, C j i`), with diagonal external-ownership
  matrix `externalDiag C`;
- an asset-share matrix `D : Matrix (Fin n) (Fin m) ℝ`, primitive asset prices `p : Fin m → ℝ`,
  failure thresholds `vThreshold : Fin n → ℝ`, and failure penalty `β : ℝ`;
- discrete-time equity dynamics `equityStep` / `equityTrajectory` with discontinuous threshold
  penalties `failurePenalty`, market values `marketValue`, shifted market-value errors
  `marketError`, bang-bang representation `bangBangInput` + `bangBangOffset`, and equivalent
  error dynamics `errorStep` / `errorTrajectory`;
- orthant signatures `Orthant n := Fin n → Bool`, diagonal reflection matrices `signMatrix`,
  healthy/failed index sets `posIndexSet` and `negIndexSet`, half-open partition orthants
  `orthantSet` and closed orthant cones `closedOrthantSet`, safe subspaces `safeSubspace`,
  transformed structure matrices `structureMatrix` and state-dependent offsets `offsetVec`,
  positive-orthant dynamics `orthantErrorStep` / `orthantErrorTrajectory` with output map
  `orthantMarketOutput`, and healthy/failed block partitions `submatrixPosRows`,
  `submatrixPosPos`, `submatrixPosNeg`, `statePos`, `stateNeg`, `offsetVecPos`, and `inHyperbox`.

## Main declarations

- **Cross-holding matrices and external ownership**: `FinancialNetwork.externalShare`,
  `FinancialNetwork.IsCrossHoldingMatrix`, `FinancialNetwork.externalDiag`,
  `FinancialNetwork.IsCrossHoldingMatrix.isUnit_externalDiag`,
  `FinancialNetwork.IsCrossHoldingMatrix.inv_externalDiag`,
  `FinancialNetwork.exists_nontrivial_isCrossHoldingMatrix_fin_two`.
- **Failure penalties and equity/error dynamics**: `FinancialNetwork.failurePenaltyVec`,
  `FinancialNetwork.failurePenalty`, `FinancialNetwork.marketValue`,
  `FinancialNetwork.equityStep`, `FinancialNetwork.equityTrajectory`,
  `FinancialNetwork.marketError`, `FinancialNetwork.bangBangInput`,
  `FinancialNetwork.bangBangOffset`, `FinancialNetwork.failurePenalty_eq_bangBangInput_add_offset`,
  `FinancialNetwork.errorStep`, `FinancialNetwork.errorTrajectory`,
  `FinancialNetwork.marketError_marketValue_equityStep`,
  `FinancialNetwork.marketError_marketValue_equityTrajectory`,
  `FinancialNetwork.equityTrajectory_eq_inv_externalDiag_mulVec`.
- **Orthants, reflection matrices, and positive-orthant dynamics**: `FinancialNetwork.Orthant`,
  `FinancialNetwork.card_orthant`, `FinancialNetwork.orthantOfState`, `FinancialNetwork.signDiag`,
  `FinancialNetwork.signMatrix`, `FinancialNetwork.posIndexSet`, `FinancialNetwork.negIndexSet`,
  `FinancialNetwork.orthantSet`, `FinancialNetwork.closedOrthantSet`,
  `FinancialNetwork.safeSubspace`, `FinancialNetwork.safeSubspace_eq_biUnion_orthantSet`,
  `FinancialNetwork.safeSubspace_eq_biUnion_closedOrthantSet`,
  `FinancialNetwork.structureMatrix`, `FinancialNetwork.offsetVec`,
  `FinancialNetwork.offsetVec_apply_of_mem_posIndexSet`,
  `FinancialNetwork.offsetVec_apply_of_mem_negIndexSet`,
  `FinancialNetwork.offsetVec_apply_zero_of_mem_negIndexSet`,
  `FinancialNetwork.orthantErrorStep`, `FinancialNetwork.orthantErrorTrajectory`,
  `FinancialNetwork.orthantMarketOutput`,
  `FinancialNetwork.orthantErrorStep_signMatrix_mulVec`,
  `FinancialNetwork.orthantErrorTrajectory_signMatrix_mulVec`,
  `FinancialNetwork.orthantMarketOutput_orthantErrorTrajectory`.
- **Block-partition submatrices, subvectors, and hyperboxes**: `FinancialNetwork.statePos`,
  `FinancialNetwork.stateNeg`, `FinancialNetwork.offsetVecPos`,
  `FinancialNetwork.submatrixPosRows`, `FinancialNetwork.submatrixPosPos`,
  `FinancialNetwork.submatrixPosNeg`, `FinancialNetwork.submatrixPosPos_isEntrywiseNonneg`,
  `FinancialNetwork.submatrixPosNeg_entry_nonpos`,
  `FinancialNetwork.statePos_orthantErrorStep_eq`, `FinancialNetwork.inHyperbox`.

## Source correspondence

- `templateArxiv.tex` (`arXiv:2305.00838v2`), Section 2:
  - Line 126 (cross-holdings $C$, external shares $\hat{c}_{ii}$, diagonal matrix $\hat{C}$):
    `externalShare`, `IsCrossHoldingMatrix`, `externalDiag`.
  - `\label{eq:equity_value_model_1}` (lines 127–133): `failurePenaltyVec`, `failurePenalty`,
    `marketValue`, `equityStep`, `equityTrajectory`.
  - `\label{eit}` (lines 136–138): `marketError`.
  - `\label{eq:ON-OFF}`, `\label{eq:bv}` (lines 143–154): `bangBangInput`, `bangBangOffset`,
    `failurePenalty_eq_bangBangInput_add_offset`.
  - `\label{eq:error_model_1}` and lines 158–165: `errorStep`, `errorTrajectory`,
    `marketError_marketValue_equityStep`, `marketError_marketValue_equityTrajectory`,
    `equityTrajectory_eq_inv_externalDiag_mulVec`.
  - `\label{eq:transform}`, `\label{eq:transformation}` and lines 167–181: `Orthant`,
    `card_orthant`, `orthantOfState`, `signDiag`, `signMatrix`, `orthantSet`, `closedOrthantSet`.
  - `\label{eq:model_etilde}`, `\label{eq:error_model_3}` (lines 183–220):
    `structureMatrix`, `offsetVec`, `orthantErrorStep`, `orthantErrorTrajectory`,
    `orthantMarketOutput`, `orthantErrorStep_signMatrix_mulVec`,
    `orthantErrorTrajectory_signMatrix_mulVec`, `orthantMarketOutput_orthantErrorTrajectory`.
- `templateArxiv.tex` (`arXiv:2305.00838v2`), Section 3 block-partition definitions:
  - Line 274 ($\mathcal{P}^{(r)}$, $\mathcal{N}^{(r)}$, $b^{(r)}_+$): `posIndexSet`,
    `negIndexSet`, `offsetVecPos`.
  - Lines 333–334, 372, 467 ($\hat{A}^{(r)}$, $A^{(r)}_+$, $A^{(r)}_-$, $X_+$, $X_-$):
    `submatrixPosRows`, `submatrixPosPos`, `submatrixPosNeg`, `statePos`, `stateNeg`,
    `statePos_orthantErrorStep_eq`.
  - Line 351 ($\mathcal{S}^{(r)}$): `safeSubspace`, `safeSubspace_eq_biUnion_orthantSet`,
    `safeSubspace_eq_biUnion_closedOrthantSet`.
  - Line 452 (hyperbox $H$): `inHyperbox`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2305_00838

namespace FinancialNetwork

/-! ### 1. Cross-holding matrices and external ownership -/

/-- Fraction $\hat{c}_{ii} := 1 - \sum_{j \neq i} c_{ji}$ of organization `i` owned by external
shareholders rather than by other organizations in the network. -/
def externalShare {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  1 - ∑ j ∈ Finset.univ.erase i, C j i

theorem externalShare_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    externalShare C i = 1 - ∑ j ∈ Finset.univ.erase i, C j i := rfl

@[grind =]
theorem externalShare_eq_one_sub_sum_erase {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    externalShare C i = 1 - ∑ j ∈ Finset.univ.erase i, C j i := rfl

/-- When `C i i = 0`, `externalShare C i` equals one minus the full `i`-th column sum of `C`. -/
theorem externalShare_eq_one_sub_colSum {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {i : Fin n}
    (hii : C i i = 0) :
    externalShare C i = 1 - ∑ j : Fin n, C j i := by
  rw [externalShare_def, ← Finset.add_sum_erase Finset.univ (fun j ↦ C j i) (Finset.mem_univ i),
    hii, zero_add]

@[simp, grind =]
theorem externalShare_zero {n : ℕ} (i : Fin n) :
    externalShare (0 : Matrix (Fin n) (Fin n) ℝ) i = 1 := by
  simp [externalShare_def]

/-- A square matrix `C` is a valid cross-holding matrix if no organization holds shares in itself
(`C i i = 0`), all off-diagonal cross-holding fractions lie in `[0, 1]`, and every organization
retains a strictly positive external ownership share `0 < externalShare C i`. -/
def IsCrossHoldingMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → C i j ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ i, 0 < externalShare C i)

theorem isCrossHoldingMatrix_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    IsCrossHoldingMatrix C ↔
      (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → C i j ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ i, 0 < externalShare C i) := Iff.rfl

@[simp, grind =]
theorem isCrossHoldingMatrix_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} :
    IsCrossHoldingMatrix C ↔
      (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → C i j ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ i, 0 < externalShare C i) := Iff.rfl

/-- The zero matrix is a valid cross-holding matrix for any network size `n`. -/
theorem isCrossHoldingMatrix_zero (n : ℕ) :
    IsCrossHoldingMatrix (0 : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ by simp⟩

/-- Concrete non-degenerate two-company cross-holding matrix with strictly positive mutual
cross-holdings (`c₀₁ = 1 / 2`, `c₁₀ = 1 / 4`). -/
theorem exists_nontrivial_isCrossHoldingMatrix_fin_two :
    ∃ C : Matrix (Fin 2) (Fin 2) ℝ, IsCrossHoldingMatrix C ∧ 0 < C 0 1 ∧ 0 < C 1 0 := by
  let C : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 / 2 : ℝ) else if i = 1 ∧ j = 0 then 1 / 4 else 0
  refine ⟨C, ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩, by norm_num [C], by norm_num [C]⟩
  · fin_cases i <;> simp [C]
  · fin_cases i <;> fin_cases j <;> simp_all [C] <;> norm_num
  · fin_cases i <;> norm_num [C, externalShare_def, Fin.sum_univ_two]

/-- A cross-holding matrix has zero diagonal entries. -/
theorem IsCrossHoldingMatrix.diag_zero {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (i : Fin n) : C i i = 0 := hC.1 i

/-- Off-diagonal entries of a cross-holding matrix lie in `[0, 1]`. -/
theorem IsCrossHoldingMatrix.offDiag_mem_Icc {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) {i j : Fin n} (hij : i ≠ j) :
    C i j ∈ Set.Icc (0 : ℝ) 1 := hC.2.1 i j hij

/-- Every entry (diagonal or off-diagonal) of a cross-holding matrix is nonnegative. -/
theorem IsCrossHoldingMatrix.entry_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (i j : Fin n) : 0 ≤ C i j := by
  by_cases hij : i = j
  · subst hij; simp [hC.diag_zero i]
  · exact (hC.offDiag_mem_Icc hij).1

/-- Every entry (diagonal or off-diagonal) of a cross-holding matrix is at most `1`. -/
theorem IsCrossHoldingMatrix.entry_le_one {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (i j : Fin n) : C i j ≤ 1 := by
  by_cases hij : i = j
  · subst hij; simp [hC.diag_zero i]
  · exact (hC.offDiag_mem_Icc hij).2

/-- Every cross-holding matrix is entrywise nonnegative. -/
theorem IsCrossHoldingMatrix.isEntrywiseNonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) : C.IsEntrywiseNonneg := hC.entry_nonneg

/-- Every organization in a cross-holding network has strictly positive external ownership share. -/
theorem IsCrossHoldingMatrix.externalShare_pos {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (i : Fin n) : 0 < externalShare C i := hC.2.2 i

/-- Every organization in a cross-holding network has nonnegative external ownership share. -/
theorem IsCrossHoldingMatrix.externalShare_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (i : Fin n) : 0 ≤ externalShare C i :=
  (hC.externalShare_pos i).le

/-- Every organization in a cross-holding network has nonzero external ownership share. -/
theorem IsCrossHoldingMatrix.externalShare_ne_zero {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (i : Fin n) : externalShare C i ≠ 0 :=
  (hC.externalShare_pos i).ne'

/-- Every organization in a cross-holding network has external ownership share at most `1`. -/
theorem IsCrossHoldingMatrix.externalShare_le_one {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (i : Fin n) : externalShare C i ≤ 1 := by
  rw [externalShare_def]
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ.erase i) ↦ hC.entry_nonneg j i]

/-- For a cross-holding matrix, `externalShare C i` equals one minus the `i`-th column sum. -/
theorem IsCrossHoldingMatrix.externalShare_eq_one_sub_colSum {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C) (i : Fin n) :
    externalShare C i = 1 - ∑ j : Fin n, C j i :=
  FinancialNetwork.externalShare_eq_one_sub_colSum (hC.diag_zero i)

/-- Diagonal matrix $\hat{C} := \mathrm{diag}(\hat{c}_{ii})$ of external ownership shares. -/
def externalDiag {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (externalShare C)

theorem externalDiag_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    externalDiag C = Matrix.diagonal (externalShare C) := rfl

@[simp, grind =]
theorem externalDiag_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    externalDiag C i j = if i = j then externalShare C i else 0 :=
  Matrix.diagonal_apply (externalShare C) i j

@[simp, grind =]
theorem transpose_externalDiag {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    (externalDiag C)ᵀ = externalDiag C :=
  Matrix.diagonal_transpose (externalShare C)

@[simp, grind =]
theorem externalDiag_mulVec_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (i : Fin n) :
    (externalDiag C *ᵥ v) i = externalShare C i * v i := by
  simp [externalDiag_def, Matrix.mulVec_diagonal]

private lemma externalDiag_mul_diagonal_inv_of_forall_ne_zero {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hne : ∀ i, externalShare C i ≠ 0) :
    externalDiag C * Matrix.diagonal (fun i ↦ (externalShare C i)⁻¹) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [externalDiag_def, mul_inv_cancel₀ (hne i)]
  · simp [externalDiag_def, hij]

private lemma diagonal_inv_mul_externalDiag_of_forall_ne_zero {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hne : ∀ i, externalShare C i ≠ 0) :
    Matrix.diagonal (fun i ↦ (externalShare C i)⁻¹) * externalDiag C = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [externalDiag_def, inv_mul_cancel₀ (hne i)]
  · simp [externalDiag_def, hij]

/-- For a valid cross-holding matrix `C`, `externalDiag C` is an invertible matrix unit. -/
theorem IsCrossHoldingMatrix.isUnit_externalDiag {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) : IsUnit (externalDiag C) :=
  ⟨⟨externalDiag C, Matrix.diagonal (fun i ↦ (externalShare C i)⁻¹),
    externalDiag_mul_diagonal_inv_of_forall_ne_zero hC.externalShare_ne_zero,
    diagonal_inv_mul_externalDiag_of_forall_ne_zero hC.externalShare_ne_zero⟩, rfl⟩

/-- For a valid cross-holding matrix `C`, the inverse of `externalDiag C` is the diagonal matrix
with diagonal entries `(externalShare C i)⁻¹`. -/
theorem IsCrossHoldingMatrix.inv_externalDiag {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) :
    (externalDiag C)⁻¹ = Matrix.diagonal fun i ↦ (externalShare C i)⁻¹ :=
  Matrix.inv_eq_right_inv
    (externalDiag_mul_diagonal_inv_of_forall_ne_zero hC.externalShare_ne_zero)

/-- Right-inverse cancellation `externalDiag C * (externalDiag C)⁻¹ = 1` for a cross-holding
matrix `C`. -/
theorem IsCrossHoldingMatrix.externalDiag_mul_inv {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) : externalDiag C * (externalDiag C)⁻¹ = 1 := by
  rw [hC.inv_externalDiag]
  exact externalDiag_mul_diagonal_inv_of_forall_ne_zero hC.externalShare_ne_zero

/-- Left-inverse cancellation `(externalDiag C)⁻¹ * externalDiag C = 1` for a cross-holding
matrix `C`. -/
theorem IsCrossHoldingMatrix.inv_mul_externalDiag {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) : (externalDiag C)⁻¹ * externalDiag C = 1 := by
  rw [hC.inv_externalDiag]
  exact diagonal_inv_mul_externalDiag_of_forall_ne_zero hC.externalShare_ne_zero

/-- Entrywise formula for `(externalDiag C)⁻¹` when `C` is a cross-holding matrix. -/
theorem IsCrossHoldingMatrix.inv_externalDiag_apply {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (i j : Fin n) :
    (externalDiag C)⁻¹ i j = if i = j then (externalShare C i)⁻¹ else 0 := by
  rw [hC.inv_externalDiag, Matrix.diagonal_apply]

/-- Coordinatewise action of `(externalDiag C)⁻¹` on a vector `v` when `C` is a cross-holding
matrix. -/
theorem IsCrossHoldingMatrix.inv_externalDiag_mulVec_apply {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (v : Fin n → ℝ) (i : Fin n) :
    ((externalDiag C)⁻¹ *ᵥ v) i = (externalShare C i)⁻¹ * v i := by
  rw [hC.inv_externalDiag, Matrix.mulVec_diagonal]

/-- Applying `externalDiag C` after `(externalDiag C)⁻¹` recovers any vector `v`. -/
theorem IsCrossHoldingMatrix.externalDiag_mulVec_inv_mulVec {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C) (v : Fin n → ℝ) :
    externalDiag C *ᵥ ((externalDiag C)⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, hC.externalDiag_mul_inv, Matrix.one_mulVec]

/-- Applying `(externalDiag C)⁻¹` after `externalDiag C` recovers any vector `v`. -/
theorem IsCrossHoldingMatrix.inv_externalDiag_mulVec_mulVec {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C) (v : Fin n → ℝ) :
    (externalDiag C)⁻¹ *ᵥ (externalDiag C *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, hC.inv_mul_externalDiag, Matrix.one_mulVec]

/-- For a cross-holding matrix `C`, `externalDiag C` is entrywise nonnegative. -/
theorem IsCrossHoldingMatrix.externalDiag_isEntrywiseNonneg {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C) :
    (externalDiag C).IsEntrywiseNonneg :=
  Matrix.IsEntrywiseNonneg.diagonal hC.externalShare_nonneg

/-- For a cross-holding matrix `C`, `(externalDiag C)⁻¹` is entrywise nonnegative. -/
theorem IsCrossHoldingMatrix.inv_externalDiag_isEntrywiseNonneg {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C) :
    ((externalDiag C)⁻¹).IsEntrywiseNonneg := by
  rw [hC.inv_externalDiag]
  exact Matrix.IsEntrywiseNonneg.diagonal fun i ↦ inv_nonneg.mpr (hC.externalShare_nonneg i)

/-! ### 2. Failure penalty, bang-bang nonlinearity, and equity/market/error dynamics -/

/-- Heterogeneous failure penalty vector $\phi(v) = [\beta_i \mathbf{1}_{v_i < \underline{v}_i}]_i$
incurring cost `βVec i` whenever market value `v i` falls strictly below `vThreshold i`. -/
noncomputable def failurePenaltyVec {n : ℕ} (vThreshold βVec v : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if v i < vThreshold i then βVec i else 0

theorem failurePenaltyVec_def {n : ℕ} (vThreshold βVec v : Fin n → ℝ) :
    failurePenaltyVec vThreshold βVec v = fun i ↦ if v i < vThreshold i then βVec i else 0 := rfl

@[simp, grind =]
theorem failurePenaltyVec_apply {n : ℕ} (vThreshold βVec v : Fin n → ℝ) (i : Fin n) :
    failurePenaltyVec vThreshold βVec v i = if v i < vThreshold i then βVec i else 0 := rfl

/-- Homogeneous failure penalty vector $\phi(v) = [\beta \mathbf{1}_{v_i < \underline{v}_i}]_i$
with uniform scalar failure cost `β`. -/
noncomputable def failurePenalty {n : ℕ} (vThreshold : Fin n → ℝ) (β : ℝ) (v : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i ↦ if v i < vThreshold i then β else 0

theorem failurePenalty_def {n : ℕ} (vThreshold : Fin n → ℝ) (β : ℝ) (v : Fin n → ℝ) :
    failurePenalty vThreshold β v = fun i ↦ if v i < vThreshold i then β else 0 := rfl

@[simp, grind =]
theorem failurePenalty_apply {n : ℕ} (vThreshold : Fin n → ℝ) (β : ℝ) (v : Fin n → ℝ)
    (i : Fin n) :
    failurePenalty vThreshold β v i = if v i < vThreshold i then β else 0 := rfl

@[simp]
theorem failurePenaltyVec_const {n : ℕ} (vThreshold : Fin n → ℝ) (β : ℝ) (v : Fin n → ℝ) :
    failurePenaltyVec vThreshold (fun _ ↦ β) v = failurePenalty vThreshold β v := rfl

/-- When `v i < vThreshold i`, company `i` incurs the full failure cost `β`. -/
theorem failurePenalty_apply_of_lt {n : ℕ} {vThreshold : Fin n → ℝ} (β : ℝ) {v : Fin n → ℝ}
    {i : Fin n} (hv : v i < vThreshold i) :
    failurePenalty vThreshold β v i = β := by simp [hv]

/-- When `vThreshold i ≤ v i`, company `i` incurs zero failure cost. -/
theorem failurePenalty_apply_of_le {n : ℕ} {vThreshold : Fin n → ℝ} (β : ℝ) {v : Fin n → ℝ}
    {i : Fin n} (hv : vThreshold i ≤ v i) :
    failurePenalty vThreshold β v i = 0 := by simp [not_lt.mpr hv]

/-- Market value vector $v = \hat{C} V$ associated with an equity value vector `V`. -/
def marketValue {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (V : Fin n → ℝ) : Fin n → ℝ :=
  externalDiag C *ᵥ V

theorem marketValue_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (V : Fin n → ℝ) :
    marketValue C V = externalDiag C *ᵥ V := rfl

@[simp, grind =]
theorem marketValue_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (V : Fin n → ℝ) (i : Fin n) :
    marketValue C V i = externalShare C i * V i :=
  externalDiag_mulVec_apply C V i

/-- Recovering the equity vector $V = \hat{C}^{-1} v$ from `marketValue C V` for a cross-holding
matrix `C`. -/
theorem IsCrossHoldingMatrix.inv_externalDiag_mulVec_marketValue {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C) (V : Fin n → ℝ) :
    (externalDiag C)⁻¹ *ᵥ marketValue C V = V :=
  hC.inv_externalDiag_mulVec_mulVec V

/-- Applying `marketValue C` to `(externalDiag C)⁻¹ *ᵥ v` recovers `v` for a cross-holding
matrix `C`. -/
theorem IsCrossHoldingMatrix.marketValue_inv_externalDiag_mulVec {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C) (v : Fin n → ℝ) :
    marketValue C ((externalDiag C)⁻¹ *ᵥ v) = v :=
  hC.externalDiag_mulVec_inv_mulVec v

/-- One-step discrete-time equity update $V(t + 1) = C V(t) + D p - \phi(\hat{C} V(t))$. -/
noncomputable def equityStep {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    (V : Fin n → ℝ) : Fin n → ℝ :=
  C *ᵥ V + D *ᵥ p - failurePenalty vThreshold β (marketValue C V)

theorem equityStep_def {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin m) ℝ)
    (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ) (V : Fin n → ℝ) :
    equityStep C D p vThreshold β V =
      C *ᵥ V + D *ᵥ p - failurePenalty vThreshold β (marketValue C V) := rfl

@[simp, grind =]
theorem equityStep_apply {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin m) ℝ)
    (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ) (V : Fin n → ℝ) (i : Fin n) :
    equityStep C D p vThreshold β V i =
      (C *ᵥ V) i + (D *ᵥ p) i - failurePenalty vThreshold β (marketValue C V) i := rfl

/-- Discrete-time equity value trajectory $t \mapsto V(t)$ starting from initial equity `V₀`. -/
noncomputable def equityTrajectory {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    (V₀ : Fin n → ℝ) : ℕ → (Fin n → ℝ)
  | 0 => V₀
  | t + 1 => equityStep C D p vThreshold β (equityTrajectory C D p vThreshold β V₀ t)

@[simp, grind =]
theorem equityTrajectory_zero {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    (V₀ : Fin n → ℝ) :
    equityTrajectory C D p vThreshold β V₀ 0 = V₀ := rfl

@[simp, grind =]
theorem equityTrajectory_succ {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    (V₀ : Fin n → ℝ) (t : ℕ) :
    equityTrajectory C D p vThreshold β V₀ (t + 1) =
      equityStep C D p vThreshold β (equityTrajectory C D p vThreshold β V₀ t) := rfl

/-- Shifted market-value error $x = v - \underline{v}$ relative to the failure threshold vector
`vThreshold`, so company `i` fails when `x i < 0` and survives when `0 ≤ x i`. -/
def marketError {n : ℕ} (vThreshold v : Fin n → ℝ) : Fin n → ℝ :=
  v - vThreshold

theorem marketError_def {n : ℕ} (vThreshold v : Fin n → ℝ) :
    marketError vThreshold v = v - vThreshold := rfl

@[simp, grind =]
theorem marketError_apply {n : ℕ} (vThreshold v : Fin n → ℝ) (i : Fin n) :
    marketError vThreshold v i = v i - vThreshold i := rfl

@[simp, grind =]
theorem marketError_add_vThreshold {n : ℕ} (vThreshold v : Fin n → ℝ) :
    marketError vThreshold v + vThreshold = v :=
  sub_add_cancel v vThreshold

@[simp, grind =]
theorem marketError_add_vThreshold_right {n : ℕ} (vThreshold x : Fin n → ℝ) :
    marketError vThreshold (x + vThreshold) = x :=
  add_sub_cancel_right x vThreshold

/-- Symmetric bang-bang nonlinearity $U_i(x)$ taking value $\beta / 2$ when $x_i < 0$ and
$-(\beta / 2)$ when $x_i \ge 0$. -/
noncomputable def bangBangInput {n : ℕ} (β : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if x i < 0 then β / 2 else -(β / 2)

theorem bangBangInput_def {n : ℕ} (β : ℝ) (x : Fin n → ℝ) :
    bangBangInput β x = fun i ↦ if x i < 0 then β / 2 else -(β / 2) := rfl

@[simp, grind =]
theorem bangBangInput_apply {n : ℕ} (β : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    bangBangInput β x i = if x i < 0 then β / 2 else -(β / 2) := rfl

/-- Constant bang-bang offset vector $U^{(\mathrm{offset})} = \mathbf{1} (\beta / 2)$. -/
noncomputable def bangBangOffset (n : ℕ) (β : ℝ) : Fin n → ℝ :=
  fun _ ↦ β / 2

theorem bangBangOffset_def (n : ℕ) (β : ℝ) :
    bangBangOffset n β = fun _ ↦ β / 2 := rfl

@[simp, grind =]
theorem bangBangOffset_apply (n : ℕ) (β : ℝ) (i : Fin n) :
    bangBangOffset n β i = β / 2 := rfl

/-- Coordinatewise evaluation of `bangBangInput β x + bangBangOffset n β` as the step function
`if x i < 0 then β else 0`. -/
theorem bangBangInput_add_offset_apply {n : ℕ} (β : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (bangBangInput β x + bangBangOffset n β) i = if x i < 0 then β else 0 := by
  change bangBangInput β x i + bangBangOffset n β i = if x i < 0 then β else 0
  rw [bangBangInput_apply, bangBangOffset_apply]
  split_ifs <;> ring

/-- When `x i < 0`, `(bangBangInput β x + bangBangOffset n β) i` evaluates to `β`. -/
theorem bangBangInput_add_offset_of_lt_zero {n : ℕ} (β : ℝ) {x : Fin n → ℝ} {i : Fin n}
    (hx : x i < 0) :
    (bangBangInput β x + bangBangOffset n β) i = β := by
  rw [bangBangInput_add_offset_apply]; simp [hx]

/-- When `0 ≤ x i`, `(bangBangInput β x + bangBangOffset n β) i` evaluates to `0`. -/
theorem bangBangInput_add_offset_of_nonneg {n : ℕ} (β : ℝ) {x : Fin n → ℝ} {i : Fin n}
    (hx : 0 ≤ x i) :
    (bangBangInput β x + bangBangOffset n β) i = 0 := by
  rw [bangBangInput_add_offset_apply]; simp [not_lt.mpr hx]

/-- Decomposition $\phi(v) = U(v - \underline{v}) + \mathbf{1}(\beta / 2)$ expressing the failure
penalty in terms of the symmetric bang-bang input and constant offset. -/
theorem failurePenalty_eq_bangBangInput_add_offset {n : ℕ} (vThreshold : Fin n → ℝ) (β : ℝ)
    (v : Fin n → ℝ) :
    failurePenalty vThreshold β v =
      bangBangInput β (marketError vThreshold v) + bangBangOffset n β := by
  ext i
  simp only [failurePenalty_apply, bangBangInput_add_offset_apply, marketError_apply, sub_lt_zero]

/-- One-step discrete-time dynamics of the market-value error $x(t) = v(t) - \underline{v}$:
$$x(t + 1) = \hat{C} C \hat{C}^{-1} x(t) + (\hat{C} C \hat{C}^{-1} - I)\underline{v}
  + \hat{C}\bigl(D p - U(x(t)) - \mathbf{1}\tfrac{\beta}{2}\bigr).$$ -/
noncomputable def errorStep {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  (externalDiag C * C * (externalDiag C)⁻¹) *ᵥ x +
    (externalDiag C * C * (externalDiag C)⁻¹ - 1) *ᵥ vThreshold +
    externalDiag C *ᵥ (D *ᵥ p - bangBangInput β x - bangBangOffset n β)

theorem errorStep_def {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin m) ℝ)
    (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ) (x : Fin n → ℝ) :
    errorStep C D p vThreshold β x =
      (externalDiag C * C * (externalDiag C)⁻¹) *ᵥ x +
        (externalDiag C * C * (externalDiag C)⁻¹ - 1) *ᵥ vThreshold +
        externalDiag C *ᵥ (D *ᵥ p - bangBangInput β x - bangBangOffset n β) := rfl

@[simp, grind =]
theorem errorStep_apply {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin m) ℝ)
    (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    errorStep C D p vThreshold β x i =
      ((externalDiag C * C * (externalDiag C)⁻¹) *ᵥ x) i +
        ((externalDiag C * C * (externalDiag C)⁻¹ - 1) *ᵥ vThreshold) i +
        externalShare C i * ((D *ᵥ p) i - bangBangInput β x i - β / 2) := by
  simp [errorStep_def]

/-- Discrete-time market-error trajectory $t \mapsto x(t)$ starting from `x₀`. -/
noncomputable def errorTrajectory {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    (x₀ : Fin n → ℝ) : ℕ → (Fin n → ℝ)
  | 0 => x₀
  | t + 1 => errorStep C D p vThreshold β (errorTrajectory C D p vThreshold β x₀ t)

@[simp, grind =]
theorem errorTrajectory_zero {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    (x₀ : Fin n → ℝ) :
    errorTrajectory C D p vThreshold β x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem errorTrajectory_succ {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    (x₀ : Fin n → ℝ) (t : ℕ) :
    errorTrajectory C D p vThreshold β x₀ (t + 1) =
      errorStep C D p vThreshold β (errorTrajectory C D p vThreshold β x₀ t) := rfl

/-- Exact one-step equivalence between the equity update `equityStep` and the error update
`errorStep` for any valid cross-holding matrix `C`. -/
theorem marketError_marketValue_equityStep {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    (vThreshold : Fin n → ℝ) (β : ℝ) (V : Fin n → ℝ) :
    marketError vThreshold (marketValue C (equityStep C D p vThreshold β V)) =
      errorStep C D p vThreshold β (marketError vThreshold (marketValue C V)) := by
  have hV : V = (externalDiag C)⁻¹ *ᵥ (marketError vThreshold (marketValue C V) + vThreshold) := by
    rw [marketError_add_vThreshold, hC.inv_externalDiag_mulVec_marketValue]
  rw [errorStep_def, equityStep_def, failurePenalty_eq_bangBangInput_add_offset, marketValue_def,
    marketError_def]
  nth_rw 1 [hV]
  rw [sub_sub (D *ᵥ p)]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

/-- Exact trajectory equivalence $v(t) - \underline{v} = x(t)$ between `equityTrajectory` and
`errorTrajectory` for any valid cross-holding matrix `C`. -/
theorem marketError_marketValue_equityTrajectory {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    (vThreshold : Fin n → ℝ) (β : ℝ) (V₀ : Fin n → ℝ) (t : ℕ) :
    marketError vThreshold (marketValue C (equityTrajectory C D p vThreshold β V₀ t)) =
      errorTrajectory C D p vThreshold β (marketError vThreshold (marketValue C V₀)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [equityTrajectory_succ, errorTrajectory_succ, marketError_marketValue_equityStep hC, ih]

/-- Recovery identity $V(t) = \hat{C}^{-1}(x(t) + \underline{v})$ expressing the equity trajectory
in terms of the error trajectory for any valid cross-holding matrix `C`. -/
theorem equityTrajectory_eq_inv_externalDiag_mulVec {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    (vThreshold : Fin n → ℝ) (β : ℝ) (V₀ : Fin n → ℝ) (t : ℕ) :
    equityTrajectory C D p vThreshold β V₀ t =
      (externalDiag C)⁻¹ *ᵥ
        (errorTrajectory C D p vThreshold β
          (marketError vThreshold (marketValue C V₀)) t + vThreshold) := by
  rw [← marketError_marketValue_equityTrajectory hC, marketError_add_vThreshold,
    hC.inv_externalDiag_mulVec_marketValue]

/-! ### 3. Orthants, signature matrices, and positive-orthant dynamics -/

/-- Sign pattern indexing the $2^n$ orthants of $\mathbb{R}^n$: `r i = true` indicates a healthy
(non-failing) coordinate ($j^{(r)}_{ii} = 1$) and `r i = false` indicates a failed coordinate
($j^{(r)}_{ii} = -1$). -/
abbrev Orthant (n : ℕ) : Type := Fin n → Bool

/-- There are exactly $\hat{r} = 2^n$ orthants in dimension `n`. -/
theorem card_orthant (n : ℕ) : Fintype.card (Orthant n) = 2 ^ n := by
  simp [Orthant]

/-- Canonical orthant label containing an error state `x`, assigning `true` where `0 ≤ x i` and
`false` where `x i < 0`. -/
noncomputable def orthantOfState {n : ℕ} (x : Fin n → ℝ) : Orthant n :=
  fun i ↦ decide (0 ≤ x i)

theorem orthantOfState_def {n : ℕ} (x : Fin n → ℝ) :
    orthantOfState x = fun i ↦ decide (0 ≤ x i) := rfl

@[simp, grind =]
theorem orthantOfState_apply_eq_true_iff {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    orthantOfState x i = true ↔ 0 ≤ x i :=
  decide_eq_true_iff

@[simp, grind =]
theorem orthantOfState_apply_eq_false_iff {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    orthantOfState x i = false ↔ x i < 0 := by
  simp [orthantOfState_def]

/-- Diagonal sign entry $j^{(r)}_{ii} \in \{-1, 1\}$ associated with orthant `r` at index `i`. -/
def signDiag {n : ℕ} (r : Orthant n) (i : Fin n) : ℝ :=
  if r i then 1 else -1

theorem signDiag_def {n : ℕ} (r : Orthant n) (i : Fin n) :
    signDiag r i = if r i then 1 else -1 := rfl

@[simp, grind =]
theorem signDiag_mul_self {n : ℕ} (r : Orthant n) (i : Fin n) :
    signDiag r i * signDiag r i = 1 := by
  cases h : r i <;> simp [signDiag_def, h]

@[simp, grind =]
theorem signDiag_sq {n : ℕ} (r : Orthant n) (i : Fin n) :
    signDiag r i ^ 2 = 1 := by
  rw [sq, signDiag_mul_self]

@[simp]
theorem signDiag_ne_zero {n : ℕ} (r : Orthant n) (i : Fin n) :
    signDiag r i ≠ 0 := by
  cases h : r i <;> simp [signDiag_def, h]

@[simp, grind =]
theorem abs_signDiag {n : ℕ} (r : Orthant n) (i : Fin n) :
    |signDiag r i| = 1 := by
  cases h : r i <;> simp [signDiag_def, h]

/-- Diagonal reflection matrix $J^{(r)} = \mathrm{diag}(j^{(r)}_{ii})$ mapping orthant `r` onto the
nonnegative orthant. -/
def signMatrix {n : ℕ} (r : Orthant n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (signDiag r)

theorem signMatrix_def {n : ℕ} (r : Orthant n) :
    signMatrix r = Matrix.diagonal (signDiag r) := rfl

@[simp, grind =]
theorem signMatrix_apply {n : ℕ} (r : Orthant n) (i j : Fin n) :
    signMatrix r i j = if i = j then signDiag r i else 0 :=
  Matrix.diagonal_apply (signDiag r) i j

@[simp, grind =]
theorem transpose_signMatrix {n : ℕ} (r : Orthant n) :
    (signMatrix r)ᵀ = signMatrix r :=
  Matrix.diagonal_transpose (signDiag r)

@[simp, grind =]
theorem signMatrix_mul_self {n : ℕ} (r : Orthant n) :
    signMatrix r * signMatrix r = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [signMatrix_def]
  · simp [signMatrix_def, hij]

@[simp, grind =]
theorem signMatrix_mulVec_apply {n : ℕ} (r : Orthant n) (x : Fin n → ℝ) (i : Fin n) :
    (signMatrix r *ᵥ x) i = signDiag r i * x i := by
  simp [signMatrix_def, Matrix.mulVec_diagonal]

/-- Multiplying a vector twice by `signMatrix r` recovers the vector. -/
@[grind =]
theorem signMatrix_mulVec_signMatrix_mulVec {n : ℕ} (r : Orthant n) (x : Fin n → ℝ) :
    signMatrix r *ᵥ (signMatrix r *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, signMatrix_mul_self, Matrix.one_mulVec]

@[simp]
theorem signMatrix_mul_externalDiag_comm {n : ℕ} (r : Orthant n) (C : Matrix (Fin n) (Fin n) ℝ) :
    signMatrix r * externalDiag C = externalDiag C * signMatrix r := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [signMatrix_def, externalDiag_def, mul_comm]
  · simp [signMatrix_def, externalDiag_def, hij]

@[simp]
theorem signMatrix_mul_inv_externalDiag_comm {n : ℕ} (r : Orthant n)
    (C : Matrix (Fin n) (Fin n) ℝ) :
    signMatrix r * (externalDiag C)⁻¹ = (externalDiag C)⁻¹ * signMatrix r := by
  by_cases hne : ∀ i, externalShare C i ≠ 0
  · have hinv : (externalDiag C)⁻¹ = Matrix.diagonal fun i ↦ (externalShare C i)⁻¹ :=
      Matrix.inv_eq_right_inv (externalDiag_mul_diagonal_inv_of_forall_ne_zero hne)
    rw [hinv]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [signMatrix_def, mul_comm]
    · simp [signMatrix_def, hij]
  · push Not at hne
    obtain ⟨i, hi⟩ := hne
    have hdet : (externalDiag C).det = 0 := by
      rw [externalDiag_def, Matrix.det_diagonal]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    have hnot : ¬ IsUnit (externalDiag C).det := by
      rw [hdet]; exact not_isUnit_zero
    rw [Matrix.nonsing_inv_apply_not_isUnit (externalDiag C) hnot, Matrix.mul_zero, Matrix.zero_mul]

/-- Set $\mathcal{P}^{(r)} := \{i \in N : j^{(r)}_{ii} = 1\}$ of healthy (non-failing) companies in
orthant `r`. -/
def posIndexSet {n : ℕ} (r : Orthant n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ r i = true

theorem posIndexSet_def {n : ℕ} (r : Orthant n) :
    posIndexSet r = Finset.univ.filter fun i ↦ r i = true := rfl

/-- Set $\mathcal{N}^{(r)} := \{i \in N : j^{(r)}_{ii} = -1\}$ of failed companies in orthant
`r`. -/
def negIndexSet {n : ℕ} (r : Orthant n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ r i = false

theorem negIndexSet_def {n : ℕ} (r : Orthant n) :
    negIndexSet r = Finset.univ.filter fun i ↦ r i = false := rfl

@[simp, grind =]
theorem mem_posIndexSet {n : ℕ} {r : Orthant n} {i : Fin n} :
    i ∈ posIndexSet r ↔ r i = true := by simp [posIndexSet_def]

/-- Membership in `posIndexSet r` holds if and only if `signDiag r i = 1`. -/
theorem mem_posIndexSet_iff_signDiag {n : ℕ} {r : Orthant n} {i : Fin n} :
    i ∈ posIndexSet r ↔ signDiag r i = 1 := by
  cases h : r i <;> norm_num [signDiag_def, h]

/-- For `i ∈ posIndexSet r`, `signDiag r i = 1`. -/
theorem signDiag_eq_one_of_mem_posIndexSet {n : ℕ} {r : Orthant n} {i : Fin n}
    (hi : i ∈ posIndexSet r) : signDiag r i = 1 :=
  mem_posIndexSet_iff_signDiag.mp hi

@[simp, grind =]
theorem mem_negIndexSet {n : ℕ} {r : Orthant n} {i : Fin n} :
    i ∈ negIndexSet r ↔ r i = false := by simp [negIndexSet_def]

/-- Membership in `negIndexSet r` holds if and only if `signDiag r i = -1`. -/
theorem mem_negIndexSet_iff_signDiag {n : ℕ} {r : Orthant n} {i : Fin n} :
    i ∈ negIndexSet r ↔ signDiag r i = -1 := by
  cases h : r i <;> norm_num [signDiag_def, h]

/-- For `i ∈ negIndexSet r`, `signDiag r i = -1`. -/
theorem signDiag_eq_neg_one_of_mem_negIndexSet {n : ℕ} {r : Orthant n} {i : Fin n}
    (hi : i ∈ negIndexSet r) : signDiag r i = -1 :=
  mem_negIndexSet_iff_signDiag.mp hi

/-- An index fails to belong to `posIndexSet r` if and only if it belongs to `negIndexSet r`. -/
theorem notMem_posIndexSet_iff {n : ℕ} {r : Orthant n} {i : Fin n} :
    i ∉ posIndexSet r ↔ i ∈ negIndexSet r := by
  cases h : r i <;> simp [h]

/-- An index fails to belong to `negIndexSet r` if and only if it belongs to `posIndexSet r`. -/
theorem notMem_negIndexSet_iff {n : ℕ} {r : Orthant n} {i : Fin n} :
    i ∉ negIndexSet r ↔ i ∈ posIndexSet r := by
  cases h : r i <;> simp [h]

/-- Healthy and failed index sets partition `Fin n`: their union is `Finset.univ`. -/
theorem posIndexSet_union_negIndexSet {n : ℕ} (r : Orthant n) :
    posIndexSet r ∪ negIndexSet r = Finset.univ := by
  ext i; cases h : r i <;> simp [h]

/-- `posIndexSet r` and `negIndexSet r` are disjoint. -/
theorem disjoint_posIndexSet_negIndexSet {n : ℕ} (r : Orthant n) :
    Disjoint (posIndexSet r) (negIndexSet r) := by
  rw [Finset.disjoint_left]
  intro i hpos hneg
  rw [mem_posIndexSet] at hpos
  rw [mem_negIndexSet, hpos] at hneg
  cases hneg

/-- The cardinalities of `posIndexSet r` and `negIndexSet r` sum to `n`. -/
theorem card_posIndexSet_add_card_negIndexSet {n : ℕ} (r : Orthant n) :
    (posIndexSet r).card + (negIndexSet r).card = n := by
  rw [← Finset.card_union_of_disjoint (disjoint_posIndexSet_negIndexSet r),
    posIndexSet_union_negIndexSet, Finset.card_fin]

/-- Half-open partition orthant $\mathcal{O}^{(r)}$ consisting of error states `x` with `0 ≤ x i`
for `i ∈ posIndexSet r` and `x i < 0` for `i ∈ negIndexSet r`. -/
def orthantSet {n : ℕ} (r : Orthant n) : Set (Fin n → ℝ) :=
  {x | (∀ i ∈ posIndexSet r, 0 ≤ x i) ∧ (∀ i ∈ negIndexSet r, x i < 0)}

theorem orthantSet_def {n : ℕ} (r : Orthant n) :
    orthantSet r = {x | (∀ i ∈ posIndexSet r, 0 ≤ x i) ∧ (∀ i ∈ negIndexSet r, x i < 0)} := rfl

@[simp, grind =]
theorem mem_orthantSet_iff {n : ℕ} {r : Orthant n} {x : Fin n → ℝ} :
    x ∈ orthantSet r ↔ (∀ i ∈ posIndexSet r, 0 ≤ x i) ∧ (∀ i ∈ negIndexSet r, x i < 0) := Iff.rfl

/-- Closed orthant cone $\{x \in \mathbb{R}^n \mid J^{(r)} x \ge 0\}$. -/
def closedOrthantSet {n : ℕ} (r : Orthant n) : Set (Fin n → ℝ) :=
  {x | ∀ i, 0 ≤ (signMatrix r *ᵥ x) i}

theorem closedOrthantSet_def {n : ℕ} (r : Orthant n) :
    closedOrthantSet r = {x | ∀ i, 0 ≤ (signMatrix r *ᵥ x) i} := rfl

@[simp, grind =]
theorem mem_closedOrthantSet_iff {n : ℕ} {r : Orthant n} {x : Fin n → ℝ} :
    x ∈ closedOrthantSet r ↔ ∀ i, 0 ≤ (signMatrix r *ᵥ x) i := Iff.rfl

/-- Every error vector `x` belongs to its canonical partition orthant
`orthantSet (orthantOfState x)`. -/
theorem mem_orthantSet_orthantOfState {n : ℕ} (x : Fin n → ℝ) :
    x ∈ orthantSet (orthantOfState x) :=
  ⟨fun i hi ↦ by simpa using hi, fun i hi ↦ by simpa using hi⟩

/-- Distinct orthant labels define disjoint partition orthants `orthantSet`. -/
theorem disjoint_orthantSet_of_ne {n : ℕ} {r k : Orthant n} (hrk : r ≠ k) :
    Disjoint (orthantSet r) (orthantSet k) := by
  rw [Set.disjoint_left]
  intro x hxr hxk
  apply hrk
  funext i
  by_cases hri : r i = true
  · have hxnonneg : 0 ≤ x i := hxr.1 i (mem_posIndexSet.mpr hri)
    by_cases hki : k i = true
    · rw [hri, hki]
    · have hkf : k i = false := Bool.eq_false_iff.mpr hki
      exact False.elim ((not_lt.mpr hxnonneg) (hxk.2 i (mem_negIndexSet.mpr hkf)))
  · have hrf : r i = false := Bool.eq_false_iff.mpr hri
    have hxneg : x i < 0 := hxr.2 i (mem_negIndexSet.mpr hrf)
    by_cases hki : k i = true
    · exact False.elim ((not_lt.mpr (hxk.1 i (mem_posIndexSet.mpr hki))) hxneg)
    · rw [hrf, Bool.eq_false_iff.mpr hki]

/-- The $2^n$ partition orthants `orthantSet r` cover the entire state space `Fin n → ℝ`. -/
theorem iUnion_orthantSet_eq_univ (n : ℕ) :
    (⋃ r : Orthant n, orthantSet r) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦
    Set.mem_iUnion.mpr ⟨orthantOfState x, mem_orthantSet_orthantOfState x⟩

/-- Every partition orthant `orthantSet r` is contained in its closed orthant cone
`closedOrthantSet r` ($x \in \mathcal{O}^{(r)} \implies J^{(r)} x \ge 0$). -/
theorem orthantSet_subset_closedOrthantSet {n : ℕ} (r : Orthant n) :
    orthantSet r ⊆ closedOrthantSet r := by
  intro x hx i
  rw [signMatrix_mulVec_apply]
  by_cases hri : r i = true
  · have hi : i ∈ posIndexSet r := mem_posIndexSet.mpr hri
    rw [signDiag_eq_one_of_mem_posIndexSet hi, one_mul]
    exact hx.1 i hi
  · have hi : i ∈ negIndexSet r := mem_negIndexSet.mpr (Bool.eq_false_iff.mpr hri)
    rw [signDiag_eq_neg_one_of_mem_negIndexSet hi, neg_one_mul, neg_nonneg]
    exact (hx.2 i hi).le

/-- For `x ∈ orthantSet r` and `i ∈ negIndexSet r`, the transformed coordinate
`(signMatrix r *ᵥ x) i` is strictly positive. -/
theorem signMatrix_mulVec_pos_of_mem_orthantSet {n : ℕ} {r : Orthant n} {x : Fin n → ℝ}
    (hx : x ∈ orthantSet r) :
    ∀ i ∈ negIndexSet r, 0 < (signMatrix r *ᵥ x) i := by
  intro i hi
  rw [signMatrix_mulVec_apply, signDiag_eq_neg_one_of_mem_negIndexSet hi, neg_one_mul, neg_pos]
  exact hx.2 i hi

/-- Characterization of `signMatrix r *ᵥ X ∈ orthantSet r` directly in terms of the positive-orthant
coordinates `X`: nonnegativity on `posIndexSet r` and strict positivity on `negIndexSet r`. -/
theorem signMatrix_mulVec_mem_orthantSet_iff {n : ℕ} {r : Orthant n} {X : Fin n → ℝ} :
    signMatrix r *ᵥ X ∈ orthantSet r ↔
      (∀ i ∈ posIndexSet r, 0 ≤ X i) ∧ (∀ i ∈ negIndexSet r, 0 < X i) := by
  rw [mem_orthantSet_iff]
  refine and_congr (forall₂_congr fun i hi ↦ ?_) (forall₂_congr fun i hi ↦ ?_)
  · rw [signMatrix_mulVec_apply, signDiag_eq_one_of_mem_posIndexSet hi, one_mul]
  · rw [signMatrix_mulVec_apply, signDiag_eq_neg_one_of_mem_negIndexSet hi, neg_one_mul,
      neg_lt_zero]

/-- Safe cone $\mathcal{S}^{(r)} := \{\xi \in \mathbb{R}^n \mid \forall i \in \mathcal{P}^{(r)},
\xi_i \ge 0\}$ in which no initially healthy company fails (though initially failed companies may
recover). -/
def safeSubspace {n : ℕ} (r : Orthant n) : Set (Fin n → ℝ) :=
  {ξ | ∀ i ∈ posIndexSet r, 0 ≤ ξ i}

theorem safeSubspace_def {n : ℕ} (r : Orthant n) :
    safeSubspace r = {ξ | ∀ i ∈ posIndexSet r, 0 ≤ ξ i} := rfl

@[simp, grind =]
theorem mem_safeSubspace_iff {n : ℕ} {r : Orthant n} {ξ : Fin n → ℝ} :
    ξ ∈ safeSubspace r ↔ ∀ i ∈ posIndexSet r, 0 ≤ ξ i := Iff.rfl

/-- Decomposition $\mathcal{S}^{(r)} = \bigcup_{k : \mathcal{P}^{(r)} \subseteq \mathcal{P}^{(k)}}
\mathcal{O}^{(k)}$ in terms of the partition orthants `orthantSet`. -/
theorem safeSubspace_eq_biUnion_orthantSet {n : ℕ} (r : Orthant n) :
    safeSubspace r = ⋃ (k : Orthant n) (_ : posIndexSet r ⊆ posIndexSet k), orthantSet k := by
  ext ξ
  simp only [mem_safeSubspace_iff, Set.mem_iUnion, mem_orthantSet_iff]
  refine ⟨fun hξ ↦ ⟨orthantOfState ξ, fun i hi ↦ ?_, mem_orthantSet_orthantOfState ξ⟩, ?_⟩
  · exact mem_posIndexSet.mpr ((orthantOfState_apply_eq_true_iff ξ i).mpr (hξ i hi))
  · rintro ⟨k, hrk, hkpos, _⟩ i hi
    exact hkpos i (hrk hi)

/-- Decomposition $\mathcal{S}^{(r)} = \bigcup_{k : \mathcal{P}^{(r)} \subseteq \mathcal{P}^{(k)}}
\mathcal{O}^{(k)}$ in terms of the closed orthant cones `closedOrthantSet`. -/
theorem safeSubspace_eq_biUnion_closedOrthantSet {n : ℕ} (r : Orthant n) :
    safeSubspace r = ⋃ (k : Orthant n) (_ : posIndexSet r ⊆ posIndexSet k), closedOrthantSet k := by
  apply Set.Subset.antisymm
  · rw [safeSubspace_eq_biUnion_orthantSet]
    exact Set.iUnion₂_mono fun k _ ↦ orthantSet_subset_closedOrthantSet k
  · intro ξ hξ i hi
    simp only [Set.mem_iUnion, mem_closedOrthantSet_iff] at hξ
    obtain ⟨k, hrk, hk⟩ := hξ
    have hval := hk i
    rwa [signMatrix_mulVec_apply, signDiag_eq_one_of_mem_posIndexSet (hrk hi), one_mul] at hval

/-- Orthant-transformed structure matrix $A^{(r)} := J^{(r)} \hat{C} C \hat{C}^{-1} J^{(r)}$. -/
noncomputable def structureMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n) :
    Matrix (Fin n) (Fin n) ℝ :=
  signMatrix r * externalDiag C * C * (externalDiag C)⁻¹ * signMatrix r

theorem structureMatrix_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n) :
    structureMatrix C r = signMatrix r * externalDiag C * C * (externalDiag C)⁻¹ * signMatrix r :=
  rfl

/-- Explicit entry formula $a^{(r)}_{il} = j^{(r)}_{ii} \hat{c}_{ii} c_{il} \hat{c}_{ll}^{-1}
j^{(r)}_{ll}$ for a valid cross-holding matrix `C`. -/
theorem structureMatrix_apply {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (r : Orthant n) (i l : Fin n) :
    structureMatrix C r i l =
      signDiag r i * externalShare C i * C i l * (externalShare C l)⁻¹ * signDiag r l := by
  rw [structureMatrix_def, hC.inv_externalDiag]
  simp [signMatrix_def, externalDiag_def, Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc]

/-- Diagonal entries of `structureMatrix C r` vanish for any cross-holding matrix `C`. -/
theorem structureMatrix_diag_eq_zero {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (r : Orthant n) (i : Fin n) :
    structureMatrix C r i i = 0 := by
  rw [structureMatrix_apply hC, hC.diag_zero i]; ring

/-- Absolute value of an entry of `structureMatrix C r` equals
$\hat{c}_{ii} c_{il} \hat{c}_{ll}^{-1}$ independently of the orthant `r`. -/
theorem abs_structureMatrix_apply {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (r : Orthant n) (i l : Fin n) :
    |structureMatrix C r i l| = externalShare C i * C i l * (externalShare C l)⁻¹ := by
  rw [structureMatrix_apply hC, abs_mul, abs_mul, abs_mul, abs_mul, abs_signDiag, abs_signDiag,
    abs_of_nonneg (hC.externalShare_nonneg i), abs_of_nonneg (hC.entry_nonneg i l),
    abs_of_nonneg (inv_nonneg.mpr (hC.externalShare_nonneg l)), one_mul, mul_one]

/-- State-dependent offset vector
$$b^{(r)}(X) := J^{(r)}\Bigl[(\hat{C} C \hat{C}^{-1} - I)\underline{v}
  + \hat{C}\bigl(D p - U(J^{(r)} X) - \mathbf{1}\tfrac{\beta}{2}\bigr)\Bigr].$$ -/
noncomputable def offsetVec {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    (r : Orthant n) (X : Fin n → ℝ) : Fin n → ℝ :=
  signMatrix r *ᵥ
    ((externalDiag C * C * (externalDiag C)⁻¹ - 1) *ᵥ vThreshold +
      externalDiag C *ᵥ (D *ᵥ p - bangBangInput β (signMatrix r *ᵥ X) - bangBangOffset n β))

theorem offsetVec_def {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin m) ℝ)
    (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ) (r : Orthant n) (X : Fin n → ℝ) :
    offsetVec C D p vThreshold β r X =
      signMatrix r *ᵥ
        ((externalDiag C * C * (externalDiag C)⁻¹ - 1) *ᵥ vThreshold +
          externalDiag C *ᵥ (D *ᵥ p - bangBangInput β (signMatrix r *ᵥ X) - bangBangOffset n β)) :=
  rfl

/-- General coordinate formula for `offsetVec C D p vThreshold β r X i` factoring out
`signDiag r i * externalShare C i` when `C` is a cross-holding matrix. -/
theorem IsCrossHoldingMatrix.offsetVec_apply {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    (vThreshold : Fin n → ℝ) (β : ℝ) (r : Orthant n) (X : Fin n → ℝ) (i : Fin n) :
    offsetVec C D p vThreshold β r X i =
      signDiag r i * externalShare C i *
        ((D *ᵥ p) i - (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i -
          (bangBangInput β (signMatrix r *ᵥ X) + bangBangOffset n β) i) := by
  have hmat : externalDiag C * C * (externalDiag C)⁻¹ - 1 =
      -(externalDiag C * ((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹)) := by
    rw [Matrix.mul_sub, hC.externalDiag_mul_inv, ← Matrix.mul_assoc, neg_sub]
  rw [offsetVec_def, signMatrix_mulVec_apply, Pi.add_apply, hmat, Matrix.neg_mulVec,
    ← Matrix.mulVec_mulVec, Pi.neg_apply, externalDiag_mulVec_apply, externalDiag_mulVec_apply,
    sub_sub (D *ᵥ p), Pi.sub_apply]
  ring

/-- For a healthy index `i ∈ posIndexSet r` and `0 ≤ X i`, the failure penalty vanishes and
`offsetVec C D p vThreshold β r X i` simplifies to
$\hat{c}_{ii} \bigl((D p)_i - ((\hat{C}^{-1} - C \hat{C}^{-1})\underline{v})_i\bigr)$. -/
theorem offsetVec_apply_of_mem_posIndexSet {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    (vThreshold : Fin n → ℝ) (β : ℝ) {r : Orthant n} {X : Fin n → ℝ} {i : Fin n}
    (hi : i ∈ posIndexSet r) (hX : 0 ≤ X i) :
    offsetVec C D p vThreshold β r X i =
      externalShare C i *
        ((D *ᵥ p) i - (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i) := by
  have hJX : 0 ≤ (signMatrix r *ᵥ X) i := by
    rwa [signMatrix_mulVec_apply, signDiag_eq_one_of_mem_posIndexSet hi, one_mul]
  rw [hC.offsetVec_apply, signDiag_eq_one_of_mem_posIndexSet hi,
    bangBangInput_add_offset_of_nonneg β hJX]
  ring

/-- For a failed index `i ∈ negIndexSet r` with strictly positive transformed state `0 < X i`
(so $x_i = -X_i < 0$), the failure penalty equals `β` and `offsetVec C D p vThreshold β r X i`
simplifies to
$\hat{c}_{ii} \bigl(((\hat{C}^{-1} - C \hat{C}^{-1})\underline{v})_i + \beta - (D p)_i\bigr)$. -/
theorem offsetVec_apply_of_mem_negIndexSet {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    (vThreshold : Fin n → ℝ) (β : ℝ) {r : Orthant n} {X : Fin n → ℝ} {i : Fin n}
    (hi : i ∈ negIndexSet r) (hX : 0 < X i) :
    offsetVec C D p vThreshold β r X i =
      externalShare C i *
        ((((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i + β - (D *ᵥ p) i) := by
  have hJX : (signMatrix r *ᵥ X) i < 0 := by
    rw [signMatrix_mulVec_apply, signDiag_eq_neg_one_of_mem_negIndexSet hi, neg_one_mul,
      neg_lt_zero]
    exact hX
  rw [hC.offsetVec_apply, signDiag_eq_neg_one_of_mem_negIndexSet hi,
    bangBangInput_add_offset_of_lt_zero β hJX]
  ring

/-- At the boundary value `X i = 0` for a failed index `i ∈ negIndexSet r`, `(signMatrix r *ᵥ X) i`
equals `0` rather than being strictly negative, so the failure penalty term vanishes and
`offsetVec C D p vThreshold β r X i` equals
$\hat{c}_{ii} \bigl(((\hat{C}^{-1} - C \hat{C}^{-1})\underline{v})_i - (D p)_i\bigr)$. -/
theorem offsetVec_apply_zero_of_mem_negIndexSet {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    (vThreshold : Fin n → ℝ) (β : ℝ) {r : Orthant n} {X : Fin n → ℝ} {i : Fin n}
    (hi : i ∈ negIndexSet r) (hX : X i = 0) :
    offsetVec C D p vThreshold β r X i =
      externalShare C i *
        ((((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i - (D *ᵥ p) i) := by
  have hJX : 0 ≤ (signMatrix r *ᵥ X) i := by
    rw [signMatrix_mulVec_apply, hX, mul_zero]
  rw [hC.offsetVec_apply, signDiag_eq_neg_one_of_mem_negIndexSet hi,
    bangBangInput_add_offset_of_nonneg β hJX]
  ring

/-- Whenever both `signMatrix r *ᵥ X` and `signMatrix r *ᵥ Y` lie in `orthantSet r`, `offsetVec`
takes the same constant vector value at `X` and at `Y`. -/
theorem offsetVec_eq_of_signMatrix_mulVec_mem_orthantSet {n m : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    (vThreshold : Fin n → ℝ) (β : ℝ) {r : Orthant n} {X Y : Fin n → ℝ}
    (hX : signMatrix r *ᵥ X ∈ orthantSet r) (hY : signMatrix r *ᵥ Y ∈ orthantSet r) :
    offsetVec C D p vThreshold β r X = offsetVec C D p vThreshold β r Y := by
  have hU : bangBangInput β (signMatrix r *ᵥ X) = bangBangInput β (signMatrix r *ᵥ Y) := by
    ext i
    rw [bangBangInput_apply, bangBangInput_apply]
    by_cases hri : r i = true
    · have hi : i ∈ posIndexSet r := mem_posIndexSet.mpr hri
      rw [ite_eq_right (not_lt.mpr (hX.1 i hi)), ite_eq_right (not_lt.mpr (hY.1 i hi))]
    · have hi : i ∈ negIndexSet r := mem_negIndexSet.mpr (Bool.eq_false_iff.mpr hri)
      rw [ite_eq_left (hX.2 i hi), ite_eq_left (hY.2 i hi)]
  rw [offsetVec_def, offsetVec_def, hU]

/-- One-step positive-orthant dynamics $X(t + 1) = A^{(r)} X(t) + b^{(r)}(X(t))$. -/
noncomputable def orthantErrorStep {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    (r : Orthant n) (X : Fin n → ℝ) : Fin n → ℝ :=
  structureMatrix C r *ᵥ X + offsetVec C D p vThreshold β r X

theorem orthantErrorStep_def {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    (r : Orthant n) (X : Fin n → ℝ) :
    orthantErrorStep C D p vThreshold β r X =
      structureMatrix C r *ᵥ X + offsetVec C D p vThreshold β r X := rfl

@[simp, grind =]
theorem orthantErrorStep_apply {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    (r : Orthant n) (X : Fin n → ℝ) (i : Fin n) :
    orthantErrorStep C D p vThreshold β r X i =
      (structureMatrix C r *ᵥ X) i + offsetVec C D p vThreshold β r X i := rfl

/-- Discrete-time positive-orthant trajectory $t \mapsto X(t)$ starting from `X₀`. -/
noncomputable def orthantErrorTrajectory {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    (r : Orthant n) (X₀ : Fin n → ℝ) : ℕ → (Fin n → ℝ)
  | 0 => X₀
  | t + 1 => orthantErrorStep C D p vThreshold β r
      (orthantErrorTrajectory C D p vThreshold β r X₀ t)

@[simp, grind =]
theorem orthantErrorTrajectory_zero {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    (r : Orthant n) (X₀ : Fin n → ℝ) :
    orthantErrorTrajectory C D p vThreshold β r X₀ 0 = X₀ := rfl

@[simp, grind =]
theorem orthantErrorTrajectory_succ {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    (r : Orthant n) (X₀ : Fin n → ℝ) (t : ℕ) :
    orthantErrorTrajectory C D p vThreshold β r X₀ (t + 1) =
      orthantErrorStep C D p vThreshold β r
        (orthantErrorTrajectory C D p vThreshold β r X₀ t) := rfl

/-- Market-value output map $v = J^{(r)} X + \underline{v}$ of the orthant-transformed system. -/
def orthantMarketOutput {n : ℕ} (vThreshold : Fin n → ℝ) (r : Orthant n) (X : Fin n → ℝ) :
    Fin n → ℝ :=
  signMatrix r *ᵥ X + vThreshold

theorem orthantMarketOutput_def {n : ℕ} (vThreshold : Fin n → ℝ) (r : Orthant n) (X : Fin n → ℝ) :
    orthantMarketOutput vThreshold r X = signMatrix r *ᵥ X + vThreshold := rfl

@[simp, grind =]
theorem orthantMarketOutput_apply {n : ℕ} (vThreshold : Fin n → ℝ) (r : Orthant n)
    (X : Fin n → ℝ) (i : Fin n) :
    orthantMarketOutput vThreshold r X i = signDiag r i * X i + vThreshold i := by
  simp [orthantMarketOutput_def]

/-- Exact one-step conjugacy $X(t + 1) = J^{(r)} x(t + 1)$ between `orthantErrorStep` and
`errorStep` under the involutive transformation $X = J^{(r)} x$. -/
theorem orthantErrorStep_signMatrix_mulVec {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    (r : Orthant n) (x : Fin n → ℝ) :
    orthantErrorStep C D p vThreshold β r (signMatrix r *ᵥ x) =
      signMatrix r *ᵥ errorStep C D p vThreshold β x := by
  rw [orthantErrorStep_def, structureMatrix_def, offsetVec_def, errorStep_def,
    signMatrix_mulVec_signMatrix_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc ( _ * _ * _ ),
    signMatrix_mul_self, Matrix.mul_one]
  simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc, add_assoc]

/-- Inverse one-step conjugacy $J^{(r)} X(t + 1) = x(t + 1)$ recovering `errorStep` from
`orthantErrorStep`. -/
theorem signMatrix_mulVec_orthantErrorStep {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    (r : Orthant n) (X : Fin n → ℝ) :
    signMatrix r *ᵥ orthantErrorStep C D p vThreshold β r X =
      errorStep C D p vThreshold β (signMatrix r *ᵥ X) := by
  have h := congrArg (signMatrix r *ᵥ ·)
    (orthantErrorStep_signMatrix_mulVec C D p vThreshold β r (signMatrix r *ᵥ X))
  simpa only [signMatrix_mulVec_signMatrix_mulVec] using h

/-- Exact trajectory conjugacy $X(t) = J^{(r)} x(t)$ between `orthantErrorTrajectory` and
`errorTrajectory`. -/
theorem orthantErrorTrajectory_signMatrix_mulVec {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    (r : Orthant n) (x₀ : Fin n → ℝ) (t : ℕ) :
    orthantErrorTrajectory C D p vThreshold β r (signMatrix r *ᵥ x₀) t =
      signMatrix r *ᵥ errorTrajectory C D p vThreshold β x₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [orthantErrorTrajectory_succ, errorTrajectory_succ, ih, orthantErrorStep_signMatrix_mulVec]

/-- Exact input-output trajectory identity $J^{(r)} X(t) + \underline{v} = \hat{C} V(t)$ relating
`orthantMarketOutput` along `orthantErrorTrajectory` to `marketValue` along `equityTrajectory` for
any valid cross-holding matrix `C`. -/
theorem orthantMarketOutput_orthantErrorTrajectory {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    (vThreshold : Fin n → ℝ) (β : ℝ) (r : Orthant n) (V₀ : Fin n → ℝ) (t : ℕ) :
    orthantMarketOutput vThreshold r
      (orthantErrorTrajectory C D p vThreshold β r
        (signMatrix r *ᵥ marketError vThreshold (marketValue C V₀)) t) =
      marketValue C (equityTrajectory C D p vThreshold β V₀ t) := by
  rw [orthantMarketOutput_def, orthantErrorTrajectory_signMatrix_mulVec,
    signMatrix_mulVec_signMatrix_mulVec, ← marketError_marketValue_equityTrajectory hC,
    marketError_add_vThreshold]

/-! ### 4. Block-partition submatrices, subvectors, and hyperbox -/

/-- Healthy-component subvector $X_+ = [X_i]_{i \in \mathcal{P}^{(r)}}$ of a state `X`. -/
def statePos {n : ℕ} (r : Orthant n) (X : Fin n → ℝ) : {i // i ∈ posIndexSet r} → ℝ :=
  fun i ↦ X i.1

theorem statePos_def {n : ℕ} (r : Orthant n) (X : Fin n → ℝ) :
    statePos r X = fun i ↦ X i.1 := rfl

@[simp, grind =]
theorem statePos_apply {n : ℕ} (r : Orthant n) (X : Fin n → ℝ) (i : {i // i ∈ posIndexSet r}) :
    statePos r X i = X i.1 := rfl

/-- Membership `X ∈ safeSubspace r` holds if and only if every coordinate of `statePos r X` is
nonnegative. -/
theorem mem_safeSubspace_iff_statePos_nonneg {n : ℕ} {r : Orthant n} {X : Fin n → ℝ} :
    X ∈ safeSubspace r ↔ ∀ i, 0 ≤ statePos r X i :=
  ⟨fun h i ↦ h i.1 i.2, fun h i hi ↦ h ⟨i, hi⟩⟩

/-- Failed-component subvector $X_- = [X_l]_{l \in \mathcal{N}^{(r)}}$ of a state `X`. -/
def stateNeg {n : ℕ} (r : Orthant n) (X : Fin n → ℝ) : {l // l ∈ negIndexSet r} → ℝ :=
  fun l ↦ X l.1

theorem stateNeg_def {n : ℕ} (r : Orthant n) (X : Fin n → ℝ) :
    stateNeg r X = fun l ↦ X l.1 := rfl

@[simp, grind =]
theorem stateNeg_apply {n : ℕ} (r : Orthant n) (X : Fin n → ℝ) (l : {l // l ∈ negIndexSet r}) :
    stateNeg r X l = X l.1 := rfl

/-- Healthy-component subvector $b^{(r)}_+(X) = [b^{(r)}_i(X)]_{i \in \mathcal{P}^{(r)}}$ of
`offsetVec`. -/
noncomputable def offsetVecPos {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    (r : Orthant n) (X : Fin n → ℝ) : {i // i ∈ posIndexSet r} → ℝ :=
  fun i ↦ offsetVec C D p vThreshold β r X i.1

theorem offsetVecPos_def {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    (r : Orthant n) (X : Fin n → ℝ) :
    offsetVecPos C D p vThreshold β r X = fun i ↦ offsetVec C D p vThreshold β r X i.1 := rfl

@[simp, grind =]
theorem offsetVecPos_apply {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    (r : Orthant n) (X : Fin n → ℝ) (i : {i // i ∈ posIndexSet r}) :
    offsetVecPos C D p vThreshold β r X i = offsetVec C D p vThreshold β r X i.1 := rfl

/-- Row-extracted submatrix $\hat{A}^{(r)} := [A^{(r)}_{i \bullet}]_{i \in \mathcal{P}^{(r)}}$
consisting of the healthy rows of `structureMatrix C r`. -/
noncomputable def submatrixPosRows {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n) :
    Matrix {i // i ∈ posIndexSet r} (Fin n) ℝ :=
  fun i j ↦ structureMatrix C r i.1 j

theorem submatrixPosRows_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n) :
    submatrixPosRows C r = fun i j ↦ structureMatrix C r i.1 j := rfl

@[simp, grind =]
theorem submatrixPosRows_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n)
    (i : {i // i ∈ posIndexSet r}) (j : Fin n) :
    submatrixPosRows C r i j = structureMatrix C r i.1 j := rfl

/-- Healthy-to-healthy principal block $A^{(r)}_+ := [a^{(r)}_{ij}]_{i, j \in \mathcal{P}^{(r)}}$
of `structureMatrix C r`. -/
noncomputable def submatrixPosPos {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n) :
    Matrix {i // i ∈ posIndexSet r} {j // j ∈ posIndexSet r} ℝ :=
  fun i j ↦ structureMatrix C r i.1 j.1

theorem submatrixPosPos_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n) :
    submatrixPosPos C r = fun i j ↦ structureMatrix C r i.1 j.1 := rfl

@[simp, grind =]
theorem submatrixPosPos_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n)
    (i j : {i // i ∈ posIndexSet r}) :
    submatrixPosPos C r i j = structureMatrix C r i.1 j.1 := rfl

/-- Healthy-to-failed coupling block $A^{(r)}_- := [a^{(r)}_{il}]_{i \in \mathcal{P}^{(r)},
l \in \mathcal{N}^{(r)}}$ of `structureMatrix C r`. -/
noncomputable def submatrixPosNeg {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n) :
    Matrix {i // i ∈ posIndexSet r} {l // l ∈ negIndexSet r} ℝ :=
  fun i l ↦ structureMatrix C r i.1 l.1

theorem submatrixPosNeg_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n) :
    submatrixPosNeg C r = fun i l ↦ structureMatrix C r i.1 l.1 := rfl

@[simp, grind =]
theorem submatrixPosNeg_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n)
    (i : {i // i ∈ posIndexSet r}) (l : {l // l ∈ negIndexSet r}) :
    submatrixPosNeg C r i l = structureMatrix C r i.1 l.1 := rfl

/-- For any cross-holding matrix `C`, the healthy-to-healthy block `submatrixPosPos C r` is
entrywise nonnegative. -/
theorem submatrixPosPos_isEntrywiseNonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (r : Orthant n) :
    (submatrixPosPos C r).IsEntrywiseNonneg := by
  intro i j
  rw [submatrixPosPos_apply, structureMatrix_apply hC, signDiag_eq_one_of_mem_posIndexSet i.2,
    signDiag_eq_one_of_mem_posIndexSet j.2, one_mul, mul_one]
  exact mul_nonneg (mul_nonneg (hC.externalShare_nonneg i.1) (hC.entry_nonneg i.1 j.1))
    (inv_nonneg.mpr (hC.externalShare_nonneg j.1))

/-- For any cross-holding matrix `C`, every entry of the healthy-to-failed coupling block
`submatrixPosNeg C r` is nonpositive. -/
theorem submatrixPosNeg_entry_nonpos {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (r : Orthant n) (i : {i // i ∈ posIndexSet r})
    (l : {l // l ∈ negIndexSet r}) :
    submatrixPosNeg C r i l ≤ 0 := by
  rw [submatrixPosNeg_apply, structureMatrix_apply hC, signDiag_eq_one_of_mem_posIndexSet i.2,
    signDiag_eq_neg_one_of_mem_negIndexSet l.2, one_mul, mul_neg_one, neg_nonpos]
  exact mul_nonneg (mul_nonneg (hC.externalShare_nonneg i.1) (hC.entry_nonneg i.1 l.1))
    (inv_nonneg.mpr (hC.externalShare_nonneg l.1))

/-- Exact healthy-block recurrence
$X_+(t + 1) = A^{(r)}_+ X_+(t) + A^{(r)}_- X_-(t) + b^{(r)}_+(X(t))$. -/
theorem statePos_orthantErrorStep_eq {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    (r : Orthant n) (X : Fin n → ℝ) :
    statePos r (orthantErrorStep C D p vThreshold β r X) =
      submatrixPosPos C r *ᵥ statePos r X + submatrixPosNeg C r *ᵥ stateNeg r X +
        offsetVecPos C D p vThreshold β r X := by
  ext i
  simp only [statePos_apply, orthantErrorStep_apply, Pi.add_apply, offsetVecPos_apply,
    Matrix.mulVec, dotProduct, submatrixPosPos_apply, submatrixPosNeg_apply, stateNeg_apply]
  have hsplit : (∑ k : Fin n, structureMatrix C r i.1 k * X k) =
      (∑ k ∈ posIndexSet r, structureMatrix C r i.1 k * X k) +
        ∑ k ∈ negIndexSet r, structureMatrix C r i.1 k * X k := by
    rw [← Finset.sum_union (disjoint_posIndexSet_negIndexSet r), posIndexSet_union_negIndexSet]
  rw [hsplit, Finset.sum_coe_sort (posIndexSet r) (fun k ↦ structureMatrix C r i.1 k * X k),
    Finset.sum_coe_sort (negIndexSet r) (fun k ↦ structureMatrix C r i.1 k * X k)]

/-- Trajectory form of the healthy-block recurrence along `orthantErrorTrajectory`. -/
theorem statePos_orthantErrorTrajectory_succ {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    (r : Orthant n) (X₀ : Fin n → ℝ) (t : ℕ) :
    statePos r (orthantErrorTrajectory C D p vThreshold β r X₀ (t + 1)) =
      submatrixPosPos C r *ᵥ statePos r (orthantErrorTrajectory C D p vThreshold β r X₀ t) +
        submatrixPosNeg C r *ᵥ stateNeg r (orthantErrorTrajectory C D p vThreshold β r X₀ t) +
        offsetVecPos C D p vThreshold β r (orthantErrorTrajectory C D p vThreshold β r X₀ t) :=
  statePos_orthantErrorStep_eq C D p vThreshold β r
    (orthantErrorTrajectory C D p vThreshold β r X₀ t)

/-- Upper-bounded hyperbox constraint $H := \{X_- \in \mathbb{R}^{|\mathcal{N}^{(r)}|} \mid
\forall l \in \mathcal{N}^{(r)}, X_l \le \bar{X}_l\}$ on the failed-component subvector. -/
def inHyperbox {n : ℕ} (r : Orthant n) (XBar : {l // l ∈ negIndexSet r} → ℝ)
    (XMinus : {l // l ∈ negIndexSet r} → ℝ) : Prop :=
  ∀ l, XMinus l ≤ XBar l

theorem inHyperbox_def {n : ℕ} (r : Orthant n)
    (XBar XMinus : {l // l ∈ negIndexSet r} → ℝ) :
    inHyperbox r XBar XMinus ↔ ∀ l, XMinus l ≤ XBar l := Iff.rfl

@[simp, grind =]
theorem inHyperbox_iff {n : ℕ} {r : Orthant n}
    {XBar XMinus : {l // l ∈ negIndexSet r} → ℝ} :
    inHyperbox r XBar XMinus ↔ ∀ l, XMinus l ≤ XBar l := Iff.rfl

/-- Because `submatrixPosNeg C r` has nonpositive entries when `C` is a cross-holding matrix,
bounding `XMinus` above by `XBar` (`inHyperbox r XBar XMinus`) bounds
`submatrixPosNeg C r *ᵥ XMinus` below by `submatrixPosNeg C r *ᵥ XBar`. -/
theorem submatrixPosNeg_mulVec_le_of_inHyperbox {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) {r : Orthant n}
    {XBar XMinus : {l // l ∈ negIndexSet r} → ℝ} (hH : inHyperbox r XBar XMinus)
    (i : {i // i ∈ posIndexSet r}) :
    (submatrixPosNeg C r *ᵥ XBar) i ≤ (submatrixPosNeg C r *ᵥ XMinus) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun l _ ↦
    mul_le_mul_of_nonpos_left (hH l) (submatrixPosNeg_entry_nonpos hC r i l)

end FinancialNetwork

end Papers.arxiv_2305_00838
