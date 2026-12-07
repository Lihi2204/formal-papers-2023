module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenghua Duan, Chun Liu, and Xingye Yue,
   "The Cumulative Distribution Function Based Method for Random Drift Model",
   arXiv:2310.17117 (CDF20231015.tex), https://arxiv.org/abs/2310.17117.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteElement.DiscreteMaxPrinciple

/-!
# Revised Finite Difference Scheme (rFDM) for the Random Drift CDF Model

This module formalizes Sections 2 and 3 of Duan, Liu, and Yue (`CDF20231015.tex`,
`arXiv:2310.17117v1`):

1. **Grid, diffusion coefficients, differences, and recovered PDF (Section 2)**:
   `gridStep`, `gridPoint`, `midPoint`, `diffCoeff`, boundary-revised coefficients
   `rFdmDiffCoeff` (`a_{1/2} = a_{K-1/2} = 0`), `forwardDiff`, `upwindDiff`, `rFdmResidual`,
   `rFdmEquation`, and `rFdmRecoveredPdf`.
2. **M-matrix structure, stability, positivity, `[0, 1]`-invariance, and monotonicity (Section 3)**:
   `rFdmStepMatrix`, `rFdmStep`, `rFdmIter`, `rFdmStep_iff_rFdmEquation`,
   Z-matrix, strict row diagonal dominance (`rowDomMargin = 1`), P-matrix, nonsingular M-matrix,
   and monotone matrix properties for arbitrary `M : ℝ → ℝ`, `ℓ_∞` unconditional stability,
   positivity, `[0, 1]`-invariance, CDF monotonicity via the increment matrix on cell
   probabilities, and explicit zero-entry counterexamples for `(B⁻¹)`.
3. **Conservation laws and pure-drift steady states (Section 3 and Remark 2.1)**:
   `discreteCellProb`, `discreteTotalProb`, `discreteTotalProb_rFdmIter`, `discreteExpectation`,
   `discreteExpectation_rFdmIter_pureDrift`, `rFdmStep_pureDrift_interior_indep_bdry`,
   `rFdmStep_pureDrift_eq_self_iff`, and concrete `K = 3, τ = 1` non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2310_17117.gridStep`, `Papers.arxiv_2310_17117.gridPoint`,
  `Papers.arxiv_2310_17117.midPoint`, `Papers.arxiv_2310_17117.diffCoeff`,
  `Papers.arxiv_2310_17117.rFdmDiffCoeff`, `Papers.arxiv_2310_17117.forwardDiff`,
  `Papers.arxiv_2310_17117.upwindDiff`, `Papers.arxiv_2310_17117.rFdmResidual`,
  `Papers.arxiv_2310_17117.rFdmEquation`, `Papers.arxiv_2310_17117.rFdmRecoveredPdf`.
- `Papers.arxiv_2310_17117.rFdmStepMatrix`, `Papers.arxiv_2310_17117.rFdmStep`,
  `Papers.arxiv_2310_17117.rFdmIter`,
  `Papers.arxiv_2310_17117.rFdmStepMatrix_mulVec_rFdmStep`,
  `Papers.arxiv_2310_17117.rFdmStep_iff_rFdmEquation`.
- `Papers.arxiv_2310_17117.isZMatrix_rFdmStepMatrix`,
  `Papers.arxiv_2310_17117.isStrictlyRowDiagDominant_rFdmStepMatrix`,
  `Papers.arxiv_2310_17117.isPMatrix_rFdmStepMatrix`,
  `Papers.arxiv_2310_17117.isNonsingularMMatrix_rFdmStepMatrix`,
  `Papers.arxiv_2310_17117.isMonotone_rFdmStepMatrix`,
  `Papers.arxiv_2310_17117.norm_rFdmIter_le`,
  `Papers.arxiv_2310_17117.rFdmIter_nonneg`,
  `Papers.arxiv_2310_17117.rFdmIter_mem_Icc`,
  `Papers.arxiv_2310_17117.rFdmIter_monotone`,
  `Papers.arxiv_2310_17117.rFdmStepMatrix_inv_zero_one_eq_zero`,
  `Papers.arxiv_2310_17117.rFdmStepMatrix_pureDrift_inv_one_zero_eq_zero`.
- `Papers.arxiv_2310_17117.discreteCellProb`,
  `Papers.arxiv_2310_17117.discreteTotalProb`,
  `Papers.arxiv_2310_17117.discreteTotalProb_rFdmIter`,
  `Papers.arxiv_2310_17117.discreteExpectation`,
  `Papers.arxiv_2310_17117.discreteExpectation_rFdmStep_pureDrift`,
  `Papers.arxiv_2310_17117.discreteExpectation_rFdmIter_pureDrift`,
  `Papers.arxiv_2310_17117.rFdmStep_pureDrift_interior_indep_bdry`,
  `Papers.arxiv_2310_17117.rFdmIter_pureDrift_interior_indep_bdry`,
  `Papers.arxiv_2310_17117.rFdmStep_pureDrift_eq_self_iff`,
  `Papers.arxiv_2310_17117.rFdmStep_pureDrift_cdf_steady_iff`.
- `Papers.arxiv_2310_17117.rFdm_concrete_three_signChange_witness`,
  `Papers.arxiv_2310_17117.rFdm_concrete_three_pureDrift_witness`.

## Source correspondence

- `CDF20231015.tex`:
  - Section 2 (lines 495–541): grid (`gridStep`, `gridPoint`, `midPoint`),
    Eq. (2.1) (`forwardDiff`, `upwindDiff`), `diffCoeff`, Eq. (2.3)
    (`rFdmDiffCoeff`), Eq. (2.2) (`rFdmResidual`, `rFdmEquation`), Eq. (2.4)
    (`rFdmRecoveredPdf`), and Remark 2.1 (`rFdmStep_pureDrift_interior_indep_bdry`).
  - Section 3 (lines 542–543, 689–759):
    - Theorem 3.1 (lines 689–723, Eq. (3.1)): `rFdmStepMatrix`,
      `rFdmStep_iff_rFdmEquation`, `isZMatrix_rFdmStepMatrix`,
      `isStrictlyRowDiagDominant_rFdmStepMatrix`, `isPMatrix_rFdmStepMatrix`,
      `isNonsingularMMatrix_rFdmStepMatrix`, `isMonotone_rFdmStepMatrix`,
      `norm_rFdmIter_le`, `rFdmIter_nonneg`, `rFdmIter_mem_Icc`, `rFdmIter_monotone`,
      `rFdmStepMatrix_inv_zero_one_eq_zero`, and `rFdmStepMatrix_pureDrift_inv_one_zero_eq_zero`.
    - Theorem 3.2 (lines 725–759, Eq. (3.2)): `discreteCellProb`,
      `discreteTotalProb`, `discreteTotalProb_rFdmIter`, `discreteExpectation`,
      `discreteExpectation_rFdmStep_pureDrift`, `discreteExpectation_rFdmIter_pureDrift`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2310_17117

/-! ### 1. Spatial Grid, Diffusion Coefficients, and Difference Operators -/

section GridAndOperators

/-- Spatial step size `h = 1 / K` for a uniform partition of `[0, 1]` into `K` subintervals. -/
@[expose] noncomputable def gridStep (K : ℕ) : ℝ := 1 / (K : ℝ)
theorem gridStep_def (K : ℕ) : gridStep K = 1 / (K : ℝ) := rfl
@[simp, grind =] theorem gridStep_apply (K : ℕ) : gridStep K = 1 / (K : ℝ) := rfl

/-- The step size `gridStep K` is strictly positive whenever `1 ≤ K`. -/
theorem gridStep_pos {K : ℕ} (hK : 1 ≤ K) : 0 < gridStep K := by rw [gridStep_apply]; positivity

/-- The step size `gridStep K` is nonzero whenever `1 ≤ K`. -/
theorem gridStep_ne_zero {K : ℕ} (hK : 1 ≤ K) : gridStep K ≠ 0 := (gridStep_pos hK).ne'

/-- Spatial grid point `x_i = i / K`. -/
@[expose] noncomputable def gridPoint (K i : ℕ) : ℝ := (i : ℝ) / K
theorem gridPoint_def (K i : ℕ) : gridPoint K i = (i : ℝ) / K := rfl
@[simp, grind =] theorem gridPoint_apply (K i : ℕ) : gridPoint K i = (i : ℝ) / K := rfl

/-- Spatial midpoint `x_{i - 1/2} = (i - 1/2) / K`. -/
@[expose] noncomputable def midPoint (K i : ℕ) : ℝ := ((i : ℝ) - 1 / 2) / K
theorem midPoint_def (K i : ℕ) : midPoint K i = ((i : ℝ) - 1 / 2) / K := rfl
@[simp, grind =] theorem midPoint_apply (K i : ℕ) : midPoint K i = ((i : ℝ) - 1 / 2) / K := rfl

/-- For `1 ≤ i ≤ K`, `midPoint K i` lies strictly in `(0, 1)`. -/
theorem midPoint_mem_Ioo {K i : ℕ} (hi1 : 1 ≤ i) (hiK : i ≤ K) :
    midPoint K i ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [midPoint_apply]
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (hi1.trans hiK)
  have hi_ge : (1 : ℝ) ≤ i := by exact_mod_cast hi1
  have hi_le : (i : ℝ) ≤ K := by exact_mod_cast hiK
  exact ⟨div_pos (by linarith) hKpos, (div_lt_one hKpos).mpr (by linarith)⟩

/-- Degenerate Wright–Fisher diffusion coefficient `a(x) = x * (1 - x)`. -/
@[expose] def diffCoeff (x : ℝ) : ℝ := x * (1 - x)
theorem diffCoeff_def (x : ℝ) : diffCoeff x = x * (1 - x) := rfl
@[simp, grind =] theorem diffCoeff_apply (x : ℝ) : diffCoeff x = x * (1 - x) := rfl

/-- The diffusion coefficient `diffCoeff x` is nonnegative on `[0, 1]`. -/
theorem diffCoeff_nonneg_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ diffCoeff x :=
  mul_nonneg hx.1 (sub_nonneg.mpr hx.2)

/-- The diffusion coefficient `diffCoeff x` is strictly positive on `(0, 1)`. -/
theorem diffCoeff_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 < diffCoeff x :=
  mul_pos hx.1 (sub_pos.mpr hx.2)

/-- Boundary-revised diffusion coefficient `a_{i - 1/2}`: equals `a(x_{i - 1/2})` for
`2 ≤ i < K`, and `0` at `i ≤ 1` or `K ≤ i` (so `a_{1/2} = a_{K - 1/2} = 0`). -/
@[expose] noncomputable def rFdmDiffCoeff (K i : ℕ) : ℝ :=
  if i ≤ 1 ∨ K ≤ i then 0 else diffCoeff (midPoint K i)

theorem rFdmDiffCoeff_def (K i : ℕ) :
    rFdmDiffCoeff K i = if i ≤ 1 ∨ K ≤ i then 0 else diffCoeff (midPoint K i) := rfl
@[simp, grind =] theorem rFdmDiffCoeff_zero (K : ℕ) : rFdmDiffCoeff K 0 = 0 := by
  simp [rFdmDiffCoeff_def]
@[simp, grind =] theorem rFdmDiffCoeff_one (K : ℕ) : rFdmDiffCoeff K 1 = 0 := by
  simp [rFdmDiffCoeff_def]
@[simp, grind =] theorem rFdmDiffCoeff_self (K : ℕ) : rFdmDiffCoeff K K = 0 := by
  simp [rFdmDiffCoeff_def]

/-- For `K ≤ i`, `rFdmDiffCoeff K i = 0`. -/
theorem rFdmDiffCoeff_of_le {K i : ℕ} (hi : K ≤ i) : rFdmDiffCoeff K i = 0 := by
  simp [rFdmDiffCoeff_def, hi]

/-- At interior midpoint indices `2 ≤ i < K`, `rFdmDiffCoeff K i = diffCoeff (midPoint K i)`. -/
theorem rFdmDiffCoeff_of_interior {K i : ℕ} (hi2 : 2 ≤ i) (hiK : i < K) :
    rFdmDiffCoeff K i = diffCoeff (midPoint K i) := by
  simp [rFdmDiffCoeff_def, show ¬ (i ≤ 1 ∨ K ≤ i) by omega]

/-- Every boundary-revised diffusion coefficient `rFdmDiffCoeff K i` is nonnegative. -/
theorem rFdmDiffCoeff_nonneg (K i : ℕ) : 0 ≤ rFdmDiffCoeff K i := by
  by_cases h : i ≤ 1 ∨ K ≤ i
  · simp [rFdmDiffCoeff_def, h]
  · rw [rFdmDiffCoeff_of_interior (by omega) (by omega)]
    exact (diffCoeff_pos_of_mem_Ioo (midPoint_mem_Ioo (by omega) (by omega))).le

/-- At interior midpoint indices `2 ≤ i < K`, `rFdmDiffCoeff K i` is strictly positive. -/
theorem rFdmDiffCoeff_pos_of_interior {K i : ℕ} (hi2 : 2 ≤ i) (hiK : i < K) :
    0 < rFdmDiffCoeff K i := by
  rw [rFdmDiffCoeff_of_interior hi2 hiK]
  exact diffCoeff_pos_of_mem_Ioo (midPoint_mem_Ioo (by omega) (by omega))

/-- First-order cell difference `D_h F_i = (F_i - F_{i-1}) / h` for `1 ≤ i ≤ K`, and `0` outside
`{1, ..., K}`. -/
@[expose] noncomputable def forwardDiff (K : ℕ) (F : Fin (K + 1) → ℝ) (i : ℕ) : ℝ :=
  if hi : 1 ≤ i ∧ i ≤ K then (F ⟨i, by omega⟩ - F ⟨i - 1, by omega⟩) / gridStep K else 0

theorem forwardDiff_def (K : ℕ) (F : Fin (K + 1) → ℝ) (i : ℕ) :
    forwardDiff K F i =
      if hi : 1 ≤ i ∧ i ≤ K then (F ⟨i, by omega⟩ - F ⟨i - 1, by omega⟩) / gridStep K else 0 :=
  rfl

/-- Evaluation of `forwardDiff` on `1 ≤ i ≤ K`. -/
theorem forwardDiff_of_mem {K i : ℕ} (F : Fin (K + 1) → ℝ) (hi1 : 1 ≤ i) (hiK : i ≤ K) :
    forwardDiff K F i = (F ⟨i, by omega⟩ - F ⟨i - 1, by omega⟩) / gridStep K := by
  simp [forwardDiff_def, hi1, hiK]

@[simp, grind =] theorem forwardDiff_zero (K : ℕ) (F : Fin (K + 1) → ℝ) :
    forwardDiff K F 0 = 0 := by simp [forwardDiff_def]

/-- Upwind first-order difference `D_h^{up} F_i` at interior index `0 < i < K`: equals
`D_h F_i` when `0 ≤ M(x_i)` and `D_h F_{i+1}` when `M(x_i) < 0` (and `0` outside `{1, ..., K-1}`).
-/
@[expose] noncomputable def upwindDiff (K : ℕ) (M : ℝ → ℝ) (F : Fin (K + 1) → ℝ) (i : ℕ) : ℝ :=
  if 0 < i ∧ i < K then
    if 0 ≤ M (gridPoint K i) then forwardDiff K F i else forwardDiff K F (i + 1)
  else 0

theorem upwindDiff_def (K : ℕ) (M : ℝ → ℝ) (F : Fin (K + 1) → ℝ) (i : ℕ) :
    upwindDiff K M F i =
      if 0 < i ∧ i < K then
        if 0 ≤ M (gridPoint K i) then forwardDiff K F i else forwardDiff K F (i + 1)
      else 0 := rfl

/-- Evaluation of `upwindDiff` when `0 < i < K` and `0 ≤ M(x_i)`. -/
theorem upwindDiff_of_nonneg {K i : ℕ} (M : ℝ → ℝ) (F : Fin (K + 1) → ℝ) (hi0 : 0 < i)
    (hiK : i < K) (hm : 0 ≤ M (gridPoint K i)) :
    upwindDiff K M F i = forwardDiff K F i := by
  simp only [upwindDiff_def, hi0, hiK, and_self, hm, ↓reduceIte]

/-- Evaluation of `upwindDiff` when `0 < i < K` and `M(x_i) < 0`. -/
theorem upwindDiff_of_neg {K i : ℕ} (M : ℝ → ℝ) (F : Fin (K + 1) → ℝ) (hi0 : 0 < i)
    (hiK : i < K) (hm : M (gridPoint K i) < 0) :
    upwindDiff K M F i = forwardDiff K F (i + 1) := by
  simp only [upwindDiff_def, hi0, hiK, and_self, hm.not_ge, ↓reduceIte]

/-- Residual of the revised finite-difference equation at node `i` advancing `Fprev` to `Fnext`
with time step `τ` and drift `M`. -/
@[expose] noncomputable def rFdmResidual (K : ℕ) (τ : ℝ) (M : ℝ → ℝ)
    (Fprev Fnext : Fin (K + 1) → ℝ) (i : Fin (K + 1)) : ℝ :=
  (Fnext i - Fprev i) / τ -
    (rFdmDiffCoeff K (i.1 + 1) * forwardDiff K Fnext (i.1 + 1) -
      rFdmDiffCoeff K i.1 * forwardDiff K Fnext i.1) / gridStep K +
    M (gridPoint K i.1) * upwindDiff K M Fnext i.1

theorem rFdmResidual_def (K : ℕ) (τ : ℝ) (M : ℝ → ℝ)
    (Fprev Fnext : Fin (K + 1) → ℝ) (i : Fin (K + 1)) :
    rFdmResidual K τ M Fprev Fnext i =
      (Fnext i - Fprev i) / τ -
        (rFdmDiffCoeff K (i.1 + 1) * forwardDiff K Fnext (i.1 + 1) -
          rFdmDiffCoeff K i.1 * forwardDiff K Fnext i.1) / gridStep K +
        M (gridPoint K i.1) * upwindDiff K M Fnext i.1 := rfl

@[simp, grind =] theorem rFdmResidual_apply (K : ℕ) (τ : ℝ) (M : ℝ → ℝ)
    (Fprev Fnext : Fin (K + 1) → ℝ) (i : Fin (K + 1)) :
    rFdmResidual K τ M Fprev Fnext i =
      (Fnext i - Fprev i) / τ -
        (rFdmDiffCoeff K (i.1 + 1) * forwardDiff K Fnext (i.1 + 1) -
          rFdmDiffCoeff K i.1 * forwardDiff K Fnext i.1) / gridStep K +
        M (gridPoint K i.1) * upwindDiff K M Fnext i.1 := rfl

/-- Interior discrete equation of the revised finite-difference scheme: `rFdmResidual = 0` at every
interior node `0 < i.1 < K`. -/
@[expose] def rFdmEquation (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) (Fprev Fnext : Fin (K + 1) → ℝ) : Prop :=
  ∀ i : Fin (K + 1), 0 < i.1 → i.1 < K → rFdmResidual K τ M Fprev Fnext i = 0

theorem rFdmEquation_def (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) (Fprev Fnext : Fin (K + 1) → ℝ) :
    rFdmEquation K τ M Fprev Fnext ↔
      ∀ i : Fin (K + 1), 0 < i.1 → i.1 < K → rFdmResidual K τ M Fprev Fnext i = 0 := Iff.rfl

@[simp, grind =] theorem rFdmEquation_iff (K : ℕ) (τ : ℝ) (M : ℝ → ℝ)
    (Fprev Fnext : Fin (K + 1) → ℝ) :
    rFdmEquation K τ M Fprev Fnext ↔
      ∀ i : Fin (K + 1), 0 < i.1 → i.1 < K → rFdmResidual K τ M Fprev Fnext i = 0 := Iff.rfl

/-- Recovered probability density `f_i` from the discrete CDF `F` for `3 ≤ K` (where the near-left
`i ∈ {0, 1}`, interior `2 ≤ i ≤ K - 2`, and near-right `i ∈ {K - 1, K}` index ranges are pairwise
disjoint; returns `0` for `K < 3`). -/
@[expose] noncomputable def rFdmRecoveredPdf (K : ℕ) (F : Fin (K + 1) → ℝ) (i : Fin (K + 1)) : ℝ :=
  if hK : 3 ≤ K then
    if hi1 : i.1 ≤ 1 then (F ⟨i.1 + 1, by omega⟩ - F i) / gridStep K
    else if hiK : K - 1 ≤ i.1 then (F i - F ⟨i.1 - 1, by omega⟩) / gridStep K
    else (F ⟨i.1 + 1, by omega⟩ - F ⟨i.1 - 1, by omega⟩) / (2 * gridStep K)
  else 0

theorem rFdmRecoveredPdf_def (K : ℕ) (F : Fin (K + 1) → ℝ) (i : Fin (K + 1)) :
    rFdmRecoveredPdf K F i =
      if hK : 3 ≤ K then
        if hi1 : i.1 ≤ 1 then (F ⟨i.1 + 1, by omega⟩ - F i) / gridStep K
        else if hiK : K - 1 ≤ i.1 then (F i - F ⟨i.1 - 1, by omega⟩) / gridStep K
        else (F ⟨i.1 + 1, by omega⟩ - F ⟨i.1 - 1, by omega⟩) / (2 * gridStep K)
      else 0 := rfl

/-- Evaluation of `rFdmRecoveredPdf` at near-left indices `i ≤ 1` when `3 ≤ K`. -/
theorem rFdmRecoveredPdf_le_one {K : ℕ} (hK : 3 ≤ K) (F : Fin (K + 1) → ℝ) {i : Fin (K + 1)}
    (hi : i.1 ≤ 1) : rFdmRecoveredPdf K F i = (F ⟨i.1 + 1, by omega⟩ - F i) / gridStep K := by
  simp [rFdmRecoveredPdf_def, hK, hi]

/-- Evaluation of `rFdmRecoveredPdf` at near-right indices `K - 1 ≤ i` when `3 ≤ K`. -/
theorem rFdmRecoveredPdf_ge_pred {K : ℕ} (hK : 3 ≤ K) (F : Fin (K + 1) → ℝ) {i : Fin (K + 1)}
    (hi : K - 1 ≤ i.1) :
    rFdmRecoveredPdf K F i = (F i - F ⟨i.1 - 1, by omega⟩) / gridStep K := by
  simp [rFdmRecoveredPdf_def, hK, show ¬ (i.1 ≤ 1) by omega, hi]

/-- Evaluation of `rFdmRecoveredPdf` at interior indices `2 ≤ i ≤ K - 2` when `3 ≤ K`. -/
theorem rFdmRecoveredPdf_interior {K : ℕ} (hK : 3 ≤ K) (F : Fin (K + 1) → ℝ) {i : Fin (K + 1)}
    (hi2 : 2 ≤ i.1) (hiK : i.1 ≤ K - 2) :
    rFdmRecoveredPdf K F i =
      (F ⟨i.1 + 1, by omega⟩ - F ⟨i.1 - 1, by omega⟩) / (2 * gridStep K) := by
  simp [rFdmRecoveredPdf_def, hK, show ¬ (i.1 ≤ 1) by omega, show ¬ (K - 1 ≤ i.1) by omega]

/-- For any monotone grid function `F`, `rFdmRecoveredPdf K F` is pointwise nonnegative. -/
theorem rFdmRecoveredPdf_nonneg_of_monotone {K : ℕ} (F : Fin (K + 1) → ℝ)
    (hmono : ∀ a b : Fin (K + 1), a ≤ b → F a ≤ F b) (i : Fin (K + 1)) :
    0 ≤ rFdmRecoveredPdf K F i := by
  by_cases hK : 3 ≤ K
  · have hh : 0 < gridStep K := gridStep_pos (by omega)
    by_cases hi1 : i.1 ≤ 1
    · rw [rFdmRecoveredPdf_le_one hK F hi1]
      exact div_nonneg (sub_nonneg.mpr (hmono i ⟨i.1 + 1, by omega⟩ (Fin.le_def.mpr (by simp))))
        hh.le
    · by_cases hiR : K - 1 ≤ i.1
      · rw [rFdmRecoveredPdf_ge_pred hK F hiR]
        exact div_nonneg (sub_nonneg.mpr (hmono ⟨i.1 - 1, by omega⟩ i
          (Fin.le_def.mpr (by dsimp; omega)))) hh.le
      · rw [rFdmRecoveredPdf_interior hK F (by omega) (by omega)]
        exact div_nonneg (sub_nonneg.mpr (hmono ⟨i.1 - 1, by omega⟩ ⟨i.1 + 1, by omega⟩
          (Fin.le_def.mpr (by dsimp; omega)))) (by positivity)
  · simp [rFdmRecoveredPdf_def, hK]

end GridAndOperators

/-! ### 2. Tridiagonal Step Matrix and Time-Stepping Map -/

section StepMatrix

private lemma sum_tridiag_entry {N : ℕ} (i : Fin N) (a0 : ℝ) (aMinus aPlus : Fin N → ℝ)
    (f : Fin N → ℝ)
    (hf : ∀ j : Fin N, f j =
      if j = i then a0 else if j.1 + 1 = i.1 then aMinus j
      else if j.1 = i.1 + 1 then aPlus j else 0) :
    ∑ j : Fin N, f j =
      a0 + (if h : 0 < i.1 then aMinus ⟨i.1 - 1, by omega⟩ else 0) +
        (if h : i.1 + 1 < N then aPlus ⟨i.1 + 1, h⟩ else 0) := by
  have hpt : ∀ j : Fin N, f j =
      (if j = i then a0 else 0) + (if j.1 + 1 = i.1 then aMinus j else 0) +
        (if j.1 = i.1 + 1 then aPlus j else 0) := fun j ↦ by
    rw [hf j]
    by_cases h1 : j = i
    · subst h1; simp
    · by_cases h2 : j.1 + 1 = i.1
      · simp [h1, h2, show j.1 ≠ i.1 + 1 by omega]
      · by_cases h3 : j.1 = i.1 + 1
        · simp [h1, h3, show i.1 + 1 + 1 ≠ i.1 by omega]
        · simp [h1, h2, h3]
  simp_rw [hpt, Finset.sum_add_distrib]
  have s1 : ∑ j : Fin N, (if j = i then a0 else 0) = a0 := by simp
  have s2 : ∑ j : Fin N, (if j.1 + 1 = i.1 then aMinus j else 0) =
      if h : 0 < i.1 then aMinus ⟨i.1 - 1, by omega⟩ else 0 := by
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · simp [show i.1 - 1 + 1 = i.1 by omega]
      · intro j _ hj; simp [show j.1 + 1 ≠ i.1 from fun hEq ↦ hj (Fin.ext (by dsimp; omega))]
      · simp
    · exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 + 1 ≠ i.1 by omega]
  have s3 : ∑ j : Fin N, (if j.1 = i.1 + 1 then aPlus j else 0) =
      if h : i.1 + 1 < N then aPlus ⟨i.1 + 1, h⟩ else 0 := by
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨i.1 + 1, h⟩]
      · simp
      · intro j _ hj; simp [show j.1 ≠ i.1 + 1 from fun hEq ↦ hj (Fin.ext (by dsimp; omega))]
      · simp
    · exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 ≠ i.1 + 1 by omega]
  rw [s1, s2, s3]

private lemma sum_erase_tridiag_entry {N : ℕ} (i : Fin N) (aMinus aPlus : Fin N → ℝ)
    (f : Fin N → ℝ)
    (hf : ∀ j : Fin N, f j =
      if j = i then f i else if j.1 + 1 = i.1 then aMinus j
      else if j.1 = i.1 + 1 then aPlus j else 0) :
    ∑ j ∈ Finset.univ.erase i, f j =
      (if h : 0 < i.1 then aMinus ⟨i.1 - 1, by omega⟩ else 0) +
        (if h : i.1 + 1 < N then aPlus ⟨i.1 + 1, h⟩ else 0) := by
  have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
  rw [sum_tridiag_entry i (f i) aMinus aPlus f hf] at hsplit
  linarith

private noncomputable def cMinus (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) (i : ℕ) : ℝ :=
  if 0 < i ∧ i < K then
    (τ / (gridStep K) ^ 2) * rFdmDiffCoeff K i + (τ / gridStep K) * max (M (gridPoint K i)) 0
  else 0

private noncomputable def cPlus (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) (i : ℕ) : ℝ :=
  if 0 < i ∧ i < K then
    (τ / (gridStep K) ^ 2) * rFdmDiffCoeff K (i + 1) +
      (τ / gridStep K) * max (-M (gridPoint K i)) 0
  else 0

private lemma cMinus_zero (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) : cMinus K τ M 0 = 0 := by simp [cMinus]
private lemma cMinus_self (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) : cMinus K τ M K = 0 := by simp [cMinus]
private lemma cPlus_zero (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) : cPlus K τ M 0 = 0 := by simp [cPlus]
private lemma cPlus_self (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) : cPlus K τ M K = 0 := by simp [cPlus]

private lemma cMinus_nonneg (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) (i : ℕ) :
    0 ≤ cMinus K τ M i := by
  by_cases hi : 0 < i ∧ i < K
  · simp only [cMinus, hi, and_self, ↓reduceIte]
    exact add_nonneg (mul_nonneg (div_nonneg hτ (sq_nonneg _)) (rFdmDiffCoeff_nonneg K i))
      (mul_nonneg (div_nonneg hτ (gridStep_pos (by omega)).le) (le_max_right _ _))
  · simp [cMinus, hi]

private lemma cPlus_nonneg (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) (i : ℕ) :
    0 ≤ cPlus K τ M i := by
  by_cases hi : 0 < i ∧ i < K
  · simp only [cPlus, hi, and_self, ↓reduceIte]
    exact add_nonneg (mul_nonneg (div_nonneg hτ (sq_nonneg _)) (rFdmDiffCoeff_nonneg K (i + 1)))
      (mul_nonneg (div_nonneg hτ (gridStep_pos (by omega)).le) (le_max_right _ _))
  · simp [cPlus, hi]

/-- Tridiagonal linear-system matrix `B` of the revised finite-difference scheme: rows `0` and `K`
enforce Dirichlet boundary values (`1` on the diagonal, `0` elsewhere), and interior rows
`0 < i < K` assemble the central-difference diffusion and upwind-convection stencil for both
`0 ≤ M(x_i)` and `M(x_i) < 0`. -/
@[expose] noncomputable def rFdmStepMatrix (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∨ i.1 = K then if i = j then 1 else 0
    else if 0 ≤ M (gridPoint K i.1) then
      if j = i then
        1 + τ / (gridStep K) ^ 2 * (rFdmDiffCoeff K (i.1 + 1) + rFdmDiffCoeff K i.1) +
          τ / gridStep K * M (gridPoint K i.1)
      else if j.1 + 1 = i.1 then
        -(τ / (gridStep K) ^ 2) * rFdmDiffCoeff K i.1 - τ / gridStep K * M (gridPoint K i.1)
      else if j.1 = i.1 + 1 then -(τ / (gridStep K) ^ 2) * rFdmDiffCoeff K (i.1 + 1) else 0
    else
      if j = i then
        1 + τ / (gridStep K) ^ 2 * (rFdmDiffCoeff K (i.1 + 1) + rFdmDiffCoeff K i.1) -
          τ / gridStep K * M (gridPoint K i.1)
      else if j.1 + 1 = i.1 then -(τ / (gridStep K) ^ 2) * rFdmDiffCoeff K i.1
      else if j.1 = i.1 + 1 then
        -(τ / (gridStep K) ^ 2) * rFdmDiffCoeff K (i.1 + 1) +
          τ / gridStep K * M (gridPoint K i.1)
      else 0

theorem rFdmStepMatrix_def (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) :
    rFdmStepMatrix K τ M =
      Matrix.of fun i j ↦
        if i.1 = 0 ∨ i.1 = K then if i = j then 1 else 0
        else if 0 ≤ M (gridPoint K i.1) then
          if j = i then
            1 + τ / (gridStep K) ^ 2 * (rFdmDiffCoeff K (i.1 + 1) + rFdmDiffCoeff K i.1) +
              τ / gridStep K * M (gridPoint K i.1)
          else if j.1 + 1 = i.1 then
            -(τ / (gridStep K) ^ 2) * rFdmDiffCoeff K i.1 - τ / gridStep K * M (gridPoint K i.1)
          else if j.1 = i.1 + 1 then -(τ / (gridStep K) ^ 2) * rFdmDiffCoeff K (i.1 + 1) else 0
        else
          if j = i then
            1 + τ / (gridStep K) ^ 2 * (rFdmDiffCoeff K (i.1 + 1) + rFdmDiffCoeff K i.1) -
              τ / gridStep K * M (gridPoint K i.1)
          else if j.1 + 1 = i.1 then -(τ / (gridStep K) ^ 2) * rFdmDiffCoeff K i.1
          else if j.1 = i.1 + 1 then
            -(τ / (gridStep K) ^ 2) * rFdmDiffCoeff K (i.1 + 1) +
              τ / gridStep K * M (gridPoint K i.1)
          else 0 := rfl

@[simp, grind =] theorem rFdmStepMatrix_apply (K : ℕ) (τ : ℝ) (M : ℝ → ℝ)
    (i j : Fin (K + 1)) :
    rFdmStepMatrix K τ M i j =
      if i.1 = 0 ∨ i.1 = K then if i = j then 1 else 0
      else if 0 ≤ M (gridPoint K i.1) then
        if j = i then
          1 + τ / (gridStep K) ^ 2 * (rFdmDiffCoeff K (i.1 + 1) + rFdmDiffCoeff K i.1) +
            τ / gridStep K * M (gridPoint K i.1)
        else if j.1 + 1 = i.1 then
          -(τ / (gridStep K) ^ 2) * rFdmDiffCoeff K i.1 - τ / gridStep K * M (gridPoint K i.1)
        else if j.1 = i.1 + 1 then -(τ / (gridStep K) ^ 2) * rFdmDiffCoeff K (i.1 + 1) else 0
      else
        if j = i then
          1 + τ / (gridStep K) ^ 2 * (rFdmDiffCoeff K (i.1 + 1) + rFdmDiffCoeff K i.1) -
            τ / gridStep K * M (gridPoint K i.1)
        else if j.1 + 1 = i.1 then -(τ / (gridStep K) ^ 2) * rFdmDiffCoeff K i.1
        else if j.1 = i.1 + 1 then
          -(τ / (gridStep K) ^ 2) * rFdmDiffCoeff K (i.1 + 1) +
            τ / gridStep K * M (gridPoint K i.1)
        else 0 := rfl

private lemma rFdmStepMatrix_eq_coupling (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) (i j : Fin (K + 1)) :
    rFdmStepMatrix K τ M i j =
      if j = i then 1 + cMinus K τ M i.1 + cPlus K τ M i.1
      else if j.1 + 1 = i.1 then -cMinus K τ M i.1
      else if j.1 = i.1 + 1 then -cPlus K τ M i.1 else 0 := by
  by_cases hbd : i.1 = 0 ∨ i.1 = K
  · simp only [rFdmStepMatrix_apply, hbd, ↓reduceIte, cMinus, cPlus,
      show ¬ (0 < i.1 ∧ i.1 < K) by omega, neg_zero, add_zero]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · have hint : 0 < i.1 ∧ i.1 < K := by omega
    rw [rFdmStepMatrix_apply]
    simp only [hbd, ↓reduceIte, cMinus, cPlus, hint, and_self]
    by_cases hm : 0 ≤ M (gridPoint K i.1)
    · simp only [hm, ↓reduceIte, max_eq_left hm, max_eq_right (neg_nonpos.mpr hm),
        mul_zero, add_zero]
      by_cases h1 : j = i
      · simp only [h1, ↓reduceIte]; ring
      · by_cases h2 : j.1 + 1 = i.1
        · simp only [h1, h2, ↓reduceIte]; ring
        · by_cases h3 : j.1 = i.1 + 1
          · simp only [h1, h3, show i.1 + 1 + 1 ≠ i.1 by omega, ↓reduceIte]; ring
          · simp only [h1, h2, h3, ↓reduceIte]
    · have hm' : M (gridPoint K i.1) < 0 := lt_of_not_ge hm
      simp only [hm, ↓reduceIte, max_eq_right hm'.le, max_eq_left (neg_nonneg.mpr hm'.le),
        mul_zero, add_zero]
      by_cases h1 : j = i
      · simp only [h1, ↓reduceIte]; ring
      · by_cases h2 : j.1 + 1 = i.1
        · simp only [h1, h2, ↓reduceIte]; ring
        · by_cases h3 : j.1 = i.1 + 1
          · simp only [h1, h3, show i.1 + 1 + 1 ≠ i.1 by omega, ↓reduceIte]; ring
          · simp only [h1, h2, h3, ↓reduceIte]

/-- Row `0` of `rFdmStepMatrix K τ M` is the `0`-th standard basis row. -/
theorem rFdmStepMatrix_row_zero (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) (j : Fin (K + 1)) :
    rFdmStepMatrix K τ M 0 j = if (0 : Fin (K + 1)) = j then 1 else 0 := by
  simp [rFdmStepMatrix_apply]

/-- Row `Fin.last K` of `rFdmStepMatrix K τ M` is the `K`-th standard basis row. -/
theorem rFdmStepMatrix_row_last (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) (j : Fin (K + 1)) :
    rFdmStepMatrix K τ M (Fin.last K) j = if Fin.last K = j then 1 else 0 := by
  simp [rFdmStepMatrix_apply]

private lemma rFdmStepMatrix_mulVec_eq_diff_form (K : ℕ) (τ : ℝ) (M : ℝ → ℝ)
    (F : Fin (K + 1) → ℝ) (i : Fin (K + 1)) :
    (rFdmStepMatrix K τ M *ᵥ F) i =
      F i +
        (if h : 0 < i.1 then cMinus K τ M i.1 * (F i - F ⟨i.1 - 1, by omega⟩) else 0) -
        (if h : i.1 + 1 < K + 1 then cPlus K τ M i.1 * (F ⟨i.1 + 1, h⟩ - F i) else 0) := by
  rw [Matrix.mulVec, dotProduct,
    sum_tridiag_entry i ((1 + cMinus K τ M i.1 + cPlus K τ M i.1) * F i)
      (fun j ↦ -cMinus K τ M i.1 * F j) (fun j ↦ -cPlus K τ M i.1 * F j) _ (fun j ↦ by
        rw [rFdmStepMatrix_eq_coupling]
        by_cases h1 : j = i
        · simp [h1]
        · by_cases h2 : j.1 + 1 = i.1 <;> by_cases h3 : j.1 = i.1 + 1 <;> simp [h1, h2, h3])]
  have h1 : (if h : 0 < i.1 then -cMinus K τ M i.1 * F ⟨i.1 - 1, by omega⟩ else 0) +
      cMinus K τ M i.1 * F i =
      if h : 0 < i.1 then cMinus K τ M i.1 * (F i - F ⟨i.1 - 1, by omega⟩) else 0 := by
    by_cases hi : 0 < i.1
    · simp only [hi, ↓reduceDIte]; ring
    · simp [show i.1 = 0 by omega, cMinus_zero]
  have h2 : (if h : i.1 + 1 < K + 1 then -cPlus K τ M i.1 * F ⟨i.1 + 1, h⟩ else 0) +
      cPlus K τ M i.1 * F i =
      -(if h : i.1 + 1 < K + 1 then cPlus K τ M i.1 * (F ⟨i.1 + 1, h⟩ - F i) else 0) := by
    by_cases hi : i.1 + 1 < K + 1
    · simp only [hi, ↓reduceDIte]; ring
    · simp [show i.1 = K by omega, cPlus_self]
  linarith

/-- Every row sum of `rFdmStepMatrix K τ M` equals `1`. -/
theorem rFdmStepMatrix_mulVec_one (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) :
    rFdmStepMatrix K τ M *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
  ext i; rw [rFdmStepMatrix_mulVec_eq_diff_form]; simp

private lemma rFdmStepMatrix_mulVec_apply_interior {K : ℕ} (hK : 1 ≤ K) (τ : ℝ) (M : ℝ → ℝ)
    (F : Fin (K + 1) → ℝ) {i : Fin (K + 1)} (hi0 : 0 < i.1) (hiK : i.1 < K) :
    (rFdmStepMatrix K τ M *ᵥ F) i =
      F i - τ * (rFdmDiffCoeff K (i.1 + 1) * forwardDiff K F (i.1 + 1) -
          rFdmDiffCoeff K i.1 * forwardDiff K F i.1) / gridStep K +
        τ * M (gridPoint K i.1) * upwindDiff K M F i.1 := by
  rw [rFdmStepMatrix_mulVec_eq_diff_form]
  have hi_next : i.1 + 1 < K + 1 := by omega
  simp only [hi0, hi_next, ↓reduceDIte]
  have hfd1 : forwardDiff K F i.1 = (F i - F ⟨i.1 - 1, by omega⟩) / gridStep K := by
    rw [forwardDiff_of_mem F (by omega) (by omega)]
  have hfd2 : forwardDiff K F (i.1 + 1) = (F ⟨i.1 + 1, hi_next⟩ - F i) / gridStep K := by
    rw [forwardDiff_of_mem F (by omega) (by omega)]; congr 2
  have hh : gridStep K ≠ 0 := gridStep_ne_zero hK
  by_cases hm : 0 ≤ M (gridPoint K i.1)
  · rw [upwindDiff_of_nonneg M F hi0 hiK hm, hfd1, hfd2]
    simp only [cMinus, cPlus, hi0, hiK, and_self, ↓reduceIte, max_eq_left hm,
      max_eq_right (neg_nonpos.mpr hm), mul_zero, add_zero]
    field_simp [hh]; ring
  · have hm' : M (gridPoint K i.1) < 0 := lt_of_not_ge hm
    rw [upwindDiff_of_neg M F hi0 hiK hm', hfd1, hfd2]
    simp only [cMinus, cPlus, hi0, hiK, and_self, ↓reduceIte, max_eq_right hm'.le,
      max_eq_left (neg_nonneg.mpr hm'.le), mul_zero, add_zero]
    field_simp [hh]; ring

private lemma rFdmStepMatrix_mulVec_apply_zero (K : ℕ) (τ : ℝ) (M : ℝ → ℝ)
    (F : Fin (K + 1) → ℝ) : (rFdmStepMatrix K τ M *ᵥ F) 0 = F 0 := by
  rw [rFdmStepMatrix_mulVec_eq_diff_form]
  simp [cPlus_zero]

private lemma rFdmStepMatrix_mulVec_apply_last (K : ℕ) (τ : ℝ) (M : ℝ → ℝ)
    (F : Fin (K + 1) → ℝ) : (rFdmStepMatrix K τ M *ᵥ F) (Fin.last K) = F (Fin.last K) := by
  rw [rFdmStepMatrix_mulVec_eq_diff_form]
  simp [cMinus_self]

/-- Equivalence between solving `rFdmStepMatrix K τ M *ᵥ Fnext = Fprev` and matching the boundary
values together with the interior difference equations `rFdmEquation`. -/
theorem rFdmStepMatrix_mulVec_eq_iff {K : ℕ} (hK : 1 ≤ K) {τ : ℝ} (hτ : 0 < τ) (M : ℝ → ℝ)
    (Fprev Fnext : Fin (K + 1) → ℝ) :
    rFdmStepMatrix K τ M *ᵥ Fnext = Fprev ↔
      Fnext 0 = Fprev 0 ∧ Fnext (Fin.last K) = Fprev (Fin.last K) ∧
        rFdmEquation K τ M Fprev Fnext := by
  constructor
  · intro hsys
    refine ⟨?_, ?_, fun i hi0 hiK ↦ ?_⟩
    · rw [← rFdmStepMatrix_mulVec_apply_zero K τ M Fnext, hsys]
    · rw [← rFdmStepMatrix_mulVec_apply_last K τ M Fnext, hsys]
    · have hi_eq := congrFun hsys i
      rw [rFdmStepMatrix_mulVec_apply_interior hK τ M Fnext hi0 hiK] at hi_eq
      have hmul : τ * rFdmResidual K τ M Fprev Fnext i = 0 := by
        rw [rFdmResidual_apply]; field_simp [hτ.ne']; linarith
      exact (mul_eq_zero.mp hmul).resolve_left hτ.ne'
  · rintro ⟨h0, hKlast, heq⟩
    ext i
    by_cases hi0 : i.1 = 0
    · rw [show i = 0 from Fin.ext hi0, rFdmStepMatrix_mulVec_apply_zero, h0]
    · by_cases hiK : i.1 = K
      · rw [show i = Fin.last K from Fin.ext hiK, rFdmStepMatrix_mulVec_apply_last, hKlast]
      · have hres := heq i (by omega) (by omega)
        rw [rFdmResidual_apply] at hres
        rw [rFdmStepMatrix_mulVec_apply_interior hK τ M Fnext (by omega) (by omega)]
        have hmul := congrArg (τ * ·) hres
        rw [mul_zero] at hmul; field_simp [hτ.ne'] at hmul; linarith

/-- One implicit time step `rFdmStep K τ M Fprev = (rFdmStepMatrix K τ M)⁻¹ *ᵥ Fprev`. -/
@[expose] noncomputable def rFdmStep (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) (Fprev : Fin (K + 1) → ℝ) :
    Fin (K + 1) → ℝ := (rFdmStepMatrix K τ M)⁻¹ *ᵥ Fprev

theorem rFdmStep_def (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) (Fprev : Fin (K + 1) → ℝ) :
    rFdmStep K τ M Fprev = (rFdmStepMatrix K τ M)⁻¹ *ᵥ Fprev := rfl
@[simp, grind =] theorem rFdmStep_apply (K : ℕ) (τ : ℝ) (M : ℝ → ℝ)
    (Fprev : Fin (K + 1) → ℝ) :
    rFdmStep K τ M Fprev = (rFdmStepMatrix K τ M)⁻¹ *ᵥ Fprev := rfl

/-- Time-step iteration `rFdmIter K τ M F₀ n = (rFdmStep K τ M)^[n] F₀`. -/
@[expose] noncomputable def rFdmIter (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) (F₀ : Fin (K + 1) → ℝ) (n : ℕ) :
    Fin (K + 1) → ℝ := (rFdmStep K τ M)^[n] F₀

theorem rFdmIter_def (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) (F₀ : Fin (K + 1) → ℝ) (n : ℕ) :
    rFdmIter K τ M F₀ n = (rFdmStep K τ M)^[n] F₀ := rfl
@[simp, grind =] theorem rFdmIter_zero_step (K : ℕ) (τ : ℝ) (M : ℝ → ℝ)
    (F₀ : Fin (K + 1) → ℝ) : rFdmIter K τ M F₀ 0 = F₀ := rfl
@[simp, grind =] theorem rFdmIter_succ (K : ℕ) (τ : ℝ) (M : ℝ → ℝ)
    (F₀ : Fin (K + 1) → ℝ) (n : ℕ) :
    rFdmIter K τ M F₀ (n + 1) = rFdmStep K τ M (rFdmIter K τ M F₀ n) :=
  Function.iterate_succ_apply' (rFdmStep K τ M) n F₀

end StepMatrix

/-! ### 3. M-Matrix Structure, Stability, Positivity, `[0, 1]`-Invariance, and CDF Monotonicity
-/

section MMatrixAndStability

/-- For any `K : ℕ`, `0 ≤ τ`, and arbitrary `M : ℝ → ℝ`, `rFdmStepMatrix K τ M` is a Z-matrix. -/
theorem isZMatrix_rFdmStepMatrix (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) :
    (rFdmStepMatrix K τ M).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro i j hij
  rw [rFdmStepMatrix_eq_coupling]
  simp only [hij.symm, ↓reduceIte]
  split_ifs
  · exact neg_nonpos.mpr (cMinus_nonneg K hτ M i.1)
  · exact neg_nonpos.mpr (cPlus_nonneg K hτ M i.1)
  · exact le_rfl

/-- Every diagonal entry of `rFdmStepMatrix K τ M` is at least `1` when `0 ≤ τ`. -/
theorem rFdmStepMatrix_diag_ge_one (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) (i : Fin (K + 1)) :
    1 ≤ rFdmStepMatrix K τ M i i := by
  rw [rFdmStepMatrix_eq_coupling]; simp only [↓reduceIte]
  linarith [cMinus_nonneg K hτ M i.1, cPlus_nonneg K hτ M i.1]

/-- Every diagonal entry of `rFdmStepMatrix K τ M` is strictly positive when `0 ≤ τ`. -/
theorem rFdmStepMatrix_diag_pos (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) (i : Fin (K + 1)) :
    0 < rFdmStepMatrix K τ M i i :=
  lt_of_lt_of_le zero_lt_one (rFdmStepMatrix_diag_ge_one K hτ M i)

/-- Every row diagonal-dominance margin of `rFdmStepMatrix K τ M` equals `1` when `0 ≤ τ`. -/
theorem rowDomMargin_rFdmStepMatrix_eq_one (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ)
    (i : Fin (K + 1)) : (rFdmStepMatrix K τ M).rowDomMargin i = 1 := by
  rw [Matrix.rowDomMargin_def, Matrix.offDiagRowSum_def]
  have hcm := cMinus_nonneg K hτ M i.1
  have hcp := cPlus_nonneg K hτ M i.1
  have hdiag : ‖rFdmStepMatrix K τ M i i‖ = 1 + cMinus K τ M i.1 + cPlus K τ M i.1 := by
    rw [Real.norm_eq_abs, abs_of_pos (rFdmStepMatrix_diag_pos K hτ M i),
      rFdmStepMatrix_eq_coupling]; simp
  have hoff : ∑ j ∈ Finset.univ.erase i, ‖rFdmStepMatrix K τ M i j‖ =
      cMinus K τ M i.1 + cPlus K τ M i.1 := by
    rw [sum_erase_tridiag_entry i (fun _ ↦ cMinus K τ M i.1) (fun _ ↦ cPlus K τ M i.1) _
      (fun j ↦ by
        by_cases hji : j = i
        · simp [hji]
        · rw [rFdmStepMatrix_eq_coupling]; simp only [hji, ↓reduceIte]
          split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg hcm, abs_of_nonneg hcp])]
    have h1 : (if h : 0 < i.1 then cMinus K τ M i.1 else 0) = cMinus K τ M i.1 := by
      by_cases hi : 0 < i.1
      · simp [hi]
      · simp [show i.1 = 0 by omega, cMinus_zero]
    have h2 : (if h : i.1 + 1 < K + 1 then cPlus K τ M i.1 else 0) = cPlus K τ M i.1 := by
      have hi_lt : i.1 < K + 1 := i.isLt
      by_cases hi : i.1 + 1 < K + 1
      · simp [hi]
      · simp [show i.1 = K by omega, cPlus_self]
    rw [h1, h2]
  rw [hdiag, hoff]; ring

/-- `rFdmStepMatrix K τ M` is strictly row diagonally dominant for arbitrary `M : ℝ → ℝ` whenever
`0 ≤ τ`. -/
theorem isStrictlyRowDiagDominant_rFdmStepMatrix (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) :
    (rFdmStepMatrix K τ M).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mpr fun i ↦ by
    rw [rowDomMargin_rFdmStepMatrix_eq_one K hτ M i]; exact zero_lt_one

/-- `rFdmStepMatrix K τ M` is a P-matrix whenever `0 ≤ τ`. -/
theorem isPMatrix_rFdmStepMatrix (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) :
    (rFdmStepMatrix K τ M).IsPMatrix :=
  Matrix.isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos
    (isStrictlyRowDiagDominant_rFdmStepMatrix K hτ M) (rFdmStepMatrix_diag_pos K hτ M)

/-- `rFdmStepMatrix K τ M` is a nonsingular M-matrix whenever `0 ≤ τ`. -/
theorem isNonsingularMMatrix_rFdmStepMatrix (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) :
    (rFdmStepMatrix K τ M).IsNonsingularMMatrix :=
  Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨isZMatrix_rFdmStepMatrix K hτ M, isPMatrix_rFdmStepMatrix K hτ M⟩

/-- `rFdmStepMatrix K τ M` is monotone (`IsUnit` and entrywise nonnegative inverse) whenever
`0 ≤ τ`. -/
theorem isMonotone_rFdmStepMatrix (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) :
    (rFdmStepMatrix K τ M).IsMonotone :=
  (isNonsingularMMatrix_rFdmStepMatrix K hτ M).isMonotone

/-- `rFdmStepMatrix K τ M` is invertible whenever `0 ≤ τ`. -/
theorem isUnit_rFdmStepMatrix (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) :
    IsUnit (rFdmStepMatrix K τ M) := (isMonotone_rFdmStepMatrix K hτ M).isUnit

/-- Every entry `(rFdmStepMatrix K τ M)⁻¹ i j` is nonnegative whenever `0 ≤ τ`. -/
theorem rFdmStepMatrix_inv_apply_nonneg (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ)
    (i j : Fin (K + 1)) : 0 ≤ (rFdmStepMatrix K τ M)⁻¹ i j :=
  (isMonotone_rFdmStepMatrix K hτ M).inv_apply_nonneg i j

/-- Left multiplication by `rFdmStepMatrix K τ M` inverts `rFdmStep K τ M` when `0 ≤ τ`. -/
theorem rFdmStepMatrix_mulVec_rFdmStep (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ)
    (Fprev : Fin (K + 1) → ℝ) :
    rFdmStepMatrix K τ M *ᵥ rFdmStep K τ M Fprev = Fprev := by
  have hdet : IsUnit (rFdmStepMatrix K τ M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_rFdmStepMatrix K hτ M)
  rw [rFdmStep_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Equivalence between `Fnext = rFdmStep K τ M Fprev` and the boundary-value finite-difference
system `Fnext 0 = 0 ∧ Fnext (Fin.last K) = 1 ∧ rFdmEquation K τ M Fprev Fnext` when `1 ≤ K`,
`0 < τ`, `Fprev 0 = 0`, and `Fprev (Fin.last K) = 1`. -/
theorem rFdmStep_iff_rFdmEquation {K : ℕ} (hK : 1 ≤ K) {τ : ℝ} (hτ : 0 < τ) (M : ℝ → ℝ)
    {Fprev : Fin (K + 1) → ℝ} (hF0 : Fprev 0 = 0) (hFK : Fprev (Fin.last K) = 1)
    (Fnext : Fin (K + 1) → ℝ) :
    Fnext = rFdmStep K τ M Fprev ↔
      Fnext 0 = 0 ∧ Fnext (Fin.last K) = 1 ∧ rFdmEquation K τ M Fprev Fnext := by
  have hdet : IsUnit (rFdmStepMatrix K τ M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_rFdmStepMatrix K hτ.le M)
  have hstep : Fnext = rFdmStep K τ M Fprev ↔ rFdmStepMatrix K τ M *ᵥ Fnext = Fprev := by
    constructor <;> intro h
    · rw [h, rFdmStepMatrix_mulVec_rFdmStep K hτ.le M Fprev]
    · rw [rFdmStep_apply, ← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
        Matrix.one_mulVec]
  rw [hstep, rFdmStepMatrix_mulVec_eq_iff hK hτ M Fprev Fnext, hF0, hFK]

/-- One-step unconditional `ℓ_∞` stability: `‖rFdmStep K τ M Fprev‖ ≤ ‖Fprev‖`. -/
theorem norm_rFdmStep_le (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) (Fprev : Fin (K + 1) → ℝ) :
    ‖rFdmStep K τ M Fprev‖ ≤ ‖Fprev‖ := by
  have hmargin : ∀ i : Fin (K + 1), (1 : ℝ) ≤ (rFdmStepMatrix K τ M).rowDomMargin i := fun i ↦ by
    rw [rowDomMargin_rFdmStepMatrix_eq_one K hτ M i]
  simpa [rFdmStep_apply] using
    Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin zero_lt_one hmargin Fprev

/-- Unconditional `ℓ_∞` stability across all time steps: `‖rFdmIter K τ M F₀ n‖ ≤ ‖F₀‖`. -/
theorem norm_rFdmIter_le (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) (F₀ : Fin (K + 1) → ℝ)
    (n : ℕ) : ‖rFdmIter K τ M F₀ n‖ ≤ ‖F₀‖ := by
  induction n with
  | zero => simp
  | succ k ih => rw [rFdmIter_succ]; exact (norm_rFdmStep_le K hτ M _).trans ih

/-- One-step positivity preservation: `0 ≤ Fprev` implies `0 ≤ rFdmStep K τ M Fprev`. -/
theorem rFdmStep_nonneg (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) {Fprev : Fin (K + 1) → ℝ}
    (hF : ∀ i, 0 ≤ Fprev i) (i : Fin (K + 1)) : 0 ≤ rFdmStep K τ M Fprev i :=
  (isMonotone_rFdmStepMatrix K hτ M).inv_isEntrywiseNonneg.mulVec_nonneg hF i

/-- Positivity preservation across all iterations:
`(∀ i, 0 ≤ F₀ i) → ∀ n i, 0 ≤ rFdmIter K τ M F₀ n i`. -/
theorem rFdmIter_nonneg (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) {F₀ : Fin (K + 1) → ℝ}
    (hF : ∀ i, 0 ≤ F₀ i) (n : ℕ) (i : Fin (K + 1)) : 0 ≤ rFdmIter K τ M F₀ n i := by
  induction n generalizing i with
  | zero => exact hF i
  | succ k ih => rw [rFdmIter_succ]; exact rFdmStep_nonneg K hτ M ih i

/-- Order preservation of `rFdmStep`: `F₁ ≤ F₂` implies `rFdmStep K τ M F₁ ≤ rFdmStep K τ M F₂`.
-/
theorem rFdmStep_mono (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) {F₁ F₂ : Fin (K + 1) → ℝ}
    (hF : ∀ i, F₁ i ≤ F₂ i) (i : Fin (K + 1)) :
    rFdmStep K τ M F₁ i ≤ rFdmStep K τ M F₂ i := by
  have hstep : 0 ≤ rFdmStep K τ M (F₂ - F₁) i :=
    rFdmStep_nonneg K hτ M (fun j ↦ sub_nonneg.mpr (hF j)) i
  have hlin : rFdmStep K τ M (F₂ - F₁) = rFdmStep K τ M F₂ - rFdmStep K τ M F₁ := by
    rw [rFdmStep_apply, Matrix.mulVec_sub]; rfl
  rw [hlin, Pi.sub_apply, sub_nonneg] at hstep; exact hstep

/-- Applying `rFdmStep K τ M` to the constant-`1` vector returns `1`. -/
theorem rFdmStep_one (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) :
    rFdmStep K τ M (fun _ ↦ 1) = fun _ ↦ 1 := by
  have hdet : IsUnit (rFdmStepMatrix K τ M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_rFdmStepMatrix K hτ M)
  rw [rFdmStep_apply]
  conv_lhs => rw [← rFdmStepMatrix_mulVec_one K τ M]
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- One-step `[0, 1]`-invariance: `Fprev i ∈ Set.Icc 0 1` for all `i` implies
`rFdmStep K τ M Fprev i ∈ Set.Icc 0 1` for all `i`. -/
theorem rFdmStep_mem_Icc (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) {Fprev : Fin (K + 1) → ℝ}
    (hF : ∀ i, Fprev i ∈ Set.Icc (0 : ℝ) 1) (i : Fin (K + 1)) :
    rFdmStep K τ M Fprev i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨rFdmStep_nonneg K hτ M (fun j ↦ (hF j).1) i, ?_⟩
  have hle := rFdmStep_mono K hτ M (fun j ↦ (hF j).2) i
  rwa [rFdmStep_one K hτ M] at hle

/-- Unit-interval `[0, 1]`-invariance across all iterations:
`(∀ i, F₀ i ∈ Set.Icc 0 1) → ∀ n i, rFdmIter K τ M F₀ n i ∈ Set.Icc 0 1`. -/
theorem rFdmIter_mem_Icc (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) {F₀ : Fin (K + 1) → ℝ}
    (hF : ∀ i, F₀ i ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (i : Fin (K + 1)) :
    rFdmIter K τ M F₀ n i ∈ Set.Icc (0 : ℝ) 1 := by
  induction n generalizing i with
  | zero => exact hF i
  | succ k ih => rw [rFdmIter_succ]; exact rFdmStep_mem_Icc K hτ M ih i

/-- Discrete cell probability `p_i = F_{i+1} - F_i` on subinterval `[x_i, x_{i+1}]`. -/
@[expose] def discreteCellProb (K : ℕ) (F : Fin (K + 1) → ℝ) (i : Fin K) : ℝ :=
  F i.succ - F i.castSucc

theorem discreteCellProb_def (K : ℕ) (F : Fin (K + 1) → ℝ) (i : Fin K) :
    discreteCellProb K F i = F i.succ - F i.castSucc := rfl
@[simp, grind =] theorem discreteCellProb_apply (K : ℕ) (F : Fin (K + 1) → ℝ) (i : Fin K) :
    discreteCellProb K F i = F i.succ - F i.castSucc := rfl

private lemma monotone_iff_cellProb_nonneg (K : ℕ) (F : Fin (K + 1) → ℝ) :
    (∀ i j : Fin (K + 1), i ≤ j → F i ≤ F j) ↔ ∀ k : Fin K, 0 ≤ discreteCellProb K F k := by
  constructor
  · intro hmono k; rw [discreteCellProb_apply, sub_nonneg]
    exact hmono k.castSucc k.succ (Fin.le_def.mpr (by simp))
  · intro hp i j hij
    have hstep : ∀ d : ℕ, ∀ a b : Fin (K + 1), b.1 = a.1 + d → F a ≤ F b := by
      intro d
      induction d with
      | zero => intro a b hab; rw [Fin.ext (by omega : a.1 = b.1)]
      | succ d ih =>
        intro a b hab
        let k : Fin K := ⟨a.1 + d, by omega⟩
        have hk_succ : k.succ = b := Fin.ext (by simp [k]; omega)
        have hk_nn := hp k; rw [discreteCellProb_apply, hk_succ, sub_nonneg] at hk_nn
        exact (ih a k.castSucc (by simp [k])).trans hk_nn
    exact hstep (j.1 - i.1) i j (by have : i.1 ≤ j.1 := hij; omega)

private noncomputable def rFdmIncrementMatrix (K : ℕ) (τ : ℝ) (M : ℝ → ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun j k ↦
    if k = j then 1 + cMinus K τ M (j.1 + 1) + cPlus K τ M j.1
    else if k.1 + 1 = j.1 then -cMinus K τ M j.1
    else if k.1 = j.1 + 1 then -cPlus K τ M (j.1 + 1) else 0

private lemma isZMatrix_rFdmIncrementMatrix (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) :
    (rFdmIncrementMatrix K τ M).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]; intro j k hjk
  simp only [rFdmIncrementMatrix, Matrix.of_apply, hjk.symm, ↓reduceIte]
  split_ifs
  · exact neg_nonpos.mpr (cMinus_nonneg K hτ M j.1)
  · exact neg_nonpos.mpr (cPlus_nonneg K hτ M (j.1 + 1))
  · exact le_rfl

private lemma rFdmIncrementMatrix_diag_pos (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) (k : Fin K) :
    0 < rFdmIncrementMatrix K τ M k k := by
  simp only [rFdmIncrementMatrix, Matrix.of_apply, ↓reduceIte]
  linarith [cMinus_nonneg K hτ M (k.1 + 1), cPlus_nonneg K hτ M k.1]

private lemma isStrictlyColDiagDominant_rFdmIncrementMatrix (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    (M : ℝ → ℝ) : (rFdmIncrementMatrix K τ M).IsStrictlyColDiagDominant := by
  rw [Matrix.isStrictlyColDiagDominant_iff]; intro k; rw [Matrix.offDiagColSum_def]
  have hcp := cPlus_nonneg K hτ M k.1
  have hcm := cMinus_nonneg K hτ M (k.1 + 1)
  have hoff : ∑ j ∈ Finset.univ.erase k, ‖rFdmIncrementMatrix K τ M j k‖ =
      cPlus K τ M k.1 + cMinus K τ M (k.1 + 1) := by
    rw [sum_erase_tridiag_entry k (fun _ ↦ cPlus K τ M k.1) (fun _ ↦ cMinus K τ M (k.1 + 1)) _
      (fun j ↦ by
        by_cases hjk : j = k
        · simp [hjk]
        · simp only [show (j = k) ↔ False from iff_false_intro hjk, ↓reduceIte]
          by_cases h1 : k.1 + 1 = j.1
          · rw [show (if j.1 + 1 = k.1 then cPlus K τ M k.1
                  else if j.1 = k.1 + 1 then cMinus K τ M (k.1 + 1) else 0) =
                cMinus K τ M j.1 by
              simp only [h1.symm, show k.1 + 1 + 1 ≠ k.1 by omega, ↓reduceIte]]
            simp [rFdmIncrementMatrix, Ne.symm hjk, h1, Real.norm_eq_abs,
              abs_of_nonneg (cMinus_nonneg K hτ M j.1)]
          · by_cases h2 : k.1 = j.1 + 1
            · rw [show (if j.1 + 1 = k.1 then cPlus K τ M k.1
                    else if j.1 = k.1 + 1 then cMinus K τ M (k.1 + 1) else 0) =
                  cPlus K τ M (j.1 + 1) by
                simp only [h2.symm, ↓reduceIte]]
              simp [rFdmIncrementMatrix, Ne.symm hjk, h2, show j.1 + 1 + 1 ≠ j.1 by omega,
                Real.norm_eq_abs, abs_of_nonneg (cPlus_nonneg K hτ M (j.1 + 1))]
            · have h3 : ¬ (j.1 + 1 = k.1) := fun h ↦ h2 h.symm
              have h4 : ¬ (j.1 = k.1 + 1) := fun h ↦ h1 h.symm
              rw [show (if j.1 + 1 = k.1 then cPlus K τ M k.1
                    else if j.1 = k.1 + 1 then cMinus K τ M (k.1 + 1) else 0) = 0 by
                simp only [h3, h4, ↓reduceIte]]
              simp [rFdmIncrementMatrix, Ne.symm hjk, h1, h2])]
    have ht1 : (if h : 0 < k.1 then cPlus K τ M k.1 else 0) = cPlus K τ M k.1 := by
      by_cases hk : 0 < k.1
      · simp [hk]
      · simp [show k.1 = 0 by omega, cPlus_zero]
    have ht2 : (if h : k.1 + 1 < K then cMinus K τ M (k.1 + 1) else 0) =
        cMinus K τ M (k.1 + 1) := by
      have hk_lt : k.1 < K := k.isLt
      by_cases hk : k.1 + 1 < K
      · simp [hk]
      · simp [show k.1 + 1 = K by omega, cMinus_self]
    rw [ht1, ht2]
  have hdiag : ‖rFdmIncrementMatrix K τ M k k‖ = 1 + cMinus K τ M (k.1 + 1) + cPlus K τ M k.1 := by
    rw [Real.norm_eq_abs, abs_of_pos (rFdmIncrementMatrix_diag_pos K hτ M k)]
    simp [rFdmIncrementMatrix]
  rw [hoff, hdiag]; linarith

private lemma isMonotone_rFdmIncrementMatrix (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) :
    (rFdmIncrementMatrix K τ M).IsMonotone :=
  (Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨isZMatrix_rFdmIncrementMatrix K hτ M,
      Matrix.isPMatrix_of_isStrictlyColDiagDominant_of_diag_pos
        (isStrictlyColDiagDominant_rFdmIncrementMatrix K hτ M)
        (rFdmIncrementMatrix_diag_pos K hτ M)⟩).isMonotone

private lemma rFdmIncrementMatrix_mulVec_cellProb (K : ℕ) (τ : ℝ) (M : ℝ → ℝ)
    (F : Fin (K + 1) → ℝ) :
    rFdmIncrementMatrix K τ M *ᵥ discreteCellProb K F =
      discreteCellProb K (rFdmStepMatrix K τ M *ᵥ F) := by
  ext j
  rw [discreteCellProb_apply, rFdmStepMatrix_mulVec_eq_diff_form,
    rFdmStepMatrix_mulVec_eq_diff_form, Matrix.mulVec, dotProduct,
    sum_tridiag_entry j ((1 + cMinus K τ M (j.1 + 1) + cPlus K τ M j.1) *
      discreteCellProb K F j) (fun k ↦ -cMinus K τ M j.1 * discreteCellProb K F k)
      (fun k ↦ -cPlus K τ M (j.1 + 1) * discreteCellProb K F k) _
      (fun k ↦ by
        simp only [rFdmIncrementMatrix, Matrix.of_apply]
        by_cases h1 : k = j
        · simp [h1]
        · by_cases h2 : k.1 + 1 = j.1
          · simp [h1, h2]
          · by_cases h3 : k.1 = j.1 + 1
            · simp [h1, h3, show j.1 + 1 + 1 ≠ j.1 by omega]
            · simp [h1, h2, h3])]
  have hj_succ_pos : 0 < j.succ.1 := by simp
  have hj_cast_lt : j.castSucc.1 + 1 < K + 1 := by simp
  have hsucc_eq : (⟨j.succ.1 - 1, by omega⟩ : Fin (K + 1)) = j.castSucc := Fin.ext (by simp)
  have hcast_eq : (⟨j.castSucc.1 + 1, hj_cast_lt⟩ : Fin (K + 1)) = j.succ := Fin.ext (by simp)
  simp only [hj_succ_pos, hj_cast_lt, ↓reduceDIte, hsucc_eq, hcast_eq]
  have hL : (if h : 0 < j.1 then -cMinus K τ M j.1 *
        discreteCellProb K F ⟨j.1 - 1, by omega⟩ else 0) =
      -(if h : 0 < j.castSucc.1 then cMinus K τ M j.castSucc.1 *
        (F j.castSucc - F ⟨j.castSucc.1 - 1, by omega⟩) else 0) := by
    by_cases hj0 : 0 < j.1
    · have hjc : 0 < j.castSucc.1 := by simpa using hj0
      have hv1 : (⟨j.1 - 1, by omega⟩ : Fin K).succ = j.castSucc := Fin.ext (by simp; omega)
      have hv2 : (⟨j.1 - 1, by omega⟩ : Fin K).castSucc = ⟨j.castSucc.1 - 1, by omega⟩ :=
        Fin.ext (by simp)
      split_ifs; simp only [discreteCellProb_apply, hv1, hv2, Fin.val_castSucc]; ring
    · have hjc : ¬ (0 < j.castSucc.1) := by simpa using hj0
      split_ifs; simp
  have hR : (if h : j.1 + 1 < K then -cPlus K τ M (j.1 + 1) *
        discreteCellProb K F ⟨j.1 + 1, h⟩ else 0) =
      -(if h : j.succ.1 + 1 < K + 1 then cPlus K τ M j.succ.1 *
        (F ⟨j.succ.1 + 1, h⟩ - F j.succ) else 0) := by
    by_cases hjK : j.1 + 1 < K
    · have hjs : j.succ.1 + 1 < K + 1 := by simp; omega
      have hv1 : (⟨j.1 + 1, hjK⟩ : Fin K).succ = ⟨j.succ.1 + 1, hjs⟩ := Fin.ext (by simp)
      have hv2 : (⟨j.1 + 1, hjK⟩ : Fin K).castSucc = j.succ := Fin.ext (by simp)
      split_ifs; simp only [discreteCellProb_apply, hv1, hv2, Fin.val_succ]; ring
    · have hjs : ¬ (j.succ.1 + 1 < K + 1) := by simp; omega
      split_ifs; simp
  rw [hL, hR]; simp only [discreteCellProb_apply, Fin.val_succ, Fin.val_castSucc]; ring

/-- One-step CDF monotonicity preservation for arbitrary `M : ℝ → ℝ` and `0 ≤ τ`. -/
theorem rFdmStep_monotone (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) {Fprev : Fin (K + 1) → ℝ}
    (hmono : ∀ i j : Fin (K + 1), i ≤ j → Fprev i ≤ Fprev j) :
    ∀ i j : Fin (K + 1), i ≤ j → rFdmStep K τ M Fprev i ≤ rFdmStep K τ M Fprev j := by
  rw [monotone_iff_cellProb_nonneg]
  have hsys : rFdmIncrementMatrix K τ M *ᵥ discreteCellProb K (rFdmStep K τ M Fprev) =
      discreteCellProb K Fprev := by
    rw [rFdmIncrementMatrix_mulVec_cellProb, rFdmStepMatrix_mulVec_rFdmStep K hτ M Fprev]
  exact (isMonotone_rFdmIncrementMatrix K hτ M).nonneg_of_mulVec_eq hsys
    ((monotone_iff_cellProb_nonneg K Fprev).mp hmono)

/-- CDF monotonicity preservation across all time steps for arbitrary `M : ℝ → ℝ` and `0 ≤ τ`. -/
theorem rFdmIter_monotone (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) {F₀ : Fin (K + 1) → ℝ}
    (hmono : ∀ i j : Fin (K + 1), i ≤ j → F₀ i ≤ F₀ j) (n : ℕ) :
    ∀ i j : Fin (K + 1), i ≤ j → rFdmIter K τ M F₀ n i ≤ rFdmIter K τ M F₀ n j := by
  induction n with
  | zero => exact hmono
  | succ k ih => rw [rFdmIter_succ]; exact rFdmStep_monotone K hτ M ih

/-- Zero-entry counterexample for `(rFdmStepMatrix K τ M)⁻¹` (addressing the strict-positivity
statement discrepancy): for `2 ≤ K` and `0 < τ`, entry `(0, 1)` of `B⁻¹` is `0`. -/
theorem rFdmStepMatrix_inv_zero_one_eq_zero {K : ℕ} (hK : 2 ≤ K) {τ : ℝ} (hτ : 0 < τ)
    (M : ℝ → ℝ) : (rFdmStepMatrix K τ M)⁻¹ 0 ⟨1, by omega⟩ = 0 := by
  have hdet : IsUnit (rFdmStepMatrix K τ M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_rFdmStepMatrix K hτ.le M)
  have hprod := congr_fun₂ (Matrix.mul_nonsing_inv (rFdmStepMatrix K τ M) hdet) 0 ⟨1, by omega⟩
  rw [Matrix.mul_apply] at hprod
  have hrow0 : ∀ k : Fin (K + 1),
      rFdmStepMatrix K τ M 0 k * (rFdmStepMatrix K τ M)⁻¹ k ⟨1, by omega⟩ =
        if (0 : Fin (K + 1)) = k then (rFdmStepMatrix K τ M)⁻¹ k ⟨1, by omega⟩ else 0 := fun k ↦ by
    rw [rFdmStepMatrix_row_zero]; split_ifs <;> simp
  simp only [hrow0, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hprod
  have hne : (0 : Fin (K + 1)) ≠ ⟨1, by omega⟩ :=
    Fin.ne_of_val_ne (by dsimp; omega)
  simpa [Matrix.one_apply_ne hne] using hprod

/-- Zero-entry counterexample in the pure-drift case `M = fun _ ↦ 0`: for `2 ≤ K` and `0 < τ`,
entry `(1, 0)` of `B⁻¹` is also `0`. -/
theorem rFdmStepMatrix_pureDrift_inv_one_zero_eq_zero {K : ℕ} (hK : 2 ≤ K) {τ : ℝ} (hτ : 0 < τ) :
    (rFdmStepMatrix K τ (fun _ ↦ 0))⁻¹ ⟨1, by omega⟩ 0 = 0 := by
  let B := rFdmStepMatrix K τ (fun _ ↦ 0)
  let e₀ : Fin (K + 1) → ℝ := Pi.single 0 1
  have hBe₀ : B *ᵥ e₀ = e₀ := by
    ext i; rw [Matrix.mulVec, dotProduct]
    have hcol : B i 0 = e₀ i := by
      by_cases hi0 : i = 0
      · subst hi0; simp [B, e₀]
      · simp only [e₀, Pi.single_eq_of_ne hi0]
        by_cases hiK : i.1 = K
        · rw [show i = Fin.last K from Fin.ext hiK]
          dsimp only [B]
          simp [Fin.ext_iff, show K ≠ 0 by omega]
        · dsimp only [B]
          rw [rFdmStepMatrix_eq_coupling]
          simp only [show (0 : Fin (K + 1)) ≠ i from fun h ↦ hi0 h.symm, ↓reduceIte]
          by_cases hi1 : (0 : ℕ) + 1 = i.1
          · simp [hi1, show cMinus K τ (fun _ ↦ 0) i.1 = 0 by rw [← hi1]; simp [cMinus]]
          · simp [hi1]
    simpa [e₀, Pi.single_apply, Finset.mem_univ] using hcol
  have hdet : IsUnit B.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_rFdmStepMatrix K hτ.le (fun _ ↦ 0))
  have hinv : B⁻¹ *ᵥ e₀ = e₀ := by
    calc B⁻¹ *ᵥ e₀ = (B⁻¹ * B) *ᵥ e₀ := by rw [← Matrix.mulVec_mulVec, hBe₀]
      _ = e₀ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have h1 := congrFun hinv ⟨1, by omega⟩
  have hne : (⟨1, by omega⟩ : Fin (K + 1)) ≠ 0 := Fin.ne_of_val_ne (by dsimp; omega)
  have hL : (B⁻¹ *ᵥ e₀) ⟨1, by omega⟩ = B⁻¹ ⟨1, by omega⟩ 0 := by simp [e₀]
  have hR : e₀ ⟨1, by omega⟩ = 0 := by simp [e₀]
  rwa [hL, hR] at h1

end MMatrixAndStability

/-! ### 4. Conservation Laws and Pure-Drift Steady States -/

section ConservationAndSteadyState

/-- Total discrete probability `P_{total} = ∑ i : Fin K, discreteCellProb K F i`. -/
@[expose] def discreteTotalProb (K : ℕ) (F : Fin (K + 1) → ℝ) : ℝ :=
  ∑ i : Fin K, discreteCellProb K F i

theorem discreteTotalProb_def (K : ℕ) (F : Fin (K + 1) → ℝ) :
    discreteTotalProb K F = ∑ i : Fin K, discreteCellProb K F i := rfl
@[simp, grind =] theorem discreteTotalProb_apply (K : ℕ) (F : Fin (K + 1) → ℝ) :
    discreteTotalProb K F = ∑ i : Fin K, discreteCellProb K F i := rfl

/-- Telescoping identity: `discreteTotalProb K F = F (Fin.last K) - F 0`. -/
theorem discreteTotalProb_eq_sub (K : ℕ) (F : Fin (K + 1) → ℝ) :
    discreteTotalProb K F = F (Fin.last K) - F 0 := by
  rw [discreteTotalProb_apply]
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hterm : ∑ i : Fin k, discreteCellProb (k + 1) F i.castSucc =
        ∑ i : Fin k, discreteCellProb k (fun j : Fin (k + 1) ↦ F j.castSucc) i :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [discreteCellProb_apply]
        rfl
    rw [hterm, ih (fun j : Fin (k + 1) ↦ F j.castSucc)]
    have h0 : (0 : Fin (k + 1)).castSucc = 0 := rfl
    simp only [discreteCellProb_apply, h0, Fin.succ_last]
    ring

/-- Boundary value at `0` is preserved by `rFdmStep` whenever `0 ≤ τ`. -/
theorem rFdmStep_apply_zero (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) (F : Fin (K + 1) → ℝ) :
    rFdmStep K τ M F 0 = F 0 := by
  rw [← rFdmStepMatrix_mulVec_apply_zero K τ M (rFdmStep K τ M F),
    rFdmStepMatrix_mulVec_rFdmStep K hτ M F]

/-- Boundary value at `Fin.last K` is preserved by `rFdmStep` whenever `0 ≤ τ`. -/
theorem rFdmStep_apply_last (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) (F : Fin (K + 1) → ℝ) :
    rFdmStep K τ M F (Fin.last K) = F (Fin.last K) := by
  rw [← rFdmStepMatrix_mulVec_apply_last K τ M (rFdmStep K τ M F),
    rFdmStepMatrix_mulVec_rFdmStep K hτ M F]

/-- Boundary value at `0` is preserved across all iterations `rFdmIter` whenever `0 ≤ τ`. -/
theorem rFdmIter_apply_zero (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) (F₀ : Fin (K + 1) → ℝ)
    (n : ℕ) : rFdmIter K τ M F₀ n 0 = F₀ 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [rFdmIter_succ, rFdmStep_apply_zero K hτ M, ih]

/-- Boundary value at `Fin.last K` is preserved across `rFdmIter` whenever `0 ≤ τ`. -/
theorem rFdmIter_apply_last (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) (F₀ : Fin (K + 1) → ℝ)
    (n : ℕ) : rFdmIter K τ M F₀ n (Fin.last K) = F₀ (Fin.last K) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [rFdmIter_succ, rFdmStep_apply_last K hτ M, ih]

/-- One-step conservation of total discrete probability when `F 0 = 0`, `F (Fin.last K) = 1`,
and `0 ≤ τ`. -/
theorem discreteTotalProb_rFdmStep (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) {F : Fin (K + 1) → ℝ}
    (hF0 : F 0 = 0) (hFK : F (Fin.last K) = 1) :
    discreteTotalProb K (rFdmStep K τ M F) = 1 := by
  rw [discreteTotalProb_eq_sub, rFdmStep_apply_last K hτ M, rFdmStep_apply_zero K hτ M, hFK, hF0,
    sub_zero]

/-- Conservation of total discrete probability across all iterations `rFdmIter`. -/
theorem discreteTotalProb_rFdmIter (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℝ → ℝ) {F₀ : Fin (K + 1) → ℝ}
    (hF0 : F₀ 0 = 0) (hFK : F₀ (Fin.last K) = 1) (n : ℕ) :
    discreteTotalProb K (rFdmIter K τ M F₀ n) = 1 := by
  rw [discreteTotalProb_eq_sub, rFdmIter_apply_last K hτ M, rFdmIter_apply_zero K hτ M, hFK, hF0,
    sub_zero]

/-- Discrete expectation `E_h` defined by the trapezoidal rule:
`1 - ∑_{i=1}^{K-1} F_i h - (h/2) F_0 - (h/2) F_K`. -/
@[expose] noncomputable def discreteExpectation (K : ℕ) (F : Fin (K + 1) → ℝ) : ℝ :=
  1 - (∑ i : Fin (K + 1), if 0 < i.1 ∧ i.1 < K then F i * gridStep K else 0) -
    (gridStep K / 2) * F 0 - (gridStep K / 2) * F (Fin.last K)

theorem discreteExpectation_def (K : ℕ) (F : Fin (K + 1) → ℝ) :
    discreteExpectation K F =
      1 - (∑ i : Fin (K + 1), if 0 < i.1 ∧ i.1 < K then F i * gridStep K else 0) -
        (gridStep K / 2) * F 0 - (gridStep K / 2) * F (Fin.last K) := rfl
@[simp, grind =] theorem discreteExpectation_apply (K : ℕ) (F : Fin (K + 1) → ℝ) :
    discreteExpectation K F =
      1 - (∑ i : Fin (K + 1), if 0 < i.1 ∧ i.1 < K then F i * gridStep K else 0) -
        (gridStep K / 2) * F 0 - (gridStep K / 2) * F (Fin.last K) := rfl

private lemma sum_range_pos_sub (m : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ Finset.range m, (if 0 < i then g (i + 1) - g i else 0) =
      if m ≤ 1 then 0 else g m - g 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases k with _ | k
    · simp
    · rcases k with _ | k
      · simp
      · simp only [show ¬ (k + 2 ≤ 1) by omega, show ¬ (k + 2 + 1 ≤ 1) by omega, ↓reduceIte,
          show 0 < k + 2 by omega]
        ring

private lemma sum_interior_diff_eq_zero (K : ℕ) (g : ℕ → ℝ) (hg1 : g 1 = 0) (hgK : g K = 0) :
    ∑ i : Fin (K + 1), (if 0 < i.1 ∧ i.1 < K then g (i.1 + 1) - g i.1 else 0) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if 0 < i ∧ i < K then g (i + 1) - g i else 0),
    Finset.sum_range_succ]
  have hprefix : ∑ i ∈ Finset.range K, (if 0 < i ∧ i < K then g (i + 1) - g i else 0) =
      ∑ i ∈ Finset.range K, (if 0 < i then g (i + 1) - g i else 0) :=
    Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi]
  rw [show (if 0 < K ∧ K < K then g (K + 1) - g K else 0) = 0 by simp, add_zero, hprefix,
    sum_range_pos_sub]
  split_ifs
  · rfl
  · rw [hg1, hgK, sub_self]

/-- One-step conservation of discrete expectation for the pure-drift case (`M = fun _ ↦ 0`)
whenever `1 ≤ K` and `0 < τ`. -/
theorem discreteExpectation_rFdmStep_pureDrift {K : ℕ} (hK : 1 ≤ K) {τ : ℝ} (hτ : 0 < τ)
    (Fprev : Fin (K + 1) → ℝ) :
    discreteExpectation K (rFdmStep K τ (fun _ ↦ 0) Fprev) = discreteExpectation K Fprev := by
  let Fnext := rFdmStep K τ (fun _ ↦ 0) Fprev
  have hsys : rFdmStepMatrix K τ (fun _ ↦ 0) *ᵥ Fnext = Fprev :=
    rFdmStepMatrix_mulVec_rFdmStep K hτ.le (fun _ ↦ 0) Fprev
  let g : ℕ → ℝ := fun i ↦ rFdmDiffCoeff K i * forwardDiff K Fnext i
  have hterm : ∀ i : Fin (K + 1),
      (if 0 < i.1 ∧ i.1 < K then Fnext i * gridStep K else 0) -
          (if 0 < i.1 ∧ i.1 < K then Fprev i * gridStep K else 0) =
        τ * (if 0 < i.1 ∧ i.1 < K then g (i.1 + 1) - g i.1 else 0) := fun i ↦ by
    by_cases hi : 0 < i.1 ∧ i.1 < K
    · simp only [hi, and_self, ↓reduceIte]
      have hres := ((rFdmStepMatrix_mulVec_eq_iff hK hτ (fun _ ↦ 0) Fprev Fnext).mp hsys).2.2
        i hi.1 hi.2
      rw [rFdmResidual_apply, zero_mul, add_zero] at hres
      have hres' : (Fnext i - Fprev i) / τ = (g (i.1 + 1) - g i.1) / gridStep K :=
        sub_eq_zero.mp hres
      have h1 : Fnext i - Fprev i = ((g (i.1 + 1) - g i.1) / gridStep K) * τ :=
        (div_eq_iff hτ.ne').mp hres'
      calc Fnext i * gridStep K - Fprev i * gridStep K
          = (Fnext i - Fprev i) * gridStep K := by ring
        _ = τ * (g (i.1 + 1) - g i.1) := by
            rw [h1, mul_right_comm, div_mul_cancel₀ _ (gridStep_ne_zero hK)]; ring
    · simp only [hi, ↓reduceIte, sub_self, mul_zero]
  have hsum_diff :
      (∑ i : Fin (K + 1), if 0 < i.1 ∧ i.1 < K then Fnext i * gridStep K else 0) -
          (∑ i : Fin (K + 1), if 0 < i.1 ∧ i.1 < K then Fprev i * gridStep K else 0) = 0 := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hterm, ← Finset.mul_sum,
      sum_interior_diff_eq_zero K g (by simp [g]) (by simp [g]), mul_zero]
  rw [discreteExpectation_apply, discreteExpectation_apply,
    rFdmStep_apply_zero K hτ.le (fun _ ↦ 0) Fprev,
    rFdmStep_apply_last K hτ.le (fun _ ↦ 0) Fprev]
  linarith

/-- Conservation of discrete expectation across all iterations for pure drift (`M = fun _ ↦ 0`)
whenever `1 ≤ K` and `0 < τ`. -/
theorem discreteExpectation_rFdmIter_pureDrift {K : ℕ} (hK : 1 ≤ K) {τ : ℝ} (hτ : 0 < τ)
    (F₀ : Fin (K + 1) → ℝ) (n : ℕ) :
    discreteExpectation K (rFdmIter K τ (fun _ ↦ 0) F₀ n) = discreteExpectation K F₀ := by
  induction n with
  | zero => rfl
  | succ k ih => rw [rFdmIter_succ, discreteExpectation_rFdmStep_pureDrift hK hτ, ih]

private lemma rFdmDiffCoeff_mul_forwardDiff_const {K : ℕ} {c : ℝ} (w : Fin (K + 1) → ℝ)
    (hw : ∀ j : Fin (K + 1), 0 < j.1 → j.1 < K → w j = c) (m : ℕ) (hm1 : 1 ≤ m) (hmK : m ≤ K) :
    rFdmDiffCoeff K m * forwardDiff K w m = 0 := by
  by_cases h1 : m = 1
  · rw [h1, rFdmDiffCoeff_one, zero_mul]
  · by_cases hK : m = K
    · rw [hK, rFdmDiffCoeff_self, zero_mul]
    · rw [forwardDiff_of_mem w hm1 hmK,
        hw ⟨m, by omega⟩ (by dsimp; omega) (by dsimp; omega),
        hw ⟨m - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega),
        sub_self, zero_div, mul_zero]

/-- Boundary decoupling for pure drift: for `M = fun _ ↦ 0` and `0 ≤ τ`, updated interior
values `(rFdmStep K τ (fun _ ↦ 0) F) i` (`0 < i.1 < K`) depend only on interior values of `F` and
do not change when `F 0` or `F (Fin.last K)` is modified. -/
theorem rFdmStep_pureDrift_interior_indep_bdry (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    {F₁ F₂ : Fin (K + 1) → ℝ}
    (hEq : ∀ i : Fin (K + 1), 0 < i.1 → i.1 < K → F₁ i = F₂ i)
    {i : Fin (K + 1)} (hi0 : 0 < i.1) (hiK : i.1 < K) :
    rFdmStep K τ (fun _ ↦ 0) F₁ i = rFdmStep K τ (fun _ ↦ 0) F₂ i := by
  let B := rFdmStepMatrix K τ (fun _ ↦ 0)
  let w : Fin (K + 1) → ℝ := F₁ - F₂
  have hw_int : ∀ j : Fin (K + 1), 0 < j.1 → j.1 < K → w j = 0 := fun j hj0 hjK ↦
    sub_eq_zero.mpr (hEq j hj0 hjK)
  have hBw : B *ᵥ w = w := by
    ext j
    by_cases hj0 : j.1 = 0
    · rw [show j = 0 from Fin.ext hj0, rFdmStepMatrix_mulVec_apply_zero]
    · by_cases hjK : j.1 = K
      · rw [show j = Fin.last K from Fin.ext hjK, rFdmStepMatrix_mulVec_apply_last]
      · rw [rFdmStepMatrix_mulVec_apply_interior (by omega) τ (fun _ ↦ 0) w (by omega) (by omega),
          hw_int j (by omega) (by omega),
          rFdmDiffCoeff_mul_forwardDiff_const w hw_int (j.1 + 1) (by omega) (by omega),
          rFdmDiffCoeff_mul_forwardDiff_const w hw_int j.1 (by omega) (by omega)]
        simp
  have hdet : IsUnit B.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_rFdmStepMatrix K hτ (fun _ ↦ 0))
  have hstep_w : rFdmStep K τ (fun _ ↦ 0) w = w := by
    rw [rFdmStep_apply]
    change B⁻¹ *ᵥ w = w
    conv_lhs => rw [← hBw]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hsub : rFdmStep K τ (fun _ ↦ 0) F₁ - rFdmStep K τ (fun _ ↦ 0) F₂ = w := by
    rw [← hstep_w, rFdmStep_apply, rFdmStep_apply, rFdmStep_apply, Matrix.mulVec_sub]
  have hval := congrFun hsub i
  rw [Pi.sub_apply, hw_int i hi0 hiK, sub_eq_zero] at hval; exact hval

/-- Boundary decoupling across all time iterations `rFdmIter` for pure drift (`M = fun _ ↦ 0`). -/
theorem rFdmIter_pureDrift_interior_indep_bdry (K : ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    {F₁ F₂ : Fin (K + 1) → ℝ}
    (hEq : ∀ i : Fin (K + 1), 0 < i.1 → i.1 < K → F₁ i = F₂ i)
    (n : ℕ) {i : Fin (K + 1)} (hi0 : 0 < i.1) (hiK : i.1 < K) :
    rFdmIter K τ (fun _ ↦ 0) F₁ n i = rFdmIter K τ (fun _ ↦ 0) F₂ n i := by
  induction n generalizing i with
  | zero => exact hEq i hi0 hiK
  | succ k ih =>
    rw [rFdmIter_succ, rFdmIter_succ]
    exact rFdmStep_pureDrift_interior_indep_bdry K hτ (fun j hj0 hjK ↦ ih hj0 hjK) hi0 hiK

/-- Characterization of pure-drift steady states: for `0 < τ`, `rFdmStep K τ (fun _ ↦ 0) F = F`
if and only if `F` takes a single constant value on all interior indices `0 < i.1 < K`. -/
theorem rFdmStep_pureDrift_eq_self_iff {K : ℕ} {τ : ℝ} (hτ : 0 < τ) (F : Fin (K + 1) → ℝ) :
    rFdmStep K τ (fun _ ↦ 0) F = F ↔
      ∀ i j : Fin (K + 1), 0 < i.1 → i.1 < K → 0 < j.1 → j.1 < K → F i = F j := by
  let B := rFdmStepMatrix K τ (fun _ ↦ 0)
  have hdet : IsUnit B.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_rFdmStepMatrix K hτ.le (fun _ ↦ 0))
  have hfixed : rFdmStep K τ (fun _ ↦ 0) F = F ↔ B *ᵥ F = F := by
    rw [rFdmStep_apply]
    constructor <;> intro h
    · calc B *ᵥ F = (B * B⁻¹) *ᵥ F := by rw [← Matrix.mulVec_mulVec, h]
        _ = F := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    · calc B⁻¹ *ᵥ F = (B⁻¹ * B) *ᵥ F := by rw [← Matrix.mulVec_mulVec, h]
        _ = F := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  let flux : ℕ → ℝ := fun m ↦ rFdmDiffCoeff K m * forwardDiff K F m
  rw [hfixed]
  constructor
  · intro hBF
    have hflux_eq : ∀ m : ℕ, 1 ≤ m → m ≤ K → flux m = 0 := by
      intro m hm1 hmK
      induction m with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le hm1 with h1 | h1
        · rw [← h1]; simp [flux]
        · have hrow := congrFun hBF ⟨m, by omega⟩
          rw [rFdmStepMatrix_mulVec_apply_interior (by omega) τ (fun _ ↦ 0) F
            (by dsimp; omega) (by dsimp; omega)] at hrow
          dsimp only at hrow
          rw [mul_zero, zero_mul, add_zero] at hrow
          have hdiff : τ * (flux (m + 1) - flux m) / gridStep K = 0 := by
            dsimp only [flux]; linarith
          have hmul : τ * (flux (m + 1) - flux m) = 0 := by
            calc τ * (flux (m + 1) - flux m) =
                (τ * (flux (m + 1) - flux m) / gridStep K) * gridStep K :=
                  (div_mul_cancel₀ _ (gridStep_ne_zero (by omega))).symm
              _ = 0 := by rw [hdiff, zero_mul]
          rw [sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hτ.ne'), ih (by omega) (by omega)]
    have hstep_eq : ∀ d : ℕ, ∀ a b : Fin (K + 1),
        0 < a.1 → a.1 < K → b.1 = a.1 + d → b.1 < K → F a = F b := by
      intro d
      induction d with
      | zero => intro a b _ _ hab _; exact congrArg F (Fin.ext (by omega))
      | succ d ih =>
        intro a b ha0 haK hab hbK
        have ha_eq := ih a ⟨a.1 + d, by omega⟩ ha0 haK rfl (by dsimp; omega)
        have ha_pos := rFdmDiffCoeff_pos_of_interior (K := K) (i := a.1 + d + 1)
          (by omega) (by omega)
        have hfd0 := (mul_eq_zero.mp (hflux_eq (a.1 + d + 1) (by omega) (by omega))).resolve_left
          ha_pos.ne'
        rw [forwardDiff_of_mem F (by omega) (by omega)] at hfd0
        have hsub0 := (div_eq_zero_iff.mp hfd0).resolve_right (gridStep_ne_zero (by omega))
        have hb_eq : (⟨a.1 + d + 1, by omega⟩ : Fin (K + 1)) = b := Fin.ext (by dsimp; omega)
        have hp_eq : (⟨a.1 + d + 1 - 1, by omega⟩ : Fin (K + 1)) = ⟨a.1 + d, by omega⟩ :=
          Fin.ext rfl
        rw [hb_eq, hp_eq, sub_eq_zero] at hsub0
        exact ha_eq.trans hsub0.symm
    intro i j hi0 hiK hj0 hjK
    rcases le_total i.1 j.1 with hij | hji
    · exact hstep_eq (j.1 - i.1) i j hi0 hiK (by omega) hjK
    · exact (hstep_eq (i.1 - j.1) j i hj0 hjK (by omega) hiK).symm
  · intro hconst
    ext i
    by_cases hi0 : i.1 = 0
    · rw [show i = 0 from Fin.ext hi0, rFdmStepMatrix_mulVec_apply_zero]
    · by_cases hiK : i.1 = K
      · rw [show i = Fin.last K from Fin.ext hiK, rFdmStepMatrix_mulVec_apply_last]
      · have hc : ∀ j : Fin (K + 1), 0 < j.1 → j.1 < K → F j = F ⟨1, by omega⟩ :=
          fun j hj0 hjK ↦ hconst j ⟨1, by omega⟩ hj0 hjK (by dsimp; omega) (by dsimp; omega)
        rw [rFdmStepMatrix_mulVec_apply_interior (by omega) τ (fun _ ↦ 0) F
          (by omega) (by omega),
          rFdmDiffCoeff_mul_forwardDiff_const F hc (i.1 + 1) (by omega) (by omega),
          rFdmDiffCoeff_mul_forwardDiff_const F hc i.1 (by omega) (by omega)]
        simp

/-- Pure-drift steady-state characterization for a discrete CDF (`3 ≤ K`, `0 < τ`, `F 0 = 0`,
`F (Fin.last K) = 1`): `rFdmStep K τ (fun _ ↦ 0) F = F` iff `F` equals a constant `c` on all
interior indices `0 < i.1 < K` (in which case
`discreteExpectation K F = 1 - (1 - 1 / K) * c - 1 / (2 * K)`). -/
theorem rFdmStep_pureDrift_cdf_steady_iff {K : ℕ} (hK : 3 ≤ K) {τ : ℝ} (hτ : 0 < τ)
    {F : Fin (K + 1) → ℝ} (hF0 : F 0 = 0) (hFK : F (Fin.last K) = 1) :
    rFdmStep K τ (fun _ ↦ 0) F = F ↔
      ∃ c : ℝ, (∀ i : Fin (K + 1), 0 < i.1 → i.1 < K → F i = c) ∧
        discreteExpectation K F = 1 - (1 - 1 / (K : ℝ)) * c - 1 / (2 * (K : ℝ)) := by
  rw [rFdmStep_pureDrift_eq_self_iff hτ F]
  constructor
  · intro hconst
    let i₁ : Fin (K + 1) := ⟨1, by omega⟩
    refine ⟨F i₁, fun i hi0 hiK ↦ hconst i i₁ hi0 hiK (by dsimp [i₁]; omega) (by dsimp [i₁]; omega),
      ?_⟩
    rw [discreteExpectation_apply, hF0, hFK]
    have hsum : ∑ i : Fin (K + 1), (if 0 < i.1 ∧ i.1 < K then F i * gridStep K else 0) =
        ((K : ℝ) - 1) * F i₁ * gridStep K := by
      have hpt : ∀ i : Fin (K + 1),
          (if 0 < i.1 ∧ i.1 < K then F i * gridStep K else 0) =
            if 0 < i.1 ∧ i.1 < K then F i₁ * gridStep K else 0 := fun i ↦ by
        split_ifs with h
        · rw [hconst i i₁ h.1 h.2 (by dsimp [i₁]; omega) (by dsimp [i₁]; omega)]
        · rfl
      simp_rw [hpt,
        Fin.sum_univ_eq_sum_range (fun i ↦ if 0 < i ∧ i < K then F i₁ * gridStep K else 0),
        Finset.sum_range_succ]
      have hlast : (if 0 < K ∧ K < K then F i₁ * gridStep K else 0) = 0 := by
        simp only [lt_self_iff_false, and_false, ↓reduceIte]
      rw [hlast, add_zero]
      have hsub : K = (K - 1) + 1 := by omega
      have hr : Finset.range K = Finset.range ((K - 1) + 1) := congrArg Finset.range hsub
      rw [hr, Finset.sum_range_succ']
      have hfirst : (if 0 < 0 ∧ 0 < K then F i₁ * gridStep K else 0) = 0 := by
        simp only [lt_self_iff_false, false_and, ↓reduceIte]
      rw [hfirst, add_zero]
      have hcongr : ∑ x ∈ Finset.range (K - 1),
          (if 0 < x + 1 ∧ x + 1 < K then F i₁ * gridStep K else 0) =
          ∑ _x ∈ Finset.range (K - 1), F i₁ * gridStep K :=
        Finset.sum_congr rfl fun x hx ↦ by
          simp [show x + 1 < K by have := Finset.mem_range.mp hx; omega]
      rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
      ring
    rw [hsum, gridStep_apply]
    have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
    field_simp [hK0]; ring
  · rintro ⟨c, hc, _⟩ i j hi0 hiK hj0 hjK
    rw [hc i hi0 hiK, hc j hj0 hjK]

end ConservationAndSteadyState

/-! ### 5. Concrete `K = 3, τ = 1` Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete `K = 3, τ = 1` non-vacuity witness with sign-changing drift `M(x) = 1 - 2x`
(`M(1/3) = 1/3 > 0`, `M(2/3) = -1/3 < 0`) and monotone initial CDF `![0, 1/4, 3/4, 1]`. -/
theorem rFdm_concrete_three_signChange_witness :
    let M : ℝ → ℝ := fun x ↦ 1 - 2 * x
    let F₀ : Fin 4 → ℝ := ![0, 1 / 4, 3 / 4, 1]
    0 < M (gridPoint 3 1) ∧ M (gridPoint 3 2) < 0 ∧
      (rFdmStepMatrix 3 1 M).IsZMatrix ∧
      (rFdmStepMatrix 3 1 M).IsStrictlyRowDiagDominant ∧
      (rFdmStepMatrix 3 1 M).IsNonsingularMMatrix ∧
      (rFdmStepMatrix 3 1 M).IsMonotone ∧
      (rFdmStepMatrix 3 1 M)⁻¹ 0 ⟨1, by decide⟩ = 0 ∧
      (∀ n : ℕ, ‖rFdmIter 3 1 M F₀ n‖ ≤ ‖F₀‖) ∧
      (∀ n : ℕ, ∀ i : Fin 4, rFdmIter 3 1 M F₀ n i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n : ℕ, ∀ i j : Fin 4, i ≤ j → rFdmIter 3 1 M F₀ n i ≤ rFdmIter 3 1 M F₀ n j) ∧
      (∀ n : ℕ, discreteTotalProb 3 (rFdmIter 3 1 M F₀ n) = 1) ∧
      (∀ n : ℕ, ∀ i : Fin 4, 0 ≤ rFdmRecoveredPdf 3 (rFdmIter 3 1 M F₀ n) i) := by
  let M : ℝ → ℝ := fun x ↦ 1 - 2 * x
  let F₀ : Fin 4 → ℝ := ![0, 1 / 4, 3 / 4, 1]
  have hm1 : 0 < M (gridPoint 3 1) := by norm_num [M, gridPoint_apply]
  have hm2 : M (gridPoint 3 2) < 0 := by norm_num [M, gridPoint_apply]
  have hF0 : F₀ 0 = 0 := by simp [F₀]
  have hFK : F₀ (Fin.last 3) = 1 := by simp [F₀, Fin.last]
  have hIcc : ∀ i : Fin 4, F₀ i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by fin_cases i <;> norm_num [F₀]
  have hmono : ∀ i j : Fin 4, i ≤ j → F₀ i ≤ F₀ j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [F₀]
  exact ⟨hm1, hm2,
    isZMatrix_rFdmStepMatrix 3 zero_le_one M,
    isStrictlyRowDiagDominant_rFdmStepMatrix 3 zero_le_one M,
    isNonsingularMMatrix_rFdmStepMatrix 3 zero_le_one M,
    isMonotone_rFdmStepMatrix 3 zero_le_one M,
    rFdmStepMatrix_inv_zero_one_eq_zero (by decide) zero_lt_one M,
    fun n ↦ norm_rFdmIter_le 3 zero_le_one M F₀ n,
    fun n i ↦ rFdmIter_mem_Icc 3 zero_le_one M hIcc n i,
    fun n ↦ rFdmIter_monotone 3 zero_le_one M hmono n,
    fun n ↦ discreteTotalProb_rFdmIter 3 zero_le_one M hF0 hFK n,
    fun n i ↦ rFdmRecoveredPdf_nonneg_of_monotone _ (rFdmIter_monotone 3 zero_le_one M hmono n) i⟩

/-- Concrete `K = 3, τ = 1` pure-drift non-vacuity witness (`M = fun _ ↦ 0`). -/
theorem rFdm_concrete_three_pureDrift_witness :
    let F₀ : Fin 4 → ℝ := ![0, 1 / 4, 3 / 4, 1]
    let Fsteady : Fin 4 → ℝ := ![0, 1 / 2, 1 / 2, 1]
    let Falt : Fin 4 → ℝ := ![5, 1 / 4, 3 / 4, -2]
    (rFdmStepMatrix 3 1 (fun _ ↦ 0))⁻¹ ⟨1, by decide⟩ 0 = 0 ∧
      (∀ n : ℕ, discreteExpectation 3 (rFdmIter 3 1 (fun _ ↦ 0) F₀ n) =
        discreteExpectation 3 F₀) ∧
      rFdmStep 3 1 (fun _ ↦ 0) Fsteady = Fsteady ∧
      discreteExpectation 3 Fsteady = 1 / 2 ∧
      (∀ i : Fin 4, 0 < i.1 → i.1 < 3 →
        rFdmStep 3 1 (fun _ ↦ 0) F₀ i = rFdmStep 3 1 (fun _ ↦ 0) Falt i) := by
  let F₀ : Fin 4 → ℝ := ![0, 1 / 4, 3 / 4, 1]
  let Fsteady : Fin 4 → ℝ := ![0, 1 / 2, 1 / 2, 1]
  let Falt : Fin 4 → ℝ := ![5, 1 / 4, 3 / 4, -2]
  have hS0 : Fsteady 0 = 0 := by simp [Fsteady]
  have hSK : Fsteady (Fin.last 3) = 1 := by simp [Fsteady, Fin.last]
  have hsteady : rFdmStep 3 1 (fun _ ↦ 0) Fsteady = Fsteady ∧
      discreteExpectation 3 Fsteady = 1 / 2 := by
    have hiff := (rFdmStep_pureDrift_cdf_steady_iff (K := 3) (by decide) zero_lt_one hS0 hSK).mpr
      ⟨1 / 2, (fun i hi0 hiK ↦ by
        fin_cases i <;> first | exact absurd hi0 (by decide) |
          exact absurd hiK (by decide) | norm_num [Fsteady]),
        by
          simp only [discreteExpectation_apply, gridStep_apply, Fin.last]
          rw [Fin.sum_univ_four]
          norm_num [Fsteady]⟩
    refine ⟨hiff, ?_⟩
    simp only [discreteExpectation_apply, gridStep_apply, Fin.last]
    rw [Fin.sum_univ_four]
    norm_num [Fsteady]
  have heq_int : ∀ i : Fin 4, 0 < i.1 → i.1 < 3 → F₀ i = Falt i := fun i hi0 hiK ↦ by
    fin_cases i <;> first | exact absurd hi0 (by decide) | exact absurd hiK (by decide) |
      norm_num [F₀, Falt]
  exact ⟨rFdmStepMatrix_pureDrift_inv_one_zero_eq_zero (by decide) zero_lt_one,
    fun n ↦ discreteExpectation_rFdmIter_pureDrift (by decide) zero_lt_one F₀ n,
    hsteady.1, hsteady.2,
    fun i hi0 hiK ↦ rFdmStep_pureDrift_interior_indep_bdry 3 zero_le_one heq_int hi0 hiK⟩

end ConcreteWitnesses

end Papers.arxiv_2310_17117
