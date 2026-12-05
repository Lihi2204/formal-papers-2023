module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaedon Park, Hong-Bae Jeon, Jungho Cho,
   Chan-Byoung Chae, "Measurement-based Close-in Path Loss Modeling with Diffraction for Rural
   Long-distance Communications", arXiv:2305.01152 (v1), https://arxiv.org/abs/2305.01152.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01152.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Close-In Path Loss Least-Squares Regression with Diffraction

Formalization of Section III and Appendix A of `arXiv:2305.01152v1` over `[Fintype ι]` (`Fin N`
specializations), recalling `PaperLib.Statistics.LinearModel.FixedInterceptOLS`
(`ProbabilityTheory.fixedInterceptOls*`, `ProbabilityTheory.fixedInterceptOlsTwo*`).

## Main declarations

- `ciNormalRhs_eq_fixedInterceptOlsNormalRhs`, `ciLeastSquaresVec_eq_fixedInterceptOlsEstimate`,
  `ciPleEstimate_eq_fixedInterceptOlsTwoEstimate₁`,
  `ciAlphaEstimate_eq_fixedInterceptOlsTwoEstimate₂`,
  `ciResidual`, `ciResidual_eq_fixedInterceptOlsResidual`, `sampleStdDev_ciResidual_le_sqrt_ciMSE`,
  `sampleStdDev_ciResidual_eq_sqrt_ciMSE_of_sampleMean_eq_zero`: `FixedInterceptOLS` bridges and
  residual shadow-fading STD vs. $\sqrt{\mathrm{MSE}}$ bounds.
- `ciSSE_nonneg`..`ciNormalRhs_one`, `ciSSE_eq_olsObjective`, `ciMSE_eq_sampleMSE`,
  `isMinOn_ciMSE_iff_isMinOn_ciSSE`, `ciLeastSquaresVec_eq_multipleOlsEstimate`: Gram/metric
  bridges.
- `hasDerivAt_ciSSE_left`, `hasDerivAt_ciSSE_right`, `hasDerivAt_ciMSE_left`,
  `hasDerivAt_ciMSE_right`, `ciPartialDeriv_eq_zero_iff_normalEq`,
  `ciMSE_partialDeriv_eq_zero_iff_normalEq`, `ciMatrixEq_iff_normalEq`: derivatives and normal eqs.
- `ciMatrixEq_iff_eq_ciLeastSquaresVec`..`ciAlphaEstimate_eq_cramer`,
  `ciSSE_eq_min_add_quadratic`..`ciPleEstimate_eq_sub_alpha_mul`: optimality, Cramer's rule,
  Pythagorean excess, strict error reduction, exact recovery, and PLE shifts.
- `ciEstimatedVec_ciDesignDist_eq_ciPathLossDiff`..`ciLeastSquaresVec_fin_three_witness`: physical
  design, `Fin N`, and `Fin 3` witness.

## Source correspondence

From `Chae_WCL1.tex` (`arXiv:2305.01152v1`, Section III and
Appendix A):
- `\label{estv}`: `ciEstimatedVec_def`, `ciEstimatedVec_ciDesignDist_eq_ciPathLossDiff`.
- `\label{cim}`, `\label{eq:eq_matrixfinalinvCIdiff_T}`: `ciGramMatrix_eq_matrix_of`,
  `ciLeastSquaresVec_def`, `ciPleEstimate_def`, `ciAlphaEstimate_def`,
  `ciLeastSquaresVec_eq_fixedInterceptOlsEstimate`,
  `ciPleEstimate_eq_fixedInterceptOlsTwoEstimate₁`,
  `ciAlphaEstimate_eq_fixedInterceptOlsTwoEstimate₂`, `ciMatrixEq_iff_eq_ciLeastSquaresVec`,
  `isMinOn_ciMSE_iff_eq_ciLeastSquaresVec`, `isMinOn_ciMSE_ciPathLoss_iff`.
- `\label{eq:eq_cost}`: `ciMSE_def`, `ciMSE_eq_sampleMSE`, `hasDerivAt_ciMSE_left`,
  `hasDerivAt_ciMSE_right`, `sampleStdDev_ciResidual_le_sqrt_ciMSE`,
  `sampleStdDev_ciResidual_eq_sqrt_ciMSE_of_sampleMean_eq_zero`.
- `\label{eq:eq_mincost}`: `ciSSE_def`, `isMinOn_ciMSE_iff_isMinOn_ciSSE`.
- `\label{eq:eq_partialBcostResultforCI}`: `hasDerivAt_ciSSE_left`, `hasDerivAt_ciSSE_right`,
  `ciPartialDeriv_eq_zero_iff_normalEq`, `ciMSE_partialDeriv_eq_zero_iff_normalEq`.
- `\label{eq:eq_matrixfinalCIfiff}`: `ciMatrixEq_iff_normalEq`,
  `ciNormalRhs_eq_fixedInterceptOlsNormalRhs`.
- `\label{eq:eq_matrixfinalinvCIdiff}`: `ciMatrixEq_iff_eq_ciEstimates`,
  `ciMSE_partialDeriv_eq_zero_iff_isMinOn`, `ciGramMatrix_inv_eq_smul_adjugate`,
  `ciPleEstimate_eq_cramer`, `ciAlphaEstimate_eq_cramer`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2305_01152

open PaperLib

/-! ### Definitions, FixedInterceptOLS Recalls, and Residual STD Bounds -/

section GramAndRhs
variable {ι : Type*}

lemma ciEstimatedVec_def (A B C : ℝ) (x₁ x₂ : ι → ℝ) :
    ciEstimatedVec A B C x₁ x₂ = fun i ↦ A + B * x₁ i + C * x₂ i := rfl

variable [Fintype ι]

lemma ciSSE_def (A : ℝ) (x₁ x₂ yHat : ι → ℝ) (B C : ℝ) :
    ciSSE A x₁ x₂ yHat B C = ∑ i : ι, (yHat i - ciEstimatedVec A B C x₁ x₂ i) ^ 2 :=
  ciSSE_apply A x₁ x₂ yHat B C

/-- The close-in sum of squared errors `ciSSE` is unconditionally nonnegative. -/
theorem ciSSE_nonneg (A : ℝ) (x₁ x₂ yHat : ι → ℝ) (B C : ℝ) :
    0 ≤ ciSSE A x₁ x₂ yHat B C := by
  change 0 ≤ ProbabilityTheory.fixedInterceptOlsTwoObjective (fun _ ↦ A) x₁ x₂ yHat B C
  rw [ProbabilityTheory.fixedInterceptOlsTwoObjective_eq_fixedInterceptOlsObjective]
  exact ProbabilityTheory.fixedInterceptOlsObjective_nonneg _ _ _ _

lemma ciMSE_def (A : ℝ) (x₁ x₂ yHat : ι → ℝ) (B C : ℝ) :
    ciMSE A x₁ x₂ yHat B C = ciSSE A x₁ x₂ yHat B C / (Fintype.card ι : ℝ) :=
  ciMSE_apply A x₁ x₂ yHat B C

/-- The close-in mean squared error `ciMSE` is unconditionally nonnegative. -/
theorem ciMSE_nonneg (A : ℝ) (x₁ x₂ yHat : ι → ℝ) (B C : ℝ) :
    0 ≤ ciMSE A x₁ x₂ yHat B C := by
  change 0 ≤ ProbabilityTheory.fixedInterceptOlsTwoMSE (fun _ ↦ A) x₁ x₂ yHat B C
  rw [ProbabilityTheory.fixedInterceptOlsTwoMSE_apply,
    ProbabilityTheory.fixedInterceptOlsTwoObjective_eq_fixedInterceptOlsObjective,
    ← ProbabilityTheory.fixedInterceptOlsMSE_apply]
  exact ProbabilityTheory.fixedInterceptOlsMSE_nonneg _ _ _ _

@[simp] lemma ciGramMatrix_zero_zero (x₁ x₂ : ι → ℝ) :
    ciGramMatrix x₁ x₂ 0 0 = ∑ i : ι, x₁ i * x₁ i := by simp [ciGramMatrix_def]
@[simp] lemma ciGramMatrix_zero_one (x₁ x₂ : ι → ℝ) :
    ciGramMatrix x₁ x₂ 0 1 = ∑ i : ι, x₁ i * x₂ i := by simp [ciGramMatrix_def]
@[simp] lemma ciGramMatrix_one_zero (x₁ x₂ : ι → ℝ) :
    ciGramMatrix x₁ x₂ 1 0 = ∑ i : ι, x₂ i * x₁ i := by simp [ciGramMatrix_def]
@[simp] lemma ciGramMatrix_one_one (x₁ x₂ : ι → ℝ) :
    ciGramMatrix x₁ x₂ 1 1 = ∑ i : ι, x₂ i * x₂ i := by simp [ciGramMatrix_def]

/-- Explicit $2 \times 2$ matrix representation of `ciGramMatrix x₁ x₂`. -/
theorem ciGramMatrix_eq_matrix_of (x₁ x₂ : ι → ℝ) : ciGramMatrix x₁ x₂ = Matrix.of
    ![![∑ i : ι, x₁ i * x₁ i, ∑ i : ι, x₁ i * x₂ i],
      ![∑ i : ι, x₂ i * x₁ i, ∑ i : ι, x₂ i * x₂ i]] := by
  ext j k; fin_cases j <;> fin_cases k <;> simp

/-- The close-in Gram matrix `ciGramMatrix x₁ x₂` is symmetric. -/
theorem ciGramMatrix_isSymm (x₁ x₂ : ι → ℝ) : (ciGramMatrix x₁ x₂).IsSymm :=
  ProbabilityTheory.gramMatrix_isSymm (ProbabilityTheory.designMatrixTwo x₁ x₂)

/-- The determinant of `ciGramMatrix x₁ x₂` equals `ProbabilityTheory.gramDetTwo x₁ x₂`. -/
theorem ciGramMatrix_det_eq (x₁ x₂ : ι → ℝ) :
    (ciGramMatrix x₁ x₂).det = ProbabilityTheory.gramDetTwo x₁ x₂ :=
  ProbabilityTheory.det_gramMatrix_designMatrixTwo x₁ x₂

lemma ciNormalRhs_def (A : ℝ) (x₁ x₂ yHat : ι → ℝ) : ciNormalRhs A x₁ x₂ yHat =
    ![∑ i : ι, x₁ i * yHat i - ∑ i : ι, A * x₁ i,
      ∑ i : ι, x₂ i * yHat i - ∑ i : ι, A * x₂ i] := rfl
@[simp] lemma ciNormalRhs_zero (A : ℝ) (x₁ x₂ yHat : ι → ℝ) :
    ciNormalRhs A x₁ x₂ yHat 0 = ∑ i : ι, x₁ i * yHat i - ∑ i : ι, A * x₁ i := rfl
@[simp] lemma ciNormalRhs_one (A : ℝ) (x₁ x₂ yHat : ι → ℝ) :
    ciNormalRhs A x₁ x₂ yHat 1 = ∑ i : ι, x₂ i * yHat i - ∑ i : ι, A * x₂ i := rfl

private lemma sum_mul_sub_const (A : ℝ) (f yHat : ι → ℝ) :
    (∑ i : ι, f i * (yHat i - A)) = ∑ i : ι, f i * yHat i - ∑ i : ι, A * f i := by
  simp_rw [fun i ↦ show f i * (yHat i - A) = f i * yHat i - A * f i by ring,
    Finset.sum_sub_distrib]

/-- Identification of `ciNormalRhs` with `ProbabilityTheory.fixedInterceptOlsNormalRhs`. -/
theorem ciNormalRhs_eq_fixedInterceptOlsNormalRhs (A : ℝ) (x₁ x₂ yHat : ι → ℝ) :
    ciNormalRhs A x₁ x₂ yHat = ProbabilityTheory.fixedInterceptOlsNormalRhs (fun _ ↦ A)
      (ProbabilityTheory.designMatrixTwo x₁ x₂) yHat := by
  ext j; fin_cases j <;> simp [ProbabilityTheory.fixedInterceptOlsNormalRhs_apply,
    ProbabilityTheory.designMatrixTwo_apply_zero, ProbabilityTheory.designMatrixTwo_apply_one,
    sum_mul_sub_const]

lemma ciLeastSquaresVec_def (A : ℝ) (x₁ x₂ yHat : ι → ℝ) :
    ciLeastSquaresVec A x₁ x₂ yHat = (ciGramMatrix x₁ x₂)⁻¹ *ᵥ ciNormalRhs A x₁ x₂ yHat := rfl

/-- Identification of `ciLeastSquaresVec` with `ProbabilityTheory.fixedInterceptOlsEstimate`. -/
theorem ciLeastSquaresVec_eq_fixedInterceptOlsEstimate (A : ℝ) (x₁ x₂ yHat : ι → ℝ) :
    ciLeastSquaresVec A x₁ x₂ yHat = ProbabilityTheory.fixedInterceptOlsEstimate (fun _ ↦ A)
      (ProbabilityTheory.designMatrixTwo x₁ x₂) yHat := by
  rw [ciLeastSquaresVec_def, ciGramMatrix_def, ciNormalRhs_eq_fixedInterceptOlsNormalRhs,
    ProbabilityTheory.fixedInterceptOlsEstimate_def]

lemma ciPleEstimate_def (A : ℝ) (x₁ x₂ yHat : ι → ℝ) :
    ciPleEstimate A x₁ x₂ yHat = ciLeastSquaresVec A x₁ x₂ yHat 0 := rfl

/-- Identification of `ciPleEstimate` with `ProbabilityTheory.fixedInterceptOlsTwoEstimate₁`. -/
theorem ciPleEstimate_eq_fixedInterceptOlsTwoEstimate₁ (A : ℝ) (x₁ x₂ yHat : ι → ℝ) :
    ciPleEstimate A x₁ x₂ yHat =
      ProbabilityTheory.fixedInterceptOlsTwoEstimate₁ (fun _ ↦ A) x₁ x₂ yHat := by
  rw [ciPleEstimate_def, ciLeastSquaresVec_eq_fixedInterceptOlsEstimate,
    ProbabilityTheory.fixedInterceptOlsTwoEstimate₁_def]

lemma ciAlphaEstimate_def (A : ℝ) (x₁ x₂ yHat : ι → ℝ) :
    ciAlphaEstimate A x₁ x₂ yHat = ciLeastSquaresVec A x₁ x₂ yHat 1 := rfl

/-- Identification of `ciAlphaEstimate` with `ProbabilityTheory.fixedInterceptOlsTwoEstimate₂`. -/
theorem ciAlphaEstimate_eq_fixedInterceptOlsTwoEstimate₂ (A : ℝ) (x₁ x₂ yHat : ι → ℝ) :
    ciAlphaEstimate A x₁ x₂ yHat =
      ProbabilityTheory.fixedInterceptOlsTwoEstimate₂ (fun _ ↦ A) x₁ x₂ yHat := by
  rw [ciAlphaEstimate_def, ciLeastSquaresVec_eq_fixedInterceptOlsEstimate,
    ProbabilityTheory.fixedInterceptOlsTwoEstimate₂_def]

lemma ciFixedAlphaPleEstimate_def (A α : ℝ) (x₁ x₂ yHat : ι → ℝ) :
    ciFixedAlphaPleEstimate A α x₁ x₂ yHat =
      (∑ i : ι, x₁ i * (yHat i - A - α * x₂ i)) / (∑ i : ι, x₁ i ^ 2) :=
  ciFixedAlphaPleEstimate_apply A α x₁ x₂ yHat

/-- Close-in shadow-fading residual vector at `(ciPleEstimate, ciAlphaEstimate)`. -/
noncomputable def ciResidual (A : ℝ) (x₁ x₂ yHat : ι → ℝ) (i : ι) : ℝ :=
  yHat i - ciEstimatedVec A (ciPleEstimate A x₁ x₂ yHat)
    (ciAlphaEstimate A x₁ x₂ yHat) x₁ x₂ i

lemma ciResidual_def (A : ℝ) (x₁ x₂ yHat : ι → ℝ) :
    ciResidual A x₁ x₂ yHat = fun i ↦ yHat i - ciEstimatedVec A
      (ciPleEstimate A x₁ x₂ yHat) (ciAlphaEstimate A x₁ x₂ yHat) x₁ x₂ i := rfl

@[simp, grind =] lemma ciResidual_apply (A : ℝ) (x₁ x₂ yHat : ι → ℝ) (i : ι) :
    ciResidual A x₁ x₂ yHat i = yHat i - (A + ciPleEstimate A x₁ x₂ yHat * x₁ i +
      ciAlphaEstimate A x₁ x₂ yHat * x₂ i) := rfl

/-- Identification of `ciResidual` with `ProbabilityTheory.fixedInterceptOlsResidual`. -/
theorem ciResidual_eq_fixedInterceptOlsResidual (A : ℝ) (x₁ x₂ yHat : ι → ℝ) :
    ciResidual A x₁ x₂ yHat = ProbabilityTheory.fixedInterceptOlsResidual (fun _ ↦ A)
      (ProbabilityTheory.designMatrixTwo x₁ x₂) yHat := by
  ext i; rw [ciResidual_apply, ProbabilityTheory.fixedInterceptOlsResidual_apply,
    ProbabilityTheory.designMatrixTwo_mulVec, ← ciLeastSquaresVec_eq_fixedInterceptOlsEstimate,
    ← ciPleEstimate_def, ← ciAlphaEstimate_def]; ring

private lemma ciMSE_estimate_eq_fixedInterceptOlsMSE (A : ℝ) (x₁ x₂ yHat : ι → ℝ) :
    ciMSE A x₁ x₂ yHat (ciPleEstimate A x₁ x₂ yHat) (ciAlphaEstimate A x₁ x₂ yHat) =
      ProbabilityTheory.fixedInterceptOlsMSE (fun _ ↦ A)
        (ProbabilityTheory.designMatrixTwo x₁ x₂) yHat
        (ProbabilityTheory.fixedInterceptOlsEstimate (fun _ ↦ A)
          (ProbabilityTheory.designMatrixTwo x₁ x₂) yHat) := by
  have hest : ![ciPleEstimate A x₁ x₂ yHat, ciAlphaEstimate A x₁ x₂ yHat] =
      ProbabilityTheory.fixedInterceptOlsEstimate (fun _ ↦ A)
        (ProbabilityTheory.designMatrixTwo x₁ x₂) yHat := by
    rw [← ciLeastSquaresVec_eq_fixedInterceptOlsEstimate]; ext j; fin_cases j <;> rfl
  change ProbabilityTheory.fixedInterceptOlsTwoMSE (fun _ ↦ A) x₁ x₂ yHat
    (ciPleEstimate A x₁ x₂ yHat) (ciAlphaEstimate A x₁ x₂ yHat) = _
  rw [ProbabilityTheory.fixedInterceptOlsTwoMSE_apply,
    ProbabilityTheory.fixedInterceptOlsTwoObjective_eq_fixedInterceptOlsObjective,
    ← ProbabilityTheory.fixedInterceptOlsMSE_apply, hest]

/-- Sample standard deviation of `ciResidual` is bounded above by `√(ciMSE)` at the OLS
estimates (Section IV–V shadow-fading STD vs. RMSE relationship). -/
theorem sampleStdDev_ciResidual_le_sqrt_ciMSE (A : ℝ) (x₁ x₂ yHat : ι → ℝ) :
    ProbabilityTheory.sampleStdDev (ciResidual A x₁ x₂ yHat) ≤
      √(ciMSE A x₁ x₂ yHat (ciPleEstimate A x₁ x₂ yHat) (ciAlphaEstimate A x₁ x₂ yHat)) := by
  rw [ciResidual_eq_fixedInterceptOlsResidual, ciMSE_estimate_eq_fixedInterceptOlsMSE]
  exact ProbabilityTheory.sampleStdDev_fixedInterceptOlsResidual_le_sqrt_mse _ _ _

/-- When `ciResidual` has sample mean zero, its sample standard deviation equals `√(ciMSE)`. -/
theorem sampleStdDev_ciResidual_eq_sqrt_ciMSE_of_sampleMean_eq_zero {A : ℝ} {x₁ x₂ yHat : ι → ℝ}
    (hm : ProbabilityTheory.sampleMean (ciResidual A x₁ x₂ yHat) = 0) :
    ProbabilityTheory.sampleStdDev (ciResidual A x₁ x₂ yHat) =
      √(ciMSE A x₁ x₂ yHat (ciPleEstimate A x₁ x₂ yHat) (ciAlphaEstimate A x₁ x₂ yHat)) := by
  rw [ciResidual_eq_fixedInterceptOlsResidual] at hm ⊢
  rw [ciMSE_estimate_eq_fixedInterceptOlsMSE]
  exact
    ProbabilityTheory.sampleStdDev_fixedInterceptOlsResidual_eq_sqrt_mse_of_sampleMean_eq_zero hm

end GramAndRhs

/-! ### Objective Bridges, Partial Derivatives, and Normal Equations -/

section ObjectiveAndDerivatives
variable {ι : Type*} [Fintype ι]

/-- Equivalence between `ciSSE` and `ProbabilityTheory.olsObjective` on `yHat - A`. -/
theorem ciSSE_eq_olsObjective (A : ℝ) (x₁ x₂ yHat : ι → ℝ) (B C : ℝ) :
    ciSSE A x₁ x₂ yHat B C = ProbabilityTheory.olsObjective
      (ProbabilityTheory.designMatrixTwo x₁ x₂) (fun i ↦ yHat i - A) ![B, C] := by
  change ProbabilityTheory.fixedInterceptOlsTwoObjective (fun _ ↦ A) x₁ x₂ yHat B C = _
  rw [ProbabilityTheory.fixedInterceptOlsTwoObjective_eq_fixedInterceptOlsObjective,
    ProbabilityTheory.fixedInterceptOlsObjective_eq_olsObjective]

/-- Bridge connecting `ciMSE` to `Statistics.sampleMSE` over `Finset.univ`. -/
theorem ciMSE_eq_sampleMSE (A : ℝ) (x₁ x₂ yHat : ι → ℝ) (B C : ℝ) :
    ciMSE A x₁ x₂ yHat B C =
      Statistics.sampleMSE Finset.univ (ciEstimatedVec A B C x₁ x₂) yHat := by
  simp only [ciMSE_apply, ciSSE_apply, Statistics.sampleMSE_apply, Finset.card_univ]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ sub_sq_comm _ _

/-- On any nonempty finite sample `ι`, global minimization of `ciMSE` iff global minimization of
`ciSSE`. -/
theorem isMinOn_ciMSE_iff_isMinOn_ciSSE [Nonempty ι] (A : ℝ) (x₁ x₂ yHat : ι → ℝ) (B C : ℝ) :
    IsMinOn (fun p : ℝ × ℝ ↦ ciMSE A x₁ x₂ yHat p.1 p.2) Set.univ (B, C) ↔
      IsMinOn (fun p : ℝ × ℝ ↦ ciSSE A x₁ x₂ yHat p.1 p.2) Set.univ (B, C) := by
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [isMinOn_univ_iff, ciMSE_apply]
  exact forall_congr' fun _ ↦ div_le_div_iff_of_pos_right hpos

/-- Partial derivative of `ciSSE A x₁ x₂ yHat · C` with respect to `B`. -/
theorem hasDerivAt_ciSSE_left (A B C : ℝ) (x₁ x₂ yHat : ι → ℝ) :
    HasDerivAt (fun b ↦ ciSSE A x₁ x₂ yHat b C)
      (-2 * ∑ i : ι, x₁ i * (yHat i - (A + B * x₁ i + C * x₂ i))) B :=
  ProbabilityTheory.hasDerivAt_fixedInterceptOlsTwoObjective_left (fun _ ↦ A) x₁ x₂ yHat B C

/-- Partial derivative of `ciSSE A x₁ x₂ yHat B ·` with respect to `C`. -/
theorem hasDerivAt_ciSSE_right (A B C : ℝ) (x₁ x₂ yHat : ι → ℝ) :
    HasDerivAt (fun c ↦ ciSSE A x₁ x₂ yHat B c)
      (-2 * ∑ i : ι, x₂ i * (yHat i - (A + B * x₁ i + C * x₂ i))) C :=
  ProbabilityTheory.hasDerivAt_fixedInterceptOlsTwoObjective_right (fun _ ↦ A) x₁ x₂ yHat B C

/-- Partial derivative of `ciMSE A x₁ x₂ yHat · C` with respect to `B`. -/
theorem hasDerivAt_ciMSE_left (A B C : ℝ) (x₁ x₂ yHat : ι → ℝ) :
    HasDerivAt (fun b ↦ ciMSE A x₁ x₂ yHat b C)
      ((-2 * ∑ i : ι, x₁ i * (yHat i - (A + B * x₁ i + C * x₂ i))) /
        (Fintype.card ι : ℝ)) B :=
  ProbabilityTheory.hasDerivAt_fixedInterceptOlsTwoMSE_left (fun _ ↦ A) x₁ x₂ yHat B C

/-- Partial derivative of `ciMSE A x₁ x₂ yHat B ·` with respect to `C`. -/
theorem hasDerivAt_ciMSE_right (A B C : ℝ) (x₁ x₂ yHat : ι → ℝ) :
    HasDerivAt (fun c ↦ ciMSE A x₁ x₂ yHat B c)
      ((-2 * ∑ i : ι, x₂ i * (yHat i - (A + B * x₁ i + C * x₂ i))) /
        (Fintype.card ι : ℝ)) C :=
  ProbabilityTheory.hasDerivAt_fixedInterceptOlsTwoMSE_right (fun _ ↦ A) x₁ x₂ yHat B C

/-- Matrix normal equation `ciGramMatrix x₁ x₂ *ᵥ ![B, C] = ciNormalRhs ...` iff the two
scalar normal equations. -/
theorem ciMatrixEq_iff_normalEq (A B C : ℝ) (x₁ x₂ yHat : ι → ℝ) :
    ciGramMatrix x₁ x₂ *ᵥ ![B, C] = ciNormalRhs A x₁ x₂ yHat ↔
      (∑ i : ι, x₁ i * yHat i =
          ∑ i : ι, A * x₁ i + ∑ i : ι, B * x₁ i * x₁ i + ∑ i : ι, C * x₁ i * x₂ i ∧
        ∑ i : ι, x₂ i * yHat i =
          ∑ i : ι, A * x₂ i + ∑ i : ι, B * x₂ i * x₁ i + ∑ i : ι, C * x₂ i * x₂ i) := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, ciGramMatrix_zero_zero,
    ciGramMatrix_zero_one, ciGramMatrix_one_zero, ciGramMatrix_one_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, ciNormalRhs_zero, ciNormalRhs_one, Finset.sum_mul]
  have hconv : ∀ (c : ℝ) (f g : ι → ℝ), (∑ i : ι, f i * g i * c) = ∑ i : ι, c * f i * g i :=
    fun c f g ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hconv, hconv, hconv, hconv]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Vanishing of the partial derivatives of `ciSSE` iff the two-equation normal system. -/
theorem ciPartialDeriv_eq_zero_iff_normalEq (A B C : ℝ) (x₁ x₂ yHat : ι → ℝ) :
    (deriv (fun b ↦ ciSSE A x₁ x₂ yHat b C) B = 0 ∧
      deriv (fun c ↦ ciSSE A x₁ x₂ yHat B c) C = 0) ↔
      (∑ i : ι, x₁ i * yHat i =
          ∑ i : ι, A * x₁ i + ∑ i : ι, B * x₁ i * x₁ i + ∑ i : ι, C * x₁ i * x₂ i ∧
        ∑ i : ι, x₂ i * yHat i =
          ∑ i : ι, A * x₂ i + ∑ i : ι, B * x₂ i * x₁ i + ∑ i : ι, C * x₂ i * x₂ i) := by
  rw [← ciMatrixEq_iff_normalEq, ciGramMatrix_def, ciNormalRhs_eq_fixedInterceptOlsNormalRhs]
  exact ProbabilityTheory.fixedInterceptOlsTwo_partialDeriv_eq_zero_iff_normalEq
    (fun _ ↦ A) x₁ x₂ yHat B C

/-- Vanishing of the partial derivatives of `ciMSE` iff the two-equation normal system. -/
theorem ciMSE_partialDeriv_eq_zero_iff_normalEq [Nonempty ι] (A B C : ℝ) (x₁ x₂ yHat : ι → ℝ) :
    (deriv (fun b ↦ ciMSE A x₁ x₂ yHat b C) B = 0 ∧
      deriv (fun c ↦ ciMSE A x₁ x₂ yHat B c) C = 0) ↔
      (∑ i : ι, x₁ i * yHat i =
          ∑ i : ι, A * x₁ i + ∑ i : ι, B * x₁ i * x₁ i + ∑ i : ι, C * x₁ i * x₂ i ∧
        ∑ i : ι, x₂ i * yHat i =
          ∑ i : ι, A * x₂ i + ∑ i : ι, B * x₂ i * x₁ i + ∑ i : ι, C * x₂ i * x₂ i) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [(hasDerivAt_ciMSE_left A B C x₁ x₂ yHat).deriv,
    (hasDerivAt_ciMSE_right A B C x₁ x₂ yHat).deriv, div_eq_zero_iff, div_eq_zero_iff,
    or_iff_left hcard, or_iff_left hcard, ← (hasDerivAt_ciSSE_left A B C x₁ x₂ yHat).deriv,
    ← (hasDerivAt_ciSSE_right A B C x₁ x₂ yHat).deriv, ciPartialDeriv_eq_zero_iff_normalEq]

end ObjectiveAndDerivatives

/-! ### Closed-Form Least-Squares Solution, Optimality, and Exact Recovery -/

section OptimalityAndRecovery
variable {ι : Type*} [Fintype ι]

/-- Equality of `ciLeastSquaresVec` with `ProbabilityTheory.multipleOlsEstimate` on `yHat - A`. -/
theorem ciLeastSquaresVec_eq_multipleOlsEstimate (A : ℝ) (x₁ x₂ yHat : ι → ℝ) :
    ciLeastSquaresVec A x₁ x₂ yHat = ProbabilityTheory.multipleOlsEstimate
      (ProbabilityTheory.designMatrixTwo x₁ x₂) (fun i ↦ yHat i - A) := by
  rw [ciLeastSquaresVec_eq_fixedInterceptOlsEstimate,
    ProbabilityTheory.fixedInterceptOlsEstimate_eq_multipleOlsEstimate]

/-- Under invertible Gram determinant, the matrix normal system holds iff `![B, C]` equals
`ciLeastSquaresVec`. -/
theorem ciMatrixEq_iff_eq_ciLeastSquaresVec {A B C : ℝ} {x₁ x₂ yHat : ι → ℝ}
    (hdet : IsUnit (ciGramMatrix x₁ x₂).det) :
    ciGramMatrix x₁ x₂ *ᵥ ![B, C] = ciNormalRhs A x₁ x₂ yHat ↔
      ![B, C] = ciLeastSquaresVec A x₁ x₂ yHat := by
  rw [ciGramMatrix_def] at hdet ⊢
  rw [ciNormalRhs_eq_fixedInterceptOlsNormalRhs, ciLeastSquaresVec_eq_fixedInterceptOlsEstimate,
    ← ProbabilityTheory.isMinOn_fixedInterceptOlsObjective_iff_normalEq,
    ProbabilityTheory.isMinOn_fixedInterceptOlsObjective_iff_eq_estimate hdet]

private lemma vecTwo_eq_iff (v : Fin 2 → ℝ) (B C : ℝ) : ![B, C] = v ↔ B = v 0 ∧ C = v 1 :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨_, _⟩ ↦ by ext j; fin_cases j <;> assumption⟩

/-- Coordinatewise form of `ciMatrixEq_iff_eq_ciLeastSquaresVec`. -/
theorem ciMatrixEq_iff_eq_ciEstimates {A B C : ℝ} {x₁ x₂ yHat : ι → ℝ}
    (hdet : IsUnit (ciGramMatrix x₁ x₂).det) :
    ciGramMatrix x₁ x₂ *ᵥ ![B, C] = ciNormalRhs A x₁ x₂ yHat ↔
      B = ciPleEstimate A x₁ x₂ yHat ∧ C = ciAlphaEstimate A x₁ x₂ yHat := by
  rw [ciMatrixEq_iff_eq_ciLeastSquaresVec hdet, vecTwo_eq_iff, ciPleEstimate_def,
    ciAlphaEstimate_def]

/-- Global least-squares optimality characterization for `ciSSE`. -/
theorem isMinOn_ciSSE_iff_eq_ciLeastSquaresVec {A B C : ℝ} {x₁ x₂ yHat : ι → ℝ}
    (hdet : 0 < ProbabilityTheory.gramDetTwo x₁ x₂) :
    IsMinOn (fun p : ℝ × ℝ ↦ ciSSE A x₁ x₂ yHat p.1 p.2) Set.univ (B, C) ↔
      B = ciPleEstimate A x₁ x₂ yHat ∧ C = ciAlphaEstimate A x₁ x₂ yHat := by
  rw [ciPleEstimate_eq_fixedInterceptOlsTwoEstimate₁,
    ciAlphaEstimate_eq_fixedInterceptOlsTwoEstimate₂]
  exact ProbabilityTheory.isMinOn_fixedInterceptOlsTwoObjective_iff_eq hdet B C

/-- Global least-squares optimality characterization for `ciMSE` on a nonempty sample. -/
theorem isMinOn_ciMSE_iff_eq_ciLeastSquaresVec [Nonempty ι] {A B C : ℝ} {x₁ x₂ yHat : ι → ℝ}
    (hdet : 0 < ProbabilityTheory.gramDetTwo x₁ x₂) :
    IsMinOn (fun p : ℝ × ℝ ↦ ciMSE A x₁ x₂ yHat p.1 p.2) Set.univ (B, C) ↔
      B = ciPleEstimate A x₁ x₂ yHat ∧ C = ciAlphaEstimate A x₁ x₂ yHat := by
  rw [ciPleEstimate_eq_fixedInterceptOlsTwoEstimate₁,
    ciAlphaEstimate_eq_fixedInterceptOlsTwoEstimate₂]
  exact ProbabilityTheory.isMinOn_fixedInterceptOlsTwoMSE_iff_eq hdet B C

/-- First-order stationarity of `ciMSE` characterizes global optimality on a nonempty sample. -/
theorem ciMSE_partialDeriv_eq_zero_iff_isMinOn [Nonempty ι] {A B C : ℝ} {x₁ x₂ yHat : ι → ℝ}
    (hdet : 0 < ProbabilityTheory.gramDetTwo x₁ x₂) :
    (deriv (fun b ↦ ciMSE A x₁ x₂ yHat b C) B = 0 ∧
      deriv (fun c ↦ ciMSE A x₁ x₂ yHat B c) C = 0) ↔
      IsMinOn (fun p : ℝ × ℝ ↦ ciMSE A x₁ x₂ yHat p.1 p.2) Set.univ (B, C) := by
  have hunit : IsUnit (ciGramMatrix x₁ x₂).det := by
    rw [ciGramMatrix_det_eq, isUnit_iff_ne_zero]; exact hdet.ne'
  rw [ciMSE_partialDeriv_eq_zero_iff_normalEq, ← ciMatrixEq_iff_normalEq,
    ciMatrixEq_iff_eq_ciEstimates hunit, ← isMinOn_ciMSE_iff_eq_ciLeastSquaresVec hdet]

/-- Explicit $2 \times 2$ adjugate inverse identity for `ciGramMatrix x₁ x₂`. -/
theorem ciGramMatrix_inv_eq_smul_adjugate {x₁ x₂ : ι → ℝ}
    (hdet : 0 < ProbabilityTheory.gramDetTwo x₁ x₂) :
    (ciGramMatrix x₁ x₂)⁻¹ =
      (ProbabilityTheory.gramDetTwo x₁ x₂)⁻¹ • Matrix.adjugate (ciGramMatrix x₁ x₂) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, Matrix.mul_adjugate, ciGramMatrix_det_eq, smul_smul,
    inv_mul_cancel₀ hdet.ne', one_smul]

/-- Bridge expressing `ciPleEstimate` via `ProbabilityTheory.olsTwoEstimate₁` on `yHat - A`. -/
theorem ciPleEstimate_eq_olsTwoEstimate₁ (A : ℝ) {x₁ x₂ : ι → ℝ} (yHat : ι → ℝ)
    (hdet : 0 < ProbabilityTheory.gramDetTwo x₁ x₂) :
    ciPleEstimate A x₁ x₂ yHat =
      ProbabilityTheory.olsTwoEstimate₁ x₁ x₂ (fun i ↦ yHat i - A) := by
  rw [ciPleEstimate_eq_fixedInterceptOlsTwoEstimate₁,
    ProbabilityTheory.fixedInterceptOlsTwoEstimate₁_eq_olsTwoEstimate₁ hdet]

/-- Bridge expressing `ciAlphaEstimate` via `ProbabilityTheory.olsTwoEstimate₂` on `yHat - A`. -/
theorem ciAlphaEstimate_eq_olsTwoEstimate₂ (A : ℝ) {x₁ x₂ : ι → ℝ} (yHat : ι → ℝ)
    (hdet : 0 < ProbabilityTheory.gramDetTwo x₁ x₂) :
    ciAlphaEstimate A x₁ x₂ yHat =
      ProbabilityTheory.olsTwoEstimate₂ x₁ x₂ (fun i ↦ yHat i - A) := by
  rw [ciAlphaEstimate_eq_fixedInterceptOlsTwoEstimate₂,
    ProbabilityTheory.fixedInterceptOlsTwoEstimate₂_eq_olsTwoEstimate₂ hdet]

/-- Explicit $2 \times 2$ Cramer's rule / determinant formula for `ciPleEstimate`. -/
theorem ciPleEstimate_eq_cramer (A : ℝ) {x₁ x₂ : ι → ℝ} (yHat : ι → ℝ)
    (hdet : 0 < ProbabilityTheory.gramDetTwo x₁ x₂) : ciPleEstimate A x₁ x₂ yHat =
      ((∑ i : ι, x₂ i ^ 2) * (∑ i : ι, x₁ i * yHat i - ∑ i : ι, A * x₁ i) -
        (∑ i : ι, x₁ i * x₂ i) * (∑ i : ι, x₂ i * yHat i - ∑ i : ι, A * x₂ i)) /
        ProbabilityTheory.gramDetTwo x₁ x₂ := by
  rw [ciPleEstimate_eq_fixedInterceptOlsTwoEstimate₁,
    ProbabilityTheory.fixedInterceptOlsTwoEstimate₁_eq_cramer hdet,
    sum_mul_sub_const A x₁ yHat, sum_mul_sub_const A x₂ yHat]

/-- Explicit $2 \times 2$ Cramer's rule / determinant formula for `ciAlphaEstimate`. -/
theorem ciAlphaEstimate_eq_cramer (A : ℝ) {x₁ x₂ : ι → ℝ} (yHat : ι → ℝ)
    (hdet : 0 < ProbabilityTheory.gramDetTwo x₁ x₂) : ciAlphaEstimate A x₁ x₂ yHat =
      ((∑ i : ι, x₁ i ^ 2) * (∑ i : ι, x₂ i * yHat i - ∑ i : ι, A * x₂ i) -
        (∑ i : ι, x₁ i * x₂ i) * (∑ i : ι, x₁ i * yHat i - ∑ i : ι, A * x₁ i)) /
        ProbabilityTheory.gramDetTwo x₁ x₂ := by
  rw [ciAlphaEstimate_eq_fixedInterceptOlsTwoEstimate₂,
    ProbabilityTheory.fixedInterceptOlsTwoEstimate₂_eq_cramer hdet,
    sum_mul_sub_const A x₁ yHat, sum_mul_sub_const A x₂ yHat]

/-- Pythagorean quadratic excess decomposition of `ciSSE` around `(ciPleEstimate, ciAlphaEstimate)`.
-/
theorem ciSSE_eq_min_add_quadratic {A : ℝ} {x₁ x₂ yHat : ι → ℝ}
    (hdet : 0 < ProbabilityTheory.gramDetTwo x₁ x₂) (B C : ℝ) : ciSSE A x₁ x₂ yHat B C =
      ciSSE A x₁ x₂ yHat (ciPleEstimate A x₁ x₂ yHat) (ciAlphaEstimate A x₁ x₂ yHat) +
        ∑ i : ι, ((B - ciPleEstimate A x₁ x₂ yHat) * x₁ i +
          (C - ciAlphaEstimate A x₁ x₂ yHat) * x₂ i) ^ 2 := by
  have hunit : IsUnit (ProbabilityTheory.gramMatrix
      (ProbabilityTheory.designMatrixTwo x₁ x₂)).det := by
    rw [ProbabilityTheory.det_gramMatrix_designMatrixTwo, isUnit_iff_ne_zero]; exact hdet.ne'
  have hest : ProbabilityTheory.fixedInterceptOlsEstimate (fun _ ↦ A)
      (ProbabilityTheory.designMatrixTwo x₁ x₂) yHat =
      ![ciPleEstimate A x₁ x₂ yHat, ciAlphaEstimate A x₁ x₂ yHat] := by
    rw [← ciLeastSquaresVec_eq_fixedInterceptOlsEstimate]; ext j; fin_cases j <;> rfl
  have hpyth := ProbabilityTheory.fixedInterceptOlsObjective_eq_min_add (a := fun _ ↦ A) hunit
    yHat ![B, C]
  rw [← ProbabilityTheory.fixedInterceptOlsTwoObjective_eq_fixedInterceptOlsObjective, hest,
    ← ProbabilityTheory.fixedInterceptOlsTwoObjective_eq_fixedInterceptOlsObjective] at hpyth
  change ProbabilityTheory.fixedInterceptOlsTwoObjective (fun _ ↦ A) x₁ x₂ yHat B C =
    ProbabilityTheory.fixedInterceptOlsTwoObjective (fun _ ↦ A) x₁ x₂ yHat
      (ciPleEstimate A x₁ x₂ yHat) (ciAlphaEstimate A x₁ x₂ yHat) + _
  rw [hpyth]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [ProbabilityTheory.designMatrixTwo_mulVec]

/-- Global `ciSSE` lower bound attained by `(ciPleEstimate, ciAlphaEstimate)`. -/
theorem ciSSE_ciLeastSquaresVec_le {A : ℝ} {x₁ x₂ yHat : ι → ℝ}
    (hdet : 0 < ProbabilityTheory.gramDetTwo x₁ x₂) (B C : ℝ) :
    ciSSE A x₁ x₂ yHat (ciPleEstimate A x₁ x₂ yHat) (ciAlphaEstimate A x₁ x₂ yHat) ≤
      ciSSE A x₁ x₂ yHat B C :=
  ((isMinOn_ciSSE_iff_eq_ciLeastSquaresVec (A := A)
    (B := ciPleEstimate A x₁ x₂ yHat) (C := ciAlphaEstimate A x₁ x₂ yHat) hdet).mpr ⟨rfl, rfl⟩)
    (Set.mem_univ (B, C))

/-- Global `ciMSE` lower bound attained by `(ciPleEstimate, ciAlphaEstimate)`. -/
theorem ciMSE_ciLeastSquaresVec_le {A : ℝ} {x₁ x₂ yHat : ι → ℝ}
    (hdet : 0 < ProbabilityTheory.gramDetTwo x₁ x₂) (B C : ℝ) :
    ciMSE A x₁ x₂ yHat (ciPleEstimate A x₁ x₂ yHat) (ciAlphaEstimate A x₁ x₂ yHat) ≤
      ciMSE A x₁ x₂ yHat B C := by
  rw [ciMSE_apply, ciMSE_apply]
  exact div_le_div_of_nonneg_right (ciSSE_ciLeastSquaresVec_le hdet B C) (Nat.cast_nonneg _)

/-- Including the regressed diffraction term never increases `ciSSE` relative to `α = 0`. -/
theorem ciSSE_le_zero_diffraction {A : ℝ} {x₁ x₂ yHat : ι → ℝ}
    (hdet : 0 < ProbabilityTheory.gramDetTwo x₁ x₂) :
    ciSSE A x₁ x₂ yHat (ciPleEstimate A x₁ x₂ yHat) (ciAlphaEstimate A x₁ x₂ yHat) ≤
      ciSSE A x₁ x₂ yHat (ciFixedAlphaPleEstimate A 0 x₁ x₂ yHat) 0 := by
  change ProbabilityTheory.fixedInterceptOlsTwoObjective (fun _ ↦ A) x₁ x₂ yHat
      (ciPleEstimate A x₁ x₂ yHat) (ciAlphaEstimate A x₁ x₂ yHat) ≤
    ProbabilityTheory.fixedInterceptOlsTwoObjective (fun _ ↦ A) x₁ x₂ yHat
      (ProbabilityTheory.fixedInterceptOlsTwoFixedSecondEstimate (fun _ ↦ A) 0 x₁ x₂ yHat) 0
  rw [ciPleEstimate_eq_fixedInterceptOlsTwoEstimate₁,
    ciAlphaEstimate_eq_fixedInterceptOlsTwoEstimate₂]
  exact ProbabilityTheory.fixedInterceptOlsTwoObjective_le_zero_second hdet

/-- Including the regressed diffraction term never increases `ciMSE` relative to `α = 0`. -/
theorem ciMSE_le_zero_diffraction {A : ℝ} {x₁ x₂ yHat : ι → ℝ}
    (hdet : 0 < ProbabilityTheory.gramDetTwo x₁ x₂) :
    ciMSE A x₁ x₂ yHat (ciPleEstimate A x₁ x₂ yHat) (ciAlphaEstimate A x₁ x₂ yHat) ≤
      ciMSE A x₁ x₂ yHat (ciFixedAlphaPleEstimate A 0 x₁ x₂ yHat) 0 := by
  change ProbabilityTheory.fixedInterceptOlsTwoMSE (fun _ ↦ A) x₁ x₂ yHat
      (ciPleEstimate A x₁ x₂ yHat) (ciAlphaEstimate A x₁ x₂ yHat) ≤
    ProbabilityTheory.fixedInterceptOlsTwoMSE (fun _ ↦ A) x₁ x₂ yHat
      (ProbabilityTheory.fixedInterceptOlsTwoFixedSecondEstimate (fun _ ↦ A) 0 x₁ x₂ yHat) 0
  rw [ciPleEstimate_eq_fixedInterceptOlsTwoEstimate₁,
    ciAlphaEstimate_eq_fixedInterceptOlsTwoEstimate₂]
  exact ProbabilityTheory.fixedInterceptOlsTwoMSE_le_zero_second hdet

/-- Strict `ciSSE` reduction over zero-diffraction CI regression when `ciAlphaEstimate ≠ 0`. -/
theorem ciSSE_lt_zero_diffraction_of_alpha_ne_zero {A : ℝ} {x₁ x₂ yHat : ι → ℝ}
    (hdet : 0 < ProbabilityTheory.gramDetTwo x₁ x₂)
    (halpha : ciAlphaEstimate A x₁ x₂ yHat ≠ 0) :
    ciSSE A x₁ x₂ yHat (ciPleEstimate A x₁ x₂ yHat) (ciAlphaEstimate A x₁ x₂ yHat) <
      ciSSE A x₁ x₂ yHat (ciFixedAlphaPleEstimate A 0 x₁ x₂ yHat) 0 := by
  rw [ciAlphaEstimate_eq_fixedInterceptOlsTwoEstimate₂] at halpha
  change ProbabilityTheory.fixedInterceptOlsTwoObjective (fun _ ↦ A) x₁ x₂ yHat
      (ciPleEstimate A x₁ x₂ yHat) (ciAlphaEstimate A x₁ x₂ yHat) <
    ProbabilityTheory.fixedInterceptOlsTwoObjective (fun _ ↦ A) x₁ x₂ yHat
      (ProbabilityTheory.fixedInterceptOlsTwoFixedSecondEstimate (fun _ ↦ A) 0 x₁ x₂ yHat) 0
  rw [ciPleEstimate_eq_fixedInterceptOlsTwoEstimate₁,
    ciAlphaEstimate_eq_fixedInterceptOlsTwoEstimate₂]
  exact ProbabilityTheory.fixedInterceptOlsTwoObjective_lt_zero_second_of_ne_zero hdet halpha

/-- Strict `ciMSE` reduction over zero-diffraction CI regression when `ciAlphaEstimate ≠ 0`. -/
theorem ciMSE_lt_zero_diffraction_of_alpha_ne_zero [Nonempty ι] {A : ℝ} {x₁ x₂ yHat : ι → ℝ}
    (hdet : 0 < ProbabilityTheory.gramDetTwo x₁ x₂)
    (halpha : ciAlphaEstimate A x₁ x₂ yHat ≠ 0) :
    ciMSE A x₁ x₂ yHat (ciPleEstimate A x₁ x₂ yHat) (ciAlphaEstimate A x₁ x₂ yHat) <
      ciMSE A x₁ x₂ yHat (ciFixedAlphaPleEstimate A 0 x₁ x₂ yHat) 0 := by
  rw [ciAlphaEstimate_eq_fixedInterceptOlsTwoEstimate₂] at halpha
  change ProbabilityTheory.fixedInterceptOlsTwoMSE (fun _ ↦ A) x₁ x₂ yHat
      (ciPleEstimate A x₁ x₂ yHat) (ciAlphaEstimate A x₁ x₂ yHat) <
    ProbabilityTheory.fixedInterceptOlsTwoMSE (fun _ ↦ A) x₁ x₂ yHat
      (ProbabilityTheory.fixedInterceptOlsTwoFixedSecondEstimate (fun _ ↦ A) 0 x₁ x₂ yHat) 0
  rw [ciPleEstimate_eq_fixedInterceptOlsTwoEstimate₁,
    ciAlphaEstimate_eq_fixedInterceptOlsTwoEstimate₂]
  exact ProbabilityTheory.fixedInterceptOlsTwoMSE_lt_zero_second_of_ne_zero hdet halpha

/-- Exact noiseless parameter recovery for two-parameter close-in OLS. -/
theorem ciLeastSquaresVec_exact_recovery {A B₀ C₀ : ℝ} {x₁ x₂ yHat : ι → ℝ}
    (hdet : 0 < ProbabilityTheory.gramDetTwo x₁ x₂)
    (hy : ∀ i : ι, yHat i = A + B₀ * x₁ i + C₀ * x₂ i) :
    ciPleEstimate A x₁ x₂ yHat = B₀ ∧ ciAlphaEstimate A x₁ x₂ yHat = C₀ := by
  rw [ciPleEstimate_eq_fixedInterceptOlsTwoEstimate₁,
    ciAlphaEstimate_eq_fixedInterceptOlsTwoEstimate₂]
  exact ProbabilityTheory.fixedInterceptOlsTwo_exact_recovery hdet hy

/-- Global optimality and uniqueness of `ciFixedAlphaPleEstimate` for fixed `α`. -/
theorem ciFixedAlphaPleEstimate_optimality {A α B : ℝ} {x₁ x₂ yHat : ι → ℝ}
    (hx₁ : 0 < ∑ i : ι, x₁ i ^ 2) : IsMinOn (fun b : ℝ ↦ ciSSE A x₁ x₂ yHat b α) Set.univ B ↔
      B = ciFixedAlphaPleEstimate A α x₁ x₂ yHat :=
  ProbabilityTheory.fixedInterceptOlsTwoFixedSecond_optimality hx₁ B

/-- Exact noiseless recovery of the single-parameter fixed-`α` PLE estimator. -/
theorem ciFixedAlphaPleEstimate_exact_recovery {A α B₀ : ℝ} {x₁ x₂ yHat : ι → ℝ}
    (hx₁ : 0 < ∑ i : ι, x₁ i ^ 2) (hy : ∀ i : ι, yHat i = A + B₀ * x₁ i + α * x₂ i) :
    ciFixedAlphaPleEstimate A α x₁ x₂ yHat = B₀ := by
  rw [ciFixedAlphaPleEstimate_apply]
  have hnum : (∑ i : ι, x₁ i * (yHat i - A - α * x₂ i)) = B₀ * ∑ i : ι, x₁ i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hy i]; ring
  rw [hnum, mul_div_cancel_right₀ B₀ hx₁.ne']

/-- Decomposition of `ciFixedAlphaPleEstimate` relative to the zero-diffraction PLE estimate. -/
theorem ciFixedAlphaPleEstimate_eq_sub (A α : ℝ) (x₁ x₂ yHat : ι → ℝ) :
    ciFixedAlphaPleEstimate A α x₁ x₂ yHat = ciFixedAlphaPleEstimate A 0 x₁ x₂ yHat -
      α * ((∑ i : ι, x₁ i * x₂ i) / (∑ i : ι, x₁ i ^ 2)) :=
  ProbabilityTheory.fixedInterceptOlsTwoFixedSecondEstimate_eq_sub (fun _ ↦ A) α x₁ x₂ yHat

/-- Decomposition of `ciPleEstimate` relative to the zero-diffraction PLE estimate. -/
theorem ciPleEstimate_eq_sub_alpha_mul {A : ℝ} {x₁ x₂ yHat : ι → ℝ}
    (hdet : 0 < ProbabilityTheory.gramDetTwo x₁ x₂) :
    ciPleEstimate A x₁ x₂ yHat = ciFixedAlphaPleEstimate A 0 x₁ x₂ yHat -
      ciAlphaEstimate A x₁ x₂ yHat * ((∑ i : ι, x₁ i * x₂ i) / (∑ i : ι, x₁ i ^ 2)) := by
  change ciPleEstimate A x₁ x₂ yHat =
    ProbabilityTheory.fixedInterceptOlsTwoFixedSecondEstimate (fun _ ↦ A) 0 x₁ x₂ yHat -
      ciAlphaEstimate A x₁ x₂ yHat * ((∑ i : ι, x₁ i * x₂ i) / (∑ i : ι, x₁ i ^ 2))
  rw [ciPleEstimate_eq_fixedInterceptOlsTwoEstimate₁,
    ciAlphaEstimate_eq_fixedInterceptOlsTwoEstimate₂]
  exact ProbabilityTheory.fixedInterceptOlsTwoEstimate₁_eq_sub hdet yHat

end OptimalityAndRecovery

/-! ### Physical CI Path-Loss Design, `Fin N` Specializations, and Concrete Witness -/

section PhysicalAndFin
variable {ι : Type*}

/-- Pointwise agreement between `ciEstimatedVec` at `(ciBaseIntercept fc, ciDesignDist d)` and
noiseless `ciPathLossDiff`. -/
theorem ciEstimatedVec_ciDesignDist_eq_ciPathLossDiff (fc B C : ℝ) (d φ : ι → ℝ) (i : ι) :
    ciEstimatedVec (ciBaseIntercept fc) B C (ciDesignDist d) φ i =
      ciPathLossDiff fc (d i) B C (φ i) 0 := by
  simp only [ciEstimatedVec_apply, ciDesignDist_apply, ciPathLossDiff_apply, add_zero]; ring

/-- Scaling of `gramDetTwo` under the logarithmic distance predictor `ciDesignDist d`. -/
theorem ciGramMatrix_ciDesignDist_det_eq [Fintype ι] (d φ : ι → ℝ) :
    ProbabilityTheory.gramDetTwo (ciDesignDist d) φ =
      100 * ProbabilityTheory.gramDetTwo (fun i ↦ Real.logb 10 (d i)) φ := by
  simp only [ProbabilityTheory.gramDetTwo_apply, ciDesignDist_apply]
  have h1 : (∑ i : ι, (10 * Real.logb 10 (d i)) ^ 2) =
      100 * ∑ i : ι, Real.logb 10 (d i) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h12 : (∑ i : ι, (10 * Real.logb 10 (d i)) * φ i) =
      10 * ∑ i : ι, Real.logb 10 (d i) * φ i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h12]; ring

/-- Global `ciMSE` optimality characterization for the physical CI path-loss design. -/
theorem isMinOn_ciMSE_ciPathLoss_iff [Fintype ι] [Nonempty ι] {fc B C : ℝ} {d φ yHat : ι → ℝ}
    (hdet : 0 < ProbabilityTheory.gramDetTwo (ciDesignDist d) φ) :
    IsMinOn (fun p : ℝ × ℝ ↦ ciMSE (ciBaseIntercept fc) (ciDesignDist d) φ yHat p.1 p.2)
      Set.univ (B, C) ↔
      B = ciPleEstimate (ciBaseIntercept fc) (ciDesignDist d) φ yHat ∧
        C = ciAlphaEstimate (ciBaseIntercept fc) (ciDesignDist d) φ yHat :=
  isMinOn_ciMSE_iff_eq_ciLeastSquaresVec hdet

/-- Exact noiseless parameter recovery for the physical CI path-loss design. -/
theorem ciLeastSquaresVec_ciPathLoss_exact_recovery [Fintype ι] {fc B₀ C₀ : ℝ} {d φ yHat : ι → ℝ}
    (hdet : 0 < ProbabilityTheory.gramDetTwo (ciDesignDist d) φ)
    (hy : ∀ i : ι, yHat i = ciPathLossDiff fc (d i) B₀ C₀ (φ i) 0) :
    ciPleEstimate (ciBaseIntercept fc) (ciDesignDist d) φ yHat = B₀ ∧
      ciAlphaEstimate (ciBaseIntercept fc) (ciDesignDist d) φ yHat = C₀ :=
  ciLeastSquaresVec_exact_recovery hdet fun i ↦ by
    rw [hy i, ← ciEstimatedVec_ciDesignDist_eq_ciPathLossDiff, ciEstimatedVec_apply]

/-- Explicit `1 / N` mean squared error evaluation on `Fin N`. -/
theorem ciMSE_fin_apply (N : ℕ) (A : ℝ) (x₁ x₂ yHat : Fin N → ℝ) (B C : ℝ) :
    ciMSE A x₁ x₂ yHat B C =
      (∑ i : Fin N, (yHat i - ciEstimatedVec A B C x₁ x₂ i) ^ 2) / (N : ℝ) := by
  simp [ciMSE_apply, ciSSE_apply]

/-- Global `ciSSE` optimality and uniqueness on `Fin N` under positive Gram determinant. -/
theorem isMinOn_ciSSE_fin_iff_eq_ciLeastSquaresVec {N : ℕ} {A B C : ℝ} {x₁ x₂ yHat : Fin N → ℝ}
    (hdet : 0 < ProbabilityTheory.gramDetTwo x₁ x₂) :
    IsMinOn (fun p : ℝ × ℝ ↦ ciSSE A x₁ x₂ yHat p.1 p.2) Set.univ (B, C) ↔
      B = ciPleEstimate A x₁ x₂ yHat ∧ C = ciAlphaEstimate A x₁ x₂ yHat :=
  isMinOn_ciSSE_iff_eq_ciLeastSquaresVec hdet

/-- Global `ciMSE` optimality and uniqueness on `Fin N` for `0 < N`. -/
theorem isMinOn_ciMSE_fin_iff_eq_ciLeastSquaresVec {N : ℕ} (hN : 0 < N) {A B C : ℝ}
    {x₁ x₂ yHat : Fin N → ℝ} (hdet : 0 < ProbabilityTheory.gramDetTwo x₁ x₂) :
    IsMinOn (fun p : ℝ × ℝ ↦ ciMSE A x₁ x₂ yHat p.1 p.2) Set.univ (B, C) ↔
      B = ciPleEstimate A x₁ x₂ yHat ∧ C = ciAlphaEstimate A x₁ x₂ yHat := by
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact isMinOn_ciMSE_iff_eq_ciLeastSquaresVec hdet

/-- Concrete `Fin 3` witness verifying exact recovery of `B₀ = 2.22` and `C₀ = 0.71`, zero MSE,
and unique global minimality. -/
theorem ciLeastSquaresVec_fin_three_witness :
    let A : ℝ := 35.3; let x₁ : Fin 3 → ℝ := ![10, 20, 30]; let x₂ : Fin 3 → ℝ := ![0, 5, 2]
    let B₀ : ℝ := 2.22; let C₀ : ℝ := 0.71
    let yHat : Fin 3 → ℝ := fun i ↦ A + B₀ * x₁ i + C₀ * x₂ i
    0 < ProbabilityTheory.gramDetTwo x₁ x₂ ∧ ciPleEstimate A x₁ x₂ yHat = B₀ ∧
      ciAlphaEstimate A x₁ x₂ yHat = C₀ ∧ ciMSE A x₁ x₂ yHat B₀ C₀ = 0 ∧
      (∀ B C : ℝ, IsMinOn (fun p : ℝ × ℝ ↦ ciMSE A x₁ x₂ yHat p.1 p.2) Set.univ (B, C) ↔
        B = B₀ ∧ C = C₀) := by
  intro A x₁ x₂ B₀ C₀ yHat
  have hdet_pos : 0 < ProbabilityTheory.gramDetTwo x₁ x₂ := by
    rw [ProbabilityTheory.gramDetTwo_apply, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three]; norm_num [x₁, x₂]
  obtain ⟨hB, hC⟩ := ciLeastSquaresVec_exact_recovery hdet_pos (fun _ ↦ rfl :
    ∀ i : Fin 3, yHat i = A + B₀ * x₁ i + C₀ * x₂ i)
  have hmse : ciMSE A x₁ x₂ yHat B₀ C₀ = 0 := by
    simp [ciMSE_apply, ciSSE_apply, ciEstimatedVec_apply, yHat]
  refine ⟨hdet_pos, hB, hC, hmse, fun B C ↦ ?_⟩
  rw [isMinOn_ciMSE_fin_iff_eq_ciLeastSquaresVec (by norm_num : 0 < 3) hdet_pos, hB, hC]

end PhysicalAndFin

end Papers.arxiv_2305_01152
