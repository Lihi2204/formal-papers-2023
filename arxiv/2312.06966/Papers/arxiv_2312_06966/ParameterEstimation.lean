module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoli Xu, Yong Zeng, "How Much Data is
   Needed for Channel Knowledge Map Construction?", arXiv:2312.06966 (v1),
   https://arxiv.org/abs/2312.06966. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_06966/README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Papers.arxiv_2312_06966.SystemModel

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Local Channel Parameter Estimation and Low-Correlation Spatial AMSE

This module formalizes the least-squares estimation of local path-loss, shadowing, and multipath
fading parameters, the asymptotic parameter estimation error covariance analysis via spatial
correlation grouping, and the average mean square prediction error under estimated parameters from
Section IV and Appendix C of *How Much Data is Needed for Channel Knowledge Map Construction?* by
Xiaoli Xu and Yong Zeng (`arXiv:2312.06966v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_06966.pathLossDesignMatrix`, `Papers.arxiv_2312_06966.pathLossLsObjective`,
  `Papers.arxiv_2312_06966.lsPathLossEst`, `Papers.arxiv_2312_06966.estIntercept`, and
  `Papers.arxiv_2312_06966.estExponent`: path-loss design matrix $\mathbf{H}$, least-squares
  objective, and closed-form estimator $(\mathbf{H}^T \mathbf{H})^{-1} \mathbf{H}^T \mathbf{y}$.
* `Papers.arxiv_2312_06966.lsErrorCovMatrix`, `Papers.arxiv_2312_06966.interceptErrorVar`, and
  `Papers.arxiv_2312_06966.exponentErrorVar`: exact parameter estimation error covariance matrix
  $\mathbf{C}_{\mathrm{LS}}$ and its isotropic reduction to $c_0 (\mathbf{H}^T \mathbf{H})^{-1}$.
* `Papers.arxiv_2312_06966.groupingFactorRandom`, `Papers.arxiv_2312_06966.groupingFactorGrid`,
  `Papers.arxiv_2312_06966.effectiveSampleCount`, `Papers.arxiv_2312_06966.logDistPdf`,
  `Papers.arxiv_2312_06966.logDistMean`, `Papers.arxiv_2312_06966.logDistVar`, and
  `Papers.arxiv_2312_06966.logDistVarPrinted`: correlation grouping factors, effective sample
  count $\tilde{N} = N / c$, decibel-distance density $f(y)$, expectation $\mu$, exact variance
  $\chi$, and printed variance expression with interval-integral proofs and counterexample.
* `Papers.arxiv_2312_06966.asympGramMatrix`, `Papers.arxiv_2312_06966.asympErrorCovMatrix`,
  `Papers.arxiv_2312_06966.approxInterceptErrorVar`, and
  `Papers.arxiv_2312_06966.approxExponentErrorVar`: $2 \times 2$ asymptotic Gram matrix inverse
  and closed-form intercept and exponent error variances.
* `Papers.arxiv_2312_06966.pathLossResidualVec`,
  `Papers.arxiv_2312_06966.empiricalShadowingCorr`,
  `Papers.arxiv_2312_06966.shadowingLogDesignMatrix`,
  `Papers.arxiv_2312_06966.shadowingWeightMatrix`,
  `Papers.arxiv_2312_06966.estShadowingLogParams`, and `Papers.arxiv_2312_06966.estFadingVar`:
  residual vector $\mathbf{s}$, empirical correlation $\hat{\varepsilon}(d_u)$, log-domain weighted
  least-squares shadowing estimator, and multipath fading variance estimator $\hat{\sigma}^2$.
* `Papers.arxiv_2312_06966.estPathLossOnlyDb`, `Papers.arxiv_2312_06966.estParamPointwiseMSE`,
  and `Papers.arxiv_2312_06966.amseLowBeta`: path-loss-only spatial predictor, second-moment
  pointwise MSE expansion, and closed-form low-$\beta$ spatial AMSE $(\alpha + \sigma^2)(1 + 2/N)$.

## Source correspondence

* Section IV-A: `pathLossDesignMatrix`, `pathLossLsObjective`, `lsPathLossEst`, `lsErrorCovMatrix`,
  `groupingFactorRandom`, `groupingFactorGrid`, `logDistMean`, `logDistVar`,
  `approxInterceptErrorVar`, and `approxExponentErrorVar`.
* Section IV-B: `pathLossResidualVec`, `empiricalShadowingCorr`, `shadowingLogDesignMatrix`,
  `shadowingWeightMatrix`, `estShadowingLogParams`, and `estFadingVar`.
* Section IV-C: `estPathLossOnlyDb`, `estParamPointwiseMSE`, `amseLowBeta`,
  `integral_estParamPointwiseMSE_eq_amseLowBeta`, `amseLowBeta_strictAntiOn`, and
  `tendsto_amseLowBeta_atTop`.
* Appendix C: `effectiveSampleCount`, `logDistPdf`, `integral_logDistPdf`,
  `integral_mul_logDistPdf_eq_logDistMean`, `integral_sq_sub_mul_logDistPdf_eq_logDistVar`,
  `asympGramMatrix`, and `asympErrorCovMatrix`.

## Formalization Notes

* In Section IV-A and Appendix C, the printed formula for the variance $\chi$ of the decibel
  distance $y_i = 10 \log_{10} d_i$ under $d_i \sim \mathcal{U}(\delta_{\min}, \delta_{\max})$
  omits the exponent $2$ on $\log_{10}(\delta_{\max}/\delta_{\min})$ in the second term
  (`logDistVarPrinted`). Evaluating the defining variance integral yields `logDistVar` with
  $(\log_{10}(\delta_{\max}/\delta_{\min}))^2$; at $\delta_{\min} = 1, \delta_{\max} = 2$,
  `logDistVarPrinted 1 2 < 0` whereas `logDistVar 1 2 > 0`.
-/

@[expose] public section

namespace Papers.arxiv_2312_06966

open MeasureTheory Matrix
open scoped BigOperators Matrix

/-! ### Section IV-A: Least-Squares Estimation of Local Path-Loss Parameters -/

/-- The $N \times 2$ path-loss regression design matrix
$\mathbf{H} = [\mathbf{1}_{N \times 1}, \mathbf{h}]$ with
$\mathbf{h}_i = -10\log_{10}\|\mathbf{q}_i\|$. -/
noncomputable def pathLossDesignMatrix {N : ℕ} (Q : Fin N → Location) : Matrix (Fin N) (Fin 2) ℝ :=
  ProbabilityTheory.designMatrixTwo (fun _ ↦ 1) (distDbVec Q)

@[grind =] theorem pathLossDesignMatrix_def {N : ℕ} (Q : Fin N → Location) :
    pathLossDesignMatrix Q = ProbabilityTheory.designMatrixTwo (fun _ ↦ 1) (distDbVec Q) := rfl

@[simp, grind =] theorem pathLossDesignMatrix_apply_zero {N : ℕ} (Q : Fin N → Location)
    (i : Fin N) : pathLossDesignMatrix Q i 0 = 1 := rfl

@[simp, grind =] theorem pathLossDesignMatrix_apply_one {N : ℕ} (Q : Fin N → Location)
    (i : Fin N) : pathLossDesignMatrix Q i 1 = distDbVec Q i := rfl

@[simp, grind =] theorem pathLossDesignMatrix_mulVec {N : ℕ} (Q : Fin N → Location)
    (θ : Fin 2 → ℝ) (i : Fin N) :
    (pathLossDesignMatrix Q *ᵥ θ) i = θ 0 + θ 1 * distDbVec Q i := by
  rw [pathLossDesignMatrix_def, ProbabilityTheory.designMatrixTwo_mulVec, mul_one]

/-- Multiplying $\mathbf{H}$ by $[K_{\mathrm{dB}}, n_{\mathrm{PL}}]^T$ produces the vector of
deterministic decibel path losses at the sample locations $\mathbf{q}_i$. -/
theorem pathLossDesignMatrix_mulVec_eq_pathLossDb {N : ℕ} (Q : Fin N → Location)
    (K_dB n_PL : ℝ) (i : Fin N) :
    (pathLossDesignMatrix Q *ᵥ ![K_dB, n_PL]) i = pathLossDb K_dB n_PL (Q i) := by
  rw [pathLossDesignMatrix_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, add_mul_distDbVec_eq_pathLossDb]

/-- Least-squares objective
$\|\mathbf{y} - K_{\mathrm{dB}}\mathbf{1} - n_{\mathrm{PL}}\mathbf{h}\|^2$
for estimating $(K_{\mathrm{dB}}, n_{\mathrm{PL}})$ from $N$ measurements $\mathbf{y}$. -/
noncomputable def pathLossLsObjective {N : ℕ} (Q : Fin N → Location) (y : Fin N → ℝ)
    (K_dB n_PL : ℝ) : ℝ :=
  ∑ i : Fin N, (y i - K_dB - n_PL * distDbVec Q i) ^ 2

@[grind =] theorem pathLossLsObjective_def {N : ℕ} (Q : Fin N → Location) (y : Fin N → ℝ)
    (K_dB n_PL : ℝ) :
    pathLossLsObjective Q y K_dB n_PL = ∑ i : Fin N, (y i - K_dB - n_PL * distDbVec Q i) ^ 2 := rfl

theorem pathLossLsObjective_nonneg {N : ℕ} (Q : Fin N → Location) (y : Fin N → ℝ) (K_dB n_PL : ℝ) :
    0 ≤ pathLossLsObjective Q y K_dB n_PL :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (y i - K_dB - n_PL * distDbVec Q i)

/-- The path-loss least-squares objective coincides with `ProbabilityTheory.olsObjective` for the
design matrix `pathLossDesignMatrix Q` and parameter vector `![K_dB, n_PL]`. -/
theorem pathLossLsObjective_eq_olsObjective {N : ℕ} (Q : Fin N → Location) (y : Fin N → ℝ)
    (K_dB n_PL : ℝ) :
    pathLossLsObjective Q y K_dB n_PL =
      ProbabilityTheory.olsObjective (pathLossDesignMatrix Q) y ![K_dB, n_PL] := by
  rw [pathLossLsObjective_def, ProbabilityTheory.olsObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pathLossDesignMatrix_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

/-- Closed-form least-squares path-loss parameter estimator
$[\hat{K}_{\mathrm{dB}}, \hat{n}_{\mathrm{PL}}]^T =
(\mathbf{H}^T \mathbf{H})^{-1} \mathbf{H}^T \mathbf{y} \in \mathbb{R}^2$. -/
noncomputable def lsPathLossEst {N : ℕ} (Q : Fin N → Location) (y : Fin N → ℝ) : Fin 2 → ℝ :=
  ((pathLossDesignMatrix Q)ᵀ * pathLossDesignMatrix Q)⁻¹ *ᵥ ((pathLossDesignMatrix Q)ᵀ *ᵥ y)

/-- Least-squares estimator $\hat{K}_{\mathrm{dB}}$ of the path-loss intercept. -/
noncomputable def estIntercept {N : ℕ} (Q : Fin N → Location) (y : Fin N → ℝ) : ℝ :=
  lsPathLossEst Q y 0

/-- Least-squares estimator $\hat{n}_{\mathrm{PL}}$ of the path-loss exponent. -/
noncomputable def estExponent {N : ℕ} (Q : Fin N → Location) (y : Fin N → ℝ) : ℝ :=
  lsPathLossEst Q y 1

@[grind =] theorem lsPathLossEst_def {N : ℕ} (Q : Fin N → Location) (y : Fin N → ℝ) :
    lsPathLossEst Q y =
      ((pathLossDesignMatrix Q)ᵀ * pathLossDesignMatrix Q)⁻¹ *ᵥ
        ((pathLossDesignMatrix Q)ᵀ *ᵥ y) := rfl

@[grind =] theorem estIntercept_def {N : ℕ} (Q : Fin N → Location) (y : Fin N → ℝ) :
    estIntercept Q y = lsPathLossEst Q y 0 := rfl

@[grind =] theorem estExponent_def {N : ℕ} (Q : Fin N → Location) (y : Fin N → ℝ) :
    estExponent Q y = lsPathLossEst Q y 1 := rfl

@[simp] theorem pair_estIntercept_estExponent {N : ℕ} (Q : Fin N → Location) (y : Fin N → ℝ) :
    ![estIntercept Q y, estExponent Q y] = lsPathLossEst Q y := by ext j; fin_cases j <;> rfl

/-- `lsPathLossEst` agrees definitionally with `ProbabilityTheory.multipleOlsEstimate`. -/
theorem lsPathLossEst_eq_multipleOlsEstimate {N : ℕ} (Q : Fin N → Location) (y : Fin N → ℝ) :
    lsPathLossEst Q y = ProbabilityTheory.multipleOlsEstimate (pathLossDesignMatrix Q) y := rfl

/-- When $\mathbf{H}^T \mathbf{H}$ is invertible, `lsPathLossEst Q y` is the unique global minimizer
of the least-squares objective on $\mathbb{R}^2$. -/
theorem isMinOn_olsObjective_pathLoss_iff_eq_lsPathLossEst {N : ℕ} (Q : Fin N → Location)
    (y : Fin N → ℝ) (hInv : IsUnit ((pathLossDesignMatrix Q)ᵀ * pathLossDesignMatrix Q).det)
    (θ : Fin 2 → ℝ) :
    IsMinOn (ProbabilityTheory.olsObjective (pathLossDesignMatrix Q) y) Set.univ θ ↔
      θ = lsPathLossEst Q y :=
  ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate hInv y θ

/-- When $\mathbf{H}^T \mathbf{H}$ is invertible, $(\hat{K}_{\mathrm{dB}}, \hat{n}_{\mathrm{PL}})$
globally minimizes `pathLossLsObjective Q y`. -/
theorem pathLossLsObjective_est_le {N : ℕ} (Q : Fin N → Location) (y : Fin N → ℝ)
    (hInv : IsUnit ((pathLossDesignMatrix Q)ᵀ * pathLossDesignMatrix Q).det) (K_dB n_PL : ℝ) :
    pathLossLsObjective Q y (estIntercept Q y) (estExponent Q y) ≤
      pathLossLsObjective Q y K_dB n_PL := by
  rw [pathLossLsObjective_eq_olsObjective, pathLossLsObjective_eq_olsObjective,
    pair_estIntercept_estExponent, lsPathLossEst_eq_multipleOlsEstimate]
  exact ProbabilityTheory.olsObjective_multipleOlsEstimate_le hInv y ![K_dB, n_PL]

/-- Uniqueness of the global minimizer of `pathLossLsObjective Q y` when $\mathbf{H}^T \mathbf{H}$
is invertible. -/
theorem forall_le_pathLossLsObjective_iff {N : ℕ} (Q : Fin N → Location) (y : Fin N → ℝ)
    (hInv : IsUnit ((pathLossDesignMatrix Q)ᵀ * pathLossDesignMatrix Q).det) (K_dB n_PL : ℝ) :
    (∀ K' n' : ℝ, pathLossLsObjective Q y K_dB n_PL ≤ pathLossLsObjective Q y K' n') ↔
      K_dB = estIntercept Q y ∧ n_PL = estExponent Q y := by
  have hMinIff :
      (∀ K' n' : ℝ, pathLossLsObjective Q y K_dB n_PL ≤ pathLossLsObjective Q y K' n') ↔
        IsMinOn (ProbabilityTheory.olsObjective (pathLossDesignMatrix Q) y)
          Set.univ ![K_dB, n_PL] := by
    refine ⟨fun h θ _ ↦ ?_, fun h K' n' ↦ ?_⟩
    · change ProbabilityTheory.olsObjective (pathLossDesignMatrix Q) y ![K_dB, n_PL] ≤
        ProbabilityTheory.olsObjective (pathLossDesignMatrix Q) y θ
      have hθ : ![θ 0, θ 1] = θ := by ext j; fin_cases j <;> rfl
      rw [← hθ, ← pathLossLsObjective_eq_olsObjective, ← pathLossLsObjective_eq_olsObjective]
      exact h (θ 0) (θ 1)
    · rw [pathLossLsObjective_eq_olsObjective, pathLossLsObjective_eq_olsObjective]
      exact h (Set.mem_univ ![K', n'])
  rw [hMinIff, isMinOn_olsObjective_pathLoss_iff_eq_lsPathLossEst Q y hInv]
  refine ⟨fun h ↦ ⟨by simpa [estIntercept_def] using congrFun h 0,
    by simpa [estExponent_def] using congrFun h 1⟩, fun ⟨hK, hn⟩ ↦ ?_⟩
  ext j; fin_cases j
  · exact hK
  · exact hn

/-- Under $\mathbf{y} = \mathbf{H}\theta + \boldsymbol{\eta}$ with invertible
$\mathbf{H}^T \mathbf{H}$, the estimation error is
$\hat{\theta} - \theta = (\mathbf{H}^T \mathbf{H})^{-1} \mathbf{H}^T \boldsymbol{\eta}$. -/
theorem lsPathLossEst_sub_eq {N : ℕ} (Q : Fin N → Location) (θ : Fin 2 → ℝ) (η : Fin N → ℝ)
    (hInv : IsUnit ((pathLossDesignMatrix Q)ᵀ * pathLossDesignMatrix Q).det) :
    lsPathLossEst Q (pathLossDesignMatrix Q *ᵥ θ + η) - θ =
      ((pathLossDesignMatrix Q)ᵀ * pathLossDesignMatrix Q)⁻¹ *ᵥ
        ((pathLossDesignMatrix Q)ᵀ *ᵥ η) := by
  rw [lsPathLossEst_eq_multipleOlsEstimate,
    ProbabilityTheory.multipleOlsEstimate_mulVec_add hInv θ η, add_sub_cancel_left,
    ProbabilityTheory.multipleOlsEstimate_def, ProbabilityTheory.gramMatrix_def]

/-- Exact covariance matrix of the least-squares path-loss parameter estimation error vector:
$\mathbf{C}_{\mathrm{LS}} = (\mathbf{H}^T \mathbf{H})^{-1} \mathbf{H}^T
(\mathbf{R}_Q + \sigma^2 \mathbf{I}_{N \times N}) \mathbf{H} (\mathbf{H}^T \mathbf{H})^{-1}$. -/
noncomputable def lsErrorCovMatrix {N : ℕ} (alpha beta sigmaSq : ℝ) (Q : Fin N → Location) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ((pathLossDesignMatrix Q)ᵀ * pathLossDesignMatrix Q)⁻¹ * (pathLossDesignMatrix Q)ᵀ *
    obsCovMatrix alpha beta sigmaSq Q * pathLossDesignMatrix Q *
    ((pathLossDesignMatrix Q)ᵀ * pathLossDesignMatrix Q)⁻¹

/-- Estimation error variance $\sigma^2_{\hat{K}_{\mathrm{dB}}} = \mathbf{C}_{\mathrm{LS}}(1, 1)$
of the path-loss intercept. -/
noncomputable def interceptErrorVar {N : ℕ} (alpha beta sigmaSq : ℝ) (Q : Fin N → Location) : ℝ :=
  lsErrorCovMatrix alpha beta sigmaSq Q 0 0

/-- Estimation error variance $\sigma^2_{\hat{n}_{\mathrm{PL}}} = \mathbf{C}_{\mathrm{LS}}(2, 2)$
of the path-loss exponent. -/
noncomputable def exponentErrorVar {N : ℕ} (alpha beta sigmaSq : ℝ) (Q : Fin N → Location) : ℝ :=
  lsErrorCovMatrix alpha beta sigmaSq Q 1 1

@[grind =] theorem lsErrorCovMatrix_def {N : ℕ} (alpha beta sigmaSq : ℝ)
    (Q : Fin N → Location) :
    lsErrorCovMatrix alpha beta sigmaSq Q =
      ((pathLossDesignMatrix Q)ᵀ * pathLossDesignMatrix Q)⁻¹ * (pathLossDesignMatrix Q)ᵀ *
        obsCovMatrix alpha beta sigmaSq Q * pathLossDesignMatrix Q *
        ((pathLossDesignMatrix Q)ᵀ * pathLossDesignMatrix Q)⁻¹ := rfl

@[grind =] theorem interceptErrorVar_def {N : ℕ} (alpha beta sigmaSq : ℝ)
    (Q : Fin N → Location) :
    interceptErrorVar alpha beta sigmaSq Q = lsErrorCovMatrix alpha beta sigmaSq Q 0 0 := rfl

@[grind =] theorem exponentErrorVar_def {N : ℕ} (alpha beta sigmaSq : ℝ)
    (Q : Fin N → Location) :
    exponentErrorVar alpha beta sigmaSq Q = lsErrorCovMatrix alpha beta sigmaSq Q 1 1 := rfl

private theorem pathLossGram_transpose {N : ℕ} (Q : Fin N → Location) :
    (((pathLossDesignMatrix Q)ᵀ * pathLossDesignMatrix Q)⁻¹)ᵀ =
      ((pathLossDesignMatrix Q)ᵀ * pathLossDesignMatrix Q)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The least-squares parameter estimation error covariance matrix $\mathbf{C}_{\mathrm{LS}}$ is
symmetric. -/
theorem lsErrorCovMatrix_isSymm {N : ℕ} (alpha beta sigmaSq : ℝ) (Q : Fin N → Location) :
    (lsErrorCovMatrix alpha beta sigmaSq Q).IsSymm := by
  rw [Matrix.IsSymm, lsErrorCovMatrix_def]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, pathLossGram_transpose,
    obsCovMatrix_transpose, Matrix.mul_assoc]

@[simp] theorem lsErrorCovMatrix_transpose {N : ℕ} (alpha beta sigmaSq : ℝ) (Q : Fin N → Location) :
    (lsErrorCovMatrix alpha beta sigmaSq Q)ᵀ = lsErrorCovMatrix alpha beta sigmaSq Q :=
  lsErrorCovMatrix_isSymm alpha beta sigmaSq Q

/-- Under isotropic error covariance $c_0 \mathbf{I}_{N \times N}$ and invertible Gram matrix
$\mathbf{H}^T \mathbf{H}$, the sandwich covariance formula collapses to
$c_0 (\mathbf{H}^T \mathbf{H})^{-1}$. -/
theorem sandwich_smul_one_eq_smul_gram_inv {N : ℕ} (Q : Fin N → Location) (c₀ : ℝ)
    (hInv : IsUnit ((pathLossDesignMatrix Q)ᵀ * pathLossDesignMatrix Q).det) :
    ((pathLossDesignMatrix Q)ᵀ * pathLossDesignMatrix Q)⁻¹ * (pathLossDesignMatrix Q)ᵀ *
        (c₀ • (1 : Matrix (Fin N) (Fin N) ℝ)) * pathLossDesignMatrix Q *
        ((pathLossDesignMatrix Q)ᵀ * pathLossDesignMatrix Q)⁻¹ =
      c₀ • ((pathLossDesignMatrix Q)ᵀ * pathLossDesignMatrix Q)⁻¹ := by
  set H := pathLossDesignMatrix Q; set G := Hᵀ * H
  calc
    G⁻¹ * Hᵀ * (c₀ • (1 : Matrix (Fin N) (Fin N) ℝ)) * H * G⁻¹ = c₀ • ((G⁻¹ * G) * G⁻¹) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc, G]
    _ = c₀ • G⁻¹ := by rw [Matrix.nonsing_inv_mul G hInv, Matrix.one_mul]

/-- In the uncorrelated effective-sample regime where $\mathbf{R}_Q + \sigma^2 \mathbf{I} =
c_0 \mathbf{I}_{N \times N}$ and $\mathbf{H}^T \mathbf{H}$ is invertible, the LS error covariance
matrix reduces to $c_0 (\mathbf{H}^T \mathbf{H})^{-1}$. -/
theorem lsErrorCovMatrix_of_obsCovMatrix_eq_smul_one {N : ℕ} (alpha beta sigmaSq c₀ : ℝ)
    (Q : Fin N → Location)
    (hCov : obsCovMatrix alpha beta sigmaSq Q = c₀ • (1 : Matrix (Fin N) (Fin N) ℝ))
    (hInv : IsUnit ((pathLossDesignMatrix Q)ᵀ * pathLossDesignMatrix Q).det) :
    lsErrorCovMatrix alpha beta sigmaSq Q =
      c₀ • ((pathLossDesignMatrix Q)ᵀ * pathLossDesignMatrix Q)⁻¹ := by
  rw [lsErrorCovMatrix_def, hCov]; exact sandwich_smul_one_eq_smul_gram_inv Q c₀ hInv

/-! ### Spatial Correlation Grouping Factor and Effective Sample Count -/

/-- Effective correlation grouping factor $c = \max\{1, \pi \lambda \beta^2\}$ for a random CGM. -/
noncomputable def groupingFactorRandom (lam beta : ℝ) : ℝ := max 1 (Real.pi * lam * beta ^ 2)

/-- Effective correlation grouping factor $c = \max\{1, \pi \beta^2 / d^2\}$ for a grid CGM. -/
noncomputable def groupingFactorGrid (d beta : ℝ) : ℝ := max 1 (Real.pi * beta ^ 2 / d ^ 2)

/-- Effective number of uncorrelated sample points $\tilde{N} = N / c$. -/
noncomputable def effectiveSampleCount (N c : ℝ) : ℝ := N / c

@[grind =] theorem groupingFactorRandom_def (lam beta : ℝ) :
    groupingFactorRandom lam beta = max 1 (Real.pi * lam * beta ^ 2) := rfl

@[grind =] theorem groupingFactorGrid_def (d beta : ℝ) :
    groupingFactorGrid d beta = max 1 (Real.pi * beta ^ 2 / d ^ 2) := rfl

@[grind =] theorem effectiveSampleCount_def (N c : ℝ) :
    effectiveSampleCount N c = N / c := rfl

theorem one_le_groupingFactorRandom (lam beta : ℝ) : 1 ≤ groupingFactorRandom lam beta :=
  le_max_left 1 _

theorem groupingFactorRandom_pos (lam beta : ℝ) : 0 < groupingFactorRandom lam beta :=
  lt_of_lt_of_le zero_lt_one (one_le_groupingFactorRandom lam beta)

theorem one_le_groupingFactorGrid (d beta : ℝ) : 1 ≤ groupingFactorGrid d beta := le_max_left 1 _

theorem groupingFactorGrid_pos (d beta : ℝ) : 0 < groupingFactorGrid d beta :=
  lt_of_lt_of_le zero_lt_one (one_le_groupingFactorGrid d beta)

/-- Under the equal-density calibration $\lambda = 1 / d^2$, the random and grid grouping factors
coincide. -/
theorem groupingFactorRandom_inv_sq_eq_groupingFactorGrid (d beta : ℝ) :
    groupingFactorRandom (1 / d ^ 2) beta = groupingFactorGrid d beta := by
  unfold groupingFactorRandom groupingFactorGrid; congr 1; ring

@[simp] theorem effectiveSampleCount_one (N : ℝ) : effectiveSampleCount N 1 = N := div_one N

/-! ### Appendix C: Decibel-Distance Density, Expectation $\mu$, and Variance $\chi$ -/

/-- Probability density $f(y) = \frac{\ln 10}{\delta_{\max} - \delta_{\min}} 10^{y / 10 - 1}$ of
$y = 10 \log_{10} r$ for $r \sim \mathcal{U}(\delta_{\min}, \delta_{\max})$. -/
noncomputable def logDistPdf (deltaMin deltaMax y : ℝ) : ℝ :=
  (Real.log 10 / (deltaMax - deltaMin)) * (10 : ℝ) ^ (y / 10 - 1)

/-- Closed-form expectation $\mu = \mathbb{E}[10 \log_{10} r]$ for
$r \sim \mathcal{U}(\delta_{\min}, \delta_{\max})$. -/
noncomputable def logDistMean (deltaMin deltaMax : ℝ) : ℝ :=
  (10 * deltaMax * Real.logb 10 deltaMax - 10 * deltaMin * Real.logb 10 deltaMin) /
    (deltaMax - deltaMin) - 10 / Real.log 10

/-- Exact closed-form variance $\chi = \mathrm{Var}(10 \log_{10} r)$ for
$r \sim \mathcal{U}(\delta_{\min}, \delta_{\max})$. -/
noncomputable def logDistVar (deltaMin deltaMax : ℝ) : ℝ :=
  100 / (Real.log 10) ^ 2 -
    100 * deltaMax * deltaMin * (Real.logb 10 (deltaMax / deltaMin)) ^ 2 /
      (deltaMax - deltaMin) ^ 2

/-- Printed expression for $\chi$ in Section IV-A and Appendix C of `arXiv:2312.06966v1`, which
omits the exponent $2$ on $\log_{10}(\delta_{\max} / \delta_{\min})$. -/
noncomputable def logDistVarPrinted (deltaMin deltaMax : ℝ) : ℝ :=
  100 / (Real.log 10) ^ 2 -
    100 * deltaMax * deltaMin * Real.logb 10 (deltaMax / deltaMin) /
      (deltaMax - deltaMin) ^ 2

@[grind =] theorem logDistPdf_def (deltaMin deltaMax y : ℝ) :
    logDistPdf deltaMin deltaMax y =
      (Real.log 10 / (deltaMax - deltaMin)) * (10 : ℝ) ^ (y / 10 - 1) := rfl

@[grind =] theorem logDistMean_def (deltaMin deltaMax : ℝ) :
    logDistMean deltaMin deltaMax =
      (10 * deltaMax * Real.logb 10 deltaMax - 10 * deltaMin * Real.logb 10 deltaMin) /
        (deltaMax - deltaMin) - 10 / Real.log 10 := rfl

@[grind =] theorem logDistVar_def (deltaMin deltaMax : ℝ) :
    logDistVar deltaMin deltaMax =
      100 / (Real.log 10) ^ 2 -
        100 * deltaMax * deltaMin * (Real.logb 10 (deltaMax / deltaMin)) ^ 2 /
          (deltaMax - deltaMin) ^ 2 := rfl

@[grind =] theorem logDistVarPrinted_def (deltaMin deltaMax : ℝ) :
    logDistVarPrinted deltaMin deltaMax =
      100 / (Real.log 10) ^ 2 -
        100 * deltaMax * deltaMin * Real.logb 10 (deltaMax / deltaMin) /
          (deltaMax - deltaMin) ^ 2 := rfl

private theorem log_ten_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
private theorem log_ten_ne_zero : Real.log 10 ≠ 0 := ne_of_gt log_ten_pos
private theorem ten_rpow_eq_exp (x : ℝ) : (10 : ℝ) ^ x = Real.exp (Real.log 10 * x) :=
  Real.rpow_def_of_pos (by norm_num) x

private theorem continuous_logDistPdf (deltaMin deltaMax : ℝ) :
    Continuous (logDistPdf deltaMin deltaMax) := by
  have hfun : logDistPdf deltaMin deltaMax = fun y : ℝ ↦ (Real.log 10 / (deltaMax - deltaMin)) *
      Real.exp (Real.log 10 * (y / 10 - 1)) := by ext y; unfold logDistPdf; rw [ten_rpow_eq_exp]
  rw [hfun]
  exact continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul ((continuous_id.div_const 10).sub continuous_const)))

private theorem ten_rpow_div_ten_sub_one (y : ℝ) :
    (10 : ℝ) ^ (y / 10 - 1) = (10 : ℝ) ^ (y / 10) / 10 := by
  rw [Real.rpow_sub (by norm_num), Real.rpow_one]

private theorem ten_rpow_ten_mul_logb_div_ten {r : ℝ} (hr : 0 < r) :
    (10 : ℝ) ^ ((10 * Real.logb 10 r) / 10) = r := by
  have hdiv : (10 * Real.logb 10 r) / 10 = Real.logb 10 r := by ring
  rw [hdiv]; exact Real.rpow_logb (by norm_num) (by norm_num) hr

private theorem hasDerivAt_ten_rpow_div_ten (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (10 : ℝ) ^ (t / 10))
      ((Real.log 10 / 10) * (10 : ℝ) ^ (y / 10)) y := by
  have hfun : (fun t : ℝ ↦ (10 : ℝ) ^ (t / 10)) =
      fun t : ℝ ↦ Real.exp (Real.log 10 * (t / 10)) := by ext t; exact ten_rpow_eq_exp (t / 10)
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.log 10 * (t / 10)) (Real.log 10 * (1 / 10)) y :=
    ((hasDerivAt_id y).div_const (10 : ℝ)).const_mul (Real.log 10)
  refine hlin.exp.congr_deriv ?_; rw [ten_rpow_eq_exp]; ring

private theorem hasDerivAt_logDistCdf (deltaMin deltaMax y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (10 : ℝ) ^ (t / 10) / (deltaMax - deltaMin))
      (logDistPdf deltaMin deltaMax y) y := by
  refine ((hasDerivAt_ten_rpow_div_ten y).div_const (deltaMax - deltaMin)).congr_deriv ?_
  unfold logDistPdf; rw [ten_rpow_div_ten_sub_one]; ring

/-- The decibel-distance density $f(y)$ integrates to $1$ over
$[10 \log_{10} \delta_{\min}, 10 \log_{10} \delta_{\max}]$ for
$0 < \delta_{\min} < \delta_{\max}$. -/
theorem integral_logDistPdf {deltaMin deltaMax : ℝ} (hMin : 0 < deltaMin)
    (hLt : deltaMin < deltaMax) :
    (∫ y in (10 * Real.logb 10 deltaMin)..(10 * Real.logb 10 deltaMax),
      logDistPdf deltaMin deltaMax y) = 1 := by
  have hMax : 0 < deltaMax := lt_trans hMin hLt
  have hSub : deltaMax - deltaMin ≠ 0 := ne_of_gt (sub_pos.mpr hLt)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hasDerivAt_logDistCdf deltaMin deltaMax y)
    ((continuous_logDistPdf deltaMin deltaMax).intervalIntegrable _ _)]
  rw [ten_rpow_ten_mul_logb_div_ten hMax, ten_rpow_ten_mul_logb_div_ten hMin,
    ← sub_div, div_self hSub]

private theorem hasDerivAt_ten_logb_antideriv {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ 10 * t * Real.logb 10 t - (10 / Real.log 10) * t)
      (10 * Real.logb 10 r) r := by
  have hfun : (fun t : ℝ ↦ 10 * t * Real.logb 10 t - (10 / Real.log 10) * t) =
      fun t : ℝ ↦ (10 / Real.log 10) * (t * Real.log t - t) := by ext t; unfold Real.logb; ring
  rw [hfun]
  have hmul : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (1 * Real.log r + r * r⁻¹) r :=
    (hasDerivAt_id r).fun_mul (Real.hasDerivAt_log hr)
  refine ((hmul.sub (hasDerivAt_id r)).const_mul (10 / Real.log 10)).congr_deriv ?_
  rw [mul_inv_cancel₀ hr]; unfold Real.logb; ring

/-- Uniform-distance expectation integral: for $0 < \delta_{\min} < \delta_{\max}$,
$\frac{1}{\delta_{\max} - \delta_{\min}} \int_{\delta_{\min}}^{\delta_{\max}}
10 \log_{10} r\,\mathrm{d}r = \mathrm{logDistMean}(\delta_{\min}, \delta_{\max})$. -/
theorem integral_ten_mul_logb_eq_logDistMean {deltaMin deltaMax : ℝ} (hMin : 0 < deltaMin)
    (hLt : deltaMin < deltaMax) :
    (1 / (deltaMax - deltaMin)) * (∫ r in deltaMin..deltaMax, 10 * Real.logb 10 r) =
      logDistMean deltaMin deltaMax := by
  have hSub : deltaMax - deltaMin ≠ 0 := ne_of_gt (sub_pos.mpr hLt)
  have hNe : ∀ r ∈ Set.uIcc deltaMin deltaMax, r ≠ 0 := fun r hr ↦ by
    rw [Set.uIcc_of_le (le_of_lt hLt)] at hr; exact ne_of_gt (lt_of_lt_of_le hMin hr.1)
  have hCont : ContinuousOn (fun r : ℝ ↦ 10 * Real.logb 10 r) (Set.uIcc deltaMin deltaMax) := by
    unfold Real.logb; exact continuousOn_const.mul ((Real.continuousOn_log.mono hNe).div_const _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr ↦ hasDerivAt_ten_logb_antideriv (hNe r hr)) (hCont.intervalIntegrable)]
  unfold logDistMean; have hL : Real.log 10 ≠ 0 := log_ten_ne_zero
  field_simp [hSub, hL]; ring

private theorem hasDerivAt_mul_logDistPdf_antideriv (deltaMin deltaMax y : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ((10 : ℝ) ^ (t / 10) / (deltaMax - deltaMin)) * (t - 10 / Real.log 10))
      (y * logDistPdf deltaMin deltaMax y) y := by
  have h1 := hasDerivAt_logDistCdf deltaMin deltaMax y
  have h2 : HasDerivAt (fun t : ℝ ↦ t - 10 / Real.log 10) 1 y :=
    (hasDerivAt_id y).sub_const (10 / Real.log 10)
  refine (h1.fun_mul h2).congr_deriv ?_
  unfold logDistPdf; rw [ten_rpow_div_ten_sub_one]
  have hL : Real.log 10 ≠ 0 := log_ten_ne_zero; field_simp [hL]; ring

/-- Decibel-domain expectation integral: for $0 < \delta_{\min} < \delta_{\max}$,
$\int_{10 \log_{10} \delta_{\min}}^{10 \log_{10} \delta_{\max}} y f(y)\,\mathrm{d}y =
\mathrm{logDistMean}(\delta_{\min}, \delta_{\max})$. -/
theorem integral_mul_logDistPdf_eq_logDistMean {deltaMin deltaMax : ℝ} (hMin : 0 < deltaMin)
    (hLt : deltaMin < deltaMax) :
    (∫ y in (10 * Real.logb 10 deltaMin)..(10 * Real.logb 10 deltaMax),
      y * logDistPdf deltaMin deltaMax y) = logDistMean deltaMin deltaMax := by
  have hMax : 0 < deltaMax := lt_trans hMin hLt
  have hSub : deltaMax - deltaMin ≠ 0 := ne_of_gt (sub_pos.mpr hLt)
  have hInt : IntervalIntegrable (fun y ↦ y * logDistPdf deltaMin deltaMax y) volume
      (10 * Real.logb 10 deltaMin) (10 * Real.logb 10 deltaMax) :=
    (continuous_id.mul (continuous_logDistPdf deltaMin deltaMax)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hasDerivAt_mul_logDistPdf_antideriv deltaMin deltaMax y) hInt]
  rw [ten_rpow_ten_mul_logb_div_ten hMax, ten_rpow_ten_mul_logb_div_ten hMin]
  unfold logDistMean; have hL : Real.log 10 ≠ 0 := log_ten_ne_zero
  field_simp [hSub, hL]; ring

private noncomputable def logDistVarQuad (mu y : ℝ) : ℝ :=
  (y - mu) ^ 2 - (20 / Real.log 10) * (y - mu) + 200 / (Real.log 10) ^ 2

private theorem hasDerivAt_logDistVarQuad (mu y : ℝ) :
    HasDerivAt (logDistVarQuad mu) (2 * (y - mu) - 20 / Real.log 10) y := by
  unfold logDistVarQuad
  have hsub : HasDerivAt (fun t : ℝ ↦ t - mu) 1 y := (hasDerivAt_id y).sub_const mu
  have hsq : HasDerivAt (fun t : ℝ ↦ (t - mu) ^ 2) (2 * (y - mu)) y :=
    (hsub.pow 2).congr_deriv (by ring)
  have hlin : HasDerivAt (fun t : ℝ ↦ (20 / Real.log 10) * (t - mu)) (20 / Real.log 10) y :=
    (hsub.const_mul (20 / Real.log 10)).congr_deriv (by ring)
  exact (hsq.sub hlin).add_const (200 / (Real.log 10) ^ 2)

private theorem logDistVar_boundary_eval {deltaMin deltaMax : ℝ} (hMin : 0 < deltaMin)
    (hLt : deltaMin < deltaMax) :
    let mu := logDistMean deltaMin deltaMax
    (deltaMax / (deltaMax - deltaMin)) * logDistVarQuad mu (10 * Real.logb 10 deltaMax) -
        (deltaMin / (deltaMax - deltaMin)) * logDistVarQuad mu (10 * Real.logb 10 deltaMin) =
      logDistVar deltaMin deltaMax := by
  intro mu
  have hMax : 0 < deltaMax := lt_trans hMin hLt
  have hSub : deltaMax - deltaMin ≠ 0 := ne_of_gt (sub_pos.mpr hLt)
  have hL : Real.log 10 ≠ 0 := log_ten_ne_zero
  have hLogDiv : Real.logb 10 (deltaMax / deltaMin) =
      Real.logb 10 deltaMax - Real.logb 10 deltaMin :=
    Real.logb_div (ne_of_gt hMax) (ne_of_gt hMin)
  dsimp only [mu]; unfold logDistVarQuad logDistMean logDistVar
  rw [hLogDiv]; field_simp [hSub, hL]; ring

private theorem hasDerivAt_sq_sub_mul_logDistPdf_antideriv (deltaMin deltaMax mu y : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ((10 : ℝ) ^ (t / 10) / (deltaMax - deltaMin)) * logDistVarQuad mu t)
      ((y - mu) ^ 2 * logDistPdf deltaMin deltaMax y) y := by
  have h1 := hasDerivAt_logDistCdf deltaMin deltaMax y
  have h2 := hasDerivAt_logDistVarQuad mu y
  refine (h1.fun_mul h2).congr_deriv ?_
  unfold logDistPdf logDistVarQuad; rw [ten_rpow_div_ten_sub_one]
  have hL : Real.log 10 ≠ 0 := log_ten_ne_zero; field_simp [hL]; ring

/-- Decibel-domain variance integral: for $0 < \delta_{\min} < \delta_{\max}$ and
$\mu = \mathrm{logDistMean}(\delta_{\min}, \delta_{\max})$,
$\int_{10 \log_{10} \delta_{\min}}^{10 \log_{10} \delta_{\max}} (y - \mu)^2 f(y)\,\mathrm{d}y =
\mathrm{logDistVar}(\delta_{\min}, \delta_{\max})$. -/
theorem integral_sq_sub_mul_logDistPdf_eq_logDistVar {deltaMin deltaMax : ℝ} (hMin : 0 < deltaMin)
    (hLt : deltaMin < deltaMax) :
    (∫ y in (10 * Real.logb 10 deltaMin)..(10 * Real.logb 10 deltaMax),
      (y - logDistMean deltaMin deltaMax) ^ 2 * logDistPdf deltaMin deltaMax y) =
      logDistVar deltaMin deltaMax := by
  have hMax : 0 < deltaMax := lt_trans hMin hLt
  set mu := logDistMean deltaMin deltaMax
  have hInt : IntervalIntegrable
      (fun y ↦ (y - mu) ^ 2 * logDistPdf deltaMin deltaMax y) volume
      (10 * Real.logb 10 deltaMin) (10 * Real.logb 10 deltaMax) :=
    (((continuous_id.sub continuous_const).pow 2).mul
      (continuous_logDistPdf deltaMin deltaMax)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hasDerivAt_sq_sub_mul_logDistPdf_antideriv deltaMin deltaMax mu y) hInt]
  rw [ten_rpow_ten_mul_logb_div_ten hMax, ten_rpow_ten_mul_logb_div_ten hMin]
  exact logDistVar_boundary_eval hMin hLt

private theorem hasDerivAt_ten_logb_sq_sub_antideriv {r : ℝ} (hr : r ≠ 0) (mu : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * logDistVarQuad mu (10 * Real.logb 10 t))
      ((10 * Real.logb 10 r - mu) ^ 2) r := by
  have hlog : HasDerivAt (fun t : ℝ ↦ 10 * Real.logb 10 t) (10 / (r * Real.log 10)) r := by
    have hfun : (fun t : ℝ ↦ 10 * Real.logb 10 t) =
        fun t : ℝ ↦ (10 / Real.log 10) * Real.log t := by ext t; unfold Real.logb; ring
    rw [hfun]; exact ((Real.hasDerivAt_log hr).const_mul (10 / Real.log 10)).congr_deriv (by ring)
  have hcomp := (hasDerivAt_logDistVarQuad mu (10 * Real.logb 10 r)).comp r hlog
  refine ((hasDerivAt_id r).fun_mul hcomp).congr_deriv ?_
  unfold logDistVarQuad; have hL : Real.log 10 ≠ 0 := log_ten_ne_zero
  change 1 * ((10 * Real.logb 10 r - mu) ^ 2 - 20 / Real.log 10 * (10 * Real.logb 10 r - mu) +
      200 / Real.log 10 ^ 2) +
    r * ((2 * (10 * Real.logb 10 r - mu) - 20 / Real.log 10) * (10 / (r * Real.log 10))) =
    (10 * Real.logb 10 r - mu) ^ 2
  field_simp [hr, hL]; ring

/-- Uniform-distance variance integral: for $0 < \delta_{\min} < \delta_{\max}$ and
$\mu = \mathrm{logDistMean}(\delta_{\min}, \delta_{\max})$,
$\frac{1}{\delta_{\max} - \delta_{\min}} \int_{\delta_{\min}}^{\delta_{\max}}
(10 \log_{10} r - \mu)^2\,\mathrm{d}r = \mathrm{logDistVar}(\delta_{\min}, \delta_{\max})$. -/
theorem integral_sq_ten_mul_logb_sub_eq_logDistVar {deltaMin deltaMax : ℝ} (hMin : 0 < deltaMin)
    (hLt : deltaMin < deltaMax) :
    (1 / (deltaMax - deltaMin)) *
        (∫ r in deltaMin..deltaMax,
          (10 * Real.logb 10 r - logDistMean deltaMin deltaMax) ^ 2) =
      logDistVar deltaMin deltaMax := by
  set mu := logDistMean deltaMin deltaMax
  have hNe : ∀ r ∈ Set.uIcc deltaMin deltaMax, r ≠ 0 := fun r hr ↦ by
    rw [Set.uIcc_of_le (le_of_lt hLt)] at hr; exact ne_of_gt (lt_of_lt_of_le hMin hr.1)
  have hCont : ContinuousOn (fun r : ℝ ↦ (10 * Real.logb 10 r - mu) ^ 2)
      (Set.uIcc deltaMin deltaMax) := by
    unfold Real.logb
    exact ((continuousOn_const.mul
      ((Real.continuousOn_log.mono hNe).div_const _)).sub continuousOn_const).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr ↦ hasDerivAt_ten_logb_sq_sub_antideriv (hNe r hr) mu) (hCont.intervalIntegrable)]
  have hRewrite :
      (1 / (deltaMax - deltaMin)) *
          (deltaMax * logDistVarQuad mu (10 * Real.logb 10 deltaMax) -
            deltaMin * logDistVarQuad mu (10 * Real.logb 10 deltaMin)) =
        (deltaMax / (deltaMax - deltaMin)) * logDistVarQuad mu (10 * Real.logb 10 deltaMax) -
          (deltaMin / (deltaMax - deltaMin)) * logDistVarQuad mu (10 * Real.logb 10 deltaMin) := by
    ring
  rw [hRewrite]; exact logDistVar_boundary_eval hMin hLt

/-- Uniform-distance second-moment integral: for $0 < \delta_{\min} < \delta_{\max}$,
$\frac{1}{\delta_{\max} - \delta_{\min}} \int_{\delta_{\min}}^{\delta_{\max}}
(10 \log_{10} r)^2\,\mathrm{d}r = \mathrm{logDistVar}(\delta_{\min}, \delta_{\max}) +
(\mathrm{logDistMean}(\delta_{\min}, \delta_{\max}))^2$. -/
theorem integral_sq_ten_mul_logb_eq_logDistVar_add_sq {deltaMin deltaMax : ℝ}
    (hMin : 0 < deltaMin) (hLt : deltaMin < deltaMax) :
    (1 / (deltaMax - deltaMin)) * (∫ r in deltaMin..deltaMax, (10 * Real.logb 10 r) ^ 2) =
      logDistVar deltaMin deltaMax + (logDistMean deltaMin deltaMax) ^ 2 := by
  have hSub : deltaMax - deltaMin ≠ 0 := ne_of_gt (sub_pos.mpr hLt)
  set mu := logDistMean deltaMin deltaMax
  have hNe : ∀ r ∈ Set.uIcc deltaMin deltaMax, r ≠ 0 := fun r hr ↦ by
    rw [Set.uIcc_of_le (le_of_lt hLt)] at hr; exact ne_of_gt (lt_of_lt_of_le hMin hr.1)
  have hContLog : ContinuousOn (fun r : ℝ ↦ 10 * Real.logb 10 r) (Set.uIcc deltaMin deltaMax) := by
    unfold Real.logb; exact continuousOn_const.mul ((Real.continuousOn_log.mono hNe).div_const _)
  have hIntVar : IntervalIntegrable (fun r : ℝ ↦ (10 * Real.logb 10 r - mu) ^ 2) volume
      deltaMin deltaMax := ((hContLog.sub continuousOn_const).pow 2).intervalIntegrable
  have hIntLin : IntervalIntegrable (fun r : ℝ ↦ (2 * mu) * (10 * Real.logb 10 r)) volume
      deltaMin deltaMax := (continuousOn_const.mul hContLog).intervalIntegrable
  have hIntConst : IntervalIntegrable (fun _ : ℝ ↦ mu ^ 2) volume deltaMin deltaMax :=
    continuousOn_const.intervalIntegrable
  have hExpand : (fun r : ℝ ↦ (10 * Real.logb 10 r) ^ 2) =
      fun r : ℝ ↦ ((10 * Real.logb 10 r - mu) ^ 2 + (2 * mu) * (10 * Real.logb 10 r)) - mu ^ 2 := by
    ext r; ring
  rw [hExpand, intervalIntegral.integral_sub (hIntVar.add hIntLin) hIntConst,
    intervalIntegral.integral_add hIntVar hIntLin,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  have hVar := integral_sq_ten_mul_logb_sub_eq_logDistVar hMin hLt
  have hMean := integral_ten_mul_logb_eq_logDistMean hMin hLt
  change (1 / (deltaMax - deltaMin)) *
      (∫ r in deltaMin..deltaMax, (10 * Real.logb 10 r - mu) ^ 2) =
    logDistVar deltaMin deltaMax at hVar
  change (1 / (deltaMax - deltaMin)) * (∫ r in deltaMin..deltaMax, 10 * Real.logb 10 r) =
    mu at hMean
  calc
    (1 / (deltaMax - deltaMin)) *
        (((∫ r in deltaMin..deltaMax, (10 * Real.logb 10 r - mu) ^ 2) +
          2 * mu * (∫ r in deltaMin..deltaMax, 10 * Real.logb 10 r)) -
          (deltaMax - deltaMin) * mu ^ 2) =
      (1 / (deltaMax - deltaMin)) *
          (∫ r in deltaMin..deltaMax, (10 * Real.logb 10 r - mu) ^ 2) +
        2 * mu * ((1 / (deltaMax - deltaMin)) *
          (∫ r in deltaMin..deltaMax, 10 * Real.logb 10 r)) -
        ((deltaMax - deltaMin) / (deltaMax - deltaMin)) * mu ^ 2 := by ring
    _ = logDistVar deltaMin deltaMax + mu ^ 2 := by rw [hVar, hMean, div_self hSub]; ring

/-! ### Strict Positivity of `logDistVar` and Discrepancy Analysis of `logDistVarPrinted` -/

private theorem two_mul_log_lt_sub_inv_of_one_lt {t : ℝ} (ht : 1 < t) :
    2 * Real.log t < t - t⁻¹ := by
  let g : ℝ → ℝ := fun x ↦ x - x⁻¹ - 2 * Real.log x
  have hPos : ∀ x ∈ Set.Icc 1 t, x ≠ 0 := fun x hx ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1)
  have hCont : ContinuousOn g (Set.Icc 1 t) :=
    (continuousOn_id.sub (continuousOn_id.inv₀ hPos)).sub
      (continuousOn_const.mul (Real.continuousOn_log.mono hPos))
  have hDeriv : ∀ x ∈ Set.Ioo 1 t, HasDerivAt g (1 - -(x ^ 2)⁻¹ - 2 * x⁻¹) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx.1)
    exact ((hasDerivAt_id x).sub (hasDerivAt_inv hx0)).sub
      ((Real.hasDerivAt_log hx0).const_mul 2)
  obtain ⟨c, hc, hSlope⟩ := exists_hasDerivAt_eq_slope g
    (fun x ↦ 1 - -(x ^ 2)⁻¹ - 2 * x⁻¹) ht hCont hDeriv
  have hg1 : g 1 = 0 := by simp [g]
  have hc0 : c ≠ 0 := ne_of_gt (lt_trans zero_lt_one hc.1)
  have hc_sub : 1 - c⁻¹ ≠ 0 := fun hEq ↦ ne_of_gt hc.1 (inv_eq_one.mp (sub_eq_zero.mp hEq).symm)
  have hDerivSq : 1 - -(c ^ 2)⁻¹ - 2 * c⁻¹ = (1 - c⁻¹) ^ 2 := by field_simp [hc0]; ring
  have hDerivPos : 0 < 1 - -(c ^ 2)⁻¹ - 2 * c⁻¹ := by
    rw [hDerivSq]; exact sq_pos_of_ne_zero hc_sub
  rw [hSlope, hg1, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr ht)] at hDerivPos
  dsimp only [g] at hDerivPos; linarith

/-- For all $0 < \delta_{\min} < \delta_{\max}$, the decibel-distance variance
$\chi = \mathrm{logDistVar}(\delta_{\min}, \delta_{\max})$ is strictly positive. -/
theorem logDistVar_pos {deltaMin deltaMax : ℝ} (hMin : 0 < deltaMin) (hLt : deltaMin < deltaMax) :
    0 < logDistVar deltaMin deltaMax := by
  have hMax : 0 < deltaMax := lt_trans hMin hLt
  set u := deltaMax / deltaMin
  have hu1 : 1 < u := (one_lt_div hMin).mpr hLt
  have hu0 : 0 < u := lt_trans zero_lt_one hu1
  set t := Real.sqrt u
  have ht1 : 1 < t := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hu1
  have ht0 : 0 < t := lt_trans zero_lt_one ht1
  have htsq : t ^ 2 = u := Real.sq_sqrt (le_of_lt hu0)
  have hLogT : 2 * Real.log t < t - t⁻¹ := two_mul_log_lt_sub_inv_of_one_lt ht1
  have hLogU_eq : Real.log u = 2 * Real.log t := by rw [← htsq, Real.log_pow, Nat.cast_ofNat]
  have hSubInv : t - t⁻¹ = (u - 1) / t := by
    have ht_ne : t ≠ 0 := ne_of_gt ht0; rw [← htsq]; field_simp [ht_ne]
  have hLogU_lt : Real.log u < (u - 1) / t := by rw [hLogU_eq, ← hSubInv]; exact hLogT
  have hLogU_nonneg : 0 ≤ Real.log u := Real.log_nonneg (le_of_lt hu1)
  have hSqLt : (Real.log u) ^ 2 < ((u - 1) / t) ^ 2 := by
    rw [sq_lt_sq, abs_of_nonneg hLogU_nonneg, abs_of_pos (div_pos (sub_pos.mpr hu1) ht0)]
    exact hLogU_lt
  have hRhsEq : ((u - 1) / t) ^ 2 = (deltaMax - deltaMin) ^ 2 / (deltaMax * deltaMin) := by
    rw [div_pow, htsq]; dsimp only [u]
    have hMinNe : deltaMin ≠ 0 := ne_of_gt hMin
    have hMaxNe : deltaMax ≠ 0 := ne_of_gt hMax
    field_simp [hMinNe, hMaxNe]
  rw [hRhsEq] at hSqLt
  have hProdPos : 0 < deltaMax * deltaMin := mul_pos hMax hMin
  have hSubSqPos : 0 < (deltaMax - deltaMin) ^ 2 := sq_pos_of_pos (sub_pos.mpr hLt)
  have hL2Pos : 0 < (Real.log 10) ^ 2 := sq_pos_of_pos log_ten_pos
  have hCross : deltaMax * deltaMin * (Real.log u) ^ 2 < (deltaMax - deltaMin) ^ 2 := by
    have h := (lt_div_iff₀ hProdPos).mp hSqLt; linarith
  unfold logDistVar Real.logb
  change 0 < 100 / (Real.log 10) ^ 2 -
    100 * deltaMax * deltaMin * (Real.log u / Real.log 10) ^ 2 / (deltaMax - deltaMin) ^ 2
  rw [sub_pos, div_pow]
  have hFracLt :
      100 * deltaMax * deltaMin * ((Real.log u) ^ 2 / (Real.log 10) ^ 2) /
          (deltaMax - deltaMin) ^ 2 <
        100 * (deltaMax - deltaMin) ^ 2 / ((Real.log 10) ^ 2 * (deltaMax - deltaMin) ^ 2) := by
    have hEq1 :
        100 * deltaMax * deltaMin * ((Real.log u) ^ 2 / (Real.log 10) ^ 2) /
            (deltaMax - deltaMin) ^ 2 =
          (100 * (deltaMax * deltaMin * (Real.log u) ^ 2)) /
            ((Real.log 10) ^ 2 * (deltaMax - deltaMin) ^ 2) := by
      rw [mul_div_assoc, div_div]; ring
    rw [hEq1]
    exact div_lt_div_of_pos_right (by linarith) (mul_pos hL2Pos hSubSqPos)
  have hCancel :
      100 * (deltaMax - deltaMin) ^ 2 / ((Real.log 10) ^ 2 * (deltaMax - deltaMin) ^ 2) =
        100 / (Real.log 10) ^ 2 :=
    mul_div_mul_right 100 ((Real.log 10) ^ 2) (ne_of_gt hSubSqPos)
  rwa [hCancel] at hFracLt

theorem logDistVar_ne_zero {deltaMin deltaMax : ℝ} (hMin : 0 < deltaMin)
    (hLt : deltaMin < deltaMax) : logDistVar deltaMin deltaMax ≠ 0 :=
  ne_of_gt (logDistVar_pos hMin hLt)

/-- Difference between `logDistVarPrinted` and `logDistVar`. -/
theorem logDistVarPrinted_sub_logDistVar (deltaMin deltaMax : ℝ) :
    logDistVarPrinted deltaMin deltaMax - logDistVar deltaMin deltaMax =
      (100 * deltaMax * deltaMin / (deltaMax - deltaMin) ^ 2) *
        Real.logb 10 (deltaMax / deltaMin) *
        (Real.logb 10 (deltaMax / deltaMin) - 1) := by
  unfold logDistVarPrinted logDistVar; ring

/-- For $0 < \delta_{\min} < \delta_{\max}$, `logDistVarPrinted` equals `logDistVar` if and only if
$\delta_{\max} / \delta_{\min} = 10$. -/
theorem logDistVarPrinted_eq_logDistVar_iff {deltaMin deltaMax : ℝ} (hMin : 0 < deltaMin)
    (hLt : deltaMin < deltaMax) :
    logDistVarPrinted deltaMin deltaMax = logDistVar deltaMin deltaMax ↔
      deltaMax / deltaMin = 10 := by
  have hMax : 0 < deltaMax := lt_trans hMin hLt
  have hRatioGt : 1 < deltaMax / deltaMin := (one_lt_div hMin).mpr hLt
  have hRatioPos : 0 < deltaMax / deltaMin := lt_trans zero_lt_one hRatioGt
  have hCoefPos : 0 < 100 * deltaMax * deltaMin / (deltaMax - deltaMin) ^ 2 :=
    div_pos (mul_pos (mul_pos (by norm_num) hMax) hMin) (sq_pos_of_pos (sub_pos.mpr hLt))
  have hLogPos : 0 < Real.logb 10 (deltaMax / deltaMin) := Real.logb_pos (by norm_num) hRatioGt
  rw [← sub_eq_zero, logDistVarPrinted_sub_logDistVar, mul_eq_zero, mul_eq_zero]
  simp only [ne_of_gt hCoefPos, ne_of_gt hLogPos, false_or, sub_eq_zero]
  refine ⟨fun hLog ↦ ?_, fun hEq ↦ by rw [hEq, Real.logb_self_eq_one (by norm_num)]⟩
  have hRpow := congrArg ((10 : ℝ) ^ ·) hLog
  rwa [Real.rpow_logb (by norm_num) (by norm_num) hRatioPos, Real.rpow_one] at hRpow

/-- Counterexample for `README.md#formalization-notes`: at $\delta_{\min} = 1, \delta_{\max} = 2$,
the printed variance
expression evaluates to a strictly negative number (`logDistVarPrinted 1 2 < 0`). -/
theorem logDistVarPrinted_one_two_lt_zero : logDistVarPrinted 1 2 < 0 := by
  have hExpHalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2)]
  have hLogHalf : Real.log (1 / 2) ≤ -1 / 2 := by
    simpa only [Real.log_exp] using Real.log_le_log (by norm_num) hExpHalf
  have hLog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by rw [one_div, Real.log_inv] at hLogHalf; linarith
  have hLog8_lt_Log10 : Real.log (2 ^ 3 : ℝ) < Real.log 10 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Nat.cast_ofNat] at hLog8_lt_Log10
  have hLog10 : (3 / 2 : ℝ) < Real.log 10 := by linarith
  have hProd : 100 < 200 * Real.log 2 * Real.log 10 := by nlinarith
  unfold logDistVarPrinted Real.logb
  have hSimp :
      100 / (Real.log 10) ^ 2 - 100 * 2 * 1 * (Real.log (2 / 1) / Real.log 10) / (2 - 1) ^ 2 =
        (100 - 200 * Real.log 2 * Real.log 10) / (Real.log 10) ^ 2 := by
    have hL : Real.log 10 ≠ 0 := log_ten_ne_zero
    have h21 : (2 / 1 : ℝ) = 2 := by ring
    rw [h21]; field_simp [hL]; ring
  rw [hSimp]; exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos log_ten_pos)

/-- At $\delta_{\min} = 1, \delta_{\max} = 2$, `logDistVarPrinted 1 2` disagrees with the defining
variance integral. -/
theorem logDistVarPrinted_one_two_ne_integral :
    logDistVarPrinted 1 2 ≠
      ∫ y in (10 * Real.logb 10 1)..(10 * Real.logb 10 2),
        (y - logDistMean 1 2) ^ 2 * logDistPdf 1 2 y := by
  rw [integral_sq_sub_mul_logDistPdf_eq_logDistVar zero_lt_one one_lt_two]
  exact ne_of_lt (lt_trans logDistVarPrinted_one_two_lt_zero
    (logDistVar_pos zero_lt_one one_lt_two))

/-! ### Asymptotic $2 \times 2$ Gram Matrix Inverse and Approximate Error Variances -/

/-- The asymptotic $2 \times 2$ effective Gram matrix $\tilde{\mathbf{H}}^T \tilde{\mathbf{H}}$. -/
def asympGramMatrix (N_tilde mu chi : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![N_tilde, -N_tilde * mu], ![-N_tilde * mu, N_tilde * (chi + mu ^ 2)]]

/-- Explicit inverse of the asymptotic $2 \times 2$ Gram matrix. -/
noncomputable def asympGramInvMatrix (N_tilde mu chi : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (N_tilde * chi)) • Matrix.of ![![chi + mu ^ 2, mu], ![mu, 1]]

/-- Asymptotic least-squares error covariance matrix $\mathbf{C}_{\mathrm{LS}}$. -/
noncomputable def asympErrorCovMatrix (alpha sigmaSq N c mu chi : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((alpha + sigmaSq / c) / ((N / c) * chi)) • Matrix.of ![![chi + mu ^ 2, mu], ![mu, 1]]

/-- Closed-form approximation for the path-loss intercept estimation error variance
$\sigma^2_{\hat{K}_{\mathrm{dB}}} =
\frac{\alpha + \sigma^2 / c}{N / c} \cdot \frac{\mu^2 + \chi}{\chi}$. -/
noncomputable def approxInterceptErrorVar (alpha sigmaSq N c mu chi : ℝ) : ℝ :=
  ((alpha + sigmaSq / c) / (N / c)) * ((mu ^ 2 + chi) / chi)

/-- Closed-form approximation for the path-loss exponent estimation error variance
$\sigma^2_{\hat{n}_{\mathrm{PL}}} = \frac{\alpha + \sigma^2 / c}{N / c} \cdot \frac{1}{\chi}$. -/
noncomputable def approxExponentErrorVar (alpha sigmaSq N c chi : ℝ) : ℝ :=
  ((alpha + sigmaSq / c) / (N / c)) * (1 / chi)

@[grind =] theorem asympGramMatrix_def (N_tilde mu chi : ℝ) :
    asympGramMatrix N_tilde mu chi =
      Matrix.of ![![N_tilde, -N_tilde * mu], ![-N_tilde * mu, N_tilde * (chi + mu ^ 2)]] := rfl

@[grind =] theorem asympErrorCovMatrix_def (alpha sigmaSq N c mu chi : ℝ) :
    asympErrorCovMatrix alpha sigmaSq N c mu chi =
      ((alpha + sigmaSq / c) / ((N / c) * chi)) •
        Matrix.of ![![chi + mu ^ 2, mu], ![mu, 1]] := rfl

@[grind =] theorem approxInterceptErrorVar_def (alpha sigmaSq N c mu chi : ℝ) :
    approxInterceptErrorVar alpha sigmaSq N c mu chi =
      ((alpha + sigmaSq / c) / (N / c)) * ((mu ^ 2 + chi) / chi) := rfl

@[grind =] theorem approxExponentErrorVar_def (alpha sigmaSq N c chi : ℝ) :
    approxExponentErrorVar alpha sigmaSq N c chi =
      ((alpha + sigmaSq / c) / (N / c)) * (1 / chi) := rfl

@[simp] theorem det_asympGramMatrix (N_tilde mu chi : ℝ) :
    (asympGramMatrix N_tilde mu chi).det = N_tilde ^ 2 * chi := by
  rw [asympGramMatrix_def, Matrix.det_fin_two_of]; ring

/-- For $\tilde{N} \ne 0$ and $\chi \ne 0$, multiplying `asympGramMatrix` on the right by
`asympGramInvMatrix` yields the $2 \times 2$ identity matrix. -/
theorem asympGramMatrix_mul_asympGramInvMatrix {N_tilde mu chi : ℝ}
    (hN : N_tilde ≠ 0) (hChi : chi ≠ 0) :
    asympGramMatrix N_tilde mu chi * asympGramInvMatrix N_tilde mu chi = 1 := by
  unfold asympGramMatrix asympGramInvMatrix
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Matrix.smul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
    smul_eq_mul]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (field_simp [hN, hChi]; ring)

/-- For $\tilde{N} \ne 0$ and $\chi \ne 0$, multiplying `asympGramInvMatrix` on the left of
`asympGramMatrix` yields the $2 \times 2$ identity matrix. -/
theorem asympGramInvMatrix_mul_asympGramMatrix {N_tilde mu chi : ℝ}
    (hN : N_tilde ≠ 0) (hChi : chi ≠ 0) :
    asympGramInvMatrix N_tilde mu chi * asympGramMatrix N_tilde mu chi = 1 := by
  unfold asympGramMatrix asympGramInvMatrix
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Matrix.smul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
    smul_eq_mul]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (field_simp [hN, hChi]; ring)

/-- For $\tilde{N} \ne 0$ and $\chi \ne 0$, the nonsingular inverse of
`asympGramMatrix N_tilde mu chi` is `asympGramInvMatrix N_tilde mu chi`. -/
theorem asympGramMatrix_inv {N_tilde mu chi : ℝ} (hN : N_tilde ≠ 0) (hChi : chi ≠ 0) :
    (asympGramMatrix N_tilde mu chi)⁻¹ = asympGramInvMatrix N_tilde mu chi :=
  Matrix.inv_eq_right_inv (asympGramMatrix_mul_asympGramInvMatrix hN hChi)

/-- For $N / c \ne 0$ and $\chi \ne 0$,
$(\alpha + \sigma^2 / c) (\tilde{\mathbf{H}}^T \tilde{\mathbf{H}})^{-1} =
\mathrm{asympErrorCovMatrix}(\alpha, \sigma^2, N, c, \mu, \chi)$. -/
theorem smul_asympGramMatrix_inv_eq_asympErrorCovMatrix {alpha sigmaSq N c mu chi : ℝ}
    (hNc : N / c ≠ 0) (hChi : chi ≠ 0) :
    (alpha + sigmaSq / c) • (asympGramMatrix (N / c) mu chi)⁻¹ =
      asympErrorCovMatrix alpha sigmaSq N c mu chi := by
  rw [asympGramMatrix_inv hNc hChi]; unfold asympGramInvMatrix asympErrorCovMatrix
  rw [smul_smul]; congr 1; ring

/-- The $(0, 0)$ entry of `asympErrorCovMatrix` equals `approxInterceptErrorVar`. -/
theorem asympErrorCovMatrix_zero_zero_eq_approxInterceptErrorVar
    (alpha sigmaSq N c mu chi : ℝ) :
    asympErrorCovMatrix alpha sigmaSq N c mu chi 0 0 =
      approxInterceptErrorVar alpha sigmaSq N c mu chi := by
  unfold asympErrorCovMatrix approxInterceptErrorVar
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul]; ring

/-- The $(1, 1)$ entry of `asympErrorCovMatrix` equals `approxExponentErrorVar`. -/
theorem asympErrorCovMatrix_one_one_eq_approxExponentErrorVar
    (alpha sigmaSq N c mu chi : ℝ) :
    asympErrorCovMatrix alpha sigmaSq N c mu chi 1 1 =
      approxExponentErrorVar alpha sigmaSq N c chi := by
  unfold asympErrorCovMatrix approxExponentErrorVar
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    smul_eq_mul]; ring

/-! ### Section IV-B: Estimation of Shadowing and Multipath Fading Parameters -/

/-- Path-loss residual channel gain vector
$\mathbf{s} = \mathbf{y} - \hat{K}_{\mathrm{dB}}\mathbf{1} - \hat{n}_{\mathrm{PL}}\mathbf{h}$. -/
noncomputable def pathLossResidualVec {N : ℕ} (Q : Fin N → Location) (y : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  y i - estIntercept Q y - estExponent Q y * distDbVec Q i

@[simp, grind =] theorem pathLossResidualVec_apply {N : ℕ} (Q : Fin N → Location) (y : Fin N → ℝ)
    (i : Fin N) :
    pathLossResidualVec Q y i = y i - estIntercept Q y - estExponent Q y * distDbVec Q i := rfl

/-- `pathLossResidualVec Q y` agrees with `ProbabilityTheory.multipleOlsResidual`. -/
theorem pathLossResidualVec_eq_multipleOlsResidual {N : ℕ} (Q : Fin N → Location)
    (y : Fin N → ℝ) :
    pathLossResidualVec Q y = ProbabilityTheory.multipleOlsResidual (pathLossDesignMatrix Q) y := by
  ext i
  rw [pathLossResidualVec_apply, ProbabilityTheory.multipleOlsResidual_apply,
    pathLossDesignMatrix_mulVec, ← lsPathLossEst_eq_multipleOlsEstimate, ← estIntercept_def,
    ← estExponent_def]; ring

/-- When $\mathbf{H}^T \mathbf{H}$ is invertible, the path-loss residual vector $\mathbf{s}$ is
orthogonal to the columns of $\mathbf{H}$ ($\mathbf{H}^T \mathbf{s} = 0$). -/
theorem transpose_mulVec_pathLossResidualVec {N : ℕ} (Q : Fin N → Location) (y : Fin N → ℝ)
    (hInv : IsUnit ((pathLossDesignMatrix Q)ᵀ * pathLossDesignMatrix Q).det) :
    (pathLossDesignMatrix Q)ᵀ *ᵥ pathLossResidualVec Q y = 0 := by
  rw [pathLossResidualVec_eq_multipleOlsResidual]
  exact ProbabilityTheory.transpose_mulVec_multipleOlsResidual hInv y

/-- Empirical shadowing correlation $\hat{\varepsilon}(d_u) =
\frac{1}{|\mathcal{I}_u|} \sum_{(i, j) \in \mathcal{I}_u} s_i s_j$ over distance bin
$\mathcal{I}_u$. -/
noncomputable def empiricalShadowingCorr {N : ℕ} (s : Fin N → ℝ)
    (I_u : Finset (Fin N × Fin N)) : ℝ :=
  (1 / (I_u.card : ℝ)) * ∑ p ∈ I_u, s p.1 * s p.2

@[grind =] theorem empiricalShadowingCorr_def {N : ℕ} (s : Fin N → ℝ)
    (I_u : Finset (Fin N × Fin N)) :
    empiricalShadowingCorr s I_u = (1 / (I_u.card : ℝ)) * ∑ p ∈ I_u, s p.1 * s p.2 := rfl

/-- The $m \times 2$ design matrix $\mathbf{M}$ with rows $[1, -d_u]$ for log-domain linear
regression of the Gudmundson shadowing correlation. -/
def shadowingLogDesignMatrix {m : ℕ} (d : Fin m → ℝ) : Matrix (Fin m) (Fin 2) ℝ :=
  ProbabilityTheory.designMatrixTwo (fun _ ↦ 1) (fun u ↦ -d u)

/-- Diagonal weight matrix $\mathbf{W} = \mathrm{diag}(w_1, \dots, w_m)$. -/
def shadowingWeightMatrix {m : ℕ} (w : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal w

@[grind =] theorem shadowingLogDesignMatrix_def {m : ℕ} (d : Fin m → ℝ) :
    shadowingLogDesignMatrix d =
      ProbabilityTheory.designMatrixTwo (fun _ ↦ 1) (fun u ↦ -d u) := rfl

@[grind =] theorem shadowingWeightMatrix_def {m : ℕ} (w : Fin m → ℝ) :
    shadowingWeightMatrix w = Matrix.diagonal w := rfl

@[simp, grind =] theorem shadowingLogDesignMatrix_mulVec {m : ℕ} (d : Fin m → ℝ) (θ : Fin 2 → ℝ)
    (u : Fin m) :
    (shadowingLogDesignMatrix d *ᵥ θ) u = θ 0 - θ 1 * d u := by
  rw [shadowingLogDesignMatrix_def, ProbabilityTheory.designMatrixTwo_mulVec]; ring

/-- Log-linearization of the Gudmundson exponential shadowing correlation: for $\alpha > 0$,
$\ln(\varepsilon(d_u)) = (\mathbf{M} [\ln \alpha, 1 / \beta]^T)_u$. -/
theorem log_shadowingCorr_eq_shadowingLogDesignMatrix_mulVec {m : ℕ} {alpha : ℝ}
    (halpha : 0 < alpha) (beta : ℝ) (d : Fin m → ℝ) (u : Fin m) :
    Real.log (shadowingCorr alpha beta (d u)) =
      (shadowingLogDesignMatrix d *ᵥ ![Real.log alpha, 1 / beta]) u := by
  rw [shadowingCorr_def, Real.log_mul (ne_of_gt halpha) (ne_of_gt (Real.exp_pos _)), Real.log_exp,
    shadowingLogDesignMatrix_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero]; ring

/-- Weighted sum of squared log-correlation residuals
$\sum_{u=1}^m w_u ((\mathbf{M}\theta)_u - \ln \hat{\varepsilon}(d_u))^2$. -/
noncomputable def shadowingWlsObjective {m : ℕ} (d w epsHat : Fin m → ℝ) (θ : Fin 2 → ℝ) : ℝ :=
  ∑ u : Fin m, w u * ((shadowingLogDesignMatrix d *ᵥ θ) u - Real.log (epsHat u)) ^ 2

@[grind =] theorem shadowingWlsObjective_def {m : ℕ} (d w epsHat : Fin m → ℝ)
    (θ : Fin 2 → ℝ) :
    shadowingWlsObjective d w epsHat θ =
      ∑ u : Fin m, w u * ((shadowingLogDesignMatrix d *ᵥ θ) u - Real.log (epsHat u)) ^ 2 := rfl

/-- Closed-form weighted least-squares estimator of the log-domain shadowing parameters
$[\ln \hat{\alpha}, 1 / \hat{\beta}]^T =
(\mathbf{M}^T \mathbf{W} \mathbf{M})^{-1} \mathbf{M}^T \mathbf{W}
\ln \hat{\boldsymbol{\varepsilon}}$. -/
noncomputable def estShadowingLogParams {m : ℕ} (d w epsHat : Fin m → ℝ) : Fin 2 → ℝ :=
  ((shadowingLogDesignMatrix d)ᵀ * shadowingWeightMatrix w * shadowingLogDesignMatrix d)⁻¹ *ᵥ
    (((shadowingLogDesignMatrix d)ᵀ * shadowingWeightMatrix w) *ᵥ fun u ↦ Real.log (epsHat u))

@[grind =] theorem estShadowingLogParams_def {m : ℕ} (d w epsHat : Fin m → ℝ) :
    estShadowingLogParams d w epsHat =
      ((shadowingLogDesignMatrix d)ᵀ * shadowingWeightMatrix w * shadowingLogDesignMatrix d)⁻¹ *ᵥ
        (((shadowingLogDesignMatrix d)ᵀ * shadowingWeightMatrix w) *ᵥ
          fun u ↦ Real.log (epsHat u)) := rfl

/-- When $\mathbf{M}^T \mathbf{W} \mathbf{M}$ is invertible, `estShadowingLogParams d w epsHat`
satisfies the weighted normal equations. -/
theorem weightedGram_mulVec_estShadowingLogParams {m : ℕ} (d w epsHat : Fin m → ℝ)
    (hInv : IsUnit
      (((shadowingLogDesignMatrix d)ᵀ * shadowingWeightMatrix w *
        shadowingLogDesignMatrix d)).det) :
    ((shadowingLogDesignMatrix d)ᵀ * shadowingWeightMatrix w * shadowingLogDesignMatrix d) *ᵥ
        estShadowingLogParams d w epsHat =
      ((shadowingLogDesignMatrix d)ᵀ * shadowingWeightMatrix w) *ᵥ
        fun u ↦ Real.log (epsHat u) := by
  unfold estShadowingLogParams
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hInv, Matrix.one_mulVec]

/-- Quadratic decomposition of `shadowingWlsObjective` around `estShadowingLogParams`. -/
theorem shadowingWlsObjective_eq_add_weighted_sq {m : ℕ} (d w epsHat : Fin m → ℝ)
    (hInv : IsUnit
      (((shadowingLogDesignMatrix d)ᵀ * shadowingWeightMatrix w *
        shadowingLogDesignMatrix d)).det)
    (θ : Fin 2 → ℝ) :
    shadowingWlsObjective d w epsHat θ =
      shadowingWlsObjective d w epsHat (estShadowingLogParams d w epsHat) +
        ∑ u : Fin m,
          w u * (shadowingLogDesignMatrix d *ᵥ (θ - estShadowingLogParams d w epsHat)) u ^ 2 := by
  set M := shadowingLogDesignMatrix d; set W := shadowingWeightMatrix w
  set z : Fin m → ℝ := fun u ↦ Real.log (epsHat u)
  set θhat := estShadowingLogParams d w epsHat; set δ := θ - θhat
  have hθ : ∀ u : Fin m, (M *ᵥ θ) u - z u = ((M *ᵥ θhat) u - z u) + (M *ᵥ δ) u := fun u ↦ by
    have hadd : (M *ᵥ δ) u = (M *ᵥ θ) u - (M *ᵥ θhat) u := by rw [Matrix.mulVec_sub, Pi.sub_apply]
    linarith
  have hterm : ∀ u : Fin m,
      w u * ((M *ᵥ θ) u - z u) ^ 2 =
        w u * ((M *ᵥ θhat) u - z u) ^ 2 + w u * (M *ᵥ δ) u ^ 2 +
          2 * ((M *ᵥ δ) u * (w u * ((M *ᵥ θhat) u - z u))) := fun u ↦ by rw [hθ u]; ring
  unfold shadowingWlsObjective
  change (∑ u : Fin m, w u * ((M *ᵥ θ) u - z u) ^ 2) =
    (∑ u : Fin m, w u * ((M *ᵥ θhat) u - z u) ^ 2) + ∑ u : Fin m, w u * (M *ᵥ δ) u ^ 2
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  suffices hCross : (∑ u : Fin m, (M *ᵥ δ) u * (w u * ((M *ᵥ θhat) u - z u))) = 0 by
    rw [hCross, mul_zero, add_zero]
  have hDot : (∑ u : Fin m, (M *ᵥ δ) u * (w u * ((M *ᵥ θhat) u - z u))) =
      (M *ᵥ δ) ⬝ᵥ (W *ᵥ (M *ᵥ θhat - z)) := by
    unfold dotProduct W shadowingWeightMatrix
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Matrix.mulVec_diagonal, Pi.sub_apply]
  have hNorm : (Mᵀ * W) *ᵥ (M *ᵥ θhat - z) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      weightedGram_mulVec_estShadowingLogParams d w epsHat hInv, sub_self]
  rw [hDot, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    hNorm, dotProduct_zero]

/-- When $\mathbf{M}^T \mathbf{W} \mathbf{M}$ is invertible and $w_u \ge 0$,
`estShadowingLogParams d w epsHat` globally minimizes `shadowingWlsObjective`. -/
theorem shadowingWlsObjective_estShadowingLogParams_le {m : ℕ} (d w epsHat : Fin m → ℝ)
    (hInv : IsUnit
      (((shadowingLogDesignMatrix d)ᵀ * shadowingWeightMatrix w *
        shadowingLogDesignMatrix d)).det)
    (hw : ∀ u : Fin m, 0 ≤ w u) (θ : Fin 2 → ℝ) :
    shadowingWlsObjective d w epsHat (estShadowingLogParams d w epsHat) ≤
      shadowingWlsObjective d w epsHat θ := by
  rw [shadowingWlsObjective_eq_add_weighted_sq d w epsHat hInv θ]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun u _ ↦ mul_nonneg (hw u) (sq_nonneg _))

/-- Estimated multipath fading variance
$\hat{\sigma}^2 = \max\{\mathbf{s}^T \mathbf{s} - \hat{\alpha}, 0\}$. -/
noncomputable def estFadingVar {N : ℕ} (s : Fin N → ℝ) (alphaHat : ℝ) : ℝ :=
  max (s ⬝ᵥ s - alphaHat) 0

@[grind =] theorem estFadingVar_def {N : ℕ} (s : Fin N → ℝ) (alphaHat : ℝ) :
    estFadingVar s alphaHat = max (s ⬝ᵥ s - alphaHat) 0 := rfl

@[simp] theorem estFadingVar_nonneg {N : ℕ} (s : Fin N → ℝ) (alphaHat : ℝ) :
    0 ≤ estFadingVar s alphaHat := le_max_right _ 0

/-! ### Section IV-C: AMSE of Spatial Channel Prediction with Estimated Parameters -/

/-- Path-loss-only channel gain predictor
$\tilde{\Upsilon}_{\mathrm{dB}}(\mathbf{q}) =
\hat{K}_{\mathrm{dB}} - 10 \hat{n}_{\mathrm{PL}} \log_{10}(\|\mathbf{q}\|)$ in the low-$\beta$
regime. -/
noncomputable def estPathLossOnlyDb (K_hat n_hat : ℝ) (q : Location) : ℝ :=
  K_hat - 10 * n_hat * Real.logb 10 ‖q‖

@[grind =] theorem estPathLossOnlyDb_def (K_hat n_hat : ℝ) (q : Location) :
    estPathLossOnlyDb K_hat n_hat q = K_hat - 10 * n_hat * Real.logb 10 ‖q‖ := rfl

/-- Pointwise decomposition of the prediction error
$\tilde{\Upsilon}_{\mathrm{dB}}(\mathbf{q}) - \Upsilon_{\mathrm{dB}}(\mathbf{q})$ into path-loss
parameter estimation errors and local shadowing plus multipath fading. -/
theorem estPathLossOnlyDb_sub_channelGainDb (K_hat n_hat K_dB n_PL : ℝ)
    (v omega : Location → ℝ) (q : Location) :
    estPathLossOnlyDb K_hat n_hat q - channelGainDb K_dB n_PL v omega q =
      (K_hat - K_dB) - (10 * Real.logb 10 ‖q‖) * (n_hat - n_PL) - (v q + omega q) := by
  rw [estPathLossOnlyDb_def, channelGainDb_def]; ring

/-- Analytical pointwise mean square error $\xi_{\mathrm{dB}}(\mathbf{q})$ at radial distance
$r = \|\mathbf{q}\|$ under path-loss parameter estimation error covariance matrix
$\mathbf{C}_{\mathrm{LS}}$. -/
noncomputable def estParamPointwiseMSE (alpha sigmaSq : ℝ) (C_LS : Matrix (Fin 2) (Fin 2) ℝ)
    (r : ℝ) : ℝ :=
  alpha + sigmaSq + C_LS 0 0 + (10 * Real.logb 10 r) ^ 2 * C_LS 1 1 -
    (10 * Real.logb 10 r) * (C_LS 1 0 + C_LS 0 1)

@[grind =] theorem estParamPointwiseMSE_def (alpha sigmaSq : ℝ)
    (C_LS : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) :
    estParamPointwiseMSE alpha sigmaSq C_LS r =
      alpha + sigmaSq + C_LS 0 0 + (10 * Real.logb 10 r) ^ 2 * C_LS 1 1 -
        (10 * Real.logb 10 r) * (C_LS 1 0 + C_LS 0 1) := rfl

/-- Second-moment derivation of the pointwise MSE under estimated path-loss parameters. -/
theorem expected_sq_err_estPathLossOnlyDb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K_dB n_PL alpha sigmaSq : ℝ) (C_LS : Matrix (Fin 2) (Fin 2) ℝ) (q : Location)
    (K_hat n_hat : Ω → ℝ) (v omega : Ω → Location → ℝ)
    (hInt_e0 : Integrable (fun ω ↦ (K_hat ω - K_dB) ^ 2) μ)
    (hInt_e1 : Integrable (fun ω ↦ (n_hat ω - n_PL) ^ 2) μ)
    (hInt_e01 : Integrable (fun ω ↦ (K_hat ω - K_dB) * (n_hat ω - n_PL)) μ)
    (hInt_eta : Integrable (fun ω ↦ (v ω q + omega ω q) ^ 2) μ)
    (hInt_e0eta : Integrable (fun ω ↦ (K_hat ω - K_dB) * (v ω q + omega ω q)) μ)
    (hInt_e1eta : Integrable (fun ω ↦ (n_hat ω - n_PL) * (v ω q + omega ω q)) μ)
    (hMom_e0 : (∫ ω, (K_hat ω - K_dB) ^ 2 ∂μ) = C_LS 0 0)
    (hMom_e1 : (∫ ω, (n_hat ω - n_PL) ^ 2 ∂μ) = C_LS 1 1)
    (hMom_e01 : 2 * (∫ ω, (K_hat ω - K_dB) * (n_hat ω - n_PL) ∂μ) = C_LS 1 0 + C_LS 0 1)
    (hMom_eta : (∫ ω, (v ω q + omega ω q) ^ 2 ∂μ) = alpha + sigmaSq)
    (hMom_e0eta : (∫ ω, (K_hat ω - K_dB) * (v ω q + omega ω q) ∂μ) = 0)
    (hMom_e1eta : (∫ ω, (n_hat ω - n_PL) * (v ω q + omega ω q) ∂μ) = 0) :
    (∫ ω,
      (estPathLossOnlyDb (K_hat ω) (n_hat ω) q -
        channelGainDb K_dB n_PL (v ω) (omega ω) q) ^ 2 ∂μ) =
      estParamPointwiseMSE alpha sigmaSq C_LS ‖q‖ := by
  set y := 10 * Real.logb 10 ‖q‖
  have hExpand :
      (fun ω ↦
        (estPathLossOnlyDb (K_hat ω) (n_hat ω) q -
          channelGainDb K_dB n_PL (v ω) (omega ω) q) ^ 2) =
      fun ω ↦
        (((v ω q + omega ω q) ^ 2 + (K_hat ω - K_dB) ^ 2) +
          y ^ 2 * (n_hat ω - n_PL) ^ 2 -
          (2 * y) * ((K_hat ω - K_dB) * (n_hat ω - n_PL))) +
        ((-2) * ((K_hat ω - K_dB) * (v ω q + omega ω q)) +
          (2 * y) * ((n_hat ω - n_PL) * (v ω q + omega ω q))) := by
    ext ω; rw [estPathLossOnlyDb_sub_channelGainDb]; dsimp only [y]; ring
  have hI1 : Integrable (fun ω ↦ (v ω q + omega ω q) ^ 2 + (K_hat ω - K_dB) ^ 2) μ :=
    hInt_eta.fun_add hInt_e0
  have hI2 : Integrable (fun ω ↦ y ^ 2 * (n_hat ω - n_PL) ^ 2) μ := hInt_e1.const_mul (y ^ 2)
  have hI3 : Integrable (fun ω ↦ (2 * y) * ((K_hat ω - K_dB) * (n_hat ω - n_PL))) μ :=
    hInt_e01.const_mul (2 * y)
  have hI4 : Integrable (fun ω ↦ (-2) * ((K_hat ω - K_dB) * (v ω q + omega ω q))) μ :=
    hInt_e0eta.const_mul (-2)
  have hI5 : Integrable (fun ω ↦ (2 * y) * ((n_hat ω - n_PL) * (v ω q + omega ω q))) μ :=
    hInt_e1eta.const_mul (2 * y)
  rw [hExpand,
    integral_add ((hI1.fun_add hI2).sub' hI3) (hI4.fun_add hI5),
    integral_sub (hI1.fun_add hI2) hI3,
    integral_add hI1 hI2,
    integral_add hInt_eta hInt_e0,
    integral_add hI4 hI5,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hMom_eta, hMom_e0, hMom_e1, hMom_e0eta, hMom_e1eta]
  unfold estParamPointwiseMSE
  change ((alpha + sigmaSq + C_LS 0 0 + y ^ 2 * C_LS 1 1 -
      2 * y * ∫ ω, (K_hat ω - K_dB) * (n_hat ω - n_PL) ∂μ) +
      (-2 * 0 + 2 * y * 0)) =
    alpha + sigmaSq + C_LS 0 0 + y ^ 2 * C_LS 1 1 - y * (C_LS 1 0 + C_LS 0 1)
  linarith [congrArg (y * ·) hMom_e01]

/-- Low-correlation-distance spatial average mean square error (AMSE)
$\mathrm{AMSE} = (\alpha + \sigma^2)(1 + 2 / N)$ with estimated path-loss parameters. -/
noncomputable def amseLowBeta (alpha sigmaSq N : ℝ) : ℝ := (alpha + sigmaSq) * (1 + 2 / N)

@[grind =] theorem amseLowBeta_def (alpha sigmaSq N : ℝ) :
    amseLowBeta alpha sigmaSq N = (alpha + sigmaSq) * (1 + 2 / N) := rfl

/-- Algebraic moment-averaging derivation of `amseLowBeta` for $c = 1$, $N \ne 0$, and
$\chi \ne 0$. -/
theorem asymp_moment_avg_estParamPointwiseMSE_eq_amseLowBeta (alpha sigmaSq N mu chi : ℝ)
    (hN : N ≠ 0) (hChi : chi ≠ 0) :
    let C_LS := asympErrorCovMatrix alpha sigmaSq N 1 mu chi
    alpha + sigmaSq + C_LS 0 0 + (chi + mu ^ 2) * C_LS 1 1 - mu * (C_LS 1 0 + C_LS 0 1) =
      amseLowBeta alpha sigmaSq N := by
  intro C_LS; dsimp only [C_LS]
  unfold asympErrorCovMatrix amseLowBeta
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul]
  field_simp [hN, hChi]; ring

/-- Direct uniform-distance integral derivation of the low-$\beta$ AMSE formula: for
$0 < \delta_{\min} < \delta_{\max}$ and $N \ne 0$, averaging `estParamPointwiseMSE` over
$r \sim \mathcal{U}(\delta_{\min}, \delta_{\max})$ yields `amseLowBeta alpha sigmaSq N`. -/
theorem integral_estParamPointwiseMSE_eq_amseLowBeta {deltaMin deltaMax : ℝ}
    (hMin : 0 < deltaMin) (hLt : deltaMin < deltaMax) (alpha sigmaSq : ℝ) {N : ℝ} (hN : N ≠ 0) :
    let mu := logDistMean deltaMin deltaMax
    let chi := logDistVar deltaMin deltaMax
    let C_LS := asympErrorCovMatrix alpha sigmaSq N 1 mu chi
    (1 / (deltaMax - deltaMin)) *
        (∫ r in deltaMin..deltaMax, estParamPointwiseMSE alpha sigmaSq C_LS r) =
      amseLowBeta alpha sigmaSq N := by
  intro mu chi C_LS
  have hSub : deltaMax - deltaMin ≠ 0 := ne_of_gt (sub_pos.mpr hLt)
  have hChi : chi ≠ 0 := logDistVar_ne_zero hMin hLt
  have hNe : ∀ r ∈ Set.uIcc deltaMin deltaMax, r ≠ 0 := fun r hr ↦ by
    rw [Set.uIcc_of_le (le_of_lt hLt)] at hr; exact ne_of_gt (lt_of_lt_of_le hMin hr.1)
  have hContLog : ContinuousOn (fun r : ℝ ↦ 10 * Real.logb 10 r) (Set.uIcc deltaMin deltaMax) := by
    unfold Real.logb; exact continuousOn_const.mul ((Real.continuousOn_log.mono hNe).div_const _)
  have hIConst : IntervalIntegrable (fun _ : ℝ ↦ alpha + sigmaSq + C_LS 0 0) volume
      deltaMin deltaMax := continuousOn_const.intervalIntegrable
  have hISq : IntervalIntegrable (fun r : ℝ ↦ (10 * Real.logb 10 r) ^ 2 * C_LS 1 1) volume
      deltaMin deltaMax := ((hContLog.pow 2).mul continuousOn_const).intervalIntegrable
  have hILin : IntervalIntegrable
      (fun r : ℝ ↦ (10 * Real.logb 10 r) * (C_LS 1 0 + C_LS 0 1)) volume
      deltaMin deltaMax := (hContLog.mul continuousOn_const).intervalIntegrable
  unfold estParamPointwiseMSE
  rw [intervalIntegral.integral_sub (hIConst.add hISq) hILin,
    intervalIntegral.integral_add hIConst hISq,
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  have hMean := integral_ten_mul_logb_eq_logDistMean hMin hLt
  have hSq := integral_sq_ten_mul_logb_eq_logDistVar_add_sq hMin hLt
  change (1 / (deltaMax - deltaMin)) * (∫ r in deltaMin..deltaMax, 10 * Real.logb 10 r) =
    mu at hMean
  change (1 / (deltaMax - deltaMin)) * (∫ r in deltaMin..deltaMax, (10 * Real.logb 10 r) ^ 2) =
    chi + mu ^ 2 at hSq
  calc
    (1 / (deltaMax - deltaMin)) *
        (((deltaMax - deltaMin) * (alpha + sigmaSq + C_LS 0 0) +
          (∫ r in deltaMin..deltaMax, (10 * Real.logb 10 r) ^ 2) * C_LS 1 1) -
          (∫ r in deltaMin..deltaMax, 10 * Real.logb 10 r) * (C_LS 1 0 + C_LS 0 1)) =
      ((deltaMax - deltaMin) / (deltaMax - deltaMin)) * (alpha + sigmaSq + C_LS 0 0) +
        ((1 / (deltaMax - deltaMin)) *
          (∫ r in deltaMin..deltaMax, (10 * Real.logb 10 r) ^ 2)) * C_LS 1 1 -
        ((1 / (deltaMax - deltaMin)) *
          (∫ r in deltaMin..deltaMax, 10 * Real.logb 10 r)) * (C_LS 1 0 + C_LS 0 1) := by ring
    _ = alpha + sigmaSq + C_LS 0 0 + (chi + mu ^ 2) * C_LS 1 1 -
          mu * (C_LS 1 0 + C_LS 0 1) := by rw [div_self hSub, one_mul, hSq, hMean]
    _ = amseLowBeta alpha sigmaSq N :=
      asymp_moment_avg_estParamPointwiseMSE_eq_amseLowBeta alpha sigmaSq N mu chi hN hChi

/-- For $\alpha + \sigma^2 > 0$, `amseLowBeta alpha sigmaSq` is strictly decreasing on
$(0, \infty)$. -/
theorem amseLowBeta_strictAntiOn {alpha sigmaSq : ℝ} (hVar : 0 < alpha + sigmaSq) :
    StrictAntiOn (amseLowBeta alpha sigmaSq) (Set.Ioi 0) := by
  intro N₁ hN₁ N₂ _ hLt; unfold amseLowBeta
  refine mul_lt_mul_of_pos_left ?_ hVar
  linarith [div_lt_div_of_pos_left zero_lt_two hN₁ hLt]

/-- As $N \to \infty$, `amseLowBeta alpha sigmaSq N` converges to $\alpha + \sigma^2$. -/
theorem tendsto_amseLowBeta_atTop (alpha sigmaSq : ℝ) :
    Filter.Tendsto (amseLowBeta alpha sigmaSq) Filter.atTop (nhds (alpha + sigmaSq)) := by
  unfold amseLowBeta
  have hInv0 : Filter.Tendsto (fun N : ℝ ↦ N⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
  have hInv : Filter.Tendsto (fun N : ℝ ↦ 2 / N) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using hInv0.const_mul 2
  have hAdd : Filter.Tendsto (fun N : ℝ ↦ 1 + 2 / N) Filter.atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add hInv
  simpa using hAdd.const_mul (alpha + sigmaSq)

end Papers.arxiv_2312_06966

end
