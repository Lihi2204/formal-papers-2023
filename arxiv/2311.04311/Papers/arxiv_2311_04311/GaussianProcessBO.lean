module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Cavoretto, Alessandra De Rossi,
   Sandro Lancellotti, "Bayesian Approach for Radial Kernel Parameter Tuning", arXiv:2311.04311,
   https://arxiv.org/abs/2311.04311. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.ExpectedImprovement
public import PaperLib.Statistics.Bayesian.OrdinaryKriging
public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Gaussian Process Surrogate Models and Expected Improvement in Bayesian Optimization

This module formalizes Section 3.2 of Cavoretto, De Rossi, and Lancellotti, *"Bayesian Approach
for Radial Kernel Parameter Tuning"* (`arXiv:2311.04311`), under standard Lean axioms:

1. **Gaussian Process Posterior Mean, Variance, and Kriging Bridge**: covariance Gram matrices
   `gpCovMatrix`, cross-covariance vectors `gpCrossCov`, posterior predictive mean
   `gpPosteriorMean`, posterior predictive variance `gpPosteriorVar`, posterior predictive standard
   deviation `gpPosteriorStd`, bridges to `ProbabilityTheory.simpleKrigingMean` and
   `ProbabilityTheory.simpleKrigingVar`, exact observation interpolation
   `gpPosteriorMean_apply_node`, and vanishing posterior variance at observed sites
   `gpPosteriorVar_apply_node`.
2. **RKHS Power Function and Sequential BO Variance Narrowing**: identification of the Gaussian
   process posterior variance with the squared reproducing-kernel Hilbert space power function
   `gpPosteriorVar_eq_powerFunction_sq`, nonnegativity `gpPosteriorVar_nonneg`, strict positivity
   off observed nodes `gpPosteriorVar_pos_of_notMem_range` for strictly positive-definite kernels,
   and monotone variance narrowing under sequential Bayesian optimization updates
   `gpPosteriorVar_append_le`.
3. **Expected Improvement Integral and Closed Forms**: closed-form maximization Expected Improvement
   `expectedImprovementMax` and exploration-exploitation trade-off `expectedImprovementTradeOff`
   (with parameter $\xi$), exact Gaussian tail integral identities
   `expectedImprovementMax_eq_setIntegral_Ioi` and `expectedImprovementTradeOff_eq_setIntegral_Ioi`,
   nonnegativity, strict positivity for $\sigma > 0$, right-continuity as $\sigma \to 0^+$ when
   $\mu \le g_{\mathrm{best}} + \xi$, and monotonicity/antitonicity in $\mu$, $g_{\mathrm{best}}$,
   $\xi$, and $\sigma$.
4. **Compiled-Source Erratum Witness**: `printedLiteralGPPosteriorMean` and
   `erratum_gp_posterior_mean_missing_plus`, witnessing the missing `+` operator in the printed
   conditional mean formula on line 374 of `revised_jcam_paper_clean_version.tex`.

## Main declarations

* `Papers.arxiv_2311_04311.gpCovMatrix`, `Papers.arxiv_2311_04311.gpCrossCov`,
  `Papers.arxiv_2311_04311.gpPosteriorMean`, `Papers.arxiv_2311_04311.gpPosteriorVar`,
  `Papers.arxiv_2311_04311.gpPosteriorStd`.
* `Papers.arxiv_2311_04311.gpPosteriorMean_eq_simpleKrigingMean`,
  `Papers.arxiv_2311_04311.gpPosteriorVar_eq_simpleKrigingVar_one`,
  `Papers.arxiv_2311_04311.gpPosteriorVar_eq_simpleKrigingVar`,
  `Papers.arxiv_2311_04311.gpPosteriorMean_apply_node`,
  `Papers.arxiv_2311_04311.gpPosteriorVar_apply_node`.
* `Papers.arxiv_2311_04311.gpPosteriorVar_eq_powerFunction_sq`,
  `Papers.arxiv_2311_04311.gpPosteriorVar_nonneg`,
  `Papers.arxiv_2311_04311.gpPosteriorVar_pos_of_notMem_range`,
  `Papers.arxiv_2311_04311.gpPosteriorVar_append_le`.
* `Papers.arxiv_2311_04311.expectedImprovementMax`,
  `Papers.arxiv_2311_04311.expectedImprovementTradeOff`,
  `Papers.arxiv_2311_04311.expectedImprovementTradeOff_eq_expectedImprovement`,
  `Papers.arxiv_2311_04311.expectedImprovementMax_eq_setIntegral_Ioi`,
  `Papers.arxiv_2311_04311.expectedImprovementTradeOff_eq_setIntegral_Ioi`,
  `Papers.arxiv_2311_04311.tendsto_expectedImprovementTradeOff_nhdsWithin_zero`,
  `Papers.arxiv_2311_04311.strictMonoOn_expectedImprovementTradeOff_stdDev`.
* `Papers.arxiv_2311_04311.printedLiteralGPPosteriorMean`,
  `Papers.arxiv_2311_04311.erratum_gp_posterior_mean_missing_plus`,
  `Papers.arxiv_2311_04311.exists_nontrivial_gp_bo_witness`.

## Source correspondence

* Section 3.2 (Gaussian Processes, lines 346-388) of `revised_jcam_paper_clean_version.tex`:
  `gpCovMatrix`, `gpCrossCov`, `gpPosteriorMean`, `gpPosteriorVar`, `gpPosteriorStd`,
  `gpPosteriorMean_apply_node`, `gpPosteriorVar_apply_node`.
* Figure 1 (`\label{fig:bayesian_steps}`, lines 381-388): `gpPosteriorVar_eq_powerFunction_sq`,
  `gpPosteriorVar_pos_of_notMem_range`, `gpPosteriorVar_append_le`.
* Section 3.2 (Acquisition Functions, `\eqref{EI_eq}`, `\eqref{EI_closed}`,
  `\eqref{EI_closed_trade-off}`, lines 392-440): `expectedImprovementMax`,
  `expectedImprovementTradeOff`, `expectedImprovementMax_eq_setIntegral_Ioi`,
  `expectedImprovementTradeOff_eq_setIntegral_Ioi`, and monotonicity/regularity lemmas.

## Formalization Notes

* Line 374 of `revised_jcam_paper_clean_version.tex` omits the `+` operator between
  $\mu(\bar{x})$ and $K(X, \bar{x})^{\intercal} K(X, X)^{-1} (\boldsymbol{g} - \mu(\mathbf{x}))$
  in the conditional Gaussian mean; formalized in `printedLiteralGPPosteriorMean` and
  `erratum_gp_posterior_mean_missing_plus`. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2311_04311

open MeasureTheory Filter Set InnerProductSpace TauCeti.Probability
open scoped Matrix NNReal Topology

/-! ### 1. Gaussian Process Posterior Mean, Variance, and Kriging Bridge -/

section GPPosterior

/-- Covariance Gram matrix $K(X, X) \in \mathbb{R}^{s \times s}$ with $(i, j)$-entry
$k(x_i, x_j)$. -/
def gpCovMatrix {Ω : Type*} {s : ℕ} (k : Ω → Ω → ℝ) (x : Fin s → Ω) :
    Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j ↦ k (x i) (x j)

/-- Unfolding equation for `gpCovMatrix`. -/
theorem gpCovMatrix_def {Ω : Type*} {s : ℕ} (k : Ω → Ω → ℝ) (x : Fin s → Ω) :
    gpCovMatrix k x = Matrix.of fun i j ↦ k (x i) (x j) := rfl

/-- Entrywise evaluation of `gpCovMatrix`. -/
@[simp, grind =]
theorem gpCovMatrix_apply {Ω : Type*} {s : ℕ} (k : Ω → Ω → ℝ) (x : Fin s → Ω) (i j : Fin s) :
    gpCovMatrix k x i j = k (x i) (x j) := rfl

/-- Cross-covariance vector $K(\mathbf{x}, \bar{x}) \in \mathbb{R}^s$ with $i$-th entry
$k(x_i, \bar{x})$. -/
def gpCrossCov {Ω : Type*} {s : ℕ} (k : Ω → Ω → ℝ) (x : Fin s → Ω) (xBar : Ω) : Fin s → ℝ :=
  fun i ↦ k (x i) xBar

/-- Unfolding equation for `gpCrossCov`. -/
theorem gpCrossCov_def {Ω : Type*} {s : ℕ} (k : Ω → Ω → ℝ) (x : Fin s → Ω) (xBar : Ω) :
    gpCrossCov k x xBar = fun i ↦ k (x i) xBar := rfl

/-- Entrywise evaluation of `gpCrossCov`. -/
@[simp, grind =]
theorem gpCrossCov_apply {Ω : Type*} {s : ℕ} (k : Ω → Ω → ℝ) (x : Fin s → Ω) (xBar : Ω)
    (i : Fin s) :
    gpCrossCov k x xBar i = k (x i) xBar := rfl

/-- Gaussian process conditional posterior mean
$\mu_{\mathrm{post}}(\bar{x}) =
\mu(\bar{x}) + K(X, \bar{x})^\top K(X, X)^{-1} (\mathbf{g} - \mu(\mathbf{x}))$. -/
noncomputable def gpPosteriorMean {Ω : Type*} {s : ℕ} (μ : Ω → ℝ) (k : Ω → Ω → ℝ)
    (x : Fin s → Ω) (g : Fin s → ℝ) (xBar : Ω) : ℝ :=
  μ xBar + dotProduct (gpCrossCov k x xBar) ((gpCovMatrix k x)⁻¹ *ᵥ fun i ↦ g i - μ (x i))

/-- Unfolding equation for `gpPosteriorMean`. -/
theorem gpPosteriorMean_def {Ω : Type*} {s : ℕ} (μ : Ω → ℝ) (k : Ω → Ω → ℝ)
    (x : Fin s → Ω) (g : Fin s → ℝ) (xBar : Ω) :
    gpPosteriorMean μ k x g xBar =
      μ xBar + dotProduct (gpCrossCov k x xBar) ((gpCovMatrix k x)⁻¹ *ᵥ fun i ↦ g i - μ (x i)) :=
  rfl

/-- Evaluation equation for `gpPosteriorMean`. -/
@[simp, grind =]
theorem gpPosteriorMean_apply {Ω : Type*} {s : ℕ} (μ : Ω → ℝ) (k : Ω → Ω → ℝ)
    (x : Fin s → Ω) (g : Fin s → ℝ) (xBar : Ω) :
    gpPosteriorMean μ k x g xBar =
      μ xBar + dotProduct (gpCrossCov k x xBar) ((gpCovMatrix k x)⁻¹ *ᵥ fun i ↦ g i - μ (x i)) :=
  rfl

/-- Gaussian process conditional posterior variance
$\sigma_{\mathrm{post}}^2(\bar{x}) =
k(\bar{x}, \bar{x}) - K(X, \bar{x})^\top K(X, X)^{-1} K(X, \bar{x})$. -/
noncomputable def gpPosteriorVar {Ω : Type*} {s : ℕ} (k : Ω → Ω → ℝ)
    (x : Fin s → Ω) (xBar : Ω) : ℝ :=
  k xBar xBar - dotProduct (gpCrossCov k x xBar) ((gpCovMatrix k x)⁻¹ *ᵥ gpCrossCov k x xBar)

/-- Unfolding equation for `gpPosteriorVar`. -/
theorem gpPosteriorVar_def {Ω : Type*} {s : ℕ} (k : Ω → Ω → ℝ) (x : Fin s → Ω) (xBar : Ω) :
    gpPosteriorVar k x xBar =
      k xBar xBar - dotProduct (gpCrossCov k x xBar) ((gpCovMatrix k x)⁻¹ *ᵥ gpCrossCov k x xBar) :=
  rfl

/-- Evaluation equation for `gpPosteriorVar`. -/
@[simp, grind =]
theorem gpPosteriorVar_apply {Ω : Type*} {s : ℕ} (k : Ω → Ω → ℝ) (x : Fin s → Ω) (xBar : Ω) :
    gpPosteriorVar k x xBar =
      k xBar xBar - dotProduct (gpCrossCov k x xBar) ((gpCovMatrix k x)⁻¹ *ᵥ gpCrossCov k x xBar) :=
  rfl

/-- Gaussian process conditional posterior standard deviation
$\sigma_{\mathrm{post}}(\bar{x}) = \sqrt{\sigma_{\mathrm{post}}^2(\bar{x})}$. -/
noncomputable def gpPosteriorStd {Ω : Type*} {s : ℕ} (k : Ω → Ω → ℝ)
    (x : Fin s → Ω) (xBar : Ω) : ℝ :=
  Real.sqrt (gpPosteriorVar k x xBar)

/-- Unfolding equation for `gpPosteriorStd`. -/
theorem gpPosteriorStd_def {Ω : Type*} {s : ℕ} (k : Ω → Ω → ℝ) (x : Fin s → Ω) (xBar : Ω) :
    gpPosteriorStd k x xBar = Real.sqrt (gpPosteriorVar k x xBar) := rfl

/-- Evaluation equation for `gpPosteriorStd`. -/
@[simp, grind =]
theorem gpPosteriorStd_apply {Ω : Type*} {s : ℕ} (k : Ω → Ω → ℝ) (x : Fin s → Ω) (xBar : Ω) :
    gpPosteriorStd k x xBar = Real.sqrt (gpPosteriorVar k x xBar) := rfl

/-- Symmetry of the GP covariance Gram matrix when the kernel `k` is symmetric. -/
theorem isSymm_gpCovMatrix {Ω : Type*} {s : ℕ} {k : Ω → Ω → ℝ}
    (hk : ∀ a b, k a b = k b a) (x : Fin s → Ω) :
    (gpCovMatrix k x).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ hk (x j) (x i)

/-- Under a constant prior mean $\mu_0$ and a symmetric kernel $k$, `gpPosteriorMean` coincides
with `ProbabilityTheory.simpleKrigingMean`. -/
theorem gpPosteriorMean_eq_simpleKrigingMean {Ω : Type*} {s : ℕ} {k : Ω → Ω → ℝ}
    (hk : ∀ a b, k a b = k b a) (μ₀ : ℝ) (x : Fin s → Ω) (g : Fin s → ℝ) (xBar : Ω) :
    gpPosteriorMean (fun _ ↦ μ₀) k x g xBar =
      ProbabilityTheory.simpleKrigingMean (gpCovMatrix k x) (gpCrossCov k x xBar) g μ₀ := by
  have hsymm : ((gpCovMatrix k x)⁻¹)ᵀ = (gpCovMatrix k x)⁻¹ :=
    (isSymm_gpCovMatrix hk x).inv.eq
  have hvec : (fun i ↦ g i - μ₀) = g - μ₀ • (fun _ ↦ 1) := by
    ext i
    simp
  have hdot :
      dotProduct (gpCrossCov k x xBar) ((gpCovMatrix k x)⁻¹ *ᵥ fun i ↦ g i - μ₀) =
        dotProduct (g - μ₀ • fun _ ↦ 1) ((gpCovMatrix k x)⁻¹ *ᵥ gpCrossCov k x xBar) := by
    rw [hvec, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm]
  rw [gpPosteriorMean_def, ProbabilityTheory.simpleKrigingMean_def, hdot]

/-- When $k(\bar{x}, \bar{x}) = 1$, `gpPosteriorVar` coincides with unit-scale
`ProbabilityTheory.simpleKrigingVar`. -/
theorem gpPosteriorVar_eq_simpleKrigingVar_one {Ω : Type*} {s : ℕ} {k : Ω → Ω → ℝ}
    (x : Fin s → Ω) {xBar : Ω} (hk1 : k xBar xBar = 1) :
    gpPosteriorVar k x xBar =
      ProbabilityTheory.simpleKrigingVar (gpCovMatrix k x) (gpCrossCov k x xBar) 1 := by
  rw [gpPosteriorVar_def, ProbabilityTheory.simpleKrigingVar_def, hk1, one_mul]

/-- When $k(\bar{x}, \bar{x}) = 1$, `gpPosteriorStd` coincides with unit-scale
`ProbabilityTheory.simpleKrigingStd`. -/
theorem gpPosteriorStd_eq_simpleKrigingStd_one {Ω : Type*} {s : ℕ} {k : Ω → Ω → ℝ}
    (x : Fin s → Ω) {xBar : Ω} (hk1 : k xBar xBar = 1) :
    gpPosteriorStd k x xBar =
      ProbabilityTheory.simpleKrigingStd (gpCovMatrix k x) (gpCrossCov k x xBar) 1 := by
  rw [gpPosteriorStd_def, gpPosteriorVar_eq_simpleKrigingVar_one x hk1,
    ProbabilityTheory.simpleKrigingVar_def, ProbabilityTheory.simpleKrigingStd_def, one_mul,
    one_mul]

private lemma gpCovMatrix_smul_inv {Ω : Type*} {s : ℕ} (σSq : ℝ) (ψ : Ω → Ω → ℝ)
    (x : Fin s → Ω) :
    (gpCovMatrix (fun a b ↦ σSq * ψ a b) x)⁻¹ = σSq⁻¹ • (gpCovMatrix ψ x)⁻¹ := by
  by_cases hσ : σSq = 0
  · subst hσ
    have hzero : gpCovMatrix (fun a b ↦ (0 : ℝ) * ψ a b) x = 0 := by
      ext i j
      simp
    rw [hzero, Matrix.inv_zero, inv_zero, zero_smul]
  · have hmat : gpCovMatrix (fun a b ↦ σSq * ψ a b) x = σSq • gpCovMatrix ψ x := by
      ext i j
      simp
    rw [hmat, Matrix.inv_def, Matrix.inv_def, Matrix.adjugate_smul, Matrix.det_smul]
    simp only [Ring.inverse_eq_inv', Fintype.card_fin, mul_inv_rev, smul_smul]
    cases s with
    | zero =>
      ext i
      exact Fin.elim0 i
    | succ m =>
      congr 1
      simp only [Nat.add_sub_cancel]
      field_simp
      ring

/-- For a scaled correlation kernel $k(a, b) = \sigma^2 \psi(a, b)$ with
$\psi(\bar{x}, \bar{x}) = 1$, `gpPosteriorVar` equals `ProbabilityTheory.simpleKrigingVar`. -/
theorem gpPosteriorVar_eq_simpleKrigingVar {Ω : Type*} {s : ℕ} (σSq : ℝ) (ψ : Ω → Ω → ℝ)
    (x : Fin s → Ω) {xBar : Ω} (hψ1 : ψ xBar xBar = 1) :
    gpPosteriorVar (fun a b ↦ σSq * ψ a b) x xBar =
      ProbabilityTheory.simpleKrigingVar (gpCovMatrix ψ x) (gpCrossCov ψ x xBar) σSq := by
  rw [gpPosteriorVar_def, ProbabilityTheory.simpleKrigingVar_def, hψ1, mul_one,
    gpCovMatrix_smul_inv]
  have hcross : gpCrossCov (fun a b ↦ σSq * ψ a b) x xBar = σSq • gpCrossCov ψ x xBar := by
    ext i
    simp
  rw [hcross, Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  by_cases hσ : σSq = 0
  · subst hσ
    simp
  · field_simp

/-- For a scaled correlation kernel $k(a, b) = \sigma^2 \psi(a, b)$ with $\sigma \ge 0$ and
$\psi(\bar{x}, \bar{x}) = 1$, `gpPosteriorStd` equals `ProbabilityTheory.simpleKrigingStd`. -/
theorem gpPosteriorStd_eq_simpleKrigingStd {Ω : Type*} {s : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (ψ : Ω → Ω → ℝ) (x : Fin s → Ω) {xBar : Ω} (hψ1 : ψ xBar xBar = 1) :
    gpPosteriorStd (fun a b ↦ σ ^ 2 * ψ a b) x xBar =
      ProbabilityTheory.simpleKrigingStd (gpCovMatrix ψ x) (gpCrossCov ψ x xBar) σ := by
  rw [gpPosteriorStd_def, gpPosteriorVar_eq_simpleKrigingVar (σ ^ 2) ψ x hψ1,
    ProbabilityTheory.simpleKrigingVar_def, ProbabilityTheory.simpleKrigingStd_def,
    Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ]

private lemma gpCovMatrix_inv_mulVec_crossCov_node {Ω : Type*} {s : ℕ} {k : Ω → Ω → ℝ}
    {x : Fin s → Ω} (hPos : (gpCovMatrix k x).PosDef) (j : Fin s) :
    (gpCovMatrix k x)⁻¹ *ᵥ gpCrossCov k x (x j) = Pi.single j 1 := by
  classical
  have hcol : gpCrossCov k x (x j) = gpCovMatrix k x *ᵥ Pi.single j 1 := by
    ext i
    simp [Matrix.mulVec_single]
  rw [hcol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hPos.det_pos.ne'.isUnit,
    Matrix.one_mulVec]

/-- Exact interpolation of observations by the GP posterior mean: whenever the covariance matrix
$K(X, X)$ is positive definite, $\mu_{\mathrm{post}}(x_j) = g_j$ for every $j$. -/
theorem gpPosteriorMean_apply_node {Ω : Type*} {s : ℕ} {μ : Ω → ℝ} {k : Ω → Ω → ℝ}
    {x : Fin s → Ω} (hPos : (gpCovMatrix k x).PosDef) (g : Fin s → ℝ) (j : Fin s) :
    gpPosteriorMean μ k x g (x j) = g j := by
  classical
  have hsymm : ((gpCovMatrix k x)⁻¹)ᵀ = (gpCovMatrix k x)⁻¹ :=
    hPos.isHermitian.isSymm.inv.eq
  have hdot :
      dotProduct (gpCrossCov k x (x j)) ((gpCovMatrix k x)⁻¹ *ᵥ fun i ↦ g i - μ (x i)) =
        dotProduct (fun i ↦ g i - μ (x i)) ((gpCovMatrix k x)⁻¹ *ᵥ gpCrossCov k x (x j)) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm]
  rw [gpPosteriorMean_def, hdot, gpCovMatrix_inv_mulVec_crossCov_node hPos j,
    dotProduct_single, mul_one]
  ring

/-- Exact vanishing of the GP posterior variance at every observed node $x_j$ when $K(X, X)$ is
positive definite. -/
theorem gpPosteriorVar_apply_node {Ω : Type*} {s : ℕ} {k : Ω → Ω → ℝ}
    {x : Fin s → Ω} (hPos : (gpCovMatrix k x).PosDef) (j : Fin s) :
    gpPosteriorVar k x (x j) = 0 := by
  classical
  rw [gpPosteriorVar_def, gpCovMatrix_inv_mulVec_crossCov_node hPos j, dotProduct_single,
    mul_one, gpCrossCov_apply, sub_self]

/-- Exact vanishing of the GP posterior standard deviation at every observed node $x_j$ when
$K(X, X)$ is positive definite. -/
theorem gpPosteriorStd_apply_node {Ω : Type*} {s : ℕ} {k : Ω → Ω → ℝ}
    {x : Fin s → Ω} (hPos : (gpCovMatrix k x).PosDef) (j : Fin s) :
    gpPosteriorStd k x (x j) = 0 := by
  rw [gpPosteriorStd_def, gpPosteriorVar_apply_node hPos j, Real.sqrt_zero]

end GPPosterior

/-! ### 2. RKHS Power Function Identification and Sequential BO Variance Narrowing -/

section PowerFunctionAndNarrowing

private lemma collocationMatrix_kolmogorovSpace_eq {Ω : Type*} {s : ℕ} {k : Ω → Ω → ℝ}
    (hk : Matrix.PosSemidef k) (x : Fin s → Ω) :
    let : RKHS ℝ hk.KolmogorovSpace Ω ℝ := hk.rkhs
    RKHS.collocationMatrix hk.KolmogorovSpace x = gpCovMatrix k x := by
  intro
  ext i j
  simp

/-- Exact equality between the GP posterior variance $\sigma_{\mathrm{post}}^2(\bar{x})$ and the
squared native-space RKHS power function $P_{k, X}(\bar{x})^2$ whenever $k$ is positive semidefinite
and $K(X, X)$ is positive definite. -/
theorem gpPosteriorVar_eq_powerFunction_sq {Ω : Type*} {s : ℕ} {k : Ω → Ω → ℝ}
    (hk : Matrix.PosSemidef k) {x : Fin s → Ω} (hPos : (gpCovMatrix k x).PosDef)
    (xBar : Ω) :
    let : RKHS ℝ hk.KolmogorovSpace Ω ℝ := hk.rkhs
    gpPosteriorVar k x xBar = (RKHS.powerFunction hk.KolmogorovSpace x xBar) ^ 2 := by
  intro
  have hcolPos : (RKHS.collocationMatrix hk.KolmogorovSpace x).PosDef := by
    rwa [collocationMatrix_kolmogorovSpace_eq hk x]
  let f : hk.KolmogorovSpace := hk.kolmogorovFeature xBar
  have hf_eval : (fun i ↦ f (x i)) = gpCrossCov k x xBar := by
    ext i
    rw [hk.rkhs_apply, hk.inner_kolmogorovFeature, gpCrossCov_apply]
  have hpf :
      RKHS.powerFunction hk.KolmogorovSpace x xBar =
        ‖f - RKHS.kernelInterpolant hk.KolmogorovSpace x (fun i ↦ f (x i))‖ := by
    rw [RKHS.powerFunction_eq_norm_sub_kernelInterpolant hcolPos xBar, hk.rkhs_kerFun_one xBar,
      show (fun i ↦ RKHS.kernel hk.KolmogorovSpace (x i) xBar 1) = fun i ↦ f (x i) from
        funext fun i ↦ (hk.rkhs_kernel_one _ _).trans (congrFun hf_eval i).symm]
  have hpyth := RKHS.norm_sub_kernelInterpolant_sq hcolPos f
  have hfnorm : ‖f‖ ^ 2 = k xBar xBar := by
    simp [f]
  rw [hpf, hpyth, hfnorm, hf_eval, collocationMatrix_kolmogorovSpace_eq hk x, gpPosteriorVar_def]

/-- Exact equality between the GP posterior standard deviation $\sigma_{\mathrm{post}}(\bar{x})$ and
the native-space RKHS power function $P_{k, X}(\bar{x})$. -/
theorem gpPosteriorStd_eq_powerFunction {Ω : Type*} {s : ℕ} {k : Ω → Ω → ℝ}
    (hk : Matrix.PosSemidef k) {x : Fin s → Ω} (hPos : (gpCovMatrix k x).PosDef)
    (xBar : Ω) :
    let : RKHS ℝ hk.KolmogorovSpace Ω ℝ := hk.rkhs
    gpPosteriorStd k x xBar = RKHS.powerFunction hk.KolmogorovSpace x xBar := by
  intro
  rw [gpPosteriorStd_def, gpPosteriorVar_eq_powerFunction_sq hk hPos xBar,
    Real.sqrt_sq (RKHS.powerFunction_nonneg x xBar)]

/-- Nonnegativity of the GP posterior variance $\sigma_{\mathrm{post}}^2(\bar{x}) \ge 0$ when $k$
is positive semidefinite and $K(X, X)$ is positive definite. -/
theorem gpPosteriorVar_nonneg {Ω : Type*} {s : ℕ} {k : Ω → Ω → ℝ}
    (hk : Matrix.PosSemidef k) {x : Fin s → Ω} (hPos : (gpCovMatrix k x).PosDef)
    (xBar : Ω) :
    0 ≤ gpPosteriorVar k x xBar := by
  rw [gpPosteriorVar_eq_powerFunction_sq hk hPos xBar]
  exact sq_nonneg _

/-- Strict positivity of the GP posterior variance $\sigma_{\mathrm{post}}^2(\bar{x}) > 0$ at any
unobserved candidate $\bar{x} \notin \mathrm{range}(\mathbf{x})$ when $k$ is strictly positive
definite and $\mathbf{x}$ is injective. -/
theorem gpPosteriorVar_pos_of_notMem_range {Ω : Type*} {s : ℕ} {k : Ω → Ω → ℝ}
    (hk : Matrix.IsStrictlyPosDefKernel k) {x : Fin s → Ω} (hx : Function.Injective x)
    {xBar : Ω} (hxBar : xBar ∉ Set.range x) :
    0 < gpPosteriorVar k x xBar := by
  have hPos : (gpCovMatrix k x).PosDef := hk.posDef_of_injective hx
  rw [gpPosteriorVar_eq_powerFunction_sq hk.posSemidef hPos xBar]
  have hk_rkhs :
      let : RKHS ℝ hk.posSemidef.KolmogorovSpace Ω ℝ := hk.posSemidef.rkhs
      Matrix.IsStrictlyPosDefKernel
        (fun a b : Ω ↦ RKHS.kernel hk.posSemidef.KolmogorovSpace a b 1) := by
    intro
    simpa only [hk.posSemidef.rkhs_kernel_one] using hk
  let : RKHS ℝ hk.posSemidef.KolmogorovSpace Ω ℝ := hk.posSemidef.rkhs
  exact sq_pos_of_pos
    (RKHS.powerFunction_pos_of_notMem_range hk.posSemidef.KolmogorovSpace hk_rkhs hx hxBar)

/-- Strict positivity of the GP posterior standard deviation $\sigma_{\mathrm{post}}(\bar{x}) > 0$
at any unobserved candidate $\bar{x} \notin \mathrm{range}(\mathbf{x})$ when $k$ is strictly
positive definite and $\mathbf{x}$ is injective. -/
theorem gpPosteriorStd_pos_of_notMem_range {Ω : Type*} {s : ℕ} {k : Ω → Ω → ℝ}
    (hk : Matrix.IsStrictlyPosDefKernel k) {x : Fin s → Ω} (hx : Function.Injective x)
    {xBar : Ω} (hxBar : xBar ∉ Set.range x) :
    0 < gpPosteriorStd k x xBar := by
  rw [gpPosteriorStd_def]
  exact Real.sqrt_pos.mpr (gpPosteriorVar_pos_of_notMem_range hk hx hxBar)

private lemma posDef_gpCovMatrix_of_snoc {Ω : Type*} {s : ℕ} {k : Ω → Ω → ℝ}
    {x : Fin s → Ω} {xNew : Ω} (hPos' : (gpCovMatrix k (Fin.snoc x xNew)).PosDef) :
    (gpCovMatrix k x).PosDef := by
  have hsub := hPos'.submatrix (Fin.castSucc_injective s)
  have heq :
      (gpCovMatrix k (Fin.snoc x xNew)).submatrix Fin.castSucc Fin.castSucc = gpCovMatrix k x := by
    ext i j
    simp
  rwa [heq] at hsub

private lemma powerFunction_snoc_le {Ω : Type*} [NormedAddCommGroup Ω] [InnerProductSpace ℝ Ω]
    [CompleteSpace Ω] {Ξ : Type*} [RKHS ℝ Ω Ξ ℝ] {s : ℕ} (x : Fin s → Ξ) (xNew xBar : Ξ) :
    RKHS.powerFunction Ω (Fin.snoc x xNew) xBar ≤ RKHS.powerFunction Ω x xBar := by
  rw [RKHS.powerFunction_def, RKHS.powerFunction_def]
  refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
  rintro _ ⟨u, rfl⟩
  refine csInf_le ⟨0, ?_⟩ ⟨Fin.snoc u 0, ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact norm_nonneg _
  · simp [Fin.sum_univ_castSucc]

/-- **Monotone variance narrowing under sequential BO updates**: appending a new observation
location `xNew` (`Fin.snoc x xNew`) yields a posterior variance bounded between $0$ and the prior
posterior variance at every point $\bar{x}$, and equal to $0$ at `xNew`. -/
theorem gpPosteriorVar_append_le {Ω : Type*} {s : ℕ} {k : Ω → Ω → ℝ}
    (hk : Matrix.PosSemidef k) {x : Fin s → Ω} {xNew : Ω}
    (hPos' : (gpCovMatrix k (Fin.snoc x xNew)).PosDef) (xBar : Ω) :
    0 ≤ gpPosteriorVar k (Fin.snoc x xNew) xBar ∧
      gpPosteriorVar k (Fin.snoc x xNew) xBar ≤ gpPosteriorVar k x xBar ∧
      gpPosteriorVar k (Fin.snoc x xNew) xNew = 0 := by
  have hPos : (gpCovMatrix k x).PosDef := posDef_gpCovMatrix_of_snoc hPos'
  have h0 : 0 ≤ gpPosteriorVar k (Fin.snoc x xNew) xBar :=
    gpPosteriorVar_nonneg hk hPos' xBar
  have hle : gpPosteriorVar k (Fin.snoc x xNew) xBar ≤ gpPosteriorVar k x xBar := by
    let : RKHS ℝ hk.KolmogorovSpace Ω ℝ := hk.rkhs
    rw [gpPosteriorVar_eq_powerFunction_sq hk hPos' xBar,
      gpPosteriorVar_eq_powerFunction_sq hk hPos xBar]
    exact (sq_le_sq₀ (RKHS.powerFunction_nonneg (Fin.snoc x xNew) xBar)
      (RKHS.powerFunction_nonneg x xBar)).mpr (powerFunction_snoc_le x xNew xBar)
  have hnew : gpPosteriorVar k (Fin.snoc x xNew) xNew = 0 := by
    simpa only [Fin.snoc_last] using gpPosteriorVar_apply_node hPos' (Fin.last s)
  exact ⟨h0, hle, hnew⟩

/-- **Monotone standard-deviation narrowing under sequential BO updates**: appending `xNew`
decreases `gpPosteriorStd` pointwise and collapses it to $0$ at `xNew`. -/
theorem gpPosteriorStd_append_le {Ω : Type*} {s : ℕ} {k : Ω → Ω → ℝ}
    (hk : Matrix.PosSemidef k) {x : Fin s → Ω} {xNew : Ω}
    (hPos' : (gpCovMatrix k (Fin.snoc x xNew)).PosDef) (xBar : Ω) :
    0 ≤ gpPosteriorStd k (Fin.snoc x xNew) xBar ∧
      gpPosteriorStd k (Fin.snoc x xNew) xBar ≤ gpPosteriorStd k x xBar ∧
      gpPosteriorStd k (Fin.snoc x xNew) xNew = 0 := by
  obtain ⟨_, hle, hnew⟩ := gpPosteriorVar_append_le hk hPos' xBar
  exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hle,
    by rw [gpPosteriorStd_def, hnew, Real.sqrt_zero]⟩

/-- Strict positive-definite kernel specialization of `gpPosteriorVar_append_le`: adding an
unobserved node `xNew ∉ Set.range x` to an injective design `x` shrinks the posterior variance
everywhere and collapses it to $0$ at `xNew`. -/
theorem gpPosteriorVar_append_le_of_isStrictlyPosDefKernel {Ω : Type*} {s : ℕ} {k : Ω → Ω → ℝ}
    (hk : Matrix.IsStrictlyPosDefKernel k) {x : Fin s → Ω} (hx : Function.Injective x)
    {xNew : Ω} (hxNew : xNew ∉ Set.range x) (xBar : Ω) :
    0 ≤ gpPosteriorVar k (Fin.snoc x xNew) xBar ∧
      gpPosteriorVar k (Fin.snoc x xNew) xBar ≤ gpPosteriorVar k x xBar ∧
      gpPosteriorVar k (Fin.snoc x xNew) xNew = 0 := by
  have hx' : Function.Injective (Fin.snoc x xNew) := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast j => exact (hxNew ⟨j, by simpa using hab.symm⟩).elim
    | cast i =>
      induction b using Fin.lastCases with
      | last => exact (hxNew ⟨i, by simpa using hab⟩).elim
      | cast j => exact congrArg Fin.castSucc (hx (by simpa using hab))
  exact gpPosteriorVar_append_le hk.posSemidef (hk.posDef_of_injective hx') xBar

end PowerFunctionAndNarrowing

/-! ### 3. Expected Improvement Integral and Closed Forms -/

section ExpectedImprovement

/-- Closed-form maximization Expected Improvement acquisition function
$\mathrm{EI}_{\max}(g_{\mathrm{best}}, \mu, \sigma) =
(\mu - g_{\mathrm{best}}) \Phi(Z) + \sigma \phi(Z)$ for $\sigma > 0$, where
$Z = (\mu - g_{\mathrm{best}}) / \sigma$, and $0$ otherwise. -/
noncomputable def expectedImprovementMax (gBest μ σ : ℝ) : ℝ :=
  if 0 < σ then
    (μ - gBest) * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((μ - gBest) / σ) +
      σ * ProbabilityTheory.gaussianPDFReal 0 1 ((μ - gBest) / σ)
  else
    0

/-- Unfolding equation for `expectedImprovementMax`. -/
theorem expectedImprovementMax_def (gBest μ σ : ℝ) :
    expectedImprovementMax gBest μ σ =
      if 0 < σ then
        (μ - gBest) * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          ((μ - gBest) / σ) +
        σ * ProbabilityTheory.gaussianPDFReal 0 1 ((μ - gBest) / σ)
      else
        0 := rfl

/-- Evaluation equation for `expectedImprovementMax`. -/
@[simp, grind =]
theorem expectedImprovementMax_apply (gBest μ σ : ℝ) :
    expectedImprovementMax gBest μ σ =
      if 0 < σ then
        (μ - gBest) * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          ((μ - gBest) / σ) +
        σ * ProbabilityTheory.gaussianPDFReal 0 1 ((μ - gBest) / σ)
      else
        0 := rfl

/-- Closed-form Expected Improvement with exploration-exploitation trade-off parameter $\xi$:
$\mathrm{EI}_{\xi}(g_{\mathrm{best}}, \mu, \sigma, \xi) =
\mathrm{EI}_{\max}(g_{\mathrm{best}} + \xi, \mu, \sigma)$. -/
noncomputable def expectedImprovementTradeOff (gBest μ σ ξ : ℝ) : ℝ :=
  expectedImprovementMax (gBest + ξ) μ σ

/-- Unfolding equation for `expectedImprovementTradeOff`. -/
theorem expectedImprovementTradeOff_def (gBest μ σ ξ : ℝ) :
    expectedImprovementTradeOff gBest μ σ ξ = expectedImprovementMax (gBest + ξ) μ σ := rfl

/-- Evaluation equation for `expectedImprovementTradeOff`. -/
@[simp, grind =]
theorem expectedImprovementTradeOff_apply (gBest μ σ ξ : ℝ) :
    expectedImprovementTradeOff gBest μ σ ξ = expectedImprovementMax (gBest + ξ) μ σ := rfl

/-- At trade-off parameter $\xi = 0$, `expectedImprovementTradeOff` reduces to
`expectedImprovementMax`. -/
theorem expectedImprovementTradeOff_zero_xi (gBest μ σ : ℝ) :
    expectedImprovementTradeOff gBest μ σ 0 = expectedImprovementMax gBest μ σ := by
  rw [expectedImprovementTradeOff_def, add_zero]

/-- Bridge between `expectedImprovementMax` and `ProbabilityTheory.expectedImprovement` via sign
reversal when $\sigma > 0$ or $\mu \le g_{\mathrm{best}}$. -/
theorem expectedImprovementMax_eq_expectedImprovement (gBest μ σ : ℝ)
    (h : 0 < σ ∨ μ ≤ gBest) :
    expectedImprovementMax gBest μ σ =
      ProbabilityTheory.expectedImprovement (-gBest) (-μ) σ := by
  by_cases hσ : 0 < σ
  · rw [expectedImprovementMax_def, ProbabilityTheory.expectedImprovement_of_pos hσ,
      ProbabilityTheory.standardizedImprovement_def]
    split_ifs
    ring_nf
  · have hμ : μ ≤ gBest := h.resolve_left hσ
    rw [expectedImprovementMax_def,
      ProbabilityTheory.expectedImprovement_of_nonpos (not_lt.mp hσ)]
    split_ifs
    exact (max_eq_right (by linarith)).symm

/-- Bridge between `expectedImprovementTradeOff` and `ProbabilityTheory.expectedImprovement` when
$\sigma > 0$ or $\mu \le g_{\mathrm{best}} + \xi$. -/
theorem expectedImprovementTradeOff_eq_expectedImprovement (gBest μ σ ξ : ℝ)
    (h : 0 < σ ∨ μ ≤ gBest + ξ) :
    expectedImprovementTradeOff gBest μ σ ξ =
      ProbabilityTheory.expectedImprovement (-(gBest + ξ)) (-μ) σ :=
  expectedImprovementMax_eq_expectedImprovement (gBest + ξ) μ σ h

private lemma gaussianPDFReal_neg_neg (μ : ℝ) (v : ℝ≥0) (t : ℝ) :
    ProbabilityTheory.gaussianPDFReal (-μ) v (-t) = ProbabilityTheory.gaussianPDFReal μ v t := by
  simp only [ProbabilityTheory.gaussianPDFReal_def]
  congr 2
  ring

/-- **Exact Gaussian tail integral identity** for `expectedImprovementMax`: for $\sigma > 0$,
$\mathrm{EI}_{\max}(g_{\mathrm{best}}, \mu, \sigma) =
\int_{(g_{\mathrm{best}}, \infty)}
(t - g_{\mathrm{best}})\, \phi_{\sigma^2}(t - \mu)\,\mathrm{d}t$. -/
theorem expectedImprovementMax_eq_setIntegral_Ioi (gBest μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    expectedImprovementMax gBest μ σ =
      ∫ t in Set.Ioi gBest,
        (t - gBest) * ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal (σ ^ 2)) t := by
  rw [expectedImprovementMax_eq_expectedImprovement gBest μ σ (Or.inl hσ),
    ProbabilityTheory.expectedImprovement_eq_setIntegral_gaussianPDFReal (-gBest) (-μ) hσ,
    ← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioi,
    ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rcases lt_trichotomy gBest t with hgt | rfl | hlt
  · have ht_Ioi : t ∈ Set.Ioi gBest := hgt
    have hnt_Iic : -t ∈ Set.Iic (-gBest) := neg_le_neg hgt.le
    rw [indicator_of_mem hnt_Iic, indicator_of_mem ht_Ioi, gaussianPDFReal_neg_neg]
    ring
  · have ht_not_Ioi : gBest ∉ Set.Ioi gBest := lt_irrefl gBest
    have hnt_Iic : -gBest ∈ Set.Iic (-gBest) := le_rfl
    rw [indicator_of_mem hnt_Iic, indicator_of_notMem ht_not_Ioi]
    ring
  · have ht_not_Ioi : t ∉ Set.Ioi gBest := not_lt.mpr hlt.le
    have hnt_not_Iic : -t ∉ Set.Iic (-gBest) := by
      simp only [mem_Iic, neg_le_neg_iff]
      exact not_le.mpr hlt
    rw [indicator_of_notMem hnt_not_Iic, indicator_of_notMem ht_not_Ioi]

/-- **Exact Gaussian tail integral identity** for `expectedImprovementTradeOff`: for $\sigma > 0$,
$\mathrm{EI}_{\xi}(g_{\mathrm{best}}, \mu, \sigma, \xi) =
\int_{(g_{\mathrm{best}} + \xi, \infty)}
(t - g_{\mathrm{best}} - \xi)\, \phi_{\sigma^2}(t - \mu)\,\mathrm{d}t$. -/
theorem expectedImprovementTradeOff_eq_setIntegral_Ioi (gBest μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (ξ : ℝ) :
    expectedImprovementTradeOff gBest μ σ ξ =
      ∫ t in Set.Ioi (gBest + ξ),
        (t - (gBest + ξ)) * ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal (σ ^ 2)) t :=
  expectedImprovementMax_eq_setIntegral_Ioi (gBest + ξ) μ hσ

/-- Unconditional nonnegativity of `expectedImprovementTradeOff`. -/
theorem expectedImprovementTradeOff_nonneg (gBest μ σ ξ : ℝ) :
    0 ≤ expectedImprovementTradeOff gBest μ σ ξ := by
  by_cases hσ : 0 < σ
  · rw [expectedImprovementTradeOff_eq_expectedImprovement gBest μ σ ξ (Or.inl hσ)]
    exact ProbabilityTheory.expectedImprovement_nonneg _ _ _
  · rw [expectedImprovementTradeOff_def, expectedImprovementMax_def]
    split_ifs
    exact le_rfl

/-- Strict positivity of `expectedImprovementTradeOff` whenever $\sigma > 0$. -/
theorem expectedImprovementTradeOff_pos (gBest μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) :
    0 < expectedImprovementTradeOff gBest μ σ ξ := by
  rw [expectedImprovementTradeOff_eq_expectedImprovement gBest μ σ ξ (Or.inl hσ)]
  exact ProbabilityTheory.expectedImprovement_pos _ _ hσ

/-- Right-continuity of `expectedImprovementTradeOff` as $\sigma \to 0^+$ when
$\mu \le g_{\mathrm{best}} + \xi$. -/
theorem tendsto_expectedImprovementTradeOff_nhdsWithin_zero (gBest μ ξ : ℝ)
    (hμ : μ ≤ gBest + ξ) :
    Filter.Tendsto (fun σ ↦ expectedImprovementTradeOff gBest μ σ ξ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hlim :
      Filter.Tendsto (fun σ : ℝ ↦ σ * (Real.sqrt (2 * Real.pi))⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : Continuous (fun σ : ℝ ↦ σ * (Real.sqrt (2 * Real.pi))⁻¹) := by fun_prop
    simpa using (hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  refine squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall fun σ ↦ expectedImprovementTradeOff_nonneg gBest μ σ ξ
  · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    rw [expectedImprovementTradeOff_def, expectedImprovementMax_def]
    split_ifs
    set z : ℝ := (μ - (gBest + ξ)) / σ
    have hterm1 :
        (μ - (gBest + ξ)) *
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (cdf_gaussianReal_pos 0 one_ne_zero z).le
    have hpdf : ProbabilityTheory.gaussianPDFReal 0 1 z ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [gaussianPDFReal_zero_one]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    have hterm2 : σ * ProbabilityTheory.gaussianPDFReal 0 1 z ≤ σ * (Real.sqrt (2 * Real.pi))⁻¹ :=
      mul_le_mul_of_nonneg_left hpdf hσ.le
    linarith

/-- Right-continuity within $[0, \infty)$ of `expectedImprovementTradeOff` at $\sigma = 0$ when
$\mu \le g_{\mathrm{best}} + \xi$. -/
theorem continuousWithinAt_expectedImprovementTradeOff_zero (gBest μ ξ : ℝ)
    (hμ : μ ≤ gBest + ξ) :
    ContinuousWithinAt (fun σ ↦ expectedImprovementTradeOff gBest μ σ ξ) (Set.Ici 0) 0 := by
  rw [ContinuousWithinAt, show expectedImprovementTradeOff gBest μ 0 ξ = 0 by simp,
    ← Set.insert_Ioi, nhdsWithin_insert, tendsto_sup]
  exact ⟨by simpa using tendsto_pure_nhds (fun σ ↦ expectedImprovementTradeOff gBest μ σ ξ) 0,
    tendsto_expectedImprovementTradeOff_nhdsWithin_zero gBest μ ξ hμ⟩

/-- Monotonicity of `expectedImprovementTradeOff` with respect to the posterior mean $\mu$. -/
theorem expectedImprovementTradeOff_mono_mean (gBest σ ξ : ℝ) :
    Monotone (fun μ ↦ expectedImprovementTradeOff gBest μ σ ξ) := by
  intro μ₁ μ₂ hμ
  dsimp only
  by_cases hσ : 0 < σ
  · rw [expectedImprovementTradeOff_eq_expectedImprovement gBest μ₁ σ ξ (Or.inl hσ),
      expectedImprovementTradeOff_eq_expectedImprovement gBest μ₂ σ ξ (Or.inl hσ)]
    exact ProbabilityTheory.expectedImprovement_anti_mean (-(gBest + ξ)) σ (neg_le_neg hμ)
  · simp [hσ]

/-- Antitonicity of `expectedImprovementTradeOff` with respect to the incumbent maximum
$g_{\mathrm{best}}$. -/
theorem expectedImprovementTradeOff_anti_gBest (μ σ ξ : ℝ) :
    Antitone (fun gBest ↦ expectedImprovementTradeOff gBest μ σ ξ) := by
  intro g₁ g₂ hg
  dsimp only
  by_cases hσ : 0 < σ
  · rw [expectedImprovementTradeOff_eq_expectedImprovement g₁ μ σ ξ (Or.inl hσ),
      expectedImprovementTradeOff_eq_expectedImprovement g₂ μ σ ξ (Or.inl hσ)]
    exact ProbabilityTheory.expectedImprovement_mono_yTarget (-μ) σ (neg_le_neg (by linarith))
  · simp [hσ]

/-- Antitonicity of `expectedImprovementTradeOff` with respect to the trade-off parameter $\xi$. -/
theorem expectedImprovementTradeOff_anti_xi (gBest μ σ : ℝ) :
    Antitone (fun ξ ↦ expectedImprovementTradeOff gBest μ σ ξ) := by
  intro ξ₁ ξ₂ hξ
  dsimp only
  by_cases hσ : 0 < σ
  · rw [expectedImprovementTradeOff_eq_expectedImprovement gBest μ σ ξ₁ (Or.inl hσ),
      expectedImprovementTradeOff_eq_expectedImprovement gBest μ σ ξ₂ (Or.inl hσ)]
    exact ProbabilityTheory.expectedImprovement_mono_yTarget (-μ) σ (neg_le_neg (by linarith))
  · simp [hσ]

/-- Strict monotonicity of `expectedImprovementTradeOff` with respect to the posterior standard
deviation $\sigma$ on $[0, \infty)$. -/
theorem strictMonoOn_expectedImprovementTradeOff_stdDev (gBest μ ξ : ℝ) :
    StrictMonoOn (fun σ ↦ expectedImprovementTradeOff gBest μ σ ξ) (Set.Ici 0) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hlt
  dsimp only
  have hσ₁_nn : 0 ≤ σ₁ := hσ₁
  have hσ₂_pos : 0 < σ₂ := hσ₁_nn.trans_lt hlt
  rcases eq_or_lt_of_le hσ₁_nn with rfl | hσ₁_pos
  · have hzero : expectedImprovementTradeOff gBest μ 0 ξ = 0 := by
      simp
    rw [hzero]
    exact expectedImprovementTradeOff_pos gBest μ hσ₂_pos ξ
  · rw [expectedImprovementTradeOff_eq_expectedImprovement gBest μ σ₁ ξ (Or.inl hσ₁_pos),
      expectedImprovementTradeOff_eq_expectedImprovement gBest μ σ₂ ξ (Or.inl hσ₂_pos)]
    exact ProbabilityTheory.strictMonoOn_expectedImprovement_stdDev (-(gBest + ξ)) (-μ)
      hσ₁ hσ₂ hlt

/-- Monotonicity of `expectedImprovementTradeOff` with respect to the posterior standard deviation
$\sigma$ on $[0, \infty)$. -/
theorem monotoneOn_expectedImprovementTradeOff_stdDev (gBest μ ξ : ℝ) :
    MonotoneOn (fun σ ↦ expectedImprovementTradeOff gBest μ σ ξ) (Set.Ici 0) :=
  (strictMonoOn_expectedImprovementTradeOff_stdDev gBest μ ξ).monotoneOn

end ExpectedImprovement

/-! ### 4. Compiled-Source Erratum Witness and Nontrivial Benchmark -/

section ErratumAndBenchmark

/-- Literal conditional Gaussian mean with the addition operator omitted, producing
multiplication $\mu(\bar{x}) K(X, \bar{x})^{\intercal} K(X, X)^{-1}
(\boldsymbol{g} - \mu(\mathbf{x}))$. -/
noncomputable def printedLiteralGPPosteriorMean {Ω : Type*} {s : ℕ} (μ : Ω → ℝ)
    (k : Ω → Ω → ℝ) (x : Fin s → Ω) (g : Fin s → ℝ) (xBar : Ω) : ℝ :=
  μ xBar * dotProduct (gpCrossCov k x xBar) ((gpCovMatrix k x)⁻¹ *ᵥ fun i ↦ g i - μ (x i))

/-- Unfolding equation for `printedLiteralGPPosteriorMean`. -/
theorem printedLiteralGPPosteriorMean_def {Ω : Type*} {s : ℕ} (μ : Ω → ℝ)
    (k : Ω → Ω → ℝ) (x : Fin s → Ω) (g : Fin s → ℝ) (xBar : Ω) :
    printedLiteralGPPosteriorMean μ k x g xBar =
      μ xBar * dotProduct (gpCrossCov k x xBar) ((gpCovMatrix k x)⁻¹ *ᵥ fun i ↦ g i - μ (x i)) :=
  rfl

/-- Evaluation equation for `printedLiteralGPPosteriorMean`. -/
@[simp, grind =]
theorem printedLiteralGPPosteriorMean_apply {Ω : Type*} {s : ℕ} (μ : Ω → ℝ)
    (k : Ω → Ω → ℝ) (x : Fin s → Ω) (g : Fin s → ℝ) (xBar : Ω) :
    printedLiteralGPPosteriorMean μ k x g xBar =
      μ xBar * dotProduct (gpCrossCov k x xBar) ((gpCovMatrix k x)⁻¹ *ᵥ fun i ↦ g i - μ (x i)) :=
  rfl

private lemma isStrictlyPosDefKernel_unitGaussian :
    Matrix.IsStrictlyPosDefKernel (fun x z : ℝ ↦ Real.exp (-(x - z) ^ 2)) := by
  have heq : (fun x z : ℝ ↦ Real.exp (-(x - z) ^ 2)) =
      RadialBasis.gaussianKernel (E := ℝ) 1 := by
    ext x z
    simp [RadialBasis.gaussianKernel_def]
  rw [heq]
  exact RadialBasis.isStrictlyPosDefKernel_gaussianKernel (V := ℝ) one_pos

/-- **Counterexample to the literal multiplicative conditional mean**: for the Gaussian radial
kernel $k(x, z) = \exp(-(x - z)^2)$ (`Matrix.IsStrictlyPosDefKernel`), zero prior mean
$\mu \equiv 0$, single observation $x_0 = 0, g_0 = 1$, and test point $\bar{x} = 0$, the printed
product evaluates to $0 \ne 1 = g_0$, whereas the repaired posterior mean `gpPosteriorMean`
interpolates $g_0 = 1$. -/
theorem erratum_gp_posterior_mean_missing_plus :
    let k : ℝ → ℝ → ℝ := fun x z ↦ Real.exp (-(x - z) ^ 2)
    let μ : ℝ → ℝ := fun _ ↦ 0
    let x : Fin 1 → ℝ := fun _ ↦ 0
    let g : Fin 1 → ℝ := fun _ ↦ 1
    let xBar : ℝ := 0
    Matrix.IsStrictlyPosDefKernel k ∧
      (gpCovMatrix k x).PosDef ∧
      printedLiteralGPPosteriorMean μ k x g xBar = 0 ∧
      printedLiteralGPPosteriorMean μ k x g xBar ≠ g 0 ∧
      gpPosteriorMean μ k x g xBar = 1 ∧
      gpPosteriorMean μ k x g xBar = g 0 := by
  intro k μ x g xBar
  have hk : Matrix.IsStrictlyPosDefKernel k := isStrictlyPosDefKernel_unitGaussian
  have hPos : (gpCovMatrix k x).PosDef :=
    hk.posDef_of_injective fun i j _ ↦ Subsingleton.elim i j
  have hlit : printedLiteralGPPosteriorMean μ k x g xBar = 0 := by
    simp [printedLiteralGPPosteriorMean_apply, μ]
  have hrep : gpPosteriorMean μ k x g xBar = g 0 :=
    gpPosteriorMean_apply_node hPos g 0
  have hrep1 : gpPosteriorMean μ k x g xBar = 1 := hrep
  refine ⟨hk, hPos, hlit, ?_, hrep1, hrep⟩
  rw [hlit]
  exact zero_ne_one

/-- **Non-degenerate two-node Gaussian Process and Bayesian Optimization witness**: on $\mathbb{R}$
with the Gaussian kernel $k(x, z) = \exp(-(x - z)^2)$, distinct nodes $\mathbf{x} = (0, 1)$,
observations $\mathbf{g} = (1, 2)$, and candidate $\bar{x} = 1/2$, the covariance matrix is
positive definite, `gpPosteriorMean` interpolates $\mathbf{g}$, `gpPosteriorVar` vanishes at both
observed nodes and is strictly positive at $1/2$, appending $1/2$ strictly narrows the posterior
variance at $1/2$ to $0$, and `expectedImprovementTradeOff` is strictly positive for $\xi = 0.01$.
-/
theorem exists_nontrivial_gp_bo_witness :
    let k : ℝ → ℝ → ℝ := fun x z ↦ Real.exp (-(x - z) ^ 2)
    let μ : ℝ → ℝ := fun _ ↦ 0
    let x : Fin 2 → ℝ := ![0, 1]
    let g : Fin 2 → ℝ := ![1, 2]
    let xNew : ℝ := 1 / 2
    (gpCovMatrix k x).PosDef ∧
      gpPosteriorMean μ k x g (x 0) = 1 ∧
      gpPosteriorMean μ k x g (x 1) = 2 ∧
      gpPosteriorVar k x (x 0) = 0 ∧
      0 < gpPosteriorVar k x xNew ∧
      gpPosteriorVar k (Fin.snoc x xNew) xNew < gpPosteriorVar k x xNew ∧
      gpPosteriorVar k (Fin.snoc x xNew) (1 / 4) ≤ gpPosteriorVar k x (1 / 4) ∧
      0 < expectedImprovementTradeOff 2 (gpPosteriorMean μ k x g xNew)
        (gpPosteriorStd k x xNew) (1 / 100) := by
  intro k μ x g xNew
  have hk : Matrix.IsStrictlyPosDefKernel k := isStrictlyPosDefKernel_unitGaussian
  have hx : Function.Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [x]
  have hxNew : xNew ∉ Set.range x := by
    rintro ⟨i, hi⟩
    fin_cases i <;> simp [x, xNew] at hi
  have hPos : (gpCovMatrix k x).PosDef := hk.posDef_of_injective hx
  have hvar_pos : 0 < gpPosteriorVar k x xNew :=
    gpPosteriorVar_pos_of_notMem_range hk hx hxNew
  have hstd_pos : 0 < gpPosteriorStd k x xNew :=
    gpPosteriorStd_pos_of_notMem_range hk hx hxNew
  obtain ⟨_, hle, hnew⟩ :=
    gpPosteriorVar_append_le_of_isStrictlyPosDefKernel hk hx hxNew (1 / 4)
  refine ⟨hPos, gpPosteriorMean_apply_node hPos g 0, gpPosteriorMean_apply_node hPos g 1,
    gpPosteriorVar_apply_node hPos 0, hvar_pos, ?_, hle,
    expectedImprovementTradeOff_pos 2 _ hstd_pos (1 / 100)⟩
  rw [hnew]
  exact hvar_pos

end ErratumAndBenchmark

end Papers.arxiv_2311_04311

end
