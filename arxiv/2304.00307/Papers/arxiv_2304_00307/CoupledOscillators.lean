/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Colangeli, M. H. Duong, A. Muntean,
   "Model reduction of Brownian oscillators: quantification of errors and long-time behaviour",
   arXiv:2304.00307, https://arxiv.org/abs/2304.00307, DOI:
   https://doi.org/10.1088/1751-8121/ace948. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeck
public import Papers.arxiv_2304_00307.LinearFokkerPlanck
public import Papers.arxiv_2304_00307.LinearFokkerPlanckPDE
public import Papers.arxiv_2304_00307.MatrixExpTwo
public import Papers.arxiv_2304_00307.WassersteinGaussian

import PaperLib.Analysis.ODE.RouthHurwitz
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Kernel.Moment

/-!
# Model Reduction of Two Coupled Overdamped Brownian Oscillators

Formalization of Section 4 of Colangeli, Duong, and Muntean (*Model reduction of Brownian
oscillators: quantification of errors and long-time behaviour*, `arXiv:2304.00307`,
`error.tex`):

1. **Deterministic coupled oscillator system, eigenvalues, and invariance equation**:
   drift/diffusion matrices `coupledDriftMatrix` (`\eqref{eq: Q}`) and `coupledDiffMatrix`
   (`\eqref{eq: D}`), characteristic polynomial and eigenvalues `coupledLambdaPlus` and
   `coupledLambdaMinus` (`\eqref{eq: lambda}`), Hurwitz stability, slaving closure derivatives
   (`macroSlavingDeriv`, `microSlavingDeriv`), sign-erratum counterexamples, and repaired roots
   `coupledAlphaPlus` and `coupledAlphaMinus` with small-`k` selection.
2. **Identical symmetric oscillators (`a = d < 0`, `σ₁ = σ₂ = 1`, `k > 0`)**:
   controllability, transient covariance positive definiteness, classical 2D Fokker–Planck PDE
   verification (`\eqref{eq: PDE}`), exact matrix exponential, mean (`symCoupledMean₁`,
   `symCoupledMean₂`), covariance (`symCoupledVar₁₁`, `symCoupledCov₁₂`), asymptotic variance
   `symCoupledInfVar₁₁`, first-coordinate marginal `symCoupledMarginalLaw`, reduced OU kernel
   `reducedCoupledOUKernel` with invariant measure `symCoupledEquilibriumMeasure`, and exact `W₂²`.
3. **Theorem 4.1 `(i)`–`(iii)` and random initial data extensions**:
   uniform-in-`k > 0` bound `theorem_4_1_i_uniform` with `theorem_4_1_i`, common exponential
   equilibrium convergence `theorem_4_1_ii`, exponential closeness `theorem_4_1_iii`, and
   random-initial-data extensions `theorem_4_1_random_i_uniform`, `theorem_4_1_random_ii`, and
   `theorem_4_1_random_iii` for arbitrary finite-second-moment joint initial laws on `ℝ × ℝ`.

## Main declarations

- `Papers.arxiv_2304_00307.coupledDriftMatrix`,
  `Papers.arxiv_2304_00307.coupledDriftMatrix_def`,
  `Papers.arxiv_2304_00307.coupledDiffMatrix`, `Papers.arxiv_2304_00307.coupledDiffMatrix_def`,
  `Papers.arxiv_2304_00307.coupledLambdaPlus`, `Papers.arxiv_2304_00307.coupledLambdaPlus_def`,
  `Papers.arxiv_2304_00307.coupledLambdaMinus`,
  `Papers.arxiv_2304_00307.coupledLambdaMinus_def`,
  `Papers.arxiv_2304_00307.coupledDriftMatrix_charpoly`,
  `Papers.arxiv_2304_00307.isRoot_coupledLambdaPlus`,
  `Papers.arxiv_2304_00307.isRoot_coupledLambdaMinus`,
  `Papers.arxiv_2304_00307.coupledLambdaMinus_lt_coupledLambdaPlus`,
  `Papers.arxiv_2304_00307.coupledLambdaPlus_neg`,
  `Papers.arxiv_2304_00307.isHurwitzStable_coupledDriftMatrix`,
  `Papers.arxiv_2304_00307.coupledLambdaPlus_sub_coupledLambdaMinus`,
  `Papers.arxiv_2304_00307.macroSlavingDeriv`, `Papers.arxiv_2304_00307.macroSlavingDeriv_def`,
  `Papers.arxiv_2304_00307.microSlavingDeriv`, `Papers.arxiv_2304_00307.microSlavingDeriv_def`,
  `Papers.arxiv_2304_00307.macroSlavingDeriv_eq_microSlavingDeriv_iff`,
  `Papers.arxiv_2304_00307.not_paper_invariance_eq_sign`,
  `Papers.arxiv_2304_00307.not_paper_alpha_plus_disc_sign`,
  `Papers.arxiv_2304_00307.coupledAlphaPlus`, `Papers.arxiv_2304_00307.coupledAlphaPlus_def`,
  `Papers.arxiv_2304_00307.coupledAlphaMinus`, `Papers.arxiv_2304_00307.coupledAlphaMinus_def`,
  `Papers.arxiv_2304_00307.coupledAlphaPlus_solves_invariance`,
  `Papers.arxiv_2304_00307.coupledAlphaMinus_solves_invariance`,
  `Papers.arxiv_2304_00307.drift_add_mul_coupledAlphaPlus`,
  `Papers.arxiv_2304_00307.drift_add_mul_coupledAlphaMinus`,
  `Papers.arxiv_2304_00307.tendsto_mul_coupledAlphaPlus_nhdsWithin_zero`,
  `Papers.arxiv_2304_00307.tendsto_reducedDrift_coupledAlphaPlus_nhdsWithin_zero`.
- `Papers.arxiv_2304_00307.symCoupledDriftMatrix`,
  `Papers.arxiv_2304_00307.symCoupledDriftMatrix_def`,
  `Papers.arxiv_2304_00307.isHurwitzStable_symCoupledDriftMatrix`,
  `Papers.arxiv_2304_00307.isControllable_symCoupled`,
  `Papers.arxiv_2304_00307.posDef_linearDiffusionCov_symCoupled`,
  `Papers.arxiv_2304_00307.linearDiffusionDensity_solves_fokkerPlanck_symCoupled`,
  `Papers.arxiv_2304_00307.exp_smul_symCoupledDriftMatrix`,
  `Papers.arxiv_2304_00307.symCoupledMean₁`,
  `Papers.arxiv_2304_00307.symCoupledMean₁_def`, `Papers.arxiv_2304_00307.symCoupledMean₂`,
  `Papers.arxiv_2304_00307.symCoupledMean₂_def`,
  `Papers.arxiv_2304_00307.linearDiffusionMean_symCoupled`,
  `Papers.arxiv_2304_00307.symCoupledVar₁₁`, `Papers.arxiv_2304_00307.symCoupledVar₁₁_def`,
  `Papers.arxiv_2304_00307.symCoupledCov₁₂`, `Papers.arxiv_2304_00307.symCoupledCov₁₂_def`,
  `Papers.arxiv_2304_00307.linearDiffusionCov_symCoupled`,
  `Papers.arxiv_2304_00307.symCoupledVar₁₁_nonneg`,
  `Papers.arxiv_2304_00307.symCoupledInfVar₁₁`,
  `Papers.arxiv_2304_00307.symCoupledInfVar₁₁_def`,
  `Papers.arxiv_2304_00307.symCoupledReducedDiff`,
  `Papers.arxiv_2304_00307.symCoupledReducedDiff_def`,
  `Papers.arxiv_2304_00307.symCoupledMarginalLaw`,
  `Papers.arxiv_2304_00307.symCoupledMarginalLaw_def`,
  `Papers.arxiv_2304_00307.symCoupledMarginalLaw_eq_gaussianReal`,
  `Papers.arxiv_2304_00307.reducedCoupledOUKernel`,
  `Papers.arxiv_2304_00307.reducedCoupledOUKernel_def`,
  `Papers.arxiv_2304_00307.reducedCoupledOUKernel_eq_gaussianReal`,
  `Papers.arxiv_2304_00307.symCoupledEquilibriumMeasure`,
  `Papers.arxiv_2304_00307.symCoupledEquilibriumMeasure_def`,
  `Papers.arxiv_2304_00307.invariant_reducedCoupledOUKernel`,
  `Papers.arxiv_2304_00307.wassersteinEDist_sq_symCoupled`.
- `Papers.arxiv_2304_00307.theorem_4_1_i_uniform`, `Papers.arxiv_2304_00307.theorem_4_1_i`,
  `Papers.arxiv_2304_00307.theorem_4_1_ii`, `Papers.arxiv_2304_00307.theorem_4_1_iii`,
  `Papers.arxiv_2304_00307.symCoupledMarginalKernel`,
  `Papers.arxiv_2304_00307.symCoupledMarginalKernel_def`,
  `Papers.arxiv_2304_00307.reducedCoupledProdKernel`,
  `Papers.arxiv_2304_00307.reducedCoupledProdKernel_def`,
  `Papers.arxiv_2304_00307.hasFiniteMoment_two_symCoupledMarginalKernel_comp`,
  `Papers.arxiv_2304_00307.hasFiniteMoment_two_reducedCoupledProdKernel_comp`,
  `Papers.arxiv_2304_00307.theorem_4_1_random_i_uniform`,
  `Papers.arxiv_2304_00307.theorem_4_1_random_ii`,
  `Papers.arxiv_2304_00307.theorem_4_1_random_iii`.

## Source correspondence

- `error.tex`:
  - Coupled system (`\eqref{eq: coupled oscillator}`, `\eqref{eq: Q}`, `\eqref{eq: lambda}`):
    `coupledDriftMatrix`, `coupledLambdaPlus`, `coupledLambdaMinus`,
    `coupledDriftMatrix_charpoly`, `isRoot_coupledLambdaPlus`, `isRoot_coupledLambdaMinus`,
    `coupledLambdaPlus_neg`, `isHurwitzStable_coupledDriftMatrix`.
  - Invariance equation (`\eqref{eq: Invariance equation}`, `\eqref{eq: reduced dynamics}`):
    `macroSlavingDeriv`, `microSlavingDeriv`, `macroSlavingDeriv_eq_microSlavingDeriv_iff`,
    `not_paper_invariance_eq_sign`, `not_paper_alpha_plus_disc_sign`,
    `coupledAlphaPlus`, `coupledAlphaMinus`, `coupledAlphaPlus_solves_invariance`,
    `drift_add_mul_coupledAlphaPlus`, `tendsto_reducedDrift_coupledAlphaPlus_nhdsWithin_zero`.
  - Noise incorporation, PDE, and Theorem 4.1 (`\eqref{eq: D}`, `\eqref{redeq}`, `\eqref{redeq2}`,
    `\eqref{eq: PDE}`): `coupledDiffMatrix`, `symCoupledDriftMatrix`,
    `isControllable_symCoupled`, `posDef_linearDiffusionCov_symCoupled`,
    `linearDiffusionDensity_solves_fokkerPlanck_symCoupled`, `exp_smul_symCoupledDriftMatrix`,
    `linearDiffusionMean_symCoupled`, `linearDiffusionCov_symCoupled`,
    `symCoupledMarginalLaw_eq_gaussianReal`, `reducedCoupledOUKernel_eq_gaussianReal`,
    `invariant_reducedCoupledOUKernel`, `wassersteinEDist_sq_symCoupled`,
    `theorem_4_1_i_uniform`, `theorem_4_1_i`, `theorem_4_1_ii`, `theorem_4_1_iii`,
    `theorem_4_1_random_i_uniform`, `theorem_4_1_random_ii`, `theorem_4_1_random_iii`.

## Formalization Notes

In `error.tex` (`arXiv:2304.00307`, Section 4):
1. **Invariance equation constant-term sign (`\eqref{eq: Invariance equation}`, line 553)**:
   prints `k α² + (a - d) α + k = 0` instead of `k α² + (a - d) α - k = 0`
   (`macroSlavingDeriv_eq_microSlavingDeriv_iff`, refuted in `not_paper_invariance_eq_sign`).
2. **Discriminant sign in selected `\hat{\alpha}` (line 593)**:
   prints `\sqrt{(a - d)² - 4 k²}` instead of `\sqrt{(a - d)² + 4 k²}`, which lacks a real
   square root at `a = d = -1, k = 1` (`not_paper_alpha_plus_disc_sign`).
3. **Reduced SDE noise coefficient (line 620 vs. line 707)**:
   writes `d\hat{x} = \lambda_+ \hat{x}\,dt + \hat{D}\,dW_t` with
   `\hat{D} = -\lambda_+ \overline{\Sigma}_{11}`, whereas the variance
   `\overline{\Sigma}_{11}(1 - e^{2\lambda_+ t})` corresponds to SDE volatility `\sqrt{2\hat{D}}`.
4. **Uniform-in-`k` `O(k)` bound and proof labeling (lines 645–649, 717–798)**:
   Theorem 4.1 `(i)` holds uniformly for all `k > 0` (`theorem_4_1_i_uniform`), not only bounded
   `k`; the proof labels items `(i)`, `(iii)`, `(iv)` instead of `(i)`, `(ii)`, `(iii)`, writes
   `\hat{\rho}_1(t)^2` for `\hat{\mu}_1(t)^2` on lines 780–781, and the random-initial-data
   remark (line 798) extends to arbitrary finite-second-moment joint laws on `ℝ × ℝ`.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Polynomial ProbabilityTheory Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2304_00307

/-! ### 1. Deterministic Coupled System, Eigenvalues, and Invariance Equation -/

section DeterministicAndInvariance

/-- Drift matrix `\mathbf{Q}(k)` (`\eqref{eq: Q}`) of the two coupled overdamped oscillators. -/
def coupledDriftMatrix (a d k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  twoByTwo (a - k) k k (d - k)

/-- Definitional expansion of `coupledDriftMatrix`. -/
theorem coupledDriftMatrix_def (a d k : ℝ) :
    coupledDriftMatrix a d k = twoByTwo (a - k) k k (d - k) := rfl

/-- Entrywise evaluation of `coupledDriftMatrix`. -/
@[simp, grind =]
theorem coupledDriftMatrix_apply (a d k : ℝ) (i j : Fin 2) :
    coupledDriftMatrix a d k i j = twoByTwo (a - k) k k (d - k) i j := rfl

/-- Symmetry of `coupledDriftMatrix`. -/
theorem coupledDriftMatrix_isSymm (a d k : ℝ) : (coupledDriftMatrix a d k).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Trace of `coupledDriftMatrix`. -/
@[simp]
theorem coupledDriftMatrix_trace (a d k : ℝ) :
    (coupledDriftMatrix a d k).trace = a + d - 2 * k := by
  rw [coupledDriftMatrix_def, twoByTwo_trace]; ring

/-- Determinant of `coupledDriftMatrix`. -/
@[simp]
theorem coupledDriftMatrix_det (a d k : ℝ) :
    (coupledDriftMatrix a d k).det = a * d - a * k - d * k := by
  rw [coupledDriftMatrix_def, twoByTwo_det]; ring

/-- Characteristic polynomial of `coupledDriftMatrix`. -/
theorem coupledDriftMatrix_charpoly (a d k : ℝ) :
    (coupledDriftMatrix a d k).charpoly =
      X ^ 2 - C (a + d - 2 * k) * X + C (a * d - a * k - d * k) := by
  rw [coupledDriftMatrix_def, twoByTwo_charpoly,
    show (a - k) + (d - k) = a + d - 2 * k by ring,
    show (a - k) * (d - k) - k * k = a * d - a * k - d * k by ring]

/-- Diffusion matrix `\boldsymbol{D}` (`\eqref{eq: D}`) of the two coupled oscillators. -/
def coupledDiffMatrix (σ₁ σ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  twoByTwo σ₁ 0 0 σ₂

/-- Definitional expansion of `coupledDiffMatrix`. -/
theorem coupledDiffMatrix_def (σ₁ σ₂ : ℝ) :
    coupledDiffMatrix σ₁ σ₂ = twoByTwo σ₁ 0 0 σ₂ := rfl

/-- Entrywise evaluation of `coupledDiffMatrix`. -/
@[simp, grind =]
theorem coupledDiffMatrix_apply (σ₁ σ₂ : ℝ) (i j : Fin 2) :
    coupledDiffMatrix σ₁ σ₂ i j = twoByTwo σ₁ 0 0 σ₂ i j := rfl

/-- Normalized diffusion matrix `coupledDiffMatrix 1 1` equals the `2 × 2` identity matrix. -/
@[simp]
theorem coupledDiffMatrix_one_one :
    coupledDiffMatrix 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Dominant real eigenvalue `\lambda_+(k)` (`\eqref{eq: lambda}`) of `coupledDriftMatrix`. -/
def coupledLambdaPlus (a d k : ℝ) : ℝ :=
  ((a + d - 2 * k) + Real.sqrt ((a - d) ^ 2 + 4 * k ^ 2)) / 2

/-- Definitional expansion of `coupledLambdaPlus`. -/
theorem coupledLambdaPlus_def (a d k : ℝ) :
    coupledLambdaPlus a d k =
      ((a + d - 2 * k) + Real.sqrt ((a - d) ^ 2 + 4 * k ^ 2)) / 2 := rfl

/-- Subdominant real eigenvalue `\lambda_-(k)` (`\eqref{eq: lambda}`) of `coupledDriftMatrix`. -/
def coupledLambdaMinus (a d k : ℝ) : ℝ :=
  ((a + d - 2 * k) - Real.sqrt ((a - d) ^ 2 + 4 * k ^ 2)) / 2

/-- Definitional expansion of `coupledLambdaMinus`. -/
theorem coupledLambdaMinus_def (a d k : ℝ) :
    coupledLambdaMinus a d k =
      ((a + d - 2 * k) - Real.sqrt ((a - d) ^ 2 + 4 * k ^ 2)) / 2 := rfl

/-- `coupledLambdaPlus a d k` is a root of `(coupledDriftMatrix a d k).charpoly`. -/
theorem isRoot_coupledLambdaPlus (a d k : ℝ) :
    (coupledDriftMatrix a d k).charpoly.IsRoot (coupledLambdaPlus a d k) := by
  rw [Polynomial.IsRoot.def, coupledDriftMatrix_charpoly]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, coupledLambdaPlus_def]
  have hsq : Real.sqrt ((a - d) ^ 2 + 4 * k ^ 2) ^ 2 = (a - d) ^ 2 + 4 * k ^ 2 :=
    Real.sq_sqrt (by positivity)
  linear_combination (1 / 4 : ℝ) * hsq

/-- `coupledLambdaMinus a d k` is a root of `(coupledDriftMatrix a d k).charpoly`. -/
theorem isRoot_coupledLambdaMinus (a d k : ℝ) :
    (coupledDriftMatrix a d k).charpoly.IsRoot (coupledLambdaMinus a d k) := by
  rw [Polynomial.IsRoot.def, coupledDriftMatrix_charpoly]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, coupledLambdaMinus_def]
  have hsq : Real.sqrt ((a - d) ^ 2 + 4 * k ^ 2) ^ 2 = (a - d) ^ 2 + 4 * k ^ 2 :=
    Real.sq_sqrt (by positivity)
  linear_combination (1 / 4 : ℝ) * hsq

/-- Exact spectral gap `\lambda_+ - \lambda_- = \sqrt{(a - d)^2 + 4 k^2}`. -/
theorem coupledLambdaPlus_sub_coupledLambdaMinus (a d k : ℝ) :
    coupledLambdaPlus a d k - coupledLambdaMinus a d k = Real.sqrt ((a - d) ^ 2 + 4 * k ^ 2) := by
  rw [coupledLambdaPlus_def, coupledLambdaMinus_def]; ring

/-- Strict spectral gap `\lambda_- < \lambda_+` whenever `0 < k`. -/
theorem coupledLambdaMinus_lt_coupledLambdaPlus {a d k : ℝ} (hk : 0 < k) :
    coupledLambdaMinus a d k < coupledLambdaPlus a d k := by
  have hgap : 0 < Real.sqrt ((a - d) ^ 2 + 4 * k ^ 2) := Real.sqrt_pos.mpr (by positivity)
  linarith [coupledLambdaPlus_sub_coupledLambdaMinus a d k]

/-- For `a < 0`, `d < 0`, and `0 < k`, `coupledLambdaPlus a d k < 0`. -/
theorem coupledLambdaPlus_neg {a d k : ℝ} (ha : a < 0) (hd : d < 0) (hk : 0 < k) :
    coupledLambdaPlus a d k < 0 := by
  have htr : 0 < -(a + d - 2 * k) := by linarith
  have hdet : 0 < a * d - a * k - d * k := by nlinarith
  have hlt_sq : (a - d) ^ 2 + 4 * k ^ 2 < (-(a + d - 2 * k)) ^ 2 := by nlinarith
  have hsqrt : Real.sqrt ((a - d) ^ 2 + 4 * k ^ 2) < -(a + d - 2 * k) :=
    (Real.sqrt_lt' htr).mpr hlt_sq
  rw [coupledLambdaPlus_def]; linarith

/-- For `a < 0`, `d < 0`, and `0 < k`, `coupledLambdaMinus a d k < 0`. -/
theorem coupledLambdaMinus_neg {a d k : ℝ} (ha : a < 0) (hd : d < 0) (hk : 0 < k) :
    coupledLambdaMinus a d k < 0 :=
  (coupledLambdaMinus_lt_coupledLambdaPlus hk).trans (coupledLambdaPlus_neg ha hd hk)

/-- For `a < 0`, `d < 0`, and `0 < k`, `coupledDriftMatrix a d k` is Hurwitz stable. -/
theorem isHurwitzStable_coupledDriftMatrix {a d k : ℝ} (ha : a < 0) (hd : d < 0) (hk : 0 < k) :
    (coupledDriftMatrix a d k).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff, coupledDriftMatrix_trace, coupledDriftMatrix_det]
  exact ⟨by linarith, by nlinarith⟩

/-- When `a = d` and `0 ≤ k`, `coupledLambdaPlus a a k = a`. -/
theorem coupledLambdaPlus_eq_of_eq (a : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    coupledLambdaPlus a a k = a := by
  rw [coupledLambdaPlus_def, sub_self, zero_pow two_ne_zero, zero_add,
    show 4 * k ^ 2 = (2 * k) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  ring

/-- Macroscopic closure time derivative `(α (a - k) + α² k) x₁`. -/
def macroSlavingDeriv (a k α x₁ : ℝ) : ℝ := (α * (a - k) + α ^ 2 * k) * x₁

/-- Definitional expansion of `macroSlavingDeriv`. -/
theorem macroSlavingDeriv_def (a k α x₁ : ℝ) :
    macroSlavingDeriv a k α x₁ = (α * (a - k) + α ^ 2 * k) * x₁ := rfl

/-- Microscopic closure time derivative `(k + α (d - k)) x₁`. -/
def microSlavingDeriv (d k α x₁ : ℝ) : ℝ := (k + α * (d - k)) * x₁

/-- Definitional expansion of `microSlavingDeriv`. -/
theorem microSlavingDeriv_def (d k α x₁ : ℝ) :
    microSlavingDeriv d k α x₁ = (k + α * (d - k)) * x₁ := rfl

/-- **Repaired invariance equation**: macroscopic and microscopic slaving derivatives coincide for
all `x₁ : ℝ` if and only if `k * α ^ 2 + (a - d) * α - k = 0`. -/
theorem macroSlavingDeriv_eq_microSlavingDeriv_iff (a d k α : ℝ) :
    (∀ x₁ : ℝ, macroSlavingDeriv a k α x₁ = microSlavingDeriv d k α x₁) ↔
      k * α ^ 2 + (a - d) * α - k = 0 := by
  refine ⟨fun h ↦ ?_, fun h x₁ ↦ ?_⟩
  · have h1 := h 1; rw [macroSlavingDeriv_def, microSlavingDeriv_def] at h1; linarith
  · rw [macroSlavingDeriv_def, microSlavingDeriv_def]; linear_combination x₁ * h

/-- **Erratum counterexample for the invariance equation sign (`\eqref{eq: Invariance equation}`)**:
at `a = -1`, `d = -1`, `k = 1`, `α = 1`, all standing assumptions hold and the macroscopic and
microscopic slaving derivatives agree everywhere, yet `k * α ^ 2 + (a - d) * α + k ≠ 0`. -/
theorem not_paper_invariance_eq_sign :
    let a : ℝ := -1; let d : ℝ := -1; let k : ℝ := 1; let α : ℝ := 1
    a < 0 ∧ d < 0 ∧ d ≤ a ∧ 0 < k ∧
      (∀ x₁ : ℝ, macroSlavingDeriv a k α x₁ = microSlavingDeriv d k α x₁) ∧
      k * α ^ 2 + (a - d) * α + k ≠ 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun x₁ ↦ ?_, by norm_num⟩
  rw [macroSlavingDeriv_def, microSlavingDeriv_def]; ring

/-- **Erratum counterexample for the selected `\hat{\alpha}` discriminant sign**:
at `a = -1`, `d = -1`, `k = 1`, all standing assumptions hold, yet `(a - d) ^ 2 - 4 * k ^ 2 < 0`
and no real square root of `(a - d) ^ 2 - 4 * k ^ 2` exists. -/
theorem not_paper_alpha_plus_disc_sign :
    let a : ℝ := -1; let d : ℝ := -1; let k : ℝ := 1
    a < 0 ∧ d < 0 ∧ d ≤ a ∧ 0 < k ∧
      (a - d) ^ 2 - 4 * k ^ 2 < 0 ∧ ¬ ∃ s : ℝ, s ^ 2 = (a - d) ^ 2 - 4 * k ^ 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨s, hs⟩; nlinarith [sq_nonneg s]

/-- Repaired upper root `\alpha_+(k)` of `k α² + (a - d) α - k = 0`. -/
def coupledAlphaPlus (a d k : ℝ) : ℝ :=
  (-(a - d) + Real.sqrt ((a - d) ^ 2 + 4 * k ^ 2)) / (2 * k)

/-- Definitional expansion of `coupledAlphaPlus`. -/
theorem coupledAlphaPlus_def (a d k : ℝ) :
    coupledAlphaPlus a d k =
      (-(a - d) + Real.sqrt ((a - d) ^ 2 + 4 * k ^ 2)) / (2 * k) := rfl

/-- Repaired lower root `\alpha_-(k)` of `k α² + (a - d) α - k = 0`. -/
def coupledAlphaMinus (a d k : ℝ) : ℝ :=
  (-(a - d) - Real.sqrt ((a - d) ^ 2 + 4 * k ^ 2)) / (2 * k)

/-- Definitional expansion of `coupledAlphaMinus`. -/
theorem coupledAlphaMinus_def (a d k : ℝ) :
    coupledAlphaMinus a d k =
      (-(a - d) - Real.sqrt ((a - d) ^ 2 + 4 * k ^ 2)) / (2 * k) := rfl

/-- For `k ≠ 0`, `coupledAlphaPlus a d k` solves `k * α ^ 2 + (a - d) * α - k = 0`. -/
theorem coupledAlphaPlus_solves_invariance (a d : ℝ) {k : ℝ} (hk : k ≠ 0) :
    k * coupledAlphaPlus a d k ^ 2 + (a - d) * coupledAlphaPlus a d k - k = 0 := by
  have hsq : Real.sqrt ((a - d) ^ 2 + 4 * k ^ 2) ^ 2 = (a - d) ^ 2 + 4 * k ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [coupledAlphaPlus_def]; field_simp [hk]; simp only [mul_comm (k ^ 2) 4]
  linear_combination hsq

/-- For `k ≠ 0`, `coupledAlphaMinus a d k` solves `k * α ^ 2 + (a - d) * α - k = 0`. -/
theorem coupledAlphaMinus_solves_invariance (a d : ℝ) {k : ℝ} (hk : k ≠ 0) :
    k * coupledAlphaMinus a d k ^ 2 + (a - d) * coupledAlphaMinus a d k - k = 0 := by
  have hsq : Real.sqrt ((a - d) ^ 2 + 4 * k ^ 2) ^ 2 = (a - d) ^ 2 + 4 * k ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [coupledAlphaMinus_def]; field_simp [hk]; simp only [mul_comm (k ^ 2) 4]
  linear_combination hsq

/-- When `a = d` and `0 < k`, `coupledAlphaPlus a a k = 1`. -/
theorem coupledAlphaPlus_eq_one_of_eq (a : ℝ) {k : ℝ} (hk : 0 < k) :
    coupledAlphaPlus a a k = 1 := by
  rw [coupledAlphaPlus_def, sub_self, neg_zero, zero_add, zero_pow two_ne_zero, zero_add,
    show 4 * k ^ 2 = (2 * k) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  field_simp [hk.ne']

/-- Reduced drift `a - k + k * coupledAlphaPlus a d k` equals `coupledLambdaPlus a d k` (`k ≠ 0`).
-/
theorem drift_add_mul_coupledAlphaPlus (a d : ℝ) {k : ℝ} (hk : k ≠ 0) :
    a - k + k * coupledAlphaPlus a d k = coupledLambdaPlus a d k := by
  rw [coupledAlphaPlus_def, coupledLambdaPlus_def]; field_simp [hk]; ring

/-- Reduced drift `a - k + k * coupledAlphaMinus a d k` equals `coupledLambdaMinus a d k`
(`k ≠ 0`). -/
theorem drift_add_mul_coupledAlphaMinus (a d : ℝ) {k : ℝ} (hk : k ≠ 0) :
    a - k + k * coupledAlphaMinus a d k = coupledLambdaMinus a d k := by
  rw [coupledAlphaMinus_def, coupledLambdaMinus_def]; field_simp [hk]; ring

/-- Under `d ≤ a`, `k * coupledAlphaPlus a d k → 0` as `k → 0+`. -/
theorem tendsto_mul_coupledAlphaPlus_nhdsWithin_zero {a d : ℝ} (hda : d ≤ a) :
    Tendsto (fun k ↦ k * coupledAlphaPlus a d k) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous fun k : ℝ ↦ (-(a - d) + Real.sqrt ((a - d) ^ 2 + 4 * k ^ 2)) / 2 := by
    fun_prop
  have hlim : Tendsto (fun k : ℝ ↦ (-(a - d) + Real.sqrt ((a - d) ^ 2 + 4 * k ^ 2)) / 2)
      (𝓝 0) (𝓝 ((-(a - d) + Real.sqrt ((a - d) ^ 2 + 4 * (0 : ℝ) ^ 2)) / 2)) :=
    hcont.continuousAt.tendsto
  have hval : (-(a - d) + Real.sqrt ((a - d) ^ 2 + 4 * (0 : ℝ) ^ 2)) / 2 = 0 := by
    rw [zero_pow two_ne_zero, mul_zero, add_zero, Real.sqrt_sq (sub_nonneg.mpr hda)]; ring
  rw [hval] at hlim
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
  rw [coupledAlphaPlus_def]; field_simp [hk.ne']

/-- Under `d ≤ a`, `a - k + k * coupledAlphaPlus a d k → a` as `k → 0+`. -/
theorem tendsto_reducedDrift_coupledAlphaPlus_nhdsWithin_zero {a d : ℝ} (hda : d ≤ a) :
    Tendsto (fun k ↦ a - k + k * coupledAlphaPlus a d k) (𝓝[>] 0) (𝓝 a) := by
  have hid : Continuous (fun k : ℝ ↦ k) := continuous_id
  have hk_nhds : Tendsto (fun k : ℝ ↦ a - k) (𝓝 0) (𝓝 (a - 0)) :=
    tendsto_const_nhds.sub hid.continuousAt.tendsto
  have hk_lim : Tendsto (fun k : ℝ ↦ a - k) (𝓝[>] 0) (𝓝 a) := by
    simpa only [sub_zero] using hk_nhds.mono_left nhdsWithin_le_nhds
  simpa only [add_zero] using hk_lim.add (tendsto_mul_coupledAlphaPlus_nhdsWithin_zero hda)

end DeterministicAndInvariance

/-! ### 2. Identical Symmetric Coupled Oscillators and Reduced OU Process -/

section SymmetricCoupledOscillators

/-- Symmetric coupled oscillator drift matrix `coupledDriftMatrix a a k`. -/
def symCoupledDriftMatrix (a k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  coupledDriftMatrix a a k

/-- Definitional expansion of `symCoupledDriftMatrix`. -/
theorem symCoupledDriftMatrix_def (a k : ℝ) :
    symCoupledDriftMatrix a k = coupledDriftMatrix a a k := rfl

/-- Entrywise evaluation of `symCoupledDriftMatrix`. -/
@[simp, grind =]
theorem symCoupledDriftMatrix_apply (a k : ℝ) (i j : Fin 2) :
    symCoupledDriftMatrix a k i j = twoByTwo (a - k) k k (a - k) i j := rfl

/-- Symmetry of `symCoupledDriftMatrix`. -/
theorem symCoupledDriftMatrix_isSymm (a k : ℝ) : (symCoupledDriftMatrix a k).IsSymm :=
  coupledDriftMatrix_isSymm a a k

/-- For `a < 0` and `0 < k`, `symCoupledDriftMatrix a k` is Hurwitz stable. -/
theorem isHurwitzStable_symCoupledDriftMatrix {a k : ℝ} (ha : a < 0) (hk : 0 < k) :
    (symCoupledDriftMatrix a k).IsHurwitzStable :=
  isHurwitzStable_coupledDriftMatrix ha ha hk

/-- Kalman controllability of `(symCoupledDriftMatrix a k, diffSqrt 1)` for all `a, k : ℝ`. -/
theorem isControllable_symCoupled (a k : ℝ) :
    (symCoupledDriftMatrix a k).IsControllable (diffSqrt 1) := by
  rw [Matrix.isControllable_iff, eq_top_iff]; intro v _
  have hmul : (symCoupledDriftMatrix a k ^ 0 * diffSqrt 1) *ᵥ ((Real.sqrt 2)⁻¹ • v) = v := by
    rw [pow_zero, Matrix.one_mul, diffSqrt_one, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul,
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos), one_smul]
  rw [← hmul]
  exact Matrix.pow_mul_mulVec_mem_reachableSubmodule (symCoupledDriftMatrix a k) (diffSqrt 1) 0 _

/-- Positive definiteness of `linearDiffusionCov (symCoupledDriftMatrix a k) 1 S₀ t` for any
`S₀.PosSemidef` and `0 < t`. -/
theorem posDef_linearDiffusionCov_symCoupled (a k : ℝ) {S₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (hS₀ : S₀.PosSemidef) {t : ℝ} (ht : 0 < t) :
    (linearDiffusionCov (symCoupledDriftMatrix a k) 1 S₀ t).PosDef :=
  posDef_linearDiffusionCov_of_isControllable (symCoupledDriftMatrix a k) hS₀
    Matrix.PosDef.one.posSemidef (isControllable_symCoupled a k) ht

/-- Classical pointwise 2D Fokker–Planck PDE verification (`\eqref{eq: PDE}`) for
`linearDiffusionDensity (symCoupledDriftMatrix a k) 1 μ₀ S₀` at every `0 < t` (`S₀.PosSemidef`).
-/
theorem linearDiffusionDensity_solves_fokkerPlanck_symCoupled (a k : ℝ)
    {S₀ : Matrix (Fin 2) (Fin 2) ℝ} (hS₀ : S₀.PosSemidef) {t : ℝ} (ht : 0 < t)
    (μ₀ x : EuclideanSpace ℝ (Fin 2)) :
    let p := linearDiffusionDensity (symCoupledDriftMatrix a k) 1 μ₀ S₀
    HasDerivAt (fun s ↦ p s x)
      (-spatialDiv (fun y i ↦ (symCoupledDriftMatrix a k).toEuclideanLin y i * p t y) x +
        spatialDiv (fun y i ↦ ∑ j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j *
          spatialPartial (p t) j y) x) t :=
  linearDiffusionDensity_solves_fokkerPlanck
    (posDef_linearDiffusionCov_symCoupled a k hS₀ ht) μ₀ x

/-- Exact closed-form matrix exponential of `t • symCoupledDriftMatrix a k` for `0 < k` and every
`t : ℝ`. -/
theorem exp_smul_symCoupledDriftMatrix {a k : ℝ} (hk : 0 < k) (t : ℝ) :
    NormedSpace.exp (t • symCoupledDriftMatrix a k) =
      (1 / 2 : ℝ) • twoByTwo
        (Real.exp ((a - 2 * k) * t) + Real.exp (a * t))
        (Real.exp (a * t) - Real.exp ((a - 2 * k) * t))
        (Real.exp (a * t) - Real.exp ((a - 2 * k) * t))
        (Real.exp ((a - 2 * k) * t) + Real.exp (a * t)) := by
  have hdisc : 0 < ((a - k) - (a - k)) ^ 2 + 4 * k * k := by positivity
  have hΔ : Real.sqrt (((a - k) - (a - k)) ^ 2 + 4 * k * k) = 2 * k := by
    rw [sub_self, zero_pow two_ne_zero, zero_add, show 4 * k * k = (2 * k) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  have hexp := exp_smul_twoByTwo_eq_of_disc_pos hdisc t
  dsimp only at hexp
  rw [hΔ, show t * (a - k + (a - k)) / 2 = (a - k) * t by ring,
    show t * (2 * k) / 2 = k * t by ring, sub_self, zero_mul, add_zero] at hexp
  rw [symCoupledDriftMatrix_def, coupledDriftMatrix_def, hexp]
  have hp : Real.exp ((a - k) * t) * Real.exp (k * t) = Real.exp (a * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hm : Real.exp ((a - k) * t) * Real.exp (-(k * t)) = Real.exp ((a - 2 * k) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcos : (2 * k)⁻¹ * (Real.exp ((a - k) * t) * (2 * k * Real.cosh (k * t))) =
      (1 / 2 : ℝ) * (Real.exp ((a - 2 * k) * t) + Real.exp (a * t)) := by
    rw [Real.cosh_eq, show Real.exp ((a - k) * t) * (2 * k * ((Real.exp (k * t) +
      Real.exp (-(k * t))) / 2)) = k * (Real.exp ((a - k) * t) * Real.exp (k * t) +
      Real.exp ((a - k) * t) * Real.exp (-(k * t))) by ring, hp, hm, ← mul_assoc,
      show (2 * k)⁻¹ * k = 1 / 2 by field_simp [hk.ne']]; ring
  have hsin : (2 * k)⁻¹ * (2 * k * Real.exp ((a - k) * t) * Real.sinh (k * t)) =
      (1 / 2 : ℝ) * (Real.exp (a * t) - Real.exp ((a - 2 * k) * t)) := by
    rw [Real.sinh_eq, show 2 * k * Real.exp ((a - k) * t) * ((Real.exp (k * t) -
      Real.exp (-(k * t))) / 2) = k * (Real.exp ((a - k) * t) * Real.exp (k * t) -
      Real.exp ((a - k) * t) * Real.exp (-(k * t))) by ring, hp, hm, ← mul_assoc,
      show (2 * k)⁻¹ * k = 1 / 2 by field_simp [hk.ne']]
  ext i j
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;>
    simp only [Matrix.smul_apply, twoByTwo_apply_zero_zero, twoByTwo_apply_zero_one,
      twoByTwo_apply_one_zero, twoByTwo_apply_one_one, smul_eq_mul]
  · exact hcos
  · exact hsin
  · exact hsin
  · exact hcos

/-- Explicit first-coordinate mean `\mu_1(t)` starting from `(x₁, x₂)`. -/
def symCoupledMean₁ (a k x₁ x₂ t : ℝ) : ℝ :=
  (1 / 2) * ((Real.exp ((a - 2 * k) * t) + Real.exp (a * t)) * x₁ +
    (Real.exp (a * t) - Real.exp ((a - 2 * k) * t)) * x₂)

/-- Definitional expansion of `symCoupledMean₁`. -/
theorem symCoupledMean₁_def (a k x₁ x₂ t : ℝ) :
    symCoupledMean₁ a k x₁ x₂ t =
      (1 / 2) * ((Real.exp ((a - 2 * k) * t) + Real.exp (a * t)) * x₁ +
        (Real.exp (a * t) - Real.exp ((a - 2 * k) * t)) * x₂) := rfl

/-- Explicit second-coordinate mean `\mu_2(t)` starting from `(x₁, x₂)`. -/
def symCoupledMean₂ (a k x₁ x₂ t : ℝ) : ℝ :=
  (1 / 2) * ((Real.exp (a * t) - Real.exp ((a - 2 * k) * t)) * x₁ +
    (Real.exp ((a - 2 * k) * t) + Real.exp (a * t)) * x₂)

/-- Definitional expansion of `symCoupledMean₂`. -/
theorem symCoupledMean₂_def (a k x₁ x₂ t : ℝ) :
    symCoupledMean₂ a k x₁ x₂ t =
      (1 / 2) * ((Real.exp (a * t) - Real.exp ((a - 2 * k) * t)) * x₁ +
        (Real.exp ((a - 2 * k) * t) + Real.exp (a * t)) * x₂) := rfl

/-- Exact mean vector `linearDiffusionMean (symCoupledDriftMatrix a k) z₀ t` from `(x₁, x₂)`. -/
theorem linearDiffusionMean_symCoupled {a k : ℝ} (hk : 0 < k) (x₁ x₂ t : ℝ) :
    linearDiffusionMean (symCoupledDriftMatrix a k)
        (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x₁ else x₂)) t =
      WithLp.toLp 2 (fun i : Fin 2 ↦
        if i = 0 then symCoupledMean₁ a k x₁ x₂ t else symCoupledMean₂ a k x₁ x₂ t) := by
  rw [linearDiffusionMean_def, exp_smul_symCoupledDriftMatrix hk t]
  ext i; fin_cases i <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, symCoupledMean₁_def, symCoupledMean₂_def] <;> ring

/-- Explicit diagonal variance `\Sigma_{11}(t)` from zero initial covariance. -/
def symCoupledVar₁₁ (a k t : ℝ) : ℝ :=
  (1 / 2) * ((Real.exp (2 * (a - 2 * k) * t) - 1) / (a - 2 * k) +
    (Real.exp (2 * a * t) - 1) / a)

/-- Definitional expansion of `symCoupledVar₁₁`. -/
theorem symCoupledVar₁₁_def (a k t : ℝ) :
    symCoupledVar₁₁ a k t =
      (1 / 2) * ((Real.exp (2 * (a - 2 * k) * t) - 1) / (a - 2 * k) +
        (Real.exp (2 * a * t) - 1) / a) := rfl

/-- Explicit off-diagonal covariance `\Sigma_{12}(t)` from zero initial covariance. -/
def symCoupledCov₁₂ (a k t : ℝ) : ℝ :=
  (1 / 2) * ((Real.exp (2 * a * t) - 1) / a -
    (Real.exp (2 * (a - 2 * k) * t) - 1) / (a - 2 * k))

/-- Definitional expansion of `symCoupledCov₁₂`. -/
theorem symCoupledCov₁₂_def (a k t : ℝ) :
    symCoupledCov₁₂ a k t =
      (1 / 2) * ((Real.exp (2 * a * t) - 1) / a -
        (Real.exp (2 * (a - 2 * k) * t) - 1) / (a - 2 * k)) := rfl

private lemma intervalIntegral_exp_two_mul {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) = (Real.exp (2 * r * t) - 1) / (2 * r) := by
  let f : ℝ → ℝ := fun s ↦ (Real.exp (2 * r * s) - 1) / (2 * r)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt f (Real.exp (2 * r * s)) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ 2 * r * u) (2 * r) s :=
      ((hasDerivAt_id s).const_mul (2 * r)).congr_deriv (by ring)
    refine (((hlin.exp).sub_const 1).div_const (2 * r)).congr_deriv (by field_simp [hr])
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (2 * r * s)) volume 0 t :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t
  simpa [f] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

section L2CoupledHelper

open scoped Matrix.Norms.L2Operator

private lemma intervalIntegral_symCoupled_exp (a k t : ℝ) (i j : Fin 2) :
    (∫ s in (0 : ℝ)..t,
      NormedSpace.exp (s • symCoupledDriftMatrix a k) * (1 : Matrix (Fin 2) (Fin 2) ℝ) *
        NormedSpace.exp (s • (symCoupledDriftMatrix a k)ᵀ)) i j =
      ∫ s in (0 : ℝ)..t, NormedSpace.exp ((2 * s) • symCoupledDriftMatrix a k) i j := by
  let Q := symCoupledDriftMatrix a k
  have hQ_symm : Qᵀ = Q := (symCoupledDriftMatrix_isSymm a k).eq
  have hcont : Continuous fun s : ℝ ↦
      NormedSpace.exp (s • Q) * (1 : Matrix (Fin 2) (Fin 2) ℝ) * NormedSpace.exp (s • Qᵀ) := by
    let : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) := .restrictScalars ℚ ℝ _
    exact ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).mul
      continuous_const).mul
      (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))
  let e : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  have hcomm := e.intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume) 0 t)
  change e (∫ s in (0 : ℝ)..t, _) = _
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change ((NormedSpace.exp (s • Q) * (1 : Matrix (Fin 2) (Fin 2) ℝ) *
    NormedSpace.exp (s • Qᵀ)) : Matrix (Fin 2) (Fin 2) ℝ) i j = _
  rw [Matrix.mul_one, hQ_symm, ← Matrix.exp_add_of_commute _ _ (Commute.refl (s • Q)),
    ← two_smul ℝ (s • Q), smul_smul]

end L2CoupledHelper

/-- Exact transient covariance matrix `linearDiffusionCov (symCoupledDriftMatrix a k) 1 0 t` for
`a < 0` and `0 < k`. -/
theorem linearDiffusionCov_symCoupled {a k : ℝ} (ha : a < 0) (hk : 0 < k) (t : ℝ) :
    linearDiffusionCov (symCoupledDriftMatrix a k) 1 0 t =
      twoByTwo (symCoupledVar₁₁ a k t) (symCoupledCov₁₂ a k t)
        (symCoupledCov₁₂ a k t) (symCoupledVar₁₁ a k t) := by
  have ha2k : a - 2 * k ≠ 0 := by linarith
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ Real.exp ((a - 2 * k) * (2 * s))) volume 0 t :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.mul continuous_id))).intervalIntegrable 0 t
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ Real.exp (a * (2 * s))) volume 0 t :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.mul continuous_id))).intervalIntegrable 0 t
  have hI1 : ∫ s in (0 : ℝ)..t, Real.exp ((a - 2 * k) * (2 * s)) =
      (Real.exp (2 * (a - 2 * k) * t) - 1) / (2 * (a - 2 * k)) := by
    simpa only [show ∀ s : ℝ, (a - 2 * k) * (2 * s) = 2 * (a - 2 * k) * s by intro s; ring] using
      intervalIntegral_exp_two_mul ha2k t
  have hI2 : ∫ s in (0 : ℝ)..t, Real.exp (a * (2 * s)) =
      (Real.exp (2 * a * t) - 1) / (2 * a) := by
    simpa only [show ∀ s : ℝ, a * (2 * s) = 2 * a * s by intro s; ring] using
      intervalIntegral_exp_two_mul ha.ne t
  have hdiag : (2 : ℝ) * ∫ s in (0 : ℝ)..t,
      (1 / 2 : ℝ) * (Real.exp ((a - 2 * k) * (2 * s)) + Real.exp (a * (2 * s))) =
      symCoupledVar₁₁ a k t := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint1 hint2,
      hI1, hI2, symCoupledVar₁₁_def]; field_simp [ha.ne, ha2k]
  have hoff : (2 : ℝ) * ∫ s in (0 : ℝ)..t,
      (1 / 2 : ℝ) * (Real.exp (a * (2 * s)) - Real.exp ((a - 2 * k) * (2 * s))) =
      symCoupledCov₁₂ a k t := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint2 hint1,
      hI1, hI2, symCoupledCov₁₂_def]; field_simp [ha.ne, ha2k]
  rw [linearDiffusionCov_def, Matrix.mul_zero, Matrix.zero_mul, zero_add]
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, intervalIntegral_symCoupled_exp]
  simp_rw [exp_smul_symCoupledDriftMatrix hk]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;>
    simp only [Matrix.smul_apply, smul_eq_mul, twoByTwo_apply_zero_zero,
      twoByTwo_apply_zero_one, twoByTwo_apply_one_zero,
      twoByTwo_apply_one_one]
  · exact hdiag
  · exact hoff
  · exact hoff
  · exact hdiag

/-- Nonnegativity of `symCoupledVar₁₁ a k t` for `a < 0`, `0 < k`, `0 ≤ t`, deduced directly from
positive semidefiniteness of `linearDiffusionCov`. -/
theorem symCoupledVar₁₁_nonneg {a k : ℝ} (ha : a < 0) (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ symCoupledVar₁₁ a k t := by
  have hpsd : (linearDiffusionCov (symCoupledDriftMatrix a k) 1 0 t).PosSemidef :=
    posSemidef_linearDiffusionCov (symCoupledDriftMatrix a k)
      Matrix.PosSemidef.zero Matrix.PosDef.one.posSemidef ht
  have hdiag := hpsd.diag_nonneg (i := 0)
  rw [linearDiffusionCov_symCoupled ha hk t, twoByTwo_apply_zero_zero] at hdiag
  exact hdiag

/-- Stationary variance `\overline{\Sigma}_{11} = -\frac{1}{2}((a - 2k)^{-1} + a^{-1})` of the
first oscillator coordinate (`\eqref{redeq2}`). -/
def symCoupledInfVar₁₁ (a k : ℝ) : ℝ := -(1 / 2) * ((a - 2 * k)⁻¹ + a⁻¹)

/-- Definitional expansion of `symCoupledInfVar₁₁`. -/
theorem symCoupledInfVar₁₁_def (a k : ℝ) :
    symCoupledInfVar₁₁ a k = -(1 / 2) * ((a - 2 * k)⁻¹ + a⁻¹) := rfl

/-- Positivity of `symCoupledInfVar₁₁ a k` for `a < 0` and `0 < k`. -/
theorem symCoupledInfVar₁₁_pos {a k : ℝ} (ha : a < 0) (hk : 0 < k) :
    0 < symCoupledInfVar₁₁ a k := by
  have h1 : (a - 2 * k)⁻¹ < 0 := inv_neg''.mpr (by linarith)
  have h2 : a⁻¹ < 0 := inv_neg''.mpr ha
  rw [symCoupledInfVar₁₁_def]; linarith

/-- Reduced diffusivity `\hat{D} = -a \overline{\Sigma}_{11}` (`\eqref{redeq2}`). -/
def symCoupledReducedDiff (a k : ℝ) : ℝ := -a * symCoupledInfVar₁₁ a k

/-- Definitional expansion of `symCoupledReducedDiff`. -/
theorem symCoupledReducedDiff_def (a k : ℝ) :
    symCoupledReducedDiff a k = -a * symCoupledInfVar₁₁ a k := rfl

/-- Positivity of `symCoupledReducedDiff a k` for `a < 0` and `0 < k`. -/
theorem symCoupledReducedDiff_pos {a k : ℝ} (ha : a < 0) (hk : 0 < k) :
    0 < symCoupledReducedDiff a k := by
  rw [symCoupledReducedDiff_def]; exact mul_pos (neg_pos.mpr ha) (symCoupledInfVar₁₁_pos ha hk)

/-- Exact asymptotic covariance matrix `linearDiffusionInfCov (symCoupledDriftMatrix a k) 1`. -/
theorem linearDiffusionInfCov_symCoupled {a k : ℝ} (ha : a < 0) (hk : 0 < k) :
    linearDiffusionInfCov (symCoupledDriftMatrix a k) 1 =
      twoByTwo (symCoupledInfVar₁₁ a k) (-(1 / 2) * (a⁻¹ - (a - 2 * k)⁻¹))
        (-(1 / 2) * (a⁻¹ - (a - 2 * k)⁻¹)) (symCoupledInfVar₁₁ a k) := by
  have hcov_lim := tendsto_linearDiffusionCov_atTop
    (isHurwitzStable_symCoupledDriftMatrix ha hk) 1 0
  have hexp1 : Tendsto (fun t : ℝ ↦ Real.exp (2 * (a - 2 * k) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have hexp2 : Tendsto (fun t : ℝ ↦ Real.exp (2 * a * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have hvar_lim : Tendsto (symCoupledVar₁₁ a k) atTop (𝓝 (symCoupledInfVar₁₁ a k)) := by
    have h1 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
      (((hexp1.sub (tendsto_const_nhds (x := (1 : ℝ)))).div_const (a - 2 * k)).add
        ((hexp2.sub (tendsto_const_nhds (x := (1 : ℝ)))).div_const a))
    rw [show (1 / 2 : ℝ) * ((0 - 1) / (a - 2 * k) + (0 - 1) / a) = symCoupledInfVar₁₁ a k by
      rw [symCoupledInfVar₁₁_def]; ring] at h1
    exact h1.congr fun t ↦ (symCoupledVar₁₁_def a k t).symm
  have hcov12_lim : Tendsto (symCoupledCov₁₂ a k) atTop
      (𝓝 (-(1 / 2) * (a⁻¹ - (a - 2 * k)⁻¹))) := by
    have h1 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
      (((hexp2.sub (tendsto_const_nhds (x := (1 : ℝ)))).div_const a).sub
        ((hexp1.sub (tendsto_const_nhds (x := (1 : ℝ)))).div_const (a - 2 * k)))
    rw [show (1 / 2 : ℝ) * ((0 - 1) / a - (0 - 1) / (a - 2 * k)) =
      -(1 / 2) * (a⁻¹ - (a - 2 * k)⁻¹) by ring] at h1
    exact h1.congr fun t ↦ (symCoupledCov₁₂_def a k t).symm
  have hmat_lim : Tendsto (linearDiffusionCov (symCoupledDriftMatrix a k) 1 0) atTop
      (𝓝 (twoByTwo (symCoupledInfVar₁₁ a k) (-(1 / 2) * (a⁻¹ - (a - 2 * k)⁻¹))
        (-(1 / 2) * (a⁻¹ - (a - 2 * k)⁻¹)) (symCoupledInfVar₁₁ a k))) := by
    refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
    have heq : (fun t : ℝ ↦ linearDiffusionCov (symCoupledDriftMatrix a k) 1 0 t i j) =
        fun t ↦ twoByTwo (symCoupledVar₁₁ a k t) (symCoupledCov₁₂ a k t)
          (symCoupledCov₁₂ a k t) (symCoupledVar₁₁ a k t) i j :=
      funext fun t ↦ congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j)
        (linearDiffusionCov_symCoupled ha hk t)
    rw [heq]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;>
      simpa only [twoByTwo_apply_zero_zero, twoByTwo_apply_zero_one,
        twoByTwo_apply_one_zero, twoByTwo_apply_one_one]
  exact tendsto_nhds_unique hcov_lim hmat_lim

/-- First-coordinate marginal law `\rho_1(t)` of the symmetric coupled oscillator starting from
`(x₁, x₂)`. -/
def symCoupledMarginalLaw (a k x₁ x₂ t : ℝ) : Measure ℝ :=
  (linearDiffusionLaw (symCoupledDriftMatrix a k) 1
    (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x₁ else x₂)) 0 t).map
    (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)

/-- Definitional expansion of `symCoupledMarginalLaw`. -/
theorem symCoupledMarginalLaw_def (a k x₁ x₂ t : ℝ) :
    symCoupledMarginalLaw a k x₁ x₂ t =
      (linearDiffusionLaw (symCoupledDriftMatrix a k) 1
        (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x₁ else x₂)) 0 t).map
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) := rfl

/-- `symCoupledMarginalLaw a k x₁ x₂ t` is a probability measure. -/
instance instIsProbabilityMeasureSymCoupledMarginalLaw (a k x₁ x₂ t : ℝ) :
    IsProbabilityMeasure (symCoupledMarginalLaw a k x₁ x₂ t) := by
  rw [symCoupledMarginalLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop :
    Measurable fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0).aemeasurable).mpr inferInstance

/-- Explicit Gaussian representation `\rho_1(t) = \mathcal{N}(\mu_1(t), \Sigma_{11}(t))`. -/
theorem symCoupledMarginalLaw_eq_gaussianReal {a k : ℝ} (ha : a < 0) (hk : 0 < k)
    (x₁ x₂ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    symCoupledMarginalLaw a k x₁ x₂ t =
      gaussianReal (symCoupledMean₁ a k x₁ x₂ t)
        (NNReal.mk (symCoupledVar₁₁ a k t) (symCoupledVar₁₁_nonneg ha hk ht)) := by
  have hpsd : (linearDiffusionCov (symCoupledDriftMatrix a k) 1 0 t).PosSemidef :=
    posSemidef_linearDiffusionCov (symCoupledDriftMatrix a k)
      Matrix.PosSemidef.zero Matrix.PosDef.one.posSemidef ht
  rw [symCoupledMarginalLaw_def, linearDiffusionLaw_def,
    (measurePreserving_eval_multivariateGaussian hpsd (i := 0)).map_eq,
    linearDiffusionMean_symCoupled hk x₁ x₂ t, linearDiffusionCov_symCoupled ha hk t]
  simp only [↓reduceIte, twoByTwo_apply_zero_zero]
  congr 1; exact Real.toNNReal_of_nonneg (symCoupledVar₁₁_nonneg ha hk ht)

/-- Reduced one-dimensional Ornstein–Uhlenbeck Markov transition kernel `\hat{\kappa}_t`
associated to `\eqref{redeq}`–`\eqref{redeq2}` for `a = d < 0`. -/
def reducedCoupledOUKernel (a k t : ℝ) : Kernel ℝ ℝ :=
  ornsteinUhlenbeckKernel (-a) 0 (Real.sqrt (2 * symCoupledReducedDiff a k)) t

/-- Definitional expansion of `reducedCoupledOUKernel`. -/
theorem reducedCoupledOUKernel_def (a k t : ℝ) :
    reducedCoupledOUKernel a k t =
      ornsteinUhlenbeckKernel (-a) 0 (Real.sqrt (2 * symCoupledReducedDiff a k)) t := rfl

/-- `reducedCoupledOUKernel a k t` is a Markov kernel. -/
instance instIsMarkovKernelReducedCoupledOUKernel (a k t : ℝ) :
    IsMarkovKernel (reducedCoupledOUKernel a k t) := by
  rw [reducedCoupledOUKernel_def]; infer_instance

/-- Pointwise evaluation of `reducedCoupledOUKernel`. -/
@[simp, grind =]
theorem reducedCoupledOUKernel_apply (a k t x₁ : ℝ) :
    reducedCoupledOUKernel a k t x₁ =
      gaussianReal (ornsteinUhlenbeckMean (-a) 0 t x₁)
        (ornsteinUhlenbeckVar (-a) (Real.sqrt (2 * symCoupledReducedDiff a k)) t) := by
  rw [reducedCoupledOUKernel_def, ornsteinUhlenbeckKernel_apply]

/-- Nonnegativity of `\overline{\Sigma}_{11}(1 - e^{2at})` for `a < 0`, `0 < k`, `0 ≤ t`. -/
theorem symCoupledReducedVar_nonneg {a k : ℝ} (ha : a < 0) (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ symCoupledInfVar₁₁ a k * (1 - Real.exp (2 * a * t)) :=
  mul_nonneg (symCoupledInfVar₁₁_pos ha hk).le
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))

/-- Explicit Gaussian representation `\hat{\rho}_1(t) = \mathcal{N}(e^{at} x_1,
\overline{\Sigma}_{11}(1 - e^{2at}))` of `reducedCoupledOUKernel a k t x₁`. -/
theorem reducedCoupledOUKernel_eq_gaussianReal {a k : ℝ} (ha : a < 0) (hk : 0 < k)
    (x₁ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    reducedCoupledOUKernel a k t x₁ =
      gaussianReal (Real.exp (a * t) * x₁)
        (NNReal.mk (symCoupledInfVar₁₁ a k * (1 - Real.exp (2 * a * t)))
          (symCoupledReducedVar_nonneg ha hk ht)) := by
  rw [reducedCoupledOUKernel_apply, ornsteinUhlenbeckMean_apply]
  have hmean : 0 + Real.exp (-(-a) * t) * (x₁ - 0) = Real.exp (a * t) * x₁ := by
    simp only [neg_neg, zero_add, sub_zero]
  rw [hmean]; congr 1; apply NNReal.coe_injective
  rw [coe_ornsteinUhlenbeckVar (neg_pos.mpr ha) ht,
    Real.sq_sqrt (by linarith [symCoupledReducedDiff_pos ha hk]), symCoupledReducedDiff_def,
    NNReal.coe_mk, show -2 * -a * t = 2 * a * t by ring]
  field_simp [ha.ne]

/-- Stationary equilibrium Gaussian law `\rho_\infty = \mathcal{N}(0, \overline{\Sigma}_{11})`. -/
def symCoupledEquilibriumMeasure (a k : ℝ) : Measure ℝ :=
  ornsteinUhlenbeckStationaryMeasure (-a) 0 (Real.sqrt (2 * symCoupledReducedDiff a k))

/-- Definitional expansion of `symCoupledEquilibriumMeasure`. -/
theorem symCoupledEquilibriumMeasure_def (a k : ℝ) :
    symCoupledEquilibriumMeasure a k =
      ornsteinUhlenbeckStationaryMeasure (-a) 0 (Real.sqrt (2 * symCoupledReducedDiff a k)) := rfl

/-- `symCoupledEquilibriumMeasure a k` is a probability measure. -/
instance instIsProbabilityMeasureSymCoupledEquilibriumMeasure (a k : ℝ) :
    IsProbabilityMeasure (symCoupledEquilibriumMeasure a k) := by
  rw [symCoupledEquilibriumMeasure_def]; infer_instance

/-- Explicit Gaussian form `\mathcal{N}(0, \overline{\Sigma}_{11})` of
`symCoupledEquilibriumMeasure a k` for `a < 0` and `0 < k`. -/
theorem symCoupledEquilibriumMeasure_eq_gaussianReal {a k : ℝ} (ha : a < 0) (hk : 0 < k) :
    symCoupledEquilibriumMeasure a k =
      gaussianReal 0 (NNReal.mk (symCoupledInfVar₁₁ a k) (symCoupledInfVar₁₁_pos ha hk).le) := by
  rw [symCoupledEquilibriumMeasure_def, ornsteinUhlenbeckStationaryMeasure_def]
  congr 1; apply NNReal.coe_injective
  have hD : 0 ≤ 2 * symCoupledReducedDiff a k := by linarith [symCoupledReducedDiff_pos ha hk]
  rw [Real.sq_sqrt hD, symCoupledReducedDiff_def,
    show 2 * (-a * symCoupledInfVar₁₁ a k) / (2 * -a) = symCoupledInfVar₁₁ a k by
      field_simp [ha.ne],
    Real.coe_toNNReal _ (symCoupledInfVar₁₁_pos ha hk).le, NNReal.coe_mk]

/-- Invariance of `symCoupledEquilibriumMeasure a k` under `reducedCoupledOUKernel a k t`. -/
theorem invariant_reducedCoupledOUKernel {a k : ℝ} (ha : a < 0) {t : ℝ} (ht : 0 ≤ t) :
    (reducedCoupledOUKernel a k t).Invariant (symCoupledEquilibriumMeasure a k) := by
  rw [reducedCoupledOUKernel_def, symCoupledEquilibriumMeasure_def]
  exact invariant_ornsteinUhlenbeckKernel (neg_pos.mpr ha) ht 0 _

/-- The first-coordinate marginal of `N(0, linearDiffusionInfCov (symCoupledDriftMatrix a k) 1)`
equals `symCoupledEquilibriumMeasure a k`. -/
theorem map_eval_zero_multivariateGaussian_linearDiffusionInfCov_symCoupled
    {a k : ℝ} (ha : a < 0) (hk : 0 < k) :
    (multivariateGaussian 0 (linearDiffusionInfCov (symCoupledDriftMatrix a k) 1)).map
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) =
      symCoupledEquilibriumMeasure a k := by
  have hpsd : (linearDiffusionInfCov (symCoupledDriftMatrix a k) 1).PosSemidef :=
    posSemidef_linearDiffusionInfCov (symCoupledDriftMatrix a k) Matrix.PosDef.one.posSemidef
  rw [(measurePreserving_eval_multivariateGaussian hpsd (i := 0)).map_eq,
    linearDiffusionInfCov_symCoupled ha hk, twoByTwo_apply_zero_zero,
    symCoupledEquilibriumMeasure_eq_gaussianReal ha hk]
  simp only [PiLp.zero_apply]
  congr 1; exact Real.toNNReal_of_nonneg (symCoupledInfVar₁₁_pos ha hk).le

/-- **Exact 1D Gaussian `W₂²` distance** between `\rho_1(t)` and `\hat{\rho}_1(t)` for
`a < 0`, `0 < k`, and `t ≥ 0`. -/
theorem wassersteinEDist_sq_symCoupled {a k : ℝ} (ha : a < 0) (hk : 0 < k) (x₁ x₂ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.wassersteinEDist 2 (symCoupledMarginalLaw a k x₁ x₂ t)
        (reducedCoupledOUKernel a k t x₁)).toReal ^ 2 =
      (symCoupledMean₁ a k x₁ x₂ t - Real.exp (a * t) * x₁) ^ 2 +
        (Real.sqrt (symCoupledVar₁₁ a k t) -
          Real.sqrt (symCoupledInfVar₁₁ a k * (1 - Real.exp (2 * a * t)))) ^ 2 := by
  rw [symCoupledMarginalLaw_eq_gaussianReal ha hk x₁ x₂ ht,
    reducedCoupledOUKernel_eq_gaussianReal ha hk x₁ ht,
    wassersteinEDist_two_gaussianReal_toReal_sq]
  rfl

end SymmetricCoupledOscillators


end Papers.arxiv_2304_00307

end
