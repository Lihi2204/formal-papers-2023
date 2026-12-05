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
public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.GaussianMoments
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Analysis.Matrix.LogDet
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# Explicit Gaussian Solutions, Fokker–Planck PDE, and Long-Time Equilibrium of Linear Diffusions

This module formalizes the explicit Gaussian solution, classical Fokker–Planck PDE verification,
long-time weak and `W₂` equilibrium convergence, repaired continuous Lyapunov equation, and sign
erratum counterexample for the general linear drift–diffusion equation from Section 2.2 of
Colangeli, Duong, and Muntean (`error.tex`, `arXiv:2304.00307`):
$$\partial_t \rho = -\mathrm{div}(C x \rho) + \mathrm{div}(D \nabla \rho), \qquad
\rho(0) = \mathcal{N}(\mu_0, \Sigma_0).$$

## Main declarations

- **Mean, covariance, law, and density**: `Papers.arxiv_2304_00307.linearDiffusionMean`,
  `Papers.arxiv_2304_00307.linearDiffusionMean_def`,
  `Papers.arxiv_2304_00307.linearDiffusionMean_zero`,
  `Papers.arxiv_2304_00307.linearDiffusionCov`,
  `Papers.arxiv_2304_00307.linearDiffusionCov_def`,
  `Papers.arxiv_2304_00307.linearDiffusionCov_zero`,
  `Papers.arxiv_2304_00307.linearDiffusionInfCov`,
  `Papers.arxiv_2304_00307.linearDiffusionInfCov_def`,
  `Papers.arxiv_2304_00307.linearDiffusionLaw`,
  `Papers.arxiv_2304_00307.linearDiffusionLaw_def`,
  `Papers.arxiv_2304_00307.linearDiffusionLaw_zero`,
  `Papers.arxiv_2304_00307.isGaussian_linearDiffusionLaw`,
  `Papers.arxiv_2304_00307.linearDiffusionDensity`,
  `Papers.arxiv_2304_00307.linearDiffusionDensity_def`,
  `Papers.arxiv_2304_00307.linearDiffusionDensity_pos`,
  `Papers.arxiv_2304_00307.linearDiffusionDensity_nonneg`.
- **Bridges and positive definiteness**:
  `Papers.arxiv_2304_00307.linearDiffusionCov_eq_ouCovariance_diffSqrt`,
  `Papers.arxiv_2304_00307.linearDiffusionInfCov_eq_infiniteControllabilityGramian`,
  `Papers.arxiv_2304_00307.isSymm_linearDiffusionCov`,
  `Papers.arxiv_2304_00307.posSemidef_linearDiffusionCov`,
  `Papers.arxiv_2304_00307.posSemidef_linearDiffusionInfCov`,
  `Papers.arxiv_2304_00307.posDef_linearDiffusionCov_of_posDef`,
  `Papers.arxiv_2304_00307.posDef_linearDiffusionCov_of_isControllable`,
  `Papers.arxiv_2304_00307.posDef_linearDiffusionInfCov`,
  `Papers.arxiv_2304_00307.linearDiffusionLaw_eq_withDensity`,
  `Papers.arxiv_2304_00307.linearDiffusionDensity_eq_inv_sqrt_two_pi_det`.
- **Time derivatives**: `Papers.arxiv_2304_00307.hasDerivAt_linearDiffusionMean`,
  `Papers.arxiv_2304_00307.mul_integral_exp_smul_add_mul_transpose`,
  `Papers.arxiv_2304_00307.hasDerivAt_linearDiffusionCov`,
  `Papers.arxiv_2304_00307.hasDerivAt_inv_linearDiffusionCov`,
  `Papers.arxiv_2304_00307.hasDerivAt_log_det_linearDiffusionCov`.
- **Spatial calculus and Fokker–Planck PDE**: `Papers.arxiv_2304_00307.spatialPartial`,
  `Papers.arxiv_2304_00307.spatialPartial_def`,
  `Papers.arxiv_2304_00307.spatialPartial_eq_of_hasDerivAt`,
  `Papers.arxiv_2304_00307.spatialPartial_eq_fderiv`, `Papers.arxiv_2304_00307.spatialDiv`,
  `Papers.arxiv_2304_00307.spatialDiv_def`,
  `Papers.arxiv_2304_00307.spatialDiv_eq_sum_of_hasDerivAt`,
  `Papers.arxiv_2304_00307.hasDerivAt_linearDiffusionDensity_time`,
  `Papers.arxiv_2304_00307.hasDerivAt_linearDiffusionDensity_space`,
  `Papers.arxiv_2304_00307.spatialPartial_linearDiffusionDensity`,
  `Papers.arxiv_2304_00307.hasDerivAt_driftFlux_linearDiffusionDensity`,
  `Papers.arxiv_2304_00307.hasDerivAt_diffusionFlux_linearDiffusionDensity`,
  `Papers.arxiv_2304_00307.linearDiffusionDensity_solves_fokkerPlanck`,
  `Papers.arxiv_2304_00307.deriv_linearDiffusionDensity_eq_fokkerPlanck`.
- **Long-time convergence, Lyapunov equation, and sign erratum**:
  `Papers.arxiv_2304_00307.tendsto_linearDiffusionMean_atTop_zero`,
  `Papers.arxiv_2304_00307.tendsto_linearDiffusionCov_atTop`,
  `Papers.arxiv_2304_00307.tendsto_linearDiffusionLaw_atTop`,
  `Papers.arxiv_2304_00307.tendsto_wassersteinEDist_linearDiffusionLaw_atTop`,
  `Papers.arxiv_2304_00307.tendsto_wassersteinEDist_toReal_linearDiffusionLaw_atTop`,
  `Papers.arxiv_2304_00307.isHurwitzStable_lyapunov_eq`,
  `Papers.arxiv_2304_00307.not_paper_lyapunov_sign_finOne`.

## Source correspondence

- `error.tex` (`arXiv:2304.00307`), Section 2.2
  (`\label{sec: linear SDE}`, lines 150–182):
  - `\eqref{eq: linear diffusion}` (line 157): `Papers.arxiv_2304_00307.spatialPartial`,
    `Papers.arxiv_2304_00307.spatialDiv`,
    `Papers.arxiv_2304_00307.linearDiffusionDensity_solves_fokkerPlanck`,
    `Papers.arxiv_2304_00307.deriv_linearDiffusionDensity_eq_fokkerPlanck`.
  - `\label{lem: Gaussian sol}`, `\eqref{eq: MKEGaussian}` (lines 162–168):
    `Papers.arxiv_2304_00307.linearDiffusionLaw`,
    `Papers.arxiv_2304_00307.linearDiffusionDensity`,
    `Papers.arxiv_2304_00307.linearDiffusionLaw_eq_withDensity`,
    `Papers.arxiv_2304_00307.linearDiffusionDensity_eq_inv_sqrt_two_pi_det`,
    `Papers.arxiv_2304_00307.posDef_linearDiffusionCov_of_posDef`,
    `Papers.arxiv_2304_00307.posDef_linearDiffusionCov_of_isControllable`.
  - `\eqref{eq: MKE Gaussian mean-variance}` (lines 170–173):
    `Papers.arxiv_2304_00307.linearDiffusionMean`, `Papers.arxiv_2304_00307.linearDiffusionCov`.
  - Equilibrium and Lyapunov equation (lines 174–181):
    `Papers.arxiv_2304_00307.linearDiffusionInfCov`,
    `Papers.arxiv_2304_00307.tendsto_linearDiffusionMean_atTop_zero`,
    `Papers.arxiv_2304_00307.tendsto_linearDiffusionCov_atTop`,
    `Papers.arxiv_2304_00307.tendsto_linearDiffusionLaw_atTop`,
    `Papers.arxiv_2304_00307.tendsto_wassersteinEDist_linearDiffusionLaw_atTop`,
    `Papers.arxiv_2304_00307.isHurwitzStable_lyapunov_eq`,
    `Papers.arxiv_2304_00307.not_paper_lyapunov_sign_finOne`.

## Formalization Notes

In `error.tex` (Section 2.2, lines 162–182):
1. **Lyapunov sign discrepancy (line 180)**: prints `2D = C \Sigma_\infty + \Sigma_\infty C^T`
   for `\Sigma_\infty = 2 \int_0^\infty e^{sC} D e^{sC^T} ds`, whereas differentiation gives
   `C \Sigma_\infty + \Sigma_\infty C^T = -(2 \cdot D)` under `C.IsHurwitzStable`
   (`Papers.arxiv_2304_00307.isHurwitzStable_lyapunov_eq`); refuted at `d = 1, C = -1, D = 1`
   (`Papers.arxiv_2304_00307.not_paper_lyapunov_sign_finOne`).
2. **Typo `K` for `D` (line 174)**: "suitable conditions on `C` and `K`" refers to `D`; the
   precise condition is `C.IsHurwitzStable` (plus `S₀.PosSemidef`, `D.PosSemidef` for Gaussian
   and `W₂` limits).
3. **Implicit nondegeneracy in `\eqref{eq: MKEGaussian}` (line 167)**: requires `\Sigma(t).PosDef`,
   proved via `Papers.arxiv_2304_00307.posDef_linearDiffusionCov_of_posDef` or
   `Papers.arxiv_2304_00307.posDef_linearDiffusionCov_of_isControllable`.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace MatrixOrder Real RealInnerProductSpace

namespace Papers.arxiv_2304_00307

/-! ### 1. Mean, Covariance, Law, and Density Definitions -/

section Definitions

variable {d : ℕ}

/-- Explicit mean trajectory `\mu(t) = \exp(t C) \mu_0` of the linear drift–diffusion equation. -/
def linearDiffusionMean (C : Matrix (Fin d) (Fin d) ℝ) (μ₀ : EuclideanSpace ℝ (Fin d))
    (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (NormedSpace.exp (t • C)).toEuclideanLin μ₀

/-- Definitional expansion of `linearDiffusionMean`. -/
theorem linearDiffusionMean_def (C : Matrix (Fin d) (Fin d) ℝ) (μ₀ : EuclideanSpace ℝ (Fin d))
    (t : ℝ) :
    linearDiffusionMean C μ₀ t = (NormedSpace.exp (t • C)).toEuclideanLin μ₀ := rfl

/-- At `t = 0`, `linearDiffusionMean C μ₀ 0 = μ₀`. -/
@[simp, grind =]
theorem linearDiffusionMean_zero (C : Matrix (Fin d) (Fin d) ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin d)) : linearDiffusionMean C μ₀ 0 = μ₀ := by
  simp [linearDiffusionMean_def]

section CovarianceDefinitions

open scoped Matrix.Norms.L2Operator

/-- Explicit transient covariance `\Sigma(t) = e^{tC} S₀ e^{tCᵀ} + 2 ∫₀ᵗ e^{sC} D e^{sCᵀ} ds`
of the linear drift–diffusion equation. -/
def linearDiffusionCov (C D S₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  NormedSpace.exp (t • C) * S₀ * NormedSpace.exp (t • Cᵀ) +
    (2 : ℝ) • ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • C) * D * NormedSpace.exp (s • Cᵀ)

/-- Definitional expansion of `linearDiffusionCov`. -/
theorem linearDiffusionCov_def (C D S₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    linearDiffusionCov C D S₀ t =
      NormedSpace.exp (t • C) * S₀ * NormedSpace.exp (t • Cᵀ) +
        (2 : ℝ) • ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • C) * D * NormedSpace.exp (s • Cᵀ) := rfl

/-- At `t = 0`, `linearDiffusionCov C D S₀ 0 = S₀`. -/
@[simp, grind =]
theorem linearDiffusionCov_zero (C D S₀ : Matrix (Fin d) (Fin d) ℝ) :
    linearDiffusionCov C D S₀ 0 = S₀ := by simp [linearDiffusionCov_def]

/-- Invariant asymptotic covariance `\Sigma_\infty = 2 ∫₀^∞ e^{sC} D e^{sCᵀ} ds` of the
linear drift–diffusion equation. -/
def linearDiffusionInfCov (C D : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (2 : ℝ) • ∫ s in Set.Ici (0 : ℝ), NormedSpace.exp (s • C) * D * NormedSpace.exp (s • Cᵀ)

/-- Definitional expansion of `linearDiffusionInfCov`. -/
theorem linearDiffusionInfCov_def (C D : Matrix (Fin d) (Fin d) ℝ) :
    linearDiffusionInfCov C D =
      (2 : ℝ) • ∫ s in Set.Ici (0 : ℝ),
        NormedSpace.exp (s • C) * D * NormedSpace.exp (s • Cᵀ) := rfl

end CovarianceDefinitions

/-- Transient Gaussian law `N(linearDiffusionMean C μ₀ t, linearDiffusionCov C D S₀ t)` on
`EuclideanSpace ℝ (Fin d)`. -/
def linearDiffusionLaw (C D : Matrix (Fin d) (Fin d) ℝ) (μ₀ : EuclideanSpace ℝ (Fin d))
    (S₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian (linearDiffusionMean C μ₀ t) (linearDiffusionCov C D S₀ t)

/-- Definitional expansion of `linearDiffusionLaw`. -/
theorem linearDiffusionLaw_def (C D : Matrix (Fin d) (Fin d) ℝ) (μ₀ : EuclideanSpace ℝ (Fin d))
    (S₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    linearDiffusionLaw C D μ₀ S₀ t =
      multivariateGaussian (linearDiffusionMean C μ₀ t) (linearDiffusionCov C D S₀ t) := rfl

/-- At `t = 0`, `linearDiffusionLaw` reduces to `multivariateGaussian μ₀ S₀`. -/
@[simp, grind =]
theorem linearDiffusionLaw_zero (C D : Matrix (Fin d) (Fin d) ℝ) (μ₀ : EuclideanSpace ℝ (Fin d))
    (S₀ : Matrix (Fin d) (Fin d) ℝ) :
    linearDiffusionLaw C D μ₀ S₀ 0 = multivariateGaussian μ₀ S₀ := by
  simp [linearDiffusionLaw_def]

/-- Every `linearDiffusionLaw` is a Gaussian probability measure. -/
instance isGaussian_linearDiffusionLaw (C D : Matrix (Fin d) (Fin d) ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin d)) (S₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    IsGaussian (linearDiffusionLaw C D μ₀ S₀ t) := by
  rw [linearDiffusionLaw_def]; infer_instance

/-- Real-valued Gaussian density of the linear drift–diffusion solution at `(t, x)`. -/
def linearDiffusionDensity (C D : Matrix (Fin d) (Fin d) ℝ) (μ₀ : EuclideanSpace ℝ (Fin d))
    (S₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal
    (linearDiffusionMean C μ₀ t) (linearDiffusionCov C D S₀ t) x

/-- Definitional expansion of `linearDiffusionDensity`. -/
theorem linearDiffusionDensity_def (C D : Matrix (Fin d) (Fin d) ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin d)) (S₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    linearDiffusionDensity C D μ₀ S₀ t x =
      TauCeti.Probability.multivariateGaussianPDFReal
        (linearDiffusionMean C μ₀ t) (linearDiffusionCov C D S₀ t) x := rfl

/-- When `(linearDiffusionCov C D S₀ t).det > 0`, `linearDiffusionDensity` is strictly positive. -/
theorem linearDiffusionDensity_pos {C D S₀ : Matrix (Fin d) (Fin d) ℝ}
    {t : ℝ} (hdet : 0 < (linearDiffusionCov C D S₀ t).det)
    (μ₀ x : EuclideanSpace ℝ (Fin d)) : 0 < linearDiffusionDensity C D μ₀ S₀ t x :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos hdet _ x

/-- `linearDiffusionDensity` is everywhere nonnegative. -/
theorem linearDiffusionDensity_nonneg (C D : Matrix (Fin d) (Fin d) ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin d)) (S₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ linearDiffusionDensity C D μ₀ S₀ t x :=
  TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ x

end Definitions

/-! ### 2. Bridges to `HurwitzLyapunov`, Positive Definiteness, and Density Representation -/

section BridgesAndPosDef

variable {d : ℕ}

private lemma diffSqrt_mul_transpose_self {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) :
    diffSqrt A * (diffSqrt A)ᵀ = (2 : ℝ) • A := by
  rw [(diffSqrt_isSymm A).eq, diffSqrt_mul_self hA]

/-- For positive-semidefinite `D`, `linearDiffusionCov C D S₀ t` coincides with
`Matrix.ouCovariance C (diffSqrt D) S₀ t`. -/
theorem linearDiffusionCov_eq_ouCovariance_diffSqrt (C : Matrix (Fin d) (Fin d) ℝ)
    {D : Matrix (Fin d) (Fin d) ℝ} (S₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (hD : D.PosSemidef) :
    linearDiffusionCov C D S₀ t = Matrix.ouCovariance C (diffSqrt D) S₀ t := by
  open scoped Matrix.Norms.L2Operator in
  rw [linearDiffusionCov_def, Matrix.ouCovariance_def, Matrix.continuousControllabilityGramian_def,
    diffSqrt_mul_transpose_self hD, ← intervalIntegral.integral_smul]
  congr 1
  exact intervalIntegral.integral_congr fun s _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]

/-- For positive-semidefinite `D`, `linearDiffusionInfCov C D` coincides with
`Matrix.infiniteControllabilityGramian C (diffSqrt D)`. -/
theorem linearDiffusionInfCov_eq_infiniteControllabilityGramian (C : Matrix (Fin d) (Fin d) ℝ)
    {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.PosSemidef) :
    linearDiffusionInfCov C D = Matrix.infiniteControllabilityGramian C (diffSqrt D) := by
  open scoped Matrix.Norms.L2Operator in
  rw [linearDiffusionInfCov_def, Matrix.infiniteControllabilityGramian_def,
    diffSqrt_mul_transpose_self hD, ← MeasureTheory.integral_smul]
  exact setIntegral_congr_fun measurableSet_Ici fun s _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]

section L2SymmHelper

open scoped Matrix.Norms.L2Operator

private lemma isSymm_linearDiffusionCov_aux (C : Matrix (Fin d) (Fin d) ℝ)
    {D S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.IsSymm) (hD : D.IsSymm) (t : ℝ) :
    (linearDiffusionCov C D S₀ t).IsSymm := by
  have hc : Continuous fun s : ℝ ↦ NormedSpace.exp (s • C) * D * NormedSpace.exp (s • Cᵀ) := by
    let : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℝ) := .restrictScalars ℚ ℝ _
    exact ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).mul
      continuous_const).mul
      (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))
  let trCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℝ ℝ).toLinearMap.toContinuousLinearMap
  have htr_int :
      (∫ s in (0 : ℝ)..t, NormedSpace.exp (s • C) * D * NormedSpace.exp (s • Cᵀ))ᵀ =
        ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • C) * D * NormedSpace.exp (s • Cᵀ) := by
    have hcomm := trCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 t)
    change trCLM (∫ s in (0 : ℝ)..t, _) = _
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change (NormedSpace.exp (s • C) * D * NormedSpace.exp (s • Cᵀ))ᵀ =
      NormedSpace.exp (s • C) * D * NormedSpace.exp (s • Cᵀ)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.exp_transpose,
      ← Matrix.exp_transpose, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_transpose, hD.eq, Matrix.mul_assoc]
  rw [IsSymm, linearDiffusionCov_def, Matrix.transpose_add, Matrix.transpose_smul, htr_int,
    Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.exp_transpose, ← Matrix.exp_transpose,
    Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_transpose, hS₀.eq,
    Matrix.mul_assoc]

end L2SymmHelper

/-- If `S₀` and `D` are symmetric, then `linearDiffusionCov C D S₀ t` is symmetric for every
`t : ℝ`. -/
theorem isSymm_linearDiffusionCov (C : Matrix (Fin d) (Fin d) ℝ)
    {D S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.IsSymm) (hD : D.IsSymm) (t : ℝ) :
    (linearDiffusionCov C D S₀ t).IsSymm :=
  isSymm_linearDiffusionCov_aux C hS₀ hD t

/-- For `0 ≤ t`, if `S₀` and `D` are positive semidefinite, then `linearDiffusionCov C D S₀ t` is
positive semidefinite. -/
theorem posSemidef_linearDiffusionCov (C : Matrix (Fin d) (Fin d) ℝ)
    {D S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosSemidef) (hD : D.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) :
    (linearDiffusionCov C D S₀ t).PosSemidef := by
  rw [linearDiffusionCov_eq_ouCovariance_diffSqrt C S₀ t hD]
  exact Matrix.posSemidef_ouCovariance C (diffSqrt D) hS₀ ht

/-- If `D` is positive semidefinite, then `linearDiffusionInfCov C D` is positive semidefinite. -/
theorem posSemidef_linearDiffusionInfCov (C : Matrix (Fin d) (Fin d) ℝ)
    {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.PosSemidef) :
    (linearDiffusionInfCov C D).PosSemidef := by
  rw [linearDiffusionInfCov_eq_infiniteControllabilityGramian C hD]
  exact Matrix.posSemidef_infiniteControllabilityGramian C (diffSqrt D)

/-- First positive-definiteness criterion: if `S₀` is positive definite, `D` is positive
semidefinite, and `0 ≤ t`, then `linearDiffusionCov C D S₀ t` is positive definite. -/
theorem posDef_linearDiffusionCov_of_posDef (C : Matrix (Fin d) (Fin d) ℝ)
    {D S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) (hD : D.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) :
    (linearDiffusionCov C D S₀ t).PosDef := by
  rw [linearDiffusionCov_eq_ouCovariance_diffSqrt C S₀ t hD, Matrix.ouCovariance_def]
  have hconj : NormedSpace.exp (t • Cᵀ) = (NormedSpace.exp (t • C))ᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.exp_transpose, Matrix.transpose_smul]
  have hinj : Function.Injective (fun v : Fin d → ℝ ↦ v ᵥ* NormedSpace.exp (t • C)) := by
    intro v₁ v₂ h
    change v₁ ᵥ* NormedSpace.exp (t • C) = v₂ ᵥ* NormedSpace.exp (t • C) at h
    have hmul : (v₁ ᵥ* NormedSpace.exp (t • C)) ᵥ* NormedSpace.exp (-(t • C)) =
        (v₂ ᵥ* NormedSpace.exp (t • C)) ᵥ* NormedSpace.exp (-(t • C)) := by rw [h]
    have hinv : NormedSpace.exp (t • C) * NormedSpace.exp (-(t • C)) = 1 := by
      open scoped Matrix.Norms.L2Operator in
      rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (t • C)).neg_right, add_neg_cancel,
        NormedSpace.exp_zero]
    simpa only [Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one] using hmul
  have h1 : (NormedSpace.exp (t • C) * S₀ * NormedSpace.exp (t • Cᵀ)).PosDef := by
    rw [hconj]
    exact hS₀.mul_mul_conjTranspose_same hinj
  exact h1.add_posSemidef (Matrix.posSemidef_continuousControllabilityGramian C (diffSqrt D) ht)

/-- Second (Kalman-hypoelliptic) positive-definiteness criterion: if `S₀` and `D` are positive
semidefinite, `(C, diffSqrt D)` is controllable, and `0 < t`, then `linearDiffusionCov C D S₀ t`
is positive definite. -/
theorem posDef_linearDiffusionCov_of_isControllable (C : Matrix (Fin d) (Fin d) ℝ)
    {D S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosSemidef) (hD : D.PosSemidef)
    (hctrl : C.IsControllable (diffSqrt D)) {t : ℝ} (ht : 0 < t) :
    (linearDiffusionCov C D S₀ t).PosDef := by
  rw [linearDiffusionCov_eq_ouCovariance_diffSqrt C S₀ t hD, Matrix.ouCovariance_def]
  have hconj : NormedSpace.exp (t • Cᵀ) = (NormedSpace.exp (t • C))ᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.exp_transpose, Matrix.transpose_smul]
  have h1 : (NormedSpace.exp (t • C) * S₀ * NormedSpace.exp (t • Cᵀ)).PosSemidef := by
    rw [hconj]
    exact hS₀.mul_mul_conjTranspose_same (NormedSpace.exp (t • C))
  have h2 : (Matrix.continuousControllabilityGramian C (diffSqrt D) t).PosDef :=
    hctrl.posDef_continuousControllabilityGramian ht
  rw [add_comm]
  exact h2.add_posSemidef h1

/-- If `C` is Hurwitz stable, `D` is positive semidefinite, and `(C, diffSqrt D)` is controllable,
then `linearDiffusionInfCov C D` is positive definite. -/
theorem posDef_linearDiffusionInfCov {C D : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsHurwitzStable)
    (hD : D.PosSemidef) (hctrl : C.IsControllable (diffSqrt D)) :
    (linearDiffusionInfCov C D).PosDef := by
  rw [linearDiffusionInfCov_eq_infiniteControllabilityGramian C hD]
  exact hC.posDef_infiniteControllabilityGramian hctrl

/-- Whenever `linearDiffusionCov C D S₀ t` is positive definite, `linearDiffusionLaw C D μ₀ S₀ t`
is Lebesgue measure weighted by `ENNReal.ofReal (linearDiffusionDensity C D μ₀ S₀ t x)`. -/
theorem linearDiffusionLaw_eq_withDensity {C D S₀ : Matrix (Fin d) (Fin d) ℝ}
    {t : ℝ} (hCov : (linearDiffusionCov C D S₀ t).PosDef) (μ₀ : EuclideanSpace ℝ (Fin d)) :
    linearDiffusionLaw C D μ₀ S₀ t =
      volume.withDensity (fun x ↦ ENNReal.ofReal (linearDiffusionDensity C D μ₀ S₀ t x)) := by
  rw [linearDiffusionLaw_def, TauCeti.Probability.multivariateGaussian_eq_withDensity hCov]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.multivariateGaussianPDF_def, linearDiffusionDensity_def]

/-- Explicit Gaussian density formula matching `\eqref{eq: MKEGaussian}` whenever
`0 < (linearDiffusionCov C D S₀ t).det`. -/
theorem linearDiffusionDensity_eq_inv_sqrt_two_pi_det {C D S₀ : Matrix (Fin d) (Fin d) ℝ}
    {t : ℝ} (hdet : 0 < (linearDiffusionCov C D S₀ t).det)
    (μ₀ x : EuclideanSpace ℝ (Fin d)) :
    linearDiffusionDensity C D μ₀ S₀ t x =
      (Real.sqrt ((2 * π) ^ d * (linearDiffusionCov C D S₀ t).det))⁻¹ *
        Real.exp (-1 / 2 *
          ⟪x - linearDiffusionMean C μ₀ t,
            (linearDiffusionCov C D S₀ t)⁻¹.toEuclideanLin
              (x - linearDiffusionMean C μ₀ t)⟫) := by
  rw [linearDiffusionDensity_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin]
  have hpi_pow : (2 * π) ^ (-(d : ℝ) / 2) = (Real.sqrt ((2 * π) ^ d))⁻¹ := by
    rw [← Real.rpow_natCast (2 * π) d, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      ← Real.rpow_neg (by positivity)]
    congr 1
    ring
  have hdet_pow : (linearDiffusionCov C D S₀ t).det ^ (-(1 : ℝ) / 2) =
      (Real.sqrt (linearDiffusionCov C D S₀ t).det)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hdet.le]
    congr 1
    ring
  rw [hpi_pow, hdet_pow, Real.sqrt_mul (by positivity), mul_inv]
  congr 2
  ring

end BridgesAndPosDef


end Papers.arxiv_2304_00307

end
