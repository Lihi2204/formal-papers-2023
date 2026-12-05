module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Bao, Zezhong Zhang, Guannan Zhang, "A
   Unified Filter Method for Jointly Estimating State and Parameters of Stochastic Dynamical
   Systems via the Ensemble Score Filter", arXiv:2312.10503 (v1),
   https://arxiv.org/abs/2312.10503v1. Original paper copyright (c) 2023 the author(s) (including
   UT-Battelle, LLC under US DOE contract DE-AC05-00OR22725), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.EnsembleFilter
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckSmoothing.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density

/-!
# Score-Based Diffusion Schedule, Analytic Score Marginalization, and Ensemble Score Filter

This module formalizes the score-based diffusion framework and training-free Ensemble Score Filter
(EnSF) score approximations under standard Lean axioms:
1. **Linear diffusion schedule, drift, and diffusion coefficients**: `ensfAlpha`, `ensfBeta`,
   `ensfDrift`, `ensfDiffusionSq`, closed forms on $t < 1$, positivity on $(0, 1)$, and conditional
   mean/variance ODEs connecting drift and diffusion to $\mathcal{N}(\alpha_t z_0, \beta_t^2 I_d)$.
2. **Gaussian transition density, marginal density, analytic score, and boundary limits**:
   `diffusionCondPDF`, its bridge to `TauCeti.Probability.multivariateGaussianPDFReal` and unit
   integral, `diffusionMarginalPDF`, `diffusionWeight`, `analyticScore`, differentiation under the
   integral sign, marginalized score identity, exact evaluation at $t = 1$, left-hand limits as
   $t \to 1^-$ to $\mathcal{N}(0, I_d)$ and $-z$, and right-hand limits as $t \to 0^+$ recovering
   $q_0(z)$ and $\nabla \log q_0(z)$.
3. **Forward and reverse-time Fokker--Planck PDE identities**: `spatialDiv`, `spatialLaplacian`,
   `reverseDrift`, the forward Fokker--Planck PDE for `diffusionCondPDF` on $(0, 1)$, and
   equivalence between forward and reverse-time Fokker--Planck operators on positive $C^2$
   densities.
4. **Training-free ensemble prior score, SLLN consistency, and damped posterior score**:
   `ensembleScoreWeight`, `ensemblePriorScore`, exact mixture-score identity, terminal $t = 1$
   identity, almost-sure SLLN consistency as $N \to \infty$, `IsDampingFunction`, `linearDamping`,
   and `dampedPosteriorScore`.

## Main declarations

* `ensfAlpha`, `ensfBeta`, `ensfDrift`, `ensfDiffusionSq`, `ensfDrift_eq_of_lt_one`,
  `ensfDiffusionSq_eq_of_lt_one`, `ensfDiffusionSq_pos`, `hasDerivAt_ensfAlpha_smul`,
  `hasDerivAt_ensfBeta_sq`.
* `diffusionCondPDF`, `diffusionCondPDF_eq_multivariateGaussianPDFReal`,
  `integral_diffusionCondPDF_eq_one`, `diffusionMarginalPDF`, `diffusionWeight`, `analyticScore`,
  `diffusionMarginalPDF_pos`, `integral_diffusionMarginalPDF_eq_one`,
  `integral_diffusionWeight_mul_eq_one`, `hasGradientAt_diffusionMarginalPDF`,
  `analyticScore_eq_integral`.
* `diffusionMarginalPDF_one`, `analyticScore_one`, `tendsto_diffusionCondPDF_nhdsWithin_one`,
  `tendsto_diffusionMarginalPDF_nhdsWithin_one`, `tendsto_analyticScore_nhdsWithin_one`,
  `tendsto_diffusionMarginalPDF_nhdsWithin_zero`, `tendsto_analyticScore_nhdsWithin_zero`.
* `spatialDiv`, `spatialLaplacian`, `reverseDrift`, `deriv_diffusionCondPDF_eq_fokkerPlanck`,
  `fokkerPlanck_forward_eq_reverse`.
* `ensembleScoreWeight`, `ensemblePriorScore`, `ensemblePriorScore_eq_gradient_log`,
  `ensemblePriorScore_one`, `ae_tendsto_ensemblePriorScore`, `IsDampingFunction`,
  `linearDamping`, `dampedPosteriorScore`, `dampedPosteriorScore_zero`,
  `dampedPosteriorScore_zero_eq_posterior_score`, `dampedPosteriorScore_one`,
  `dampedPosteriorScore_ensemblePriorScore_one`.

## Source correspondence

Source file: `United_Filter_arXiv.tex` (`arXiv:2312.10503v1`,
Section 3.1, lines 254--333):
* ,  (lines 258--267): `spatialDiv`, `spatialLaplacian`,
  `reverseDrift`, `deriv_diffusionCondPDF_eq_fokkerPlanck`, `fokkerPlanck_forward_eq_reverse`.
*  and schedule/kernel lines 270--286: `ensfAlpha`, `ensfBeta`,
  `ensfDrift`, `ensfDiffusionSq`, `diffusionCondPDF`, `diffusionMarginalPDF`, `diffusionWeight`,
  `analyticScore`, `analyticScore_eq_integral`, and $t \to 1^-$ / $t \to 0^+$ boundary limits.
*  (lines 300--306): `ensembleScoreWeight`, `ensemblePriorScore`,
  `ensemblePriorScore_eq_gradient_log`, `ae_tendsto_ensemblePriorScore`.
*  and boundary analysis (lines 310--329): `IsDampingFunction`,
  `linearDamping`, `dampedPosteriorScore`, `dampedPosteriorScore_zero`,
  `dampedPosteriorScore_zero_eq_posterior_score`, `dampedPosteriorScore_one`,
  `dampedPosteriorScore_ensemblePriorScore_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_10503

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Real
open scoped ENNReal Gradient RealInnerProductSpace Topology

/-! ### 1. Linear Diffusion Schedule, Drift, and Diffusion Coefficients -/

/-- Linear mean-scaling schedule $\alpha_t = 1 - t$ for pseudo-time $t \in \mathbb{R}$. -/
def ensfAlpha (t : ℝ) : ℝ := 1 - t
/-- Definitional unfolding of `ensfAlpha`. -/
lemma ensfAlpha_def : ensfAlpha = fun t ↦ 1 - t := rfl
/-- Pointwise evaluation of `ensfAlpha t`. -/
@[simp, grind =] lemma ensfAlpha_apply (t : ℝ) : ensfAlpha t = 1 - t := rfl

/-- Strict positivity of `ensfAlpha t` for $t < 1$. -/
theorem ensfAlpha_pos {t : ℝ} (ht : t < 1) : 0 < ensfAlpha t := by simp; linarith

/-- Linear standard-deviation schedule $\beta_t = t$ for pseudo-time $t \in \mathbb{R}$. -/
def ensfBeta (t : ℝ) : ℝ := t
/-- Definitional unfolding of `ensfBeta`. -/
lemma ensfBeta_def : ensfBeta = fun t ↦ t := rfl
/-- Pointwise evaluation of `ensfBeta t`. -/
@[simp, grind =] lemma ensfBeta_apply (t : ℝ) : ensfBeta t = t := rfl

/-- Strict positivity of `ensfBeta t` for $0 < t$. -/
theorem ensfBeta_pos {t : ℝ} (ht : 0 < t) : 0 < ensfBeta t := ht

/-- Forward SDE drift coefficient $b(t) = \frac{d \log \alpha_t}{dt}$. -/
noncomputable def ensfDrift (t : ℝ) : ℝ := deriv (fun s ↦ Real.log (ensfAlpha s)) t
/-- Definitional unfolding of `ensfDrift`. -/
lemma ensfDrift_def (t : ℝ) : ensfDrift t = deriv (fun s ↦ Real.log (ensfAlpha s)) t := rfl

/-- Forward SDE squared diffusion coefficient
$\sigma^2(t) = \frac{d(\beta_t^2)}{dt} - 2 b(t) \beta_t^2$. -/
noncomputable def ensfDiffusionSq (t : ℝ) : ℝ :=
  deriv (fun s ↦ ensfBeta s ^ 2) t - 2 * ensfDrift t * ensfBeta t ^ 2
/-- Definitional unfolding of `ensfDiffusionSq`. -/
lemma ensfDiffusionSq_def (t : ℝ) :
    ensfDiffusionSq t = deriv (fun s ↦ ensfBeta s ^ 2) t - 2 * ensfDrift t * ensfBeta t ^ 2 := rfl

private theorem hasDerivAt_one_sub (t : ℝ) : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
  ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)

/-- Derivative of $s \mapsto \log \alpha_s$ at $t < 1$. -/
theorem hasDerivAt_log_ensfAlpha {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s ↦ Real.log (ensfAlpha s)) (-(1 - t)⁻¹) t :=
  ((hasDerivAt_one_sub t).log (by linarith)).congr_deriv (by ring)

/-- Explicit formula $b(t) = -(1 - t)^{-1}$ for `ensfDrift t` whenever $t < 1$. -/
theorem ensfDrift_eq_of_lt_one {t : ℝ} (ht : t < 1) : ensfDrift t = -(1 - t)⁻¹ :=
  (hasDerivAt_log_ensfAlpha ht).deriv

/-- Explicit formula $\sigma^2(t) = \frac{2t}{1 - t}$ for `ensfDiffusionSq t` whenever $t < 1$. -/
theorem ensfDiffusionSq_eq_of_lt_one {t : ℝ} (ht : t < 1) :
    ensfDiffusionSq t = 2 * t / (1 - t) := by
  have hpow : deriv (fun s : ℝ ↦ s ^ 2) t = 2 * t := by simp
  have hne : 1 - t ≠ 0 := by linarith
  rw [ensfDiffusionSq_def, ensfDrift_eq_of_lt_one ht]
  simp only [ensfBeta_apply, hpow]; field_simp [hne]; ring

/-- Strict positivity $\sigma^2(t) > 0$ on the open pseudo-time interval $t \in (0, 1)$. -/
theorem ensfDiffusionSq_pos {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) : 0 < ensfDiffusionSq t := by
  have hsub : 0 < 1 - t := by linarith
  rw [ensfDiffusionSq_eq_of_lt_one ht₁]; positivity

/-- Conditional mean ODE $\frac{d}{dt}(\alpha_t z_0) = b(t) (\alpha_t z_0)$ for $t < 1$. -/
theorem hasDerivAt_ensfAlpha_smul {d : ℕ} {t : ℝ} (ht : t < 1) (z₀ : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ ensfAlpha s • z₀) (ensfDrift t • (ensfAlpha t • z₀)) t := by
  have hne : 1 - t ≠ 0 := by linarith
  refine ((hasDerivAt_one_sub t).smul_const z₀).congr_deriv ?_
  rw [ensfDrift_eq_of_lt_one ht, ensfAlpha_apply, smul_smul, neg_mul, inv_mul_cancel₀ hne]

/-- Conditional variance ODE $\frac{d}{dt}(\beta_t^2) = 2 b(t) \beta_t^2 + \sigma^2(t)$. -/
theorem hasDerivAt_ensfBeta_sq (t : ℝ) :
    HasDerivAt (fun s ↦ ensfBeta s ^ 2)
      (2 * ensfDrift t * ensfBeta t ^ 2 + ensfDiffusionSq t) t := by
  refine (hasDerivAt_pow 2 t).congr_deriv ?_
  have hpow : deriv (fun s : ℝ ↦ s ^ 2) t = 2 * t := by simp
  rw [ensfDiffusionSq_def]; simp only [ensfBeta_apply, hpow]; ring

/-! ### 2. Transition Density, Marginal Density, Analytic Score, and Boundary Limits -/

/-- Conditional isotropic Gaussian transition density
$Q_t(z \mid z_0) = (2\pi \beta^2)^{-d/2} \exp(-\|z - \alpha z_0\|^2 / (2\beta^2))$ for $\beta > 0$
(and $0$ for $\beta \le 0$). -/
noncomputable def diffusionCondPDF {d : ℕ} (α β : ℝ) (z z₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < β then
    (2 * Real.pi * β ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖z - α • z₀‖ ^ 2 / (2 * β ^ 2))
  else 0
/-- Definitional unfolding of `diffusionCondPDF`. -/
lemma diffusionCondPDF_def {d : ℕ} (α β : ℝ) (z z₀ : EuclideanSpace ℝ (Fin d)) :
    diffusionCondPDF α β z z₀ =
      if 0 < β then
        (2 * Real.pi * β ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖z - α • z₀‖ ^ 2 / (2 * β ^ 2))
      else 0 := rfl

/-- Closed-form expression for `diffusionCondPDF` when $\beta > 0$. -/
theorem diffusionCondPDF_of_pos {d : ℕ} {β : ℝ} (hβ : 0 < β) (α : ℝ)
    (z z₀ : EuclideanSpace ℝ (Fin d)) :
    diffusionCondPDF α β z z₀ =
      (2 * Real.pi * β ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖z - α • z₀‖ ^ 2 / (2 * β ^ 2)) := by
  simp [diffusionCondPDF_def, hβ]

/-- Vanishing of `diffusionCondPDF` when $\beta \le 0$. -/
@[simp] theorem diffusionCondPDF_of_nonpos {d : ℕ} {β : ℝ} (hβ : β ≤ 0) (α : ℝ)
    (z z₀ : EuclideanSpace ℝ (Fin d)) : diffusionCondPDF α β z z₀ = 0 := by
  simp [diffusionCondPDF_def, not_lt.mpr hβ]

/-- Strict positivity of `diffusionCondPDF` for $\beta > 0$. -/
theorem diffusionCondPDF_pos {d : ℕ} {β : ℝ} (hβ : 0 < β) (α : ℝ)
    (z z₀ : EuclideanSpace ℝ (Fin d)) : 0 < diffusionCondPDF α β z z₀ := by
  rw [diffusionCondPDF_of_pos hβ]; positivity

/-- Nonnegativity of `diffusionCondPDF` for all parameters. -/
theorem diffusionCondPDF_nonneg {d : ℕ} (α β : ℝ) (z z₀ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ diffusionCondPDF α β z z₀ := by
  rcases le_or_gt β 0 with hβ | hβ
  · simp [hβ]
  · exact (diffusionCondPDF_pos hβ α z z₀).le

/-- Uniform upper bound $Q_t(z \mid z_0) \le (2\pi \beta^2)^{-d/2}$ for $\beta > 0$. -/
theorem diffusionCondPDF_le {d : ℕ} {β : ℝ} (hβ : 0 < β) (α : ℝ)
    (z z₀ : EuclideanSpace ℝ (Fin d)) :
    diffusionCondPDF α β z z₀ ≤ (2 * Real.pi * β ^ 2) ^ (-(d : ℝ) / 2) := by
  rw [diffusionCondPDF_of_pos hβ]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

private theorem continuous_gaussian_uncurry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c α β : ℝ) : Continuous (fun p : E × E ↦ c * Real.exp (-‖p.1 - α • p.2‖ ^ 2 / (2 * β ^ 2))) :=
  by fun_prop

private theorem continuous_gaussian_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c α β : ℝ) (z₀ : E) :
    Continuous (fun z : E ↦ c * Real.exp (-‖z - α • z₀‖ ^ 2 / (2 * β ^ 2))) := by fun_prop

private theorem continuous_gaussian_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c α β : ℝ) (z : E) :
    Continuous (fun z₀ : E ↦ c * Real.exp (-‖z - α • z₀‖ ^ 2 / (2 * β ^ 2))) := by fun_prop

private theorem continuous_diffusionCondPDF_uncurry {d : ℕ} (α β : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      diffusionCondPDF α β p.1 p.2) := by
  by_cases hβ : 0 < β
  · simp_rw [diffusionCondPDF_of_pos hβ]; exact continuous_gaussian_uncurry _ α β
  · simp_rw [diffusionCondPDF_of_nonpos (le_of_not_gt hβ)]; exact continuous_const

private theorem continuous_diffusionCondPDF_left {d : ℕ} (α β : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) : Continuous (fun z ↦ diffusionCondPDF α β z z₀) := by
  by_cases hβ : 0 < β
  · simp_rw [diffusionCondPDF_of_pos hβ]; exact continuous_gaussian_left _ α β z₀
  · simp_rw [diffusionCondPDF_of_nonpos (le_of_not_gt hβ)]; exact continuous_const

private theorem continuous_diffusionCondPDF_right {d : ℕ} (α β : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : Continuous (fun z₀ ↦ diffusionCondPDF α β z z₀) := by
  by_cases hβ : 0 < β
  · simp_rw [diffusionCondPDF_of_pos hβ]; exact continuous_gaussian_right _ α β z
  · simp_rw [diffusionCondPDF_of_nonpos (le_of_not_gt hβ)]; exact continuous_const

private theorem continuous_affine_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (z : E) : Continuous (fun x : E ↦ a • z + b • x) := by fun_prop

private theorem continuous_const_smul_map {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) {f : X → E} (hf : Continuous f) :
    Continuous (fun x ↦ c • f x) := continuous_const.smul hf

private theorem continuous_sub_smul_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c α : ℝ) (z : E) : Continuous (fun x : E ↦ c • (z - α • x)) := by fun_prop

private theorem continuousAt_shift_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z u : E) : ContinuousAt (fun t : ℝ ↦ (1 - t)⁻¹ • (z + t • u)) 0 :=
  (ContinuousAt.inv₀ (by fun_prop) (by norm_num)).smul (by fun_prop)

private theorem tendsto_score_vec_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z z₀ : E) :
    Tendsto (fun t : ℝ ↦ -(t ^ 2)⁻¹ • (z - (1 - t) • z₀)) (𝓝[<] 1) (𝓝 (-z)) := by
  have hc1 : ContinuousAt (fun t : ℝ ↦ -(t ^ 2)⁻¹) 1 :=
    ContinuousAt.neg (ContinuousAt.inv₀ (by fun_prop) (by norm_num))
  have hc2 : ContinuousAt (fun t : ℝ ↦ z - (1 - t) • z₀) 1 := by fun_prop
  have hlim : Tendsto (fun t : ℝ ↦ -(t ^ 2)⁻¹ • (z - (1 - t) • z₀)) (𝓝[<] 1)
      (𝓝 (-((1 : ℝ) ^ 2)⁻¹ • (z - ((1 : ℝ) - 1) • z₀))) :=
    (hc1.smul hc2).tendsto.mono_left nhdsWithin_le_nhds
  have hz1 : -((1 : ℝ) ^ 2)⁻¹ • (z - ((1 : ℝ) - 1) • z₀) = -z := by simp
  exact hz1 ▸ hlim

/-- Exact identification of `diffusionCondPDF` with
`TauCeti.Probability.multivariateGaussianPDFReal` at mean $\alpha z_0$ and isotropic covariance
$\beta^2 I_d$ for $\beta > 0$. -/
theorem diffusionCondPDF_eq_multivariateGaussianPDFReal {d : ℕ} {β : ℝ} (hβ : 0 < β) (α : ℝ)
    (z z₀ : EuclideanSpace ℝ (Fin d)) :
    diffusionCondPDF α β z z₀ =
      TauCeti.Probability.multivariateGaussianPDFReal (α • z₀)
        ((β ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) z := by
  have hβ2 : (0 : ℝ) < β ^ 2 := sq_pos_of_pos hβ
  have hinv : ((β ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      (β ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    Matrix.inv_eq_right_inv <| by
      rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_inv_cancel₀ hβ2.ne', one_smul]
  have hdet : (((β ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det) ^ (-(1 : ℝ) / 2) =
      (β ^ 2) ^ (-(d : ℝ) / 2) := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
      ← Real.rpow_natCast (β ^ 2) d, ← Real.rpow_mul hβ2.le]
    congr 1; ring
  have hpref : (2 * Real.pi) ^ (-(d : ℝ) / 2) * (β ^ 2) ^ (-(d : ℝ) / 2) =
      (2 * Real.pi * β ^ 2) ^ (-(d : ℝ) / 2) :=
    (Real.mul_rpow (by positivity) hβ2.le).symm
  have hquad : ⟪z - α • z₀,
      (((β ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹).toEuclideanLin (z - α • z₀)⟫ =
      (β ^ 2)⁻¹ * ‖z - α • z₀‖ ^ 2 := by
    rw [hinv, map_smul, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [diffusionCondPDF_of_pos hβ, TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin]; rw [hdet, hpref, hquad]; congr 2; ring

/-- At $(\alpha, \beta) = (0, 1)$, `diffusionCondPDF` coincides with the standard multivariate
Gaussian density $\mathcal{N}(0, I_d)$. -/
theorem diffusionCondPDF_zero_one {d : ℕ} (z z₀ : EuclideanSpace ℝ (Fin d)) :
    diffusionCondPDF 0 1 z z₀ = TauCeti.Probability.multivariateGaussianPDFReal 0 1 z := by
  simpa using diffusionCondPDF_eq_multivariateGaussianPDFReal zero_lt_one 0 z z₀

private theorem map_add_smul_stdGaussian_eq_diffusionCondPDF {d : ℕ} {β : ℝ} (hβ : 0 < β) (α : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun w ↦ α • z₀ + β • w) =
      volume.withDensity fun z ↦ ENNReal.ofReal (diffusionCondPDF α β z z₀) := by
  rw [PaperLib.ProbabilityTheory.map_add_smul_stdGaussian hβ (α • z₀)]
  refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only; rw [finrank_euclideanSpace_fin, diffusionCondPDF_of_pos hβ]

/-- Lebesgue integrability of $z \mapsto Q_t(z \mid z_0)$ for $\beta > 0$. -/
theorem integrable_diffusionCondPDF_left {d : ℕ} {β : ℝ} (hβ : 0 < β) (α : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) : Integrable (fun z ↦ diffusionCondPDF α β z z₀) volume :=
  TauCeti.Probability.integrable_of_eq_withDensity
    (map_add_smul_stdGaussian_eq_diffusionCondPDF hβ α z₀)
    (continuous_diffusionCondPDF_left α β z₀).measurable.aemeasurable
    (ae_of_all _ fun z ↦ diffusionCondPDF_nonneg α β z z₀)

/-- Unit normalization $\int_{\mathbb{R}^d} Q_t(z \mid z_0)\,dz = 1$ for $\beta > 0$. -/
theorem integral_diffusionCondPDF_eq_one {d : ℕ} {β : ℝ} (hβ : 0 < β) (α : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) : ∫ z, diffusionCondPDF α β z z₀ = 1 := by
  have hlaw := map_add_smul_stdGaussian_eq_diffusionCondPDF hβ α z₀
  have h := TauCeti.Probability.integral_withDensity_ofReal
    (continuous_diffusionCondPDF_left α β z₀).measurable.aemeasurable
    (ae_of_all (volume : Measure (EuclideanSpace ℝ (Fin d)))
      fun z ↦ diffusionCondPDF_nonneg α β z z₀)
    (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, ← hlaw, integral_const, probReal_univ] at h
  exact h.symm

/-- Marginal diffused density $Q_t(z) = \int_{\mathbb{R}^d} Q_t(z \mid z_0) q_0(z_0)\,dz_0$. -/
noncomputable def diffusionMarginalPDF {d : ℕ} (α β : ℝ)
    (q₀ : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z₀, diffusionCondPDF α β z z₀ * q₀ z₀
/-- Definitional unfolding of `diffusionMarginalPDF`. -/
lemma diffusionMarginalPDF_def {d : ℕ} (α β : ℝ) (q₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    diffusionMarginalPDF α β q₀ z = ∫ z₀, diffusionCondPDF α β z z₀ * q₀ z₀ := rfl

/-- Marginalized importance weight $w_t(z, z_0) = Q_t(z \mid z_0) / Q_t(z)$. -/
noncomputable def diffusionWeight {d : ℕ} (α β : ℝ)
    (q₀ : EuclideanSpace ℝ (Fin d) → ℝ) (z z₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  diffusionCondPDF α β z z₀ / diffusionMarginalPDF α β q₀ z
/-- Definitional unfolding of `diffusionWeight`. -/
lemma diffusionWeight_def {d : ℕ} (α β : ℝ) (q₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z z₀ : EuclideanSpace ℝ (Fin d)) :
    diffusionWeight α β q₀ z z₀ =
      diffusionCondPDF α β z z₀ / diffusionMarginalPDF α β q₀ z := rfl

/-- Exact analytic score $S(z, t) = \nabla_z \log Q_t(z)$. -/
noncomputable def analyticScore {d : ℕ} (α β : ℝ) (q₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∇ (fun y ↦ Real.log (diffusionMarginalPDF α β q₀ y)) z
/-- Definitional unfolding of `analyticScore`. -/
lemma analyticScore_def {d : ℕ} (α β : ℝ) (q₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    analyticScore α β q₀ z = ∇ (fun y ↦ Real.log (diffusionMarginalPDF α β q₀ y)) z := rfl

private theorem integrable_diffusionCondPDF_mul {d : ℕ} {β : ℝ} (hβ : 0 < β) (α : ℝ)
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hq₀_int : Integrable q₀)
    (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z₀ ↦ diffusionCondPDF α β z z₀ * q₀ z₀) := by
  refine (hq₀_int.norm.const_mul ((2 * Real.pi * β ^ 2) ^ (-(d : ℝ) / 2))).mono'
    ((continuous_diffusionCondPDF_right α β z).aestronglyMeasurable.mul
      hq₀_int.aestronglyMeasurable) (ae_of_all _ fun z₀ ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (diffusionCondPDF_nonneg α β z z₀)]
  exact mul_le_mul_of_nonneg_right (diffusionCondPDF_le hβ α z z₀) (norm_nonneg _)

/-- Strict positivity $Q_t(z) > 0$ for $\beta > 0$ and any nonnegative integrable density $q_0$
with strictly positive total integral. -/
theorem diffusionMarginalPDF_pos {d : ℕ} {β : ℝ} (hβ : 0 < β) (α : ℝ)
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hq₀_nn : ∀ z₀, 0 ≤ q₀ z₀)
    (hq₀_int : Integrable q₀) (hq₀_pos : 0 < ∫ z₀, q₀ z₀) (z : EuclideanSpace ℝ (Fin d)) :
    0 < diffusionMarginalPDF α β q₀ z := by
  rw [diffusionMarginalPDF_def]
  have hsupp_pos : 0 < volume (Function.support q₀) :=
    (integral_pos_iff_support_of_nonneg hq₀_nn hq₀_int).mp hq₀_pos
  have hg_nn : 0 ≤ fun z₀ ↦ diffusionCondPDF α β z z₀ * q₀ z₀ := fun z₀ ↦
    mul_nonneg (diffusionCondPDF_nonneg α β z z₀) (hq₀_nn z₀)
  rw [integral_pos_iff_support_of_nonneg hg_nn (integrable_diffusionCondPDF_mul hβ α hq₀_int z)]
  have hsupp_eq : Function.support (fun z₀ ↦ diffusionCondPDF α β z z₀ * q₀ z₀) =
      Function.support q₀ := by ext z₀; simp [(diffusionCondPDF_pos hβ α z z₀).ne']
  rwa [hsupp_eq]

/-- Strict positivity $Q_t(z) > 0$ specialized to a unit-integral probability density $q_0$. -/
theorem diffusionMarginalPDF_pos_of_integral_eq_one {d : ℕ} {β : ℝ} (hβ : 0 < β) (α : ℝ)
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hq₀_nn : ∀ z₀, 0 ≤ q₀ z₀)
    (hq₀_int : Integrable q₀) (hq₀_one : ∫ z₀, q₀ z₀ = 1) (z : EuclideanSpace ℝ (Fin d)) :
    0 < diffusionMarginalPDF α β q₀ z :=
  diffusionMarginalPDF_pos hβ α hq₀_nn hq₀_int (by linarith) z

/-- Unit total mass $\int_{\mathbb{R}^d} Q_t(z)\,dz = 1$ for $\beta > 0$ whenever $q_0 \ge 0$ is a
unit-integral probability density. -/
theorem integral_diffusionMarginalPDF_eq_one {d : ℕ} {β : ℝ} (hβ : 0 < β) (α : ℝ)
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hq₀_nn : ∀ z₀, 0 ≤ q₀ z₀)
    (hq₀_int : Integrable q₀) (hq₀_one : ∫ z₀, q₀ z₀ = 1) :
    ∫ z, diffusionMarginalPDF α β q₀ z = 1 := by
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ diffusionCondPDF α β p.2 p.1 * q₀ p.1
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
    ((continuous_diffusionCondPDF_uncurry α β).comp continuous_swap).aestronglyMeasurable.mul
      (hq₀_int.aestronglyMeasurable.comp_fst)
  have hF_int : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨ae_of_all _ fun z₀ ↦ (integrable_diffusionCondPDF_left hβ α z₀).mul_const (q₀ z₀), ?_⟩
    have hnorm : (fun z₀ ↦ ∫ z, ‖diffusionCondPDF α β z z₀ * q₀ z₀‖) = q₀ := by
      ext z₀
      have hpt : (fun z ↦ ‖diffusionCondPDF α β z z₀ * q₀ z₀‖) =
          fun z ↦ diffusionCondPDF α β z z₀ * q₀ z₀ :=
        funext fun z ↦ Real.norm_of_nonneg
          (mul_nonneg (diffusionCondPDF_nonneg α β z z₀) (hq₀_nn z₀))
      rw [hpt, integral_mul_const, integral_diffusionCondPDF_eq_one hβ α z₀, one_mul]
    rwa [hnorm]
  calc ∫ z, diffusionMarginalPDF α β q₀ z
      = ∫ z, ∫ z₀, F (z₀, z) := rfl
    _ = ∫ z₀, ∫ z, F (z₀, z) := (integral_integral_swap hF_int).symm
    _ = ∫ z₀, (∫ z, diffusionCondPDF α β z z₀) * q₀ z₀ := by simp_rw [F, integral_mul_const]
    _ = ∫ z₀, q₀ z₀ := by simp_rw [integral_diffusionCondPDF_eq_one hβ α, one_mul]
    _ = 1 := hq₀_one

/-- Normalization $\int_{\mathbb{R}^d} w_t(z, z_0) q_0(z_0)\,dz_0 = 1$ for $\beta > 0$ and any
nonnegative integrable density $q_0$ with $\int q_0 > 0$. -/
theorem integral_diffusionWeight_mul_eq_one {d : ℕ} {β : ℝ} (hβ : 0 < β) (α : ℝ)
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hq₀_nn : ∀ z₀, 0 ≤ q₀ z₀)
    (hq₀_int : Integrable q₀) (hq₀_pos : 0 < ∫ z₀, q₀ z₀) (z : EuclideanSpace ℝ (Fin d)) :
    ∫ z₀, diffusionWeight α β q₀ z z₀ * q₀ z₀ = 1 := by
  have hm_pos := diffusionMarginalPDF_pos hβ α hq₀_nn hq₀_int hq₀_pos z
  have hrew : (fun z₀ ↦ diffusionWeight α β q₀ z z₀ * q₀ z₀) =
      fun z₀ ↦ (diffusionMarginalPDF α β q₀ z)⁻¹ * (diffusionCondPDF α β z z₀ * q₀ z₀) := by
    ext z₀; rw [diffusionWeight_def, div_eq_inv_mul, mul_assoc]
  rw [hrew, integral_const_mul, ← diffusionMarginalPDF_def, inv_mul_cancel₀ hm_pos.ne']

/-- Pointwise spatial gradient of $y \mapsto Q_t(y \mid z_0)$ for $\beta > 0$. -/
theorem hasGradientAt_diffusionCondPDF_left {d : ℕ} {β : ℝ} (hβ : 0 < β) (α : ℝ)
    (z z₀ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y ↦ diffusionCondPDF α β y z₀)
      (diffusionCondPDF α β z z₀ • (-(β ^ 2)⁻¹ • (z - α • z₀))) z := by
  let c : ℝ := (2 * Real.pi * β ^ 2) ^ (-(d : ℝ) / 2)
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ -(2 * β ^ 2)⁻¹ * ‖y - α • z₀‖ ^ 2
  have hnorm := TauCeti.hasGradientAt_norm_sq_sub (α • z₀) z
  have hq : HasGradientAt q (-(β ^ 2)⁻¹ • (z - α • z₀)) z := by
    rw [hasGradientAt_iff_hasFDerivAt] at hnorm ⊢
    refine (hnorm.const_mul (-(2 * β ^ 2)⁻¹)).congr_fderiv ?_
    ext w
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      toDual_apply_apply, real_inner_smul_left]
    field_simp [hβ.ne']
  have hexp := (Real.hasDerivAt_exp (q z)).comp_hasGradientAt hq
  have hscaled : HasGradientAt (fun y ↦ c * Real.exp (q y))
      (diffusionCondPDF α β z z₀ • (-(β ^ 2)⁻¹ • (z - α • z₀))) z := by
    rw [hasGradientAt_iff_hasFDerivAt] at hexp ⊢
    refine (hexp.const_mul c).congr_fderiv ?_
    ext w
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      toDual_apply_apply, real_inner_smul_left, diffusionCondPDF_of_pos hβ, q, c, neg_mul,
      ← div_eq_inv_mul, neg_div]
    ring
  have hfun : (fun y ↦ diffusionCondPDF α β y z₀) = fun y ↦ c * Real.exp (q y) := by
    ext y; rw [diffusionCondPDF_of_pos hβ]; simp only [c, q, neg_mul, ← div_eq_inv_mul, neg_div]
  rwa [hfun]

/-- Uniform global norm bound on the spatial gradient of `diffusionCondPDF` for $\beta > 0$. -/
theorem norm_diffusionCondPDF_gradient_le {d : ℕ} {β : ℝ} (hβ : 0 < β) (α : ℝ)
    (y z₀ : EuclideanSpace ℝ (Fin d)) :
    ‖diffusionCondPDF α β y z₀ • (-(β ^ 2)⁻¹ • (y - α • z₀))‖ ≤
      (2 * Real.pi * β ^ 2) ^ (-(d : ℝ) / 2) * β⁻¹ := by
  let r : ℝ := ‖y - α • z₀‖ / β
  have hr_exp : r * Real.exp (-r ^ 2 / 2) ≤ 1 := by
    have h1 : r ≤ Real.exp (r ^ 2 / 2) := by
      linarith [sq_nonneg (r - 1), Real.add_one_le_exp (r ^ 2 / 2)]
    calc r * Real.exp (-r ^ 2 / 2)
        ≤ Real.exp (r ^ 2 / 2) * Real.exp (-r ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, show r ^ 2 / 2 + -r ^ 2 / 2 = 0 by ring, Real.exp_zero]
  have hnorm :
      ‖diffusionCondPDF α β y z₀ • (-(β ^ 2)⁻¹ • (y - α • z₀))‖ =
        (2 * Real.pi * β ^ 2) ^ (-(d : ℝ) / 2) * β⁻¹ * (r * Real.exp (-r ^ 2 / 2)) := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (diffusionCondPDF_nonneg α β y z₀), norm_neg,
      Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg β)), diffusionCondPDF_of_pos hβ]
    have hexp : -‖y - α • z₀‖ ^ 2 / (2 * β ^ 2) = -r ^ 2 / 2 := by
      simp only [r, div_pow]; field_simp [hβ.ne']
    rw [hexp]; simp only [r]; field_simp [hβ.ne']
  rw [hnorm]; exact mul_le_of_le_one_right (by positivity) hr_exp

private theorem integrable_diffusionCondPDF_grad_mul {d : ℕ} {β : ℝ} (hβ : 0 < β) (α : ℝ)
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hq₀_int : Integrable q₀)
    (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z₀ ↦
      (diffusionCondPDF α β z z₀ * q₀ z₀) • (-(β ^ 2)⁻¹ • (z - α • z₀))) := by
  let C : ℝ := (2 * Real.pi * β ^ 2) ^ (-(d : ℝ) / 2) * β⁻¹
  have hmeas : AEStronglyMeasurable (fun z₀ ↦
      (diffusionCondPDF α β z z₀ * q₀ z₀) • (-(β ^ 2)⁻¹ • (z - α • z₀))) volume :=
    ((continuous_diffusionCondPDF_right α β z).aestronglyMeasurable.mul
      hq₀_int.aestronglyMeasurable).smul
      (continuous_sub_smul_vec (-(β ^ 2)⁻¹) α z).aestronglyMeasurable
  refine (hq₀_int.norm.const_mul C).mono' hmeas (ae_of_all _ fun z₀ ↦ ?_)
  have hrew : (diffusionCondPDF α β z z₀ * q₀ z₀) • (-(β ^ 2)⁻¹ • (z - α • z₀)) =
      q₀ z₀ • (diffusionCondPDF α β z z₀ • (-(β ^ 2)⁻¹ • (z - α • z₀))) := by
    rw [mul_comm, mul_smul]
  rw [hrew, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_diffusionCondPDF_gradient_le hβ α z z₀) (norm_nonneg _)

/-- Differentiation under the integral sign for `diffusionMarginalPDF α β q₀` when $\beta > 0$ and
$q_0$ is Lebesgue integrable (requiring no moment assumptions on $q_0$). -/
theorem hasGradientAt_diffusionMarginalPDF {d : ℕ} {β : ℝ} (hβ : 0 < β) (α : ℝ)
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hq₀_int : Integrable q₀)
    (z : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (diffusionMarginalPDF α β q₀)
      (∫ z₀, (diffusionCondPDF α β z z₀ * q₀ z₀) • (-(β ^ 2)⁻¹ • (z - α • z₀))) z := by
  let E := EuclideanSpace ℝ (Fin d)
  let L : E →L[ℝ] StrongDual ℝ E := (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  let v : E → E → E := fun y z₀ ↦
    (diffusionCondPDF α β y z₀ * q₀ z₀) • (-(β ^ 2)⁻¹ • (y - α • z₀))
  let C : ℝ := (2 * Real.pi * β ^ 2) ^ (-(d : ℝ) / 2) * β⁻¹
  have hv_int : Integrable (fun z₀ ↦ v z z₀) volume :=
    integrable_diffusionCondPDF_grad_mul hβ α hq₀_int z
  have hf_bound : ∀ᵐ z₀ ∂(volume : Measure E), ∀ y ∈ (Set.univ : Set E),
      ‖L (v y z₀)‖ ≤ C * ‖q₀ z₀‖ :=
    ae_of_all _ fun z₀ y _ ↦ by
      change ‖(toDual ℝ E) (v y z₀)‖ ≤ C * ‖q₀ z₀‖
      rw [LinearIsometryEquiv.norm_map]
      have hrew : v y z₀ =
          q₀ z₀ • (diffusionCondPDF α β y z₀ • (-(β ^ 2)⁻¹ • (y - α • z₀))) := by
        dsimp only [v]; rw [mul_comm, mul_smul]
      rw [hrew, norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_diffusionCondPDF_gradient_le hβ α y z₀)
        (norm_nonneg _)
  have hF_meas : ∀ᶠ y in 𝓝 z,
      AEStronglyMeasurable (fun z₀ ↦ diffusionCondPDF α β y z₀ * q₀ z₀) volume :=
    Eventually.of_forall fun y ↦
      (continuous_diffusionCondPDF_right α β y).aestronglyMeasurable.mul
        hq₀_int.aestronglyMeasurable
  have hF_int : Integrable (fun z₀ ↦ diffusionCondPDF α β z z₀ * q₀ z₀) volume :=
    integrable_diffusionCondPDF_mul hβ α hq₀_int z
  have hF'_meas : AEStronglyMeasurable (fun z₀ ↦ L (v z z₀)) volume :=
    L.continuous.comp_aestronglyMeasurable hv_int.aestronglyMeasurable
  have hdiff : ∀ᵐ z₀ ∂(volume : Measure E), ∀ y ∈ (Set.univ : Set E),
      HasFDerivAt (fun w ↦ diffusionCondPDF α β w z₀ * q₀ z₀) (L (v y z₀)) y :=
    ae_of_all _ fun z₀ y _ ↦ by
      have hg := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_diffusionCondPDF_left hβ α y z₀)
      refine (hg.mul_const (q₀ z₀)).congr_fderiv ?_
      change q₀ z₀ • (toDual ℝ E) (diffusionCondPDF α β y z₀ • (-(β ^ 2)⁻¹ • (y - α • z₀))) =
        (toDual ℝ E) ((diffusionCondPDF α β y z₀ * q₀ z₀) • (-(β ^ 2)⁻¹ • (y - α • z₀)))
      rw [← map_smul, smul_smul, mul_comm]
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem hF_meas hF_int
    hF'_meas hf_bound (hq₀_int.norm.const_mul C) hdiff
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp : (toDual ℝ E) (∫ z₀, v z z₀) = ∫ z₀, L (v z z₀) :=
    (L.integral_comp_comm hv_int).symm
  rwa [show (toDual ℝ E)
        (∫ z₀, (diffusionCondPDF α β z z₀ * q₀ z₀) • (-(β ^ 2)⁻¹ • (z - α • z₀))) =
      ∫ z₀, L (v z z₀) from hcomp]

/-- Analytic marginalized score identity
$S(z, t) = \int_{\mathbb{R}^d} -\frac{z - \alpha z_0}{\beta^2} w_t(z, z_0) q_0(z_0)\,dz_0$
for $\beta > 0$ and any nonnegative integrable density $q_0$ with $\int q_0 > 0$. -/
theorem analyticScore_eq_integral {d : ℕ} {β : ℝ} (hβ : 0 < β) (α : ℝ)
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hq₀_nn : ∀ z₀, 0 ≤ q₀ z₀)
    (hq₀_int : Integrable q₀) (hq₀_pos : 0 < ∫ z₀, q₀ z₀) (z : EuclideanSpace ℝ (Fin d)) :
    analyticScore α β q₀ z =
      ∫ z₀, (diffusionWeight α β q₀ z z₀ * q₀ z₀) • (-(β ^ 2)⁻¹ • (z - α • z₀)) := by
  have hm_pos := diffusionMarginalPDF_pos hβ α hq₀_nn hq₀_int hq₀_pos z
  have hlog : HasGradientAt (fun y ↦ Real.log (diffusionMarginalPDF α β q₀ y))
      ((diffusionMarginalPDF α β q₀ z)⁻¹ •
        ∫ z₀, (diffusionCondPDF α β z z₀ * q₀ z₀) • (-(β ^ 2)⁻¹ • (z - α • z₀))) z :=
    (Real.hasDerivAt_log hm_pos.ne').comp_hasGradientAt
      (hasGradientAt_diffusionMarginalPDF hβ α hq₀_int z)
  rw [analyticScore_def, hlog.gradient, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun z₀ ↦ ?_)
  dsimp only; rw [smul_smul, diffusionWeight_def, div_eq_inv_mul, mul_assoc]

/-- Analytic marginalized score identity specialized to unit-integral probability densities. -/
theorem analyticScore_eq_integral_of_integral_eq_one {d : ℕ} {β : ℝ} (hβ : 0 < β) (α : ℝ)
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hq₀_nn : ∀ z₀, 0 ≤ q₀ z₀)
    (hq₀_int : Integrable q₀) (hq₀_one : ∫ z₀, q₀ z₀ = 1) (z : EuclideanSpace ℝ (Fin d)) :
    analyticScore α β q₀ z =
      ∫ z₀, (diffusionWeight α β q₀ z z₀ * q₀ z₀) • (-(β ^ 2)⁻¹ • (z - α • z₀)) :=
  analyticScore_eq_integral hβ α hq₀_nn hq₀_int (by linarith) z

/-! #### Boundary Limits at $t = 1$, $t \to 1^-$, and $t \to 0^+$ -/

/-- At terminal pseudo-time $t = 1$, the marginal density equals $\mathcal{N}(0, I_d)(z)$ for any
probability density $q_0$. -/
theorem diffusionMarginalPDF_one {d : ℕ} {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq₀_one : ∫ z₀, q₀ z₀ = 1) (z : EuclideanSpace ℝ (Fin d)) :
    diffusionMarginalPDF (ensfAlpha 1) (ensfBeta 1) q₀ z =
      TauCeti.Probability.multivariateGaussianPDFReal 0 1 z := by
  rw [diffusionMarginalPDF_def]
  simp only [ensfAlpha_apply, sub_self, ensfBeta_apply, diffusionCondPDF_zero_one]
  rw [integral_const_mul, hq₀_one, mul_one]

/-- At terminal pseudo-time $t = 1$, the analytic score equals $-z$ for any probability density
$q_0$. -/
theorem analyticScore_one {d : ℕ} {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq₀_nn : ∀ z₀, 0 ≤ q₀ z₀) (hq₀_int : Integrable q₀) (hq₀_one : ∫ z₀, q₀ z₀ = 1)
    (z : EuclideanSpace ℝ (Fin d)) :
    analyticScore (ensfAlpha 1) (ensfBeta 1) q₀ z = -z := by
  rw [analyticScore_eq_integral_of_integral_eq_one (by simp) (ensfAlpha 1) hq₀_nn hq₀_int hq₀_one z]
  have hpt : ∀ z₀ : EuclideanSpace ℝ (Fin d),
      (diffusionWeight (ensfAlpha 1) (ensfBeta 1) q₀ z z₀ * q₀ z₀) •
        (-((ensfBeta 1) ^ 2)⁻¹ • (z - ensfAlpha 1 • z₀)) =
        (diffusionWeight 0 1 q₀ z z₀ * q₀ z₀) • (-z) := fun z₀ ↦ by simp
  simp_rw [hpt, integral_smul_const,
    integral_diffusionWeight_mul_eq_one zero_lt_one 0 hq₀_nn hq₀_int (by linarith) z, one_smul]

/-- Left-hand limit $\lim_{t \to 1^-} Q_t(z \mid z_0) = \mathcal{N}(0, I_d)(z)$. -/
theorem tendsto_diffusionCondPDF_nhdsWithin_one {d : ℕ} (z z₀ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t ↦ diffusionCondPDF (ensfAlpha t) (ensfBeta t) z z₀)
      (𝓝[<] 1) (𝓝 (TauCeti.Probability.multivariateGaussianPDFReal 0 1 z)) := by
  let f : ℝ → ℝ := fun t ↦
    (2 * Real.pi * t ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖z - (1 - t) • z₀‖ ^ 2 / (2 * t ^ 2))
  have hf_cont : ContinuousAt f 1 := by
    have hbase_c : ContinuousAt (fun t : ℝ ↦ 2 * Real.pi * t ^ 2) 1 :=
      (continuous_const.mul (continuous_pow 2)).continuousAt
    have hbase_ne : 2 * Real.pi * (1 : ℝ) ^ 2 ≠ 0 := by positivity
    have hnorm_c : ContinuousAt (fun t : ℝ ↦ z - (1 - t) • z₀) 1 := by fun_prop
    exact (hbase_c.rpow_const (Or.inl hbase_ne)).mul
      (Real.continuous_exp.continuousAt.comp
        (ContinuousAt.div (hnorm_c.norm.pow 2).neg
          ((continuous_const.mul (continuous_pow 2)).continuousAt) (by norm_num)))
  have hf_one : f 1 = TauCeti.Probability.multivariateGaussianPDFReal 0 1 z := by
    rw [← diffusionCondPDF_zero_one z z₀, diffusionCondPDF_of_pos zero_lt_one]; simp [f]
  have hev : f =ᶠ[𝓝[<] 1] fun t ↦ diffusionCondPDF (ensfAlpha t) (ensfBeta t) z z₀ := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with t ht
    rw [ensfAlpha_apply, ensfBeta_apply, diffusionCondPDF_of_pos ht]
  exact ((hf_one ▸ hf_cont.tendsto).mono_left nhdsWithin_le_nhds).congr' hev

private lemma rpow_neg_div_two_le_of_half_lt {d : ℕ} {t : ℝ} (ht : 1 / 2 < t) :
    (2 * Real.pi * t ^ 2) ^ (-(d : ℝ) / 2) ≤ (2 * Real.pi * (1 / 2 : ℝ) ^ 2) ^ (-(d : ℝ) / 2) :=
  Real.rpow_le_rpow_of_nonpos (by positivity)
    (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    (by linarith [Nat.cast_nonneg (α := ℝ) d])

/-- Left-hand limit $\lim_{t \to 1^-} Q_t(z) = \mathcal{N}(0, I_d)(z)$ for any probability density
$q_0$. -/
theorem tendsto_diffusionMarginalPDF_nhdsWithin_one {d : ℕ}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hq₀_nn : ∀ z₀, 0 ≤ q₀ z₀)
    (hq₀_int : Integrable q₀) (hq₀_one : ∫ z₀, q₀ z₀ = 1) (z : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t ↦ diffusionMarginalPDF (ensfAlpha t) (ensfBeta t) q₀ z)
      (𝓝[<] 1) (𝓝 (TauCeti.Probability.multivariateGaussianPDFReal 0 1 z)) := by
  let B : ℝ := (2 * Real.pi * (1 / 2 : ℝ) ^ 2) ^ (-(d : ℝ) / 2)
  have hIoo : Set.Ioo (1 / 2 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Set.Ioi (1 / 2), isOpen_Ioi, by norm_num, fun _ hx ↦ ⟨hx.1, hx.2⟩⟩
  rw [show TauCeti.Probability.multivariateGaussianPDFReal 0 1 z =
      ∫ z₀, TauCeti.Probability.multivariateGaussianPDFReal 0 1 z * q₀ z₀ by
    rw [integral_const_mul, hq₀_one, mul_one]]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z₀ ↦ B * q₀ z₀) ?_ ?_ (hq₀_int.const_mul B) ?_
  · filter_upwards [hIoo] with t _
    exact (continuous_diffusionCondPDF_right (ensfAlpha t) (ensfBeta t) z).aestronglyMeasurable.mul
      hq₀_int.aestronglyMeasurable
  · filter_upwards [hIoo] with t ht
    refine ae_of_all _ fun z₀ ↦ ?_
    have ht₀ : 0 < t := by linarith [ht.1]
    rw [Real.norm_of_nonneg (mul_nonneg (diffusionCondPDF_nonneg _ _ z z₀) (hq₀_nn z₀))]
    exact mul_le_mul_of_nonneg_right
      ((diffusionCondPDF_le ht₀ (ensfAlpha t) z z₀).trans (rpow_neg_div_two_le_of_half_lt ht.1))
      (hq₀_nn z₀)
  · exact ae_of_all _ fun z₀ ↦
      (tendsto_diffusionCondPDF_nhdsWithin_one z z₀).mul tendsto_const_nhds

/-- Left-hand limit $\lim_{t \to 1^-} S(z, t) = -z$ for any probability density $q_0$. -/
theorem tendsto_analyticScore_nhdsWithin_one {d : ℕ}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hq₀_nn : ∀ z₀, 0 ≤ q₀ z₀)
    (hq₀_int : Integrable q₀) (hq₀_one : ∫ z₀, q₀ z₀ = 1) (z : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t ↦ analyticScore (ensfAlpha t) (ensfBeta t) q₀ z) (𝓝[<] 1) (𝓝 (-z)) := by
  let B : ℝ := (2 * Real.pi * (1 / 2 : ℝ) ^ 2) ^ (-(d : ℝ) / 2) * 2
  let g₀ : ℝ := TauCeti.Probability.multivariateGaussianPDFReal 0 1 z
  have hg₀_pos : 0 < g₀ := TauCeti.Probability.multivariateGaussianPDFReal_pos (by simp) 0 z
  have hIoo : Set.Ioo (1 / 2 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Set.Ioi (1 / 2), isOpen_Ioi, by norm_num, fun _ hx ↦ ⟨hx.1, hx.2⟩⟩
  have hnum : Tendsto (fun t : ℝ ↦
      ∫ z₀, (diffusionCondPDF (ensfAlpha t) (ensfBeta t) z z₀ * q₀ z₀) •
        (-((ensfBeta t) ^ 2)⁻¹ • (z - ensfAlpha t • z₀))) (𝓝[<] 1) (𝓝 (g₀ • (-z))) := by
    rw [show g₀ • (-z) = ∫ z₀, (g₀ * q₀ z₀) • (-z) by
      rw [integral_smul_const, integral_const_mul, hq₀_one, mul_one]]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z₀ ↦ B * q₀ z₀) ?_ ?_ (hq₀_int.const_mul B) ?_
    · filter_upwards [hIoo] with t ht
      have ht₀ : 0 < ensfBeta t := by simp only [ensfBeta_apply]; linarith [ht.1]
      exact (integrable_diffusionCondPDF_grad_mul ht₀ (ensfAlpha t) hq₀_int z).aestronglyMeasurable
    · filter_upwards [hIoo] with t ht
      refine ae_of_all _ fun z₀ ↦ ?_
      have ht₀ : 0 < t := by linarith [ht.1]
      have hrew : (diffusionCondPDF (ensfAlpha t) (ensfBeta t) z z₀ * q₀ z₀) •
          (-((ensfBeta t) ^ 2)⁻¹ • (z - ensfAlpha t • z₀)) =
          q₀ z₀ • (diffusionCondPDF (ensfAlpha t) t z z₀ •
            (-(t ^ 2)⁻¹ • (z - ensfAlpha t • z₀))) := by
        simp only [ensfBeta_apply]; rw [mul_comm, mul_smul]
      rw [hrew, norm_smul, Real.norm_of_nonneg (hq₀_nn z₀), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (hq₀_nn z₀)
      have hinv : t⁻¹ ≤ 2 := by rw [inv_le_comm₀ ht₀ (by norm_num)]; linarith [ht.1]
      exact (norm_diffusionCondPDF_gradient_le ht₀ (ensfAlpha t) z z₀).trans
        (mul_le_mul (rpow_neg_div_two_le_of_half_lt ht.1) hinv
          (inv_nonneg.mpr ht₀.le) (by positivity))
    · exact ae_of_all _ fun z₀ ↦
        ((tendsto_diffusionCondPDF_nhdsWithin_one z z₀).mul tendsto_const_nhds).smul
          (tendsto_score_vec_one z z₀)
  have hcomb := ((tendsto_diffusionMarginalPDF_nhdsWithin_one hq₀_nn hq₀_int hq₀_one z).inv₀
    hg₀_pos.ne').smul hnum
  rw [smul_smul, inv_mul_cancel₀ hg₀_pos.ne', one_smul] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hIoo] with t ht
  have ht₀ : 0 < ensfBeta t := by simp only [ensfBeta_apply]; linarith [ht.1]
  rw [analyticScore_eq_integral_of_integral_eq_one ht₀ (ensfAlpha t) hq₀_nn hq₀_int hq₀_one z,
    ← integral_smul]
  exact integral_congr_ae (ae_of_all _ fun z₀ ↦ by
    dsimp only; rw [smul_smul, diffusionWeight_def, div_eq_inv_mul, mul_assoc])

/-- Gaussian change-of-variables representation of `diffusionMarginalPDF (ensfAlpha t) (ensfBeta t)`
on $t \in (0, 1)$. -/
private theorem diffusionMarginalPDF_eq_stdGaussian_integral {d : ℕ} {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) {q₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hq₀_cont : Continuous q₀)
    (z : EuclideanSpace ℝ (Fin d)) :
    diffusionMarginalPDF (ensfAlpha t) (ensfBeta t) q₀ z =
      ((1 - t) ^ d)⁻¹ *
        ∫ u, q₀ ((1 - t)⁻¹ • (z + t • u)) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let E := EuclideanSpace ℝ (Fin d)
  have h1t : 0 < 1 - t := by linarith
  let σ : ℝ := t / (1 - t)
  have hσ : 0 < σ := div_pos ht₀ h1t
  let c : E := (1 - t)⁻¹ • z
  have hρ_cont : Continuous (fun z₀ : E ↦ diffusionCondPDF 1 σ z₀ c) :=
    continuous_diffusionCondPDF_left 1 σ c
  have hρ_nn : ∀ z₀ : E, 0 ≤ diffusionCondPDF 1 σ z₀ c :=
    fun z₀ ↦ diffusionCondPDF_nonneg 1 σ z₀ c
  have hmap : (stdGaussian E).map (fun u ↦ c + σ • u) =
      volume.withDensity fun z₀ ↦ ENNReal.ofReal (diffusionCondPDF 1 σ z₀ c) := by
    simpa [one_smul] using map_add_smul_stdGaussian_eq_diffusionCondPDF hσ 1 c
  have hint_wd := TauCeti.Probability.integral_withDensity_ofReal
    hρ_cont.measurable.aemeasurable (ae_of_all (volume : Measure E) hρ_nn) q₀
  have haff_meas : Measurable (fun u : E ↦ c + σ • u) :=
    ((continuous_affine_vec (1 : ℝ) σ c).congr (fun u ↦ by simp)).measurable
  have hint_map : ∫ z₀, q₀ z₀ ∂((stdGaussian E).map (fun u ↦ c + σ • u)) =
      ∫ u, q₀ (c + σ • u) ∂(stdGaussian E) :=
    integral_map haff_meas.aemeasurable hq₀_cont.aestronglyMeasurable
  rw [← hmap, hint_map] at hint_wd
  have haff : ∀ u : E, c + σ • u = (1 - t)⁻¹ • (z + t • u) := fun u ↦ by
    simp only [c, σ, div_eq_inv_mul, smul_add, mul_smul]
  simp_rw [haff, smul_eq_mul] at hint_wd
  rw [hint_wd, ← integral_const_mul, diffusionMarginalPDF_def]
  refine integral_congr_ae (ae_of_all _ fun z₀ ↦ ?_)
  dsimp only
  rw [diffusionCondPDF_of_pos hσ, one_smul, ensfAlpha_apply, ensfBeta_apply,
    diffusionCondPDF_of_pos ht₀]
  have hpref : ((1 - t) ^ d)⁻¹ * (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) =
      (2 * Real.pi * t ^ 2) ^ (-(d : ℝ) / 2) := by
    have hσ_sq : 2 * Real.pi * σ ^ 2 = (2 * Real.pi * t ^ 2) * ((1 - t) ^ 2)⁻¹ := by
      dsimp only [σ]; field_simp [h1t.ne']
    have hrpow_inv : (((1 - t) ^ 2)⁻¹) ^ (-(d : ℝ) / 2) = (1 - t) ^ d := by
      rw [Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast (1 - t) 2, ← Real.rpow_mul h1t.le,
        ← Real.rpow_neg h1t.le, ← Real.rpow_natCast (1 - t) d]
      congr 1; push_cast; ring
    rw [hσ_sq, Real.mul_rpow (by positivity) (by positivity), hrpow_inv]; field_simp [h1t.ne']
  have hexp_eq : -‖z₀ - c‖ ^ 2 / (2 * σ ^ 2) = -‖z - (1 - t) • z₀‖ ^ 2 / (2 * t ^ 2) := by
    have hdiff : z₀ - c = (-(1 - t)⁻¹) • (z - (1 - t) • z₀) := by
      dsimp only [c]; rw [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ h1t.ne', neg_one_smul,
        neg_smul]; abel
    rw [hdiff, norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr h1t.le)]
    dsimp only [σ]; field_simp [ht₀.ne', h1t.ne']
  rw [hexp_eq, ← mul_assoc, ← mul_assoc, hpref]

/-- Right-hand limit $\lim_{t \to 0^+} Q_t(z) = q_0(z)$ for any continuous bounded nonnegative
density $q_0$. -/
theorem tendsto_diffusionMarginalPDF_nhdsWithin_zero {d : ℕ}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hq₀_cont : Continuous q₀)
    (hq₀_nn : ∀ x, 0 ≤ q₀ x) (hq₀_bdd : ∃ B, ∀ x, q₀ x ≤ B) (z : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t ↦ diffusionMarginalPDF (ensfAlpha t) (ensfBeta t) q₀ z) (𝓝[>] 0) (𝓝 (q₀ z)) := by
  let E := EuclideanSpace ℝ (Fin d)
  rcases hq₀_bdd with ⟨B, hB⟩
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, by norm_num, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  have hshift_cont : ∀ t : ℝ, Continuous (fun u : E ↦ (1 - t)⁻¹ • (z + t • u)) := fun t ↦
    (continuous_affine_vec (1 - t)⁻¹ ((1 - t)⁻¹ * t) z).congr fun _ ↦ by rw [smul_add, smul_smul]
  have hint_lim : Tendsto (fun t : ℝ ↦
      ∫ u, q₀ ((1 - t)⁻¹ • (z + t • u)) ∂(stdGaussian E)) (𝓝[>] 0) (𝓝 (q₀ z)) := by
    have hconst : q₀ z = ∫ _u, q₀ z ∂(stdGaussian E) := by simp
    rw [hconst]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ B) ?_ ?_ (integrable_const B) ?_
    · filter_upwards [hIoo] with t _
      exact (hq₀_cont.comp (hshift_cont t)).aestronglyMeasurable
    · filter_upwards [hIoo] with _ _
      exact ae_of_all _ fun u ↦ by rw [Real.norm_of_nonneg (hq₀_nn _)]; exact hB _
    · refine ae_of_all _ fun u ↦ ?_
      have hc : ContinuousAt (fun t : ℝ ↦ q₀ ((1 - t)⁻¹ • (z + t • u))) 0 :=
        hq₀_cont.continuousAt.comp (continuousAt_shift_real z u)
      have hz0 : q₀ ((1 - (0 : ℝ))⁻¹ • (z + (0 : ℝ) • u)) = q₀ z := by simp
      exact hz0 ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
  have hpref : Tendsto (fun t : ℝ ↦ ((1 - t) ^ d)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun t : ℝ ↦ ((1 - t) ^ d)⁻¹) 0 :=
      ContinuousAt.inv₀ (((continuous_const.sub continuous_id).pow d).continuousAt) (by simp)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hprod := hpref.mul hint_lim
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [hIoo] with t ht
  exact (diffusionMarginalPDF_eq_stdGaussian_integral ht.1 ht.2 hq₀_cont z).symm

/-- Differentiability under the standard Gaussian integral for `diffusionMarginalPDF` when $q_0$ is
$C^1$ with bounded values and bounded spatial gradient on $t \in (0, 1)$. -/
private theorem hasGradientAt_diffusionMarginalPDF_stdGaussian {d : ℕ} {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq₀_diff : ContDiff ℝ 1 q₀) (hq₀_nn : ∀ x, 0 ≤ q₀ x) (hq₀_bdd : ∃ B, ∀ x, q₀ x ≤ B)
    (hq₀_grad : ∃ G, ∀ x, ‖∇ q₀ x‖ ≤ G) (z : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (diffusionMarginalPDF (ensfAlpha t) (ensfBeta t) q₀)
      ((((1 - t) ^ d)⁻¹ * (1 - t)⁻¹) •
        ∫ u, ∇ q₀ ((1 - t)⁻¹ • (z + t • u)) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) z := by
  let E := EuclideanSpace ℝ (Fin d)
  rcases hq₀_bdd with ⟨B, hB⟩
  rcases hq₀_grad with ⟨G, hG⟩
  have h1t : 0 < 1 - t := by linarith
  let L : E →L[ℝ] StrongDual ℝ E := (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  let φ : E → E → E := fun y u ↦ (1 - t)⁻¹ • (y + t • u)
  let v : E → E → E := fun y u ↦ (1 - t)⁻¹ • ∇ q₀ (φ y u)
  have hφ_cont : ∀ y, Continuous (fun u ↦ φ y u) := fun y ↦
    (continuous_affine_vec (1 - t)⁻¹ ((1 - t)⁻¹ * t) y).congr fun u ↦ by
      dsimp only [φ]; rw [smul_add, smul_smul]
  have hgrad_cont : Continuous (∇ q₀) := hq₀_diff.continuous_gradient one_ne_zero
  have hv_cont : ∀ y, Continuous (fun u ↦ v y u) := fun y ↦
    continuous_const_smul_map (1 - t)⁻¹ (hgrad_cont.comp (hφ_cont y))
  have hv_int : Integrable (fun u ↦ v z u) (stdGaussian E) := by
    refine (integrable_const ((1 - t)⁻¹ * G)).mono' (hv_cont z).aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1t.le)]
    exact mul_le_mul_of_nonneg_left (hG _) (inv_nonneg.mpr h1t.le)
  have hf_bound : ∀ᵐ u ∂(stdGaussian E), ∀ y ∈ (Set.univ : Set E),
      ‖L (v y u)‖ ≤ (1 - t)⁻¹ * G :=
    ae_of_all _ fun u y _ ↦ by
      change ‖(toDual ℝ E) (v y u)‖ ≤ (1 - t)⁻¹ * G
      rw [LinearIsometryEquiv.norm_map]; dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1t.le)]
      exact mul_le_mul_of_nonneg_left (hG _) (inv_nonneg.mpr h1t.le)
  have hF_meas : ∀ᶠ y in 𝓝 z,
      AEStronglyMeasurable (fun u ↦ q₀ (φ y u)) (stdGaussian E) :=
    Eventually.of_forall fun y ↦ (hq₀_diff.continuous.comp (hφ_cont y)).aestronglyMeasurable
  have hF_int : Integrable (fun u ↦ q₀ (φ z u)) (stdGaussian E) := by
    refine (integrable_const B).mono'
      (hq₀_diff.continuous.comp (hφ_cont z)).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (hq₀_nn _)]; exact hB _
  have hF'_meas : AEStronglyMeasurable (fun u ↦ L (v z u)) (stdGaussian E) :=
    L.continuous.comp_aestronglyMeasurable hv_int.aestronglyMeasurable
  have hdiff : ∀ᵐ u ∂(stdGaussian E), ∀ y ∈ (Set.univ : Set E),
      HasFDerivAt (fun w ↦ q₀ (φ w u)) (L (v y u)) y :=
    ae_of_all _ fun u y _ ↦ by
      have hq_at := hasGradientAt_iff_hasFDerivAt.mp
        (hq₀_diff.differentiable one_ne_zero (φ y u)).hasGradientAt
      have hφ_at : HasFDerivAt (fun w ↦ φ w u) ((1 - t)⁻¹ • ContinuousLinearMap.id ℝ E) y :=
        ((hasFDerivAt_id y).add_const (t • u)).const_smul (1 - t)⁻¹
      refine (hq_at.comp y hφ_at).congr_fderiv ?_
      ext w
      change ((toDual ℝ E) (∇ q₀ (φ y u))) ((1 - t)⁻¹ • w) =
        ((toDual ℝ E) ((1 - t)⁻¹ • ∇ q₀ (φ y u))) w
      rw [map_smul, map_smul]; rfl
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem hF_meas hF_int
    hF'_meas hf_bound (integrable_const ((1 - t)⁻¹ * G)) hdiff
  have hfun : diffusionMarginalPDF (ensfAlpha t) (ensfBeta t) q₀ =
      fun y ↦ ((1 - t) ^ d)⁻¹ * ∫ u, q₀ (φ y u) ∂(stdGaussian E) :=
    funext fun y ↦ diffusionMarginalPDF_eq_stdGaussian_integral ht₀ ht₁ hq₀_diff.continuous y
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  refine (hfderiv.const_mul (((1 - t) ^ d)⁻¹)).congr_fderiv ?_
  have hcomp : ∫ u, L (v z u) ∂(stdGaussian E) = (toDual ℝ E) (∫ u, v z u ∂(stdGaussian E)) :=
    L.integral_comp_comm hv_int
  have hv_pull : ∫ u, v z u ∂(stdGaussian E) =
      (1 - t)⁻¹ • ∫ u, ∇ q₀ (φ z u) ∂(stdGaussian E) := integral_smul (1 - t)⁻¹ _
  rw [hcomp, hv_pull, ← map_smul, smul_smul]

/-- Score recovery as $t \to 0^+$:
$\lim_{t \to 0^+} S(z, t) = \nabla \log q_0(z)$ at every point $z$ with $q_0(z) > 0$, for any
nonnegative bounded $C^1$ density $q_0$ with globally bounded spatial gradient. -/
theorem tendsto_analyticScore_nhdsWithin_zero {d : ℕ}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hq₀_diff : ContDiff ℝ 1 q₀)
    (hq₀_nn : ∀ x, 0 ≤ q₀ x) (hq₀_bdd : ∃ B, ∀ x, q₀ x ≤ B)
    (hq₀_grad : ∃ G, ∀ x, ‖∇ q₀ x‖ ≤ G)
    {z : EuclideanSpace ℝ (Fin d)} (hq₀_pos : 0 < q₀ z) :
    Tendsto (fun t ↦ analyticScore (ensfAlpha t) (ensfBeta t) q₀ z)
      (𝓝[>] 0) (𝓝 (∇ (fun y ↦ Real.log (q₀ y)) z)) := by
  let E := EuclideanSpace ℝ (Fin d)
  rcases hq₀_grad with ⟨G, hG⟩
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, by norm_num, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  have hpdf_lim :=
    tendsto_diffusionMarginalPDF_nhdsWithin_zero hq₀_diff.continuous hq₀_nn hq₀_bdd z
  have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < diffusionMarginalPDF (ensfAlpha t) (ensfBeta t) q₀ z :=
    hpdf_lim.eventually (Ioi_mem_nhds hq₀_pos)
  have hshift_cont : ∀ t : ℝ, Continuous (fun u : E ↦ (1 - t)⁻¹ • (z + t • u)) := fun t ↦
    (continuous_affine_vec (1 - t)⁻¹ ((1 - t)⁻¹ * t) z).congr fun u ↦ by
      rw [smul_add, smul_smul]
  have hgrad_cont : Continuous (∇ q₀) := hq₀_diff.continuous_gradient one_ne_zero
  have hint_grad : Tendsto (fun t : ℝ ↦
      ∫ u, ∇ q₀ ((1 - t)⁻¹ • (z + t • u)) ∂(stdGaussian E)) (𝓝[>] 0) (𝓝 (∇ q₀ z)) := by
    have hconst : ∇ q₀ z = ∫ _u, ∇ q₀ z ∂(stdGaussian E) := by simp
    rw [hconst]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ G) ?_ ?_ (integrable_const G) ?_
    · filter_upwards [hIoo] with t _
      exact (hgrad_cont.comp (hshift_cont t)).aestronglyMeasurable
    · filter_upwards [hIoo] with _ _
      exact ae_of_all _ fun u ↦ hG _
    · refine ae_of_all _ fun u ↦ ?_
      have hc : ContinuousAt (fun t : ℝ ↦ ∇ q₀ ((1 - t)⁻¹ • (z + t • u))) 0 :=
        hgrad_cont.continuousAt.comp (continuousAt_shift_real z u)
      have hz0 : ∇ q₀ ((1 - (0 : ℝ))⁻¹ • (z + (0 : ℝ) • u)) = ∇ q₀ z := by simp
      exact hz0 ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
  have hpref : Tendsto (fun t : ℝ ↦ ((1 - t) ^ d)⁻¹ * (1 - t)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun t : ℝ ↦ ((1 - t) ^ d)⁻¹ * (1 - t)⁻¹) 0 :=
      (ContinuousAt.inv₀ (((continuous_const.sub continuous_id).pow d).continuousAt)
        (by simp)).mul
        (ContinuousAt.inv₀ ((continuous_const.sub continuous_id).continuousAt) (by norm_num))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hnum := hpref.smul hint_grad
  rw [one_smul] at hnum
  have hcomb := (hpdf_lim.inv₀ hq₀_pos.ne').smul hnum
  have htarget : (q₀ z)⁻¹ • ∇ q₀ z = ∇ (fun y ↦ Real.log (q₀ y)) z := by
    have hlog_q : HasGradientAt (fun y ↦ Real.log (q₀ y)) ((q₀ z)⁻¹ • ∇ q₀ z) z :=
      (Real.hasDerivAt_log hq₀_pos.ne').comp_hasGradientAt
        (hq₀_diff.differentiable one_ne_zero z).hasGradientAt
    exact hlog_q.gradient.symm
  rw [htarget] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hIoo, hev_pos] with t ht hpos
  have hg := hasGradientAt_diffusionMarginalPDF_stdGaussian ht.1 ht.2 hq₀_diff hq₀_nn hq₀_bdd
    ⟨G, hG⟩ z
  have hlog : HasGradientAt
      (fun y ↦ Real.log (diffusionMarginalPDF (ensfAlpha t) (ensfBeta t) q₀ y))
      ((diffusionMarginalPDF (ensfAlpha t) (ensfBeta t) q₀ z)⁻¹ •
        ((((1 - t) ^ d)⁻¹ * (1 - t)⁻¹) •
          ∫ u, ∇ q₀ ((1 - t)⁻¹ • (z + t • u)) ∂(stdGaussian E))) z :=
    (Real.hasDerivAt_log hpos.ne').comp_hasGradientAt hg
  rw [analyticScore_def, hlog.gradient]

/-! ### 3. Forward and Reverse-Time Fokker--Planck PDE Identities -/

/-- Spatial divergence $\nabla \cdot V(z) = \sum_{i=1}^d \partial_{z_i} V_i(z)$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def spatialDiv {d : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, (fderiv ℝ V z (EuclideanSpace.single i 1)) i
/-- Definitional unfolding of `spatialDiv`. -/
lemma spatialDiv_def {d : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    spatialDiv V z = ∑ i : Fin d, (fderiv ℝ V z (EuclideanSpace.single i 1)) i := rfl

/-- Spatial Laplacian $\Delta u(z) = \nabla \cdot (\nabla u)(z)$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def spatialLaplacian {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ := spatialDiv (∇ u) z
/-- Definitional unfolding of `spatialLaplacian`. -/
lemma spatialLaplacian_def {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    spatialLaplacian u z = spatialDiv (∇ u) z := rfl

/-- Reverse-time SDE drift vector field $b z - \sigma^2 S(z)$. -/
noncomputable def reverseDrift {d : ℕ} (b σSq : ℝ)
    (S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := b • z - σSq • S z
/-- Definitional unfolding of `reverseDrift`. -/
lemma reverseDrift_def {d : ℕ} (b σSq : ℝ)
    (S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    reverseDrift b σSq S = fun z ↦ b • z - σSq • S z := rfl
/-- Pointwise evaluation of `reverseDrift b σSq S z`. -/
@[simp, grind =] lemma reverseDrift_apply {d : ℕ} (b σSq : ℝ)
    (S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    reverseDrift b σSq S z = b • z - σSq • S z := rfl

private theorem spatialDiv_smul {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d)} {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {z : EuclideanSpace ℝ (Fin d)}
    (hφ : HasGradientAt φ g z) (hV : HasFDerivAt V L z) :
    spatialDiv (fun y ↦ φ y • V y) z = ⟪g, V z⟫ + φ z * spatialDiv V z := by
  have hprod : HasFDerivAt (fun y ↦ φ y • V y)
      (φ z • L + ContinuousLinearMap.smulRight ((toDual ℝ (EuclideanSpace ℝ (Fin d))) g) (V z))
      z := (hasGradientAt_iff_hasFDerivAt.mp hφ).smul hV
  rw [spatialDiv_def, hprod.fderiv, spatialDiv_def, hV.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, toDual_apply_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [add_comm]; congr 1; rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.inner_single_right]; simp [mul_comm]

private theorem hasFDerivAt_const_smul_sub {d : ℕ} (c : ℝ) (a z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y ↦ c • (y - a))
      (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) z :=
  ((hasFDerivAt_id z).sub_const a).const_smul c

private theorem spatialDiv_const_smul_sub {d : ℕ} (c : ℝ) (a z : EuclideanSpace ℝ (Fin d)) :
    spatialDiv (fun y ↦ c • (y - a)) z = (d : ℝ) * c := by
  rw [spatialDiv_def, (hasFDerivAt_const_smul_sub c a z).fderiv]; simp [mul_comm]

private theorem spatialLaplacian_diffusionCondPDF {d : ℕ} {β : ℝ} (hβ : 0 < β) (α : ℝ)
    (z z₀ : EuclideanSpace ℝ (Fin d)) :
    spatialLaplacian (fun y ↦ diffusionCondPDF α β y z₀) z =
      diffusionCondPDF α β z z₀ * ((β ^ 4)⁻¹ * ‖z - α • z₀‖ ^ 2 - (d : ℝ) * (β ^ 2)⁻¹) := by
  have hgrad_eq : (∇ fun y ↦ diffusionCondPDF α β y z₀) =
      fun y ↦ diffusionCondPDF α β y z₀ • (-(β ^ 2)⁻¹ • (y - α • z₀)) :=
    funext fun y ↦ (hasGradientAt_diffusionCondPDF_left hβ α y z₀).gradient
  rw [spatialLaplacian_def, hgrad_eq,
    spatialDiv_smul (hasGradientAt_diffusionCondPDF_left hβ α z z₀)
      (hasFDerivAt_const_smul_sub (-(β ^ 2)⁻¹) (α • z₀) z),
    spatialDiv_const_smul_sub, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp [hβ.ne']; ring

private theorem spatialDiv_diffusionCondPDF_drift {d : ℕ} {β : ℝ} (hβ : 0 < β) (α b : ℝ)
    (z z₀ : EuclideanSpace ℝ (Fin d)) :
    spatialDiv (fun y ↦ diffusionCondPDF α β y z₀ • (b • y)) z =
      diffusionCondPDF α β z z₀ * (-(β ^ 2)⁻¹ * b * ⟪z - α • z₀, z⟫ + (d : ℝ) * b) := by
  have hV : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ b • y)
      (b • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) z :=
    (hasFDerivAt_id z).const_smul b
  have hdiv_lin : spatialDiv (fun y : EuclideanSpace ℝ (Fin d) ↦ b • y) z = (d : ℝ) * b := by
    rw [spatialDiv_def, hV.fderiv]; simp [mul_comm]
  rw [spatialDiv_smul (hasGradientAt_diffusionCondPDF_left hβ α z z₀) hV, hdiv_lin,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right]
  ring

private theorem hasDerivAt_diffusionCondPDF_time {d : ℕ} {t : ℝ} (ht₀ : 0 < t)
    (z z₀ : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ diffusionCondPDF (ensfAlpha s) (ensfBeta s) z z₀)
      (diffusionCondPDF (ensfAlpha t) (ensfBeta t) z z₀ *
        (-(d : ℝ) / t - (t ^ 2)⁻¹ * ⟪z - (1 - t) • z₀, z₀⟫ +
          (t ^ 3)⁻¹ * ‖z - (1 - t) • z₀‖ ^ 2)) t := by
  let A : ℝ → ℝ := fun s ↦ (2 * Real.pi * s ^ 2) ^ (-(d : ℝ) / 2)
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ z - (1 - s) • z₀
  let E : ℝ → ℝ := fun s ↦ -‖γ s‖ ^ 2 * (2 * s ^ 2)⁻¹
  have hA : HasDerivAt A (-(d : ℝ) / t * A t) t := by
    have hbase : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s ^ 2) (4 * Real.pi * t) t :=
      ((hasDerivAt_pow 2 t).const_mul (2 * Real.pi)).congr_deriv (by ring)
    refine (hbase.rpow_const (p := -(d : ℝ) / 2) (Or.inl (by positivity))).congr_deriv ?_
    have hpos : 0 < 2 * Real.pi * t ^ 2 := by positivity
    rw [show -(d : ℝ) / 2 - 1 = -(d : ℝ) / 2 + (-1 : ℝ) by ring,
      Real.rpow_add hpos, Real.rpow_neg_one]
    dsimp only [A]; field_simp [ht₀.ne', Real.pi_pos.ne']; ring
  have hγ : HasDerivAt γ z₀ t :=
    ((hasDerivAt_const t z).sub ((hasDerivAt_one_sub t).smul_const z₀)).congr_deriv (by simp)
  have hnorm_sq : HasDerivAt (fun s ↦ ‖γ s‖ ^ 2) (2 * ⟪γ t, z₀⟫) t := by
    simpa [real_inner_comm] using hγ.norm_sq
  have hinv : HasDerivAt (fun s : ℝ ↦ (2 * s ^ 2)⁻¹) (-(t ^ 3)⁻¹) t := by
    have hd : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2) (4 * t) t :=
      ((hasDerivAt_pow 2 t).const_mul (2 : ℝ)).congr_deriv (by ring)
    refine (hd.inv (by positivity)).congr_deriv ?_
    field_simp [ht₀.ne']; ring
  have hE : HasDerivAt E (-(t ^ 2)⁻¹ * ⟪γ t, z₀⟫ + (t ^ 3)⁻¹ * ‖γ t‖ ^ 2) t := by
    have hneg_norm : HasDerivAt (fun s ↦ -‖γ s‖ ^ 2) (-(2 * ⟪γ t, z₀⟫)) t := hnorm_sq.neg
    refine (hneg_norm.mul hinv).congr_deriv ?_
    field_simp [ht₀.ne']
  have hev : (fun s ↦ A s * Real.exp (E s)) =ᶠ[𝓝 t]
      fun s ↦ diffusionCondPDF (ensfAlpha s) (ensfBeta s) z z₀ := by
    filter_upwards [Ioi_mem_nhds ht₀] with s hs
    rw [ensfAlpha_apply, ensfBeta_apply, diffusionCondPDF_of_pos hs]
    simp [A, E, γ, div_eq_mul_inv]
  refine ((hA.mul hE.exp).congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [ensfAlpha_apply, ensfBeta_apply, diffusionCondPDF_of_pos ht₀]
  simp only [A, E, γ, div_eq_mul_inv]; ring

/-- **Forward Fokker--Planck Equation**: for $t \in (0, 1)$, the conditional Gaussian transition
density $p_t(z) = Q_t(z \mid z_0)$ satisfies
$\partial_t p_t(z) = -\nabla_z \cdot (p_t(z) b(t) z) + \frac{1}{2} \sigma^2(t) \Delta_z p_t(z)$. -/
theorem deriv_diffusionCondPDF_eq_fokkerPlanck {d : ℕ} {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (z z₀ : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ diffusionCondPDF (ensfAlpha s) (ensfBeta s) z z₀) t =
      -spatialDiv (fun y ↦ diffusionCondPDF (ensfAlpha t) (ensfBeta t) y z₀ •
          (ensfDrift t • y)) z +
        (1 / 2 : ℝ) * ensfDiffusionSq t *
          spatialLaplacian (fun y ↦ diffusionCondPDF (ensfAlpha t) (ensfBeta t) y z₀) z := by
  have h1t : 1 - t ≠ 0 := by linarith
  have hβt : 0 < ensfBeta t := ht₀
  rw [(hasDerivAt_diffusionCondPDF_time ht₀ z z₀).deriv,
    spatialDiv_diffusionCondPDF_drift hβt (ensfAlpha t) (ensfDrift t) z z₀,
    spatialLaplacian_diffusionCondPDF hβt (ensfAlpha t) z z₀,
    ensfDrift_eq_of_lt_one ht₁, ensfDiffusionSq_eq_of_lt_one ht₁]
  simp only [ensfAlpha_apply, ensfBeta_apply]
  let w : EuclideanSpace ℝ (Fin d) := z - (1 - t) • z₀
  have hz_eq : z = w + (1 - t) • z₀ := by simp [w]
  have hinner : ⟪w, z⟫ = ‖w‖ ^ 2 + (1 - t) * ⟪w, z₀⟫ := by
    rw [hz_eq, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  change diffusionCondPDF (1 - t) t z z₀ *
      (-(d : ℝ) / t - (t ^ 2)⁻¹ * ⟪w, z₀⟫ + (t ^ 3)⁻¹ * ‖w‖ ^ 2) =
    -(diffusionCondPDF (1 - t) t z z₀ * (-(t ^ 2)⁻¹ * -(1 - t)⁻¹ * ⟪w, z⟫ +
        (d : ℝ) * -(1 - t)⁻¹)) +
      1 / 2 * (2 * t / (1 - t)) * (diffusionCondPDF (1 - t) t z z₀ *
        ((t ^ 4)⁻¹ * ‖w‖ ^ 2 - (d : ℝ) * (t ^ 2)⁻¹))
  rw [hinner]; field_simp [ht₀.ne', h1t]; ring

/-- **Reverse-Time Fokker--Planck Equivalence**: for any everywhere positive $C^2$ density $q$, the
forward Fokker--Planck spatial operator $-\nabla \cdot (q(z) b z) + \frac{1}{2}\sigma^2 \Delta q(z)$
coincides identically with the reverse-time Fokker--Planck operator
$-\nabla \cdot (q(z) [b z - \sigma^2 \nabla \log q(z)]) - \frac{1}{2}\sigma^2 \Delta q(z)$. -/
theorem fokkerPlanck_forward_eq_reverse {d : ℕ} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq_smooth : ContDiff ℝ 2 q) (hq_pos : ∀ y, 0 < q y) (b σSq : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    -spatialDiv (fun y ↦ q y • (b • y)) z + (1 / 2 : ℝ) * σSq * spatialLaplacian q z =
      -spatialDiv (fun y ↦
          q y • reverseDrift b σSq (fun w ↦ ∇ (fun v ↦ Real.log (q v)) w) y) z -
        (1 / 2 : ℝ) * σSq * spatialLaplacian q z := by
  have hq_diff1 : Differentiable ℝ q := (hq_smooth.of_le one_le_two).differentiable one_ne_zero
  have hgrad_diff : DifferentiableAt ℝ (∇ q) z :=
    ((hq_smooth.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero) z
  have hfield_eq : (fun y ↦
      q y • reverseDrift b σSq (fun w ↦ ∇ (fun v ↦ Real.log (q v)) w) y) =
      fun y ↦ q y • (b • y) - σSq • ∇ q y := by
    ext y i
    have hlog_g : HasGradientAt (fun v ↦ Real.log (q v)) ((q y)⁻¹ • ∇ q y) y :=
      (Real.hasDerivAt_log (hq_pos y).ne').comp_hasGradientAt (hq_diff1 y).hasGradientAt
    rw [reverseDrift_apply, hlog_g.gradient]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [(hq_pos y).ne']
  have hV_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ q y • (b • y)) z :=
    (hq_diff1 z).smul (differentiableAt_id.const_smul b)
  have hdiv_sub : spatialDiv (fun y ↦ q y • (b • y) - σSq • ∇ q y) z =
      spatialDiv (fun y ↦ q y • (b • y)) z - σSq * spatialLaplacian q z := by
    have hfderiv_sub : fderiv ℝ (fun y ↦ q y • (b • y) - σSq • ∇ q y) z =
        fderiv ℝ (fun y ↦ q y • (b • y)) z - σSq • fderiv ℝ (∇ q) z :=
      (hV_diff.hasFDerivAt.sub (hgrad_diff.hasFDerivAt.const_smul σSq)).fderiv
    rw [spatialDiv_def, hfderiv_sub]
    simp only [sub_apply, smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, spatialLaplacian_def, spatialDiv_def]
  rw [hfield_eq, hdiv_sub]; ring

/-! ### 4. Training-Free Ensemble Prior Score, SLLN Consistency, and Damped Posterior Score -/

/-- Normalized ensemble score weight
$\bar{w}_t(z, x^{(m)}) = Q_t(z \mid x^{(m)}) / \sum_{k=1}^M Q_t(z \mid x^{(k)})$. -/
noncomputable def ensembleScoreWeight {d M : ℕ} (α β : ℝ)
    (batch : Fin M → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) (m : Fin M) : ℝ :=
  ProbabilityTheory.normalizeWeights (fun k ↦ diffusionCondPDF α β z (batch k)) m
/-- Definitional unfolding of `ensembleScoreWeight`. -/
lemma ensembleScoreWeight_def {d M : ℕ} (α β : ℝ)
    (batch : Fin M → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    ensembleScoreWeight α β batch z =
      ProbabilityTheory.normalizeWeights (fun k ↦ diffusionCondPDF α β z (batch k)) := rfl
/-- Pointwise evaluation of `ensembleScoreWeight`. -/
lemma ensembleScoreWeight_apply {d M : ℕ} (α β : ℝ)
    (batch : Fin M → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) (m : Fin M) :
    ensembleScoreWeight α β batch z m =
      diffusionCondPDF α β z (batch m) / ∑ k : Fin M, diffusionCondPDF α β z (batch k) := rfl

/-- Training-free mini-batch prior score estimator
$\bar{S}_{n+1\mid n}(z, t) = \sum_{m=1}^M -\frac{z - \alpha_t x^{(m)}}{\beta_t^2}
\bar{w}_t(z, x^{(m)})$. -/
noncomputable def ensemblePriorScore {d M : ℕ} (α β : ℝ)
    (batch : Fin M → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ m : Fin M, ensembleScoreWeight α β batch z m • (-(β ^ 2)⁻¹ • (z - α • batch m))
/-- Definitional unfolding of `ensemblePriorScore`. -/
lemma ensemblePriorScore_def {d M : ℕ} (α β : ℝ)
    (batch : Fin M → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    ensemblePriorScore α β batch z =
      ∑ m : Fin M, ensembleScoreWeight α β batch z m • (-(β ^ 2)⁻¹ • (z - α • batch m)) := rfl

/-- Strict positivity of every ensemble score weight when $\beta > 0$. -/
theorem ensembleScoreWeight_pos {d M : ℕ} {β : ℝ} (hβ : 0 < β) (α : ℝ)
    (batch : Fin M → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) (m : Fin M) :
    0 < ensembleScoreWeight α β batch z m :=
  ProbabilityTheory.normalizeWeights_pos (fun k ↦ diffusionCondPDF_pos hβ α z (batch k)) m

/-- The ensemble score weights form a finite probability distribution when $M \ge 1$ and
$\beta > 0$. -/
theorem isProbDist_ensembleScoreWeight {d M : ℕ} [NeZero M] {β : ℝ} (hβ : 0 < β) (α : ℝ)
    (batch : Fin M → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.IsProbDist (ensembleScoreWeight α β batch z) :=
  ProbabilityTheory.isProbDist_normalizeWeights
    (fun k ↦ (diffusionCondPDF_pos hβ α z (batch k)).le)
    ⟨⟨0, NeZero.pos M⟩, diffusionCondPDF_pos hβ α z (batch ⟨0, NeZero.pos M⟩)⟩

/-- Unit sum $\sum_{m=1}^M \bar{w}_t(z, x^{(m)}) = 1$ when $M \ge 1$ and $\beta > 0$. -/
theorem sum_ensembleScoreWeight_eq_one {d M : ℕ} [NeZero M] {β : ℝ} (hβ : 0 < β) (α : ℝ)
    (batch : Fin M → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    ∑ m : Fin M, ensembleScoreWeight α β batch z m = 1 :=
  (isProbDist_ensembleScoreWeight hβ α batch z).sum_eq_one

/-- **Exact Mixture-Score Theorem**: for $M \ge 1$ and $\beta > 0$, the training-free ensemble
prior score equals the exact spatial score of the empirical Gaussian mixture
$\frac{1}{M} \sum_{m=1}^M Q_t(\cdot \mid x^{(m)})$. -/
theorem ensemblePriorScore_eq_gradient_log {d M : ℕ} [NeZero M] {β : ℝ} (hβ : 0 < β) (α : ℝ)
    (batch : Fin M → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    ensemblePriorScore α β batch z =
      ∇ (fun y ↦ Real.log ((M : ℝ)⁻¹ * ∑ m : Fin M, diffusionCondPDF α β y (batch m))) z := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hsum_pos : 0 < ∑ m : Fin M, diffusionCondPDF α β z (batch m) :=
    Finset.sum_pos (fun m _ ↦ diffusionCondPDF_pos hβ α z (batch m)) Finset.univ_nonempty
  let mix : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ (M : ℝ)⁻¹ * ∑ m : Fin M, diffusionCondPDF α β y (batch m)
  have hmix_pos : 0 < mix z := mul_pos (inv_pos.mpr hM_pos) hsum_pos
  have hmix_grad : HasGradientAt mix
      ((M : ℝ)⁻¹ • ∑ m : Fin M,
        diffusionCondPDF α β z (batch m) • (-(β ^ 2)⁻¹ • (z - α • batch m))) z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsum_fderiv : HasFDerivAt (fun y ↦ ∑ m : Fin M, diffusionCondPDF α β y (batch m))
        (∑ m : Fin M, (toDual ℝ (EuclideanSpace ℝ (Fin d)))
          (diffusionCondPDF α β z (batch m) • (-(β ^ 2)⁻¹ • (z - α • batch m)))) z :=
      HasFDerivAt.fun_sum fun m _ ↦
        hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_diffusionCondPDF_left hβ α z (batch m))
    refine (hsum_fderiv.const_mul (M : ℝ)⁻¹).congr_fderiv ?_
    rw [map_smul, map_sum]
  have hlog : HasGradientAt (fun y ↦ Real.log (mix y))
      ((mix z)⁻¹ • ((M : ℝ)⁻¹ • ∑ m : Fin M,
        diffusionCondPDF α β z (batch m) • (-(β ^ 2)⁻¹ • (z - α • batch m)))) z :=
    (Real.hasDerivAt_log hmix_pos.ne').comp_hasGradientAt hmix_grad
  change ensemblePriorScore α β batch z = ∇ (fun y ↦ Real.log (mix y)) z
  rw [hlog.gradient, smul_smul, Finset.smul_sum, ensemblePriorScore_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcoeff : ((mix z)⁻¹ * (M : ℝ)⁻¹) * diffusionCondPDF α β z (batch m) =
      ensembleScoreWeight α β batch z m := by
    dsimp only [mix]; rw [ensembleScoreWeight_apply]; field_simp [hM_pos.ne', hsum_pos.ne']
  rw [← mul_smul ((mix z)⁻¹ * (M : ℝ)⁻¹) (diffusionCondPDF α β z (batch m)), hcoeff]

/-- **Terminal $t = 1$ Identity**: at $t = 1$, `ensemblePriorScore` equals $-z$ identically for
every nonempty mini-batch. -/
theorem ensemblePriorScore_one {d M : ℕ} [NeZero M]
    (batch : Fin M → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    ensemblePriorScore (ensfAlpha 1) (ensfBeta 1) batch z = -z := by
  rw [ensemblePriorScore_def]
  have hpt : ∀ m : Fin M,
      ensembleScoreWeight (ensfAlpha 1) (ensfBeta 1) batch z m •
        (-((ensfBeta 1) ^ 2)⁻¹ • (z - ensfAlpha 1 • batch m)) =
        ensembleScoreWeight 0 1 batch z m • (-z) := fun m ↦ by simp
  simp_rw [hpt, ← Finset.sum_smul, sum_ensembleScoreWeight_eq_one zero_lt_one 0 batch z, one_smul]

/-- **Strong Law of Large Numbers Consistency**: for any i.i.d. sequence $X_0, X_1, \dots$ on a
probability space $(\Omega_0, P)$ with density $q_0$ ($q_0 \ge 0$, integrable, $\int q_0 = 1$) and
any $\beta > 0$, $\alpha \in \mathbb{R}$, and $z \in \mathbb{R}^d$, the ensemble prior score
$\bar{S}(z, t)$ converges $P$-almost surely to the exact analytic score $S(z, t)$ as $N \to \infty$.
-/
theorem ae_tendsto_ensemblePriorScore {d : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hindep : Pairwise (Function.onFun (fun Y Z ↦ ProbabilityTheory.IndepFun Y Z P) X))
    (hident : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hlaw : P.map (X 0) = volume.withDensity fun x ↦ ENNReal.ofReal (q₀ x))
    (hq₀_nn : ∀ x, 0 ≤ q₀ x) (hq₀_int : Integrable q₀) (hq₀_one : ∫ x, q₀ x = 1)
    {β : ℝ} (hβ : 0 < β) (α : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N ↦ ensemblePriorScore α β (fun m : Fin (N + 1) ↦ X m.1 ω) z)
      atTop (𝓝 (analyticScore α β q₀ z)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let g : E → ℝ := fun x ↦ diffusionCondPDF α β z x
  let H : E → E := fun x ↦ diffusionCondPDF α β z x • (-(β ^ 2)⁻¹ • (z - α • x))
  have hg_meas : Measurable g := (continuous_diffusionCondPDF_right α β z).measurable
  have hH_meas : Measurable H :=
    hg_meas.smul (continuous_sub_smul_vec (-(β ^ 2)⁻¹) α z).measurable
  have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hg_int : Integrable (g ∘ X 0) P := by
    refine (integrable_const ((2 * Real.pi * β ^ 2) ^ (-(d : ℝ) / 2))).mono'
      (hg_meas.comp_aemeasurable hX0_aem).aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    rw [Function.comp_apply, Real.norm_of_nonneg (diffusionCondPDF_nonneg α β z _)]
    exact diffusionCondPDF_le hβ α z _
  have hH_int : Integrable (H ∘ X 0) P :=
    (integrable_const ((2 * Real.pi * β ^ 2) ^ (-(d : ℝ) / 2) * β⁻¹)).mono'
      (hH_meas.comp_aemeasurable hX0_aem).aestronglyMeasurable
      (ae_of_all P fun ω ↦ norm_diffusionCondPDF_gradient_le hβ α z (X 0 ω))
  have hg_exp : ∫ ω, (g ∘ X 0) ω ∂P = diffusionMarginalPDF α β q₀ z := by
    rw [Function.comp_def, ← integral_map hX0_aem hg_meas.aestronglyMeasurable, hlaw,
      TauCeti.Probability.integral_withDensity_ofReal hq₀_int.aemeasurable (ae_of_all _ hq₀_nn),
      diffusionMarginalPDF_def]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [g, mul_comm])
  have hH_exp : ∫ ω, (H ∘ X 0) ω ∂P =
      ∫ x, (diffusionCondPDF α β z x * q₀ x) • (-(β ^ 2)⁻¹ • (z - α • x)) := by
    rw [Function.comp_def, ← integral_map hX0_aem hH_meas.aestronglyMeasurable, hlaw,
      TauCeti.Probability.integral_withDensity_ofReal hq₀_int.aemeasurable (ae_of_all _ hq₀_nn)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [H]; rw [smul_smul, mul_comm])
  have hslln_den := ProbabilityTheory.strong_law_ae_real (fun n ↦ g ∘ X n) hg_int
    (fun _ _ hij ↦ (hindep hij).comp hg_meas hg_meas) (fun n ↦ (hident n).comp hg_meas)
  have hslln_num : ∀ i : Fin d, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (H (X k ω)) i) / (n : ℝ))
        atTop (𝓝 ((∫ ω', (H ∘ X 0) ω' ∂P) i)) := fun i ↦ by
    let proj : E →L[ℝ] ℝ := EuclideanSpace.proj i
    have hp_meas : Measurable (proj ∘ H) := proj.continuous.measurable.comp hH_meas
    have hp_int : Integrable ((proj ∘ H) ∘ X 0) P := proj.integrable_comp hH_int
    have hlaw_i := ProbabilityTheory.strong_law_ae_real (fun n ↦ (proj ∘ H) ∘ X n) hp_int
      (fun _ _ hij ↦ (hindep hij).comp hp_meas hp_meas) (fun n ↦ (hident n).comp hp_meas)
    have hint_proj : ∫ ω', ((proj ∘ H) ∘ X 0) ω' ∂P = (∫ ω', (H ∘ X 0) ω' ∂P) i :=
      proj.integral_comp_comm hH_int
    rwa [hint_proj] at hlaw_i
  have hm_pos := diffusionMarginalPDF_pos_of_integral_eq_one hβ α hq₀_nn hq₀_int hq₀_one z
  filter_upwards [hslln_den, ae_all_iff.mpr hslln_num] with ω hden hnum_coord
  have hden_succ : Tendsto
      (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ m : Fin (N + 1), g (X m.1 ω))
      atTop (𝓝 (diffusionMarginalPDF α β q₀ z)) := by
    have h1 := hden.comp (tendsto_add_atTop_nat 1)
    rw [hg_exp] at h1
    refine h1.congr fun N ↦ ?_
    simp only [Function.comp_apply, div_eq_inv_mul]
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ g (X k ω)) (N + 1)]
  have hnum_succ : Tendsto
      (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹ • ∑ m : Fin (N + 1), H (X m.1 ω))
      atTop (𝓝 (∫ x, (diffusionCondPDF α β z x * q₀ x) • (-(β ^ 2)⁻¹ • (z - α • x)))) := by
    let vLim : E := ∫ x, (diffusionCondPDF α β z x * q₀ x) • (-(β ^ 2)⁻¹ • (z - α • x))
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    have hcoord : ∀ i : Fin d, Tendsto
        (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ)⁻¹ • ∑ m : Fin (N + 1), H (X m.1 ω)) i)
        atTop (𝓝 (vLim i)) := fun i ↦ by
      have h1 := (hnum_coord i).comp (tendsto_add_atTop_nat 1)
      rw [hH_exp] at h1
      refine h1.congr fun N ↦ ?_
      let proj : E →L[ℝ] ℝ := EuclideanSpace.proj i
      have hproj_eq : (((N + 1 : ℕ) : ℝ)⁻¹ • ∑ m : Fin (N + 1), H (X m.1 ω)) i =
          ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ m : Fin (N + 1), (H (X m.1 ω)) i := by
        change proj (((N + 1 : ℕ) : ℝ)⁻¹ • ∑ m : Fin (N + 1), H (X m.1 ω)) = _
        rw [map_smul, map_sum, smul_eq_mul]; rfl
      rw [hproj_eq, Function.comp_apply, div_eq_inv_mul,
        ← Fin.sum_univ_eq_sum_range (fun k ↦ (H (X k ω)) i) (N + 1)]
    have hsum_lim : ∀ s : Finset (Fin d), Tendsto
        (fun N : ℕ ↦ ∑ i ∈ s,
          (((N + 1 : ℕ) : ℝ)⁻¹ • ∑ m : Fin (N + 1), H (X m.1 ω)) i • b i)
        atTop (𝓝 (∑ i ∈ s, vLim i • b i)) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        simp_rw [Finset.sum_cons]
        exact ((hcoord a).smul_const (b a)).add ih
    have hrepr : ∀ w : E, (∑ i : Fin d, w i • b i) = w := fun w ↦ by simpa [b] using b.sum_repr w
    simpa only [hrepr] using hsum_lim Finset.univ
  have hcomb := (hden_succ.inv₀ hm_pos.ne').smul hnum_succ
  have htarget : (diffusionMarginalPDF α β q₀ z)⁻¹ •
      ∫ x, (diffusionCondPDF α β z x * q₀ x) • (-(β ^ 2)⁻¹ • (z - α • x)) =
      analyticScore α β q₀ z := by
    rw [analyticScore_eq_integral_of_integral_eq_one hβ α hq₀_nn hq₀_int hq₀_one z,
      ← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [smul_smul, diffusionWeight_def, div_eq_inv_mul, mul_assoc])
  rw [htarget] at hcomb
  refine hcomb.congr fun N ↦ ?_
  have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hS_pos : 0 < ∑ k : Fin (N + 1), g (X k.1 ω) :=
    Finset.sum_pos (fun k _ ↦ diffusionCondPDF_pos hβ α z (X k.1 ω)) Finset.univ_nonempty
  rw [smul_smul, Finset.smul_sum, ensemblePriorScore_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcoeff : ((((N + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (N + 1), g (X k.1 ω))⁻¹ *
      ((N + 1 : ℕ) : ℝ)⁻¹) * diffusionCondPDF α β z (X m.1 ω) =
      ensembleScoreWeight α β (fun k : Fin (N + 1) ↦ X k.1 ω) z m := by
    dsimp only [g]; rw [ensembleScoreWeight_apply]; field_simp [hN_pos.ne', hS_pos.ne']
  dsimp only [H]
  rw [← mul_smul ((((N + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (N + 1), g (X k.1 ω))⁻¹ *
      ((N + 1 : ℕ) : ℝ)⁻¹) (diffusionCondPDF α β z (X m.1 ω)), hcoeff]

/-! #### Damping Schedule and Damped Posterior Score -/

/-- Damping function predicate: monotonically decreasing on $[0, 1]$ with $h(0) = 1$ and
$h(1) = 0$. -/
def IsDampingFunction (h : ℝ → ℝ) : Prop :=
  AntitoneOn h (Set.Icc 0 1) ∧ h 0 = 1 ∧ h 1 = 0
/-- Definitional characterization of `IsDampingFunction h`. -/
@[simp, grind =] lemma isDampingFunction_iff (h : ℝ → ℝ) :
    IsDampingFunction h ↔ AntitoneOn h (Set.Icc 0 1) ∧ h 0 = 1 ∧ h 1 = 0 := Iff.rfl

/-- Nonnegativity $0 \le h(t)$ on $[0, 1]$ for any damping function $h$. -/
theorem IsDampingFunction.nonneg {h : ℝ → ℝ} (hh : IsDampingFunction h)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) : 0 ≤ h t :=
  hh.2.2 ▸ hh.1 ht ⟨zero_le_one, le_rfl⟩ ht.2

/-- Upper bound $h(t) \le 1$ on $[0, 1]$ for any damping function $h$. -/
theorem IsDampingFunction.le_one {h : ℝ → ℝ} (hh : IsDampingFunction h)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) : h t ≤ 1 :=
  hh.2.1 ▸ hh.1 ⟨le_rfl, zero_le_one⟩ ht ht.1

/-- Canonical linear damping function $h(t) = 1 - t$. -/
def linearDamping (t : ℝ) : ℝ := 1 - t
/-- Definitional unfolding of `linearDamping`. -/
lemma linearDamping_def : linearDamping = fun t ↦ 1 - t := rfl
/-- Pointwise evaluation of `linearDamping t`. -/
@[simp, grind =] lemma linearDamping_apply (t : ℝ) : linearDamping t = 1 - t := rfl

/-- The linear schedule `linearDamping` satisfies `IsDampingFunction`. -/
theorem isDampingFunction_linearDamping : IsDampingFunction linearDamping :=
  ⟨fun _ _ _ _ hxy ↦ by simp; linarith, by simp, by simp⟩

/-- The identically zero function does not satisfy `IsDampingFunction`. -/
theorem not_isDampingFunction_zero : ¬ IsDampingFunction 0 := fun h ↦ one_ne_zero h.2.1.symm

/-- Damped posterior score approximation
$\bar{S}_{n+1\mid n+1}(z, t) = \bar{S}_{n+1\mid n}(z, t) + h(t) \nabla \log p(Y_{n+1} \mid z)$. -/
def dampedPosteriorScore {d : ℕ}
    (priorScore : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (logLikGrad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  priorScore z t + h t • logLikGrad z
/-- Definitional unfolding of `dampedPosteriorScore`. -/
lemma dampedPosteriorScore_def {d : ℕ}
    (priorScore : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (logLikGrad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    dampedPosteriorScore priorScore logLikGrad h z t = priorScore z t + h t • logLikGrad z := rfl
/-- Pointwise evaluation of `dampedPosteriorScore`. -/
@[simp, grind =] lemma dampedPosteriorScore_apply {d : ℕ}
    (priorScore : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (logLikGrad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    dampedPosteriorScore priorScore logLikGrad h z t = priorScore z t + h t • logLikGrad z := rfl

/-- Initial boundary identity at $t = 0$: `dampedPosteriorScore` equals
`priorScore z 0 + logLikGrad z`. -/
theorem dampedPosteriorScore_zero {d : ℕ}
    (priorScore : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (logLikGrad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {h : ℝ → ℝ} (hh : IsDampingFunction h) (z : EuclideanSpace ℝ (Fin d)) :
    dampedPosteriorScore priorScore logLikGrad h z 0 = priorScore z 0 + logLikGrad z := by
  simp [hh.2.1]

/-- Exact Bayes posterior score recovery at $t = 0$: when `priorScore z 0 = ∇ (log priorPDF) z` and
$h$ is a damping function, `dampedPosteriorScore` at $t = 0$ equals
$\nabla \log (c \cdot \mathrm{priorPDF} \cdot \mathrm{likPDF})(z)$ for any $c > 0$. -/
theorem dampedPosteriorScore_zero_eq_posterior_score {d : ℕ}
    {priorScore : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {priorPDF likPDF : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ} {h : ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hh : IsDampingFunction h) (hc : 0 < c)
    (hprior_pos : 0 < priorPDF z) (hlik_pos : 0 < likPDF z)
    (hprior_diff : DifferentiableAt ℝ priorPDF z) (hlik_diff : DifferentiableAt ℝ likPDF z)
    (hprior_zero : priorScore z 0 = ∇ (fun y ↦ Real.log (priorPDF y)) z) :
    dampedPosteriorScore priorScore (fun y ↦ ∇ (fun w ↦ Real.log (likPDF w)) y) h z 0 =
      ∇ (fun y ↦ Real.log (c * (priorPDF y * likPDF y))) z := by
  rw [dampedPosteriorScore_zero _ _ hh z, hprior_zero]
  let post : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ c * (priorPDF y * likPDF y)
  have hp_grad : HasGradientAt (fun y ↦ Real.log (priorPDF y))
      ((priorPDF z)⁻¹ • ∇ priorPDF z) z :=
    (Real.hasDerivAt_log hprior_pos.ne').comp_hasGradientAt hprior_diff.hasGradientAt
  have hl_grad : HasGradientAt (fun w ↦ Real.log (likPDF w))
      ((likPDF z)⁻¹ • ∇ likPDF z) z :=
    (Real.hasDerivAt_log hlik_pos.ne').comp_hasGradientAt hlik_diff.hasGradientAt
  have hprod_diff : HasGradientAt post
      ((c * likPDF z) • ∇ priorPDF z + (c * priorPDF z) • ∇ likPDF z) z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hprior_diff.hasFDerivAt.mul hlik_diff.hasFDerivAt).const_mul c).congr_fderiv ?_
    ext w
    simp only [smul_apply, add_apply, map_add, map_smul, toDual_gradient, smul_eq_mul]; ring
  have hpost_pos : 0 < post z := mul_pos hc (mul_pos hprior_pos hlik_pos)
  have hpost_grad : HasGradientAt (fun y ↦ Real.log (post y))
      ((post z)⁻¹ • ((c * likPDF z) • ∇ priorPDF z + (c * priorPDF z) • ∇ likPDF z)) z :=
    (Real.hasDerivAt_log hpost_pos.ne').comp_hasGradientAt hprod_diff
  change ∇ (fun y ↦ Real.log (priorPDF y)) z + ∇ (fun w ↦ Real.log (likPDF w)) z =
    ∇ (fun y ↦ Real.log (post y)) z
  rw [hp_grad.gradient, hl_grad.gradient, hpost_grad.gradient, smul_add, smul_smul, smul_smul]
  dsimp only [post]; congr 1
  · congr 1; field_simp [hc.ne', hprior_pos.ne', hlik_pos.ne']
  · congr 1; field_simp [hc.ne', hprior_pos.ne', hlik_pos.ne']

/-- Terminal boundary identity at $t = 1$: `dampedPosteriorScore` equals `priorScore z 1`. -/
theorem dampedPosteriorScore_one {d : ℕ}
    (priorScore : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (logLikGrad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {h : ℝ → ℝ} (hh : IsDampingFunction h) (z : EuclideanSpace ℝ (Fin d)) :
    dampedPosteriorScore priorScore logLikGrad h z 1 = priorScore z 1 := by simp [hh.2.2]

/-- Terminal Gaussian score identity at $t = 1$: when paired with `ensemblePriorScore` on any
nonempty mini-batch ($M \ge 1$), `dampedPosteriorScore` at $t = 1$ equals $-z$. -/
theorem dampedPosteriorScore_ensemblePriorScore_one {d M : ℕ} [NeZero M]
    (batch : Fin M → EuclideanSpace ℝ (Fin d))
    (logLikGrad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {h : ℝ → ℝ} (hh : IsDampingFunction h) (z : EuclideanSpace ℝ (Fin d)) :
    dampedPosteriorScore (fun y s ↦ ensemblePriorScore (ensfAlpha s) (ensfBeta s) batch y)
      logLikGrad h z 1 = -z := by
  rw [dampedPosteriorScore_one _ _ hh z, ensemblePriorScore_one]

end Papers.arxiv_2312_10503
