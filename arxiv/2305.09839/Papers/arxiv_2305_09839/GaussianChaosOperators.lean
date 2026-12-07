module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Luís Peixoto Considera, Simon
   Thalabard, "Spontaneous stochasticity in the presence of intermittency", arXiv:2305.09839
   (v2), https://arxiv.org/abs/2305.09839. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.Generator
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2305_09839.CorrelationCholesky
public import TauCeti.Probability.Distributions.LogNormal.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian Multiplicative Chaos Normalization and Two-Particle Diffusion Operators

This module formalizes the log-normal Gaussian multiplicative chaos (GMC) $L^2$-normalization,
Gaussian moment-generating identities, the quenched GMC two-particle separation diffusion
generator $\mathcal{L}_2^Y$, its derivation from the Cholesky SDE representation, boundary-value
maximum/minimum principles, monotonicity, positivity, and uniqueness for $(\gamma\text{-BVP})$, and
the mean-field and effective Kraichnan operators $\mathcal{L}_2^*$ and $r^{\xi_\gamma}\partial_{rr}$
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_09839.gmcNorm`: $L^2$-normalization constant $Z_\eta = e^{\gamma^2 v}$.
- `Papers.arxiv_2305_09839.gmc_mgf_gaussianReal`,
  `Papers.arxiv_2305_09839.gmc_normalized_sq_expectation`,
  `Papers.arxiv_2305_09839.gmc_logNormal_second_moment`,
  `Papers.arxiv_2305_09839.gmc_two_point_mgf`, and
  `Papers.arxiv_2305_09839.gmc_increment_mgf_of_log_cov`: single-point, two-point correlated,
  and log-correlated increment Gaussian exponential moment identities.
- `Papers.arxiv_2305_09839.gmcPairVariance` and
  `Papers.arxiv_2305_09839.gmcPairGenerator`: diffusion variance and generator
  $\mathcal{L}_2^Y(X_1, r)$ via `ProbabilityTheory.diffusionGenerator`.
- `Papers.arxiv_2305_09839.gmcPairVariance_eq_cholesky_quadVar` and
  `Papers.arxiv_2305_09839.gmcPairGenerator_expected_eq_kraichnan`: Cholesky SDE quadratic
  variation identity and annealed two-point generator expectation.
- `Papers.arxiv_2305_09839.IsGmcSeparationBVP`,
  `Papers.arxiv_2305_09839.not_isLocalMin_of_isGmcSeparationBVP`,
  `Papers.arxiv_2305_09839.isGmcSeparationBVP_strictAntiOn`,
  `Papers.arxiv_2305_09839.isGmcSeparationBVP_pos`,
  `Papers.arxiv_2305_09839.isGmcSeparationBVP_unique`, and
  `Papers.arxiv_2305_09839.isGmcSeparationBVP_monofractal`: $(\gamma\text{-BVP})$ extremum,
  monotonicity, positivity, uniqueness, and monofractal existence witness.
- `Papers.arxiv_2305_09839.effectiveHurst`, `Papers.arxiv_2305_09839.meanFieldVariance`,
  `Papers.arxiv_2305_09839.meanFieldGenerator`,
  `Papers.arxiv_2305_09839.kraichnanEffectiveGenerator`, and
  `Papers.arxiv_2305_09839.meanFieldVariance_bounds`: mean-field operator $\mathcal{L}_2^*$ and
  two-sided comparison against the effective Kraichnan generator.

## Source correspondence

- Source: `main.tex` (`arXiv:2305.09839v2`), Eqs. (5), (9), (10),
  (11), (12), (13), (14) (labels `eq:MarkovGMC`, `eq:randompotentials`, `eq:pb2`, `eq:op2`,
  `eq:meanfield`, `eq:op3`, `eq:xigamma`) and surrounding text (lines 140–280, 310).
- `Source discrepancies`: None. (Note that $Z_\eta = \exp(\gamma^2 \mathbb{E}[Y^2])$ is the
  exact $L^2$
  normalization making $\mathbb{E}[e^{2\gamma Y} / Z_\eta^2] = 1$, whereas
  $\mathbb{E}[e^{\gamma Y} / Z_\eta] = \exp(-\gamma^2 \mathbb{E}[Y^2]/2)$.)
-/

public section

namespace Papers.arxiv_2305_09839

open MeasureTheory Filter Set Matrix
open scoped Topology

/-! ### Log-Normal GMC Normalization and Gaussian Moment Identities -/

/-- Log-normal Gaussian multiplicative chaos $L^2$-normalization factor
$Z_\eta = \exp(\gamma^2 v)$ for intermittency parameter $\gamma$ and field variance $v$
(`eq:MarkovGMC`, line 148). -/
noncomputable def gmcNorm (γ v : ℝ) : ℝ :=
  Real.exp (γ ^ 2 * v)

/-- Defining equation for `gmcNorm`. -/
theorem gmcNorm_def (γ v : ℝ) : gmcNorm γ v = Real.exp (γ ^ 2 * v) := by rfl

/-- At vanishing intermittency $\gamma = 0$, the GMC normalization equals $1$. -/
@[simp]
theorem gmcNorm_zero_left (v : ℝ) : gmcNorm 0 v = 1 := by
  simp [gmcNorm_def]

/-- At vanishing field variance $v = 0$, the GMC normalization equals $1$. -/
@[simp]
theorem gmcNorm_zero_right (γ : ℝ) : gmcNorm γ 0 = 1 := by
  simp [gmcNorm_def]

/-- Even symmetry of `gmcNorm` in the intermittency parameter $\gamma$. -/
@[simp]
theorem gmcNorm_neg (γ v : ℝ) : gmcNorm (-γ) v = gmcNorm γ v := by
  simp [gmcNorm_def]

/-- The GMC normalization factor $Z_\eta$ is strictly positive. -/
theorem gmcNorm_pos (γ v : ℝ) : 0 < gmcNorm γ v :=
  Real.exp_pos _

/-- Square of the GMC normalization factor: $Z_\eta^2 = \exp(2 \gamma^2 v)$. -/
theorem gmcNorm_sq (γ v : ℝ) : gmcNorm γ v ^ 2 = Real.exp (2 * γ ^ 2 * v) := by
  rw [gmcNorm_def, ← Real.exp_nat_mul]
  congr 1
  ring

/-- Exponential moment (MGF) identity for a centered Gaussian random variable
$Y \sim \mathcal{N}(0, v)$: $\mathbb{E}[e^{\gamma Y}] = \exp(\gamma^2 v / 2)$. -/
theorem gmc_mgf_gaussianReal (γ : ℝ) (v : NNReal) :
    ∫ y, Real.exp (γ * y) ∂(ProbabilityTheory.gaussianReal 0 v) =
      Real.exp (γ ^ 2 * (v : ℝ) / 2) := by
  have hmgf := congrFun (ProbabilityTheory.mgf_fun_id_gaussianReal (μ := 0) (v := v)) γ
  change ∫ y, Real.exp (γ * y) ∂(ProbabilityTheory.gaussianReal 0 v) =
    Real.exp (0 * γ + (v : ℝ) * γ ^ 2 / 2) at hmgf
  rw [hmgf]
  congr 1
  ring

/-- Exact $L^2$-normalization of the GMC weight $y \mapsto e^{\gamma y} / Z_\eta$ under
$Y \sim \mathcal{N}(0, v)$: $\mathbb{E}[(e^{\gamma Y} / Z_\eta)^2] = 1$. -/
theorem gmc_normalized_sq_expectation (γ : ℝ) (v : NNReal) :
    ∫ y, (Real.exp (γ * y) / gmcNorm γ v) ^ 2 ∂(ProbabilityTheory.gaussianReal 0 v) = 1 := by
  have heq : (fun y : ℝ ↦ (Real.exp (γ * y) / gmcNorm γ v) ^ 2) =
      fun y : ℝ ↦ Real.exp ((2 * γ) * y) * (gmcNorm γ v ^ 2)⁻¹ := by
    ext y
    rw [div_pow, div_eq_mul_inv, ← Real.exp_nat_mul]
    congr 1
    ring_nf
  rw [heq, integral_mul_const, gmc_mgf_gaussianReal (2 * γ) v, gmcNorm_sq]
  have harg : (2 * γ) ^ 2 * (v : ℝ) / 2 = 2 * γ ^ 2 * (v : ℝ) := by ring
  rw [harg, mul_inv_cancel₀ (Real.exp_pos _).ne']

/-- Unsquared form of the $L^2$-normalization identity for $e^{2\gamma Y} / Z_\eta^2$. -/
theorem gmc_normalized_sq_integral (γ : ℝ) (v : NNReal) :
    ∫ y, Real.exp (2 * γ * y) / gmcNorm γ v ^ 2 ∂(ProbabilityTheory.gaussianReal 0 v) = 1 := by
  have heq : (fun y : ℝ ↦ Real.exp (2 * γ * y) / gmcNorm γ v ^ 2) =
      fun y : ℝ ↦ (Real.exp (γ * y) / gmcNorm γ v) ^ 2 := by
    ext y
    rw [div_pow, ← Real.exp_nat_mul]
    congr 1
    ring_nf
  rw [heq]
  exact gmc_normalized_sq_expectation γ v

/-- Equivalent log-normal second-moment normalization on `TauCeti.Probability.logNormalMeasure 0 v`:
for $X = e^Y \sim \mathrm{LogNormal}(0, v)$, $\mathbb{E}[(X^\gamma / Z_\eta)^2] = 1$. -/
theorem gmc_logNormal_second_moment (γ : ℝ) (v : NNReal) :
    ∫ x, (x ^ γ / gmcNorm γ v) ^ 2 ∂(TauCeti.Probability.logNormalMeasure 0 v) = 1 := by
  have hae : (fun x : ℝ ↦ (x ^ γ / gmcNorm γ v) ^ 2) =ᵐ[TauCeti.Probability.logNormalMeasure 0 v]
      fun x : ℝ ↦ x ^ (2 * γ) * (gmcNorm γ v ^ 2)⁻¹ := by
    filter_upwards [TauCeti.Probability.ae_pos_logNormalMeasure 0 v] with x hx
    rw [div_pow, div_eq_mul_inv, ← Real.rpow_two (x ^ γ), ← Real.rpow_mul hx.le]
    ring_nf
  rw [integral_congr_ae hae, integral_mul_const,
    TauCeti.Probability.integral_rpow_logNormalMeasure 0 v (2 * γ), gmcNorm_sq]
  have harg : (2 * γ) * 0 + (2 * γ) ^ 2 * (v : ℝ) / 2 = 2 * γ ^ 2 * (v : ℝ) := by ring
  rw [harg, mul_inv_cancel₀ (Real.exp_pos _).ne']

/-- Joint exponential moment identity for two correlated centered Gaussians
$Y_1 = \sqrt{v}\, z_1$ and $Y_2 = \sqrt{v}(\rho z_1 + \sqrt{1 - \rho^2}\, z_2)$ realized on
independent standard normal coordinates $(z_1, z_2) \sim \mathcal{N}(0,1) \otimes \mathcal{N}(0,1)$:
$\mathbb{E}[e^{a Y_1 + b Y_2}] = \exp\bigl(\frac{v}{2}(a^2 + 2ab\rho + b^2)\bigr)$. -/
theorem gmc_two_point_mgf {v ρ : ℝ} (hv : 0 ≤ v) (hρ : ρ ^ 2 ≤ 1) (a b : ℝ) :
    ∫ z : ℝ × ℝ,
        Real.exp (a * (Real.sqrt v * z.1) +
          b * (Real.sqrt v * (ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2)))
        ∂((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)) =
      Real.exp (v * (a ^ 2 + 2 * a * b * ρ + b ^ 2) / 2) := by
  let u : ℝ := Real.sqrt v * (a + b * ρ)
  let w : ℝ := Real.sqrt v * (b * Real.sqrt (1 - ρ ^ 2))
  have hsplit :
      (fun z : ℝ × ℝ ↦
        Real.exp (a * (Real.sqrt v * z.1) +
          b * (Real.sqrt v * (ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2)))) =
      fun z : ℝ × ℝ ↦ Real.exp (u * z.1) * Real.exp (w * z.2) := by
    ext z
    rw [← Real.exp_add]
    congr 1
    dsimp [u, w]
    ring
  rw [hsplit, MeasureTheory.integral_prod_mul (fun x ↦ Real.exp (u * x)) (fun y ↦ Real.exp (w * y))]
  rw [gmc_mgf_gaussianReal u 1, gmc_mgf_gaussianReal w 1, ← Real.exp_add]
  congr 1
  have hsv : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv
  have hsρ : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hρ)
  have hu2 : u ^ 2 = v * (a + b * ρ) ^ 2 := by
    dsimp [u]
    rw [mul_pow, hsv]
  have hw2 : w ^ 2 = v * b ^ 2 * (1 - ρ ^ 2) := by
    dsimp [w]
    rw [mul_pow, mul_pow, hsv, hsρ]
    ring
  simp only [NNReal.coe_one, mul_one]
  rw [← add_div, hu2, hw2]
  ring

/-- Exponential moment of a centered Gaussian pair increment
$\Delta Y \sim \mathcal{N}(0, 2(v - c))$ with marginal variance $v$ and two-point covariance
$c \le v$: $\mathbb{E}[e^{a \Delta Y}] = \exp(a^2 (v - c))$. -/
theorem gmc_pair_increment_mgf (a : ℝ) {v c : ℝ} (hcv : c ≤ v) :
    let varInc : NNReal := ⟨2 * (v - c), mul_nonneg (by norm_num) (sub_nonneg.mpr hcv)⟩
    ∫ dy, Real.exp (a * dy) ∂(ProbabilityTheory.gaussianReal 0 varInc) =
      Real.exp (a ^ 2 * (v - c)) := by
  intro varInc
  rw [gmc_mgf_gaussianReal a varInc]
  congr 1
  change a ^ 2 * (2 * (v - c)) / 2 = a ^ 2 * (v - c)
  ring

/-- Exact power-law exponential moment of the log-correlated increment
$\Delta Y \sim \mathcal{N}(0, 2 \log(r/\eta))$ for $0 < \eta \le r$:
$\mathbb{E}[e^{a \Delta Y}] = (r / \eta)^{a^2}$, yielding $(r/\eta)^{\gamma^2}$ at $a = \gamma$
(`eq:meanfield`) and $(r/\eta)^{4\gamma^2}$ at $a = 2\gamma$ (`eq:op3`). -/
theorem gmc_increment_mgf_of_log_cov (a : ℝ) {η r : ℝ} (hη : 0 < η) (hηr : η ≤ r) :
    let varInc : NNReal :=
      ⟨2 * Real.log (r / η), mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hη).mpr hηr))⟩
    ∫ dy, Real.exp (a * dy) ∂(ProbabilityTheory.gaussianReal 0 varInc) = (r / η) ^ (a ^ 2) := by
  intro varInc
  rw [gmc_mgf_gaussianReal a varInc]
  have hlog : (varInc : ℝ) = 2 * Real.log (r / η) := rfl
  rw [hlog, Real.rpow_def_of_pos (div_pos (lt_of_lt_of_le hη hηr) hη)]
  congr 1
  ring

/-! ### Pair-Separation Diffusion Variance and Generator $\mathcal{L}_2^Y$ -/

/-- Diffusion variance coefficient of the relative-separation generator $\mathcal{L}_2^Y(x_1, r)$
(`eq:op2`, line 247):
$a_2^Y(x_1, r) = \frac{e^{2\gamma Y(x_1)}}{z^2}
\bigl(r^\xi + e^{2\gamma(Y(x_1+r)-Y(x_1))}(2 - r^\xi)\bigr) r^\xi$.
When $z = Z_\eta$, dividing by $2$ gives the coefficient of $\partial_{rr}$ in $\mathcal{L}_2^Y$. -/
noncomputable def gmcPairVariance (ξ γ z : ℝ) (Y : ℝ → ℝ) (x₁ r : ℝ) : ℝ :=
  (Real.exp (2 * γ * Y x₁) / z ^ 2) *
    (r ^ ξ + Real.exp (2 * γ * (Y (x₁ + r) - Y x₁)) * (2 - r ^ ξ)) * r ^ ξ

/-- Defining equation for `gmcPairVariance`. -/
theorem gmcPairVariance_def (ξ γ z : ℝ) (Y : ℝ → ℝ) (x₁ r : ℝ) :
    gmcPairVariance ξ γ z Y x₁ r =
      (Real.exp (2 * γ * Y x₁) / z ^ 2) *
        (r ^ ξ + Real.exp (2 * γ * (Y (x₁ + r) - Y x₁)) * (2 - r ^ ξ)) * r ^ ξ := by rfl

/-- Quenched GMC pair-separation diffusion generator $\mathcal{L}_2^Y(x_1, r)$ (`eq:op2`, line 247),
defined via `ProbabilityTheory.diffusionGenerator 0 (gmcPairVariance ...)`. -/
noncomputable def gmcPairGenerator (ξ γ z : ℝ) (Y : ℝ → ℝ) (x₁ : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ProbabilityTheory.diffusionGenerator 0 (gmcPairVariance ξ γ z Y x₁) f r

/-- Defining equation for `gmcPairGenerator`. -/
theorem gmcPairGenerator_def (ξ γ z : ℝ) (Y : ℝ → ℝ) (x₁ : ℝ) (f : ℝ → ℝ) :
    gmcPairGenerator ξ γ z Y x₁ f =
      ProbabilityTheory.diffusionGenerator 0 (gmcPairVariance ξ γ z Y x₁) f := by rfl

/-- Pointwise evaluation of the quenched GMC pair-separation diffusion generator (`eq:op2`). -/
@[simp]
theorem gmcPairGenerator_apply (ξ γ z : ℝ) (Y : ℝ → ℝ) (x₁ : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    gmcPairGenerator ξ γ z Y x₁ f r =
      (Real.exp (2 * γ * Y x₁) / (2 * z ^ 2)) *
        (r ^ ξ + Real.exp (2 * γ * (Y (x₁ + r) - Y x₁)) * (2 - r ^ ξ)) * r ^ ξ *
        deriv (deriv f) r := by
  rw [gmcPairGenerator_def, ProbabilityTheory.diffusionGenerator_zero_drift, gmcPairVariance_def]
  ring

/-- Symmetric two-point decomposition of `gmcPairVariance`, rewriting the exponential increment
in terms of $Y(x_1)$ and $Y(x_1 + r)$. -/
theorem gmcPairVariance_eq_split (ξ γ z : ℝ) (Y : ℝ → ℝ) (x₁ r : ℝ) :
    gmcPairVariance ξ γ z Y x₁ r =
      (Real.exp (2 * γ * Y x₁) / z ^ 2 * r ^ ξ +
        Real.exp (2 * γ * Y (x₁ + r)) / z ^ 2 * (2 - r ^ ξ)) * r ^ ξ := by
  have hexp : Real.exp (2 * γ * Y x₁) * Real.exp (2 * γ * (Y (x₁ + r) - Y x₁)) =
      Real.exp (2 * γ * Y (x₁ + r)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [gmcPairVariance_def]
  calc
    (Real.exp (2 * γ * Y x₁) / z ^ 2) *
        (r ^ ξ + Real.exp (2 * γ * (Y (x₁ + r) - Y x₁)) * (2 - r ^ ξ)) * r ^ ξ =
        (Real.exp (2 * γ * Y x₁) / z ^ 2 * r ^ ξ +
          (Real.exp (2 * γ * Y x₁) * Real.exp (2 * γ * (Y (x₁ + r) - Y x₁))) / z ^ 2 *
            (2 - r ^ ξ)) * r ^ ξ := by ring
    _ = (Real.exp (2 * γ * Y x₁) / z ^ 2 * r ^ ξ +
          Real.exp (2 * γ * Y (x₁ + r)) / z ^ 2 * (2 - r ^ ξ)) * r ^ ξ := by rw [hexp]

/-- Cholesky-to-generator bridge (`eq:randompotentials` $\to$ `eq:op2`): for $0 \le \xi$ and
$0 \le r \le 1$, the quadratic variation of the relative separation $d(X_2 - X_1)$ driven by the
Cholesky factor `choleskyFactor ξ r` with GMC weights $e^{\gamma Y(x_1)}/z$ and
$e^{\gamma Y(x_1 + r)}/z$ equals `gmcPairVariance ξ γ z Y x₁ r`. -/
theorem gmcPairVariance_eq_cholesky_quadVar {ξ r : ℝ} (hξ : 0 ≤ ξ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (γ z : ℝ) (Y : ℝ → ℝ) (x₁ : ℝ) :
    let d : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 1
    let weight : Fin 2 → ℝ := fun j ↦
      Real.exp (γ * (if j = 0 then Y x₁ else Y (x₁ + r))) / z
    let relVol : Fin 2 → ℝ := fun j ↦
      ((choleskyFactor ξ r)ᵀ.mulVec d) j * weight j
    dotProduct relVol relVol = gmcPairVariance ξ γ z Y x₁ r := by
  intro d weight relVol
  have hp₀ : 0 ≤ r ^ ξ := Real.rpow_nonneg hr₀ ξ
  have hp₁ : r ^ ξ ≤ 1 := Real.rpow_le_one hr₀ hr₁ hξ
  have hrad_nonneg : 0 ≤ 1 - (1 - r ^ ξ) ^ 2 := by
    have hfac : 1 - (1 - r ^ ξ) ^ 2 = r ^ ξ * (2 - r ^ ξ) := by ring
    rw [hfac]
    exact mul_nonneg hp₀ (by linarith)
  have hsq : Real.sqrt (1 - (1 - r ^ ξ) ^ 2) * Real.sqrt (1 - (1 - r ^ ξ) ^ 2) =
      1 - (1 - r ^ ξ) ^ 2 := Real.mul_self_sqrt hrad_nonneg
  have hexp₁ : Real.exp (γ * Y x₁) * Real.exp (γ * Y x₁) = Real.exp (2 * γ * Y x₁) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp₂ : Real.exp (γ * Y (x₁ + r)) * Real.exp (γ * Y (x₁ + r)) =
      Real.exp (2 * γ * Y (x₁ + r)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [gmcPairVariance_eq_split]
  simp only [relVol, weight, d, dotProduct, Matrix.mulVec, Matrix.transpose_apply,
    Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, choleskyFactor_zero_zero,
    choleskyFactor_one_zero, choleskyFactor_zero_one, choleskyFactor_one_one, one_mul, zero_mul]
  calc
    ((-1 + (1 - r ^ ξ) * 1) * (Real.exp (γ * Y x₁) / z)) *
          ((-1 + (1 - r ^ ξ) * 1) * (Real.exp (γ * Y x₁) / z)) +
        ((0 + Real.sqrt (1 - (1 - r ^ ξ) ^ 2) * 1) * (Real.exp (γ * Y (x₁ + r)) / z)) *
          ((0 + Real.sqrt (1 - (1 - r ^ ξ) ^ 2) * 1) * (Real.exp (γ * Y (x₁ + r)) / z)) =
        (r ^ ξ * r ^ ξ) * ((Real.exp (γ * Y x₁) * Real.exp (γ * Y x₁)) / z ^ 2) +
          (Real.sqrt (1 - (1 - r ^ ξ) ^ 2) * Real.sqrt (1 - (1 - r ^ ξ) ^ 2)) *
            ((Real.exp (γ * Y (x₁ + r)) * Real.exp (γ * Y (x₁ + r))) / z ^ 2) := by ring
    _ = (r ^ ξ * r ^ ξ) * (Real.exp (2 * γ * Y x₁) / z ^ 2) +
          (1 - (1 - r ^ ξ) ^ 2) * (Real.exp (2 * γ * Y (x₁ + r)) / z ^ 2) := by
      rw [hsq, hexp₁, hexp₂]
    _ = (Real.exp (2 * γ * Y x₁) / z ^ 2 * r ^ ξ +
          Real.exp (2 * γ * Y (x₁ + r)) / z ^ 2 * (2 - r ^ ξ)) * r ^ ξ := by ring

/-- Nonnegativity of `gmcPairVariance` for $0 \le \xi$ and $0 \le r \le 1$. -/
theorem gmcPairVariance_nonneg {ξ r : ℝ} (hξ : 0 ≤ ξ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (γ z : ℝ) (Y : ℝ → ℝ) (x₁ : ℝ) :
    0 ≤ gmcPairVariance ξ γ z Y x₁ r := by
  have hp₀ : 0 ≤ r ^ ξ := Real.rpow_nonneg hr₀ ξ
  have hp₁ : r ^ ξ ≤ 1 := Real.rpow_le_one hr₀ hr₁ hξ
  rw [gmcPairVariance_def]
  exact mul_nonneg
    (mul_nonneg (div_nonneg (Real.exp_pos _).le (sq_nonneg _))
      (add_nonneg hp₀ (mul_nonneg (Real.exp_pos _).le (by linarith))))
    hp₀

/-- Strict positivity of `gmcPairVariance` for $0 \le \xi$, $0 < r \le 1$, and $z \ne 0$. -/
theorem gmcPairVariance_pos {ξ r z : ℝ} (hξ : 0 ≤ ξ) (hr₀ : 0 < r) (hr₁ : r ≤ 1) (hz : z ≠ 0)
    (γ : ℝ) (Y : ℝ → ℝ) (x₁ : ℝ) :
    0 < gmcPairVariance ξ γ z Y x₁ r := by
  have hp₀ : 0 < r ^ ξ := Real.rpow_pos_of_pos hr₀ ξ
  have hp₁ : r ^ ξ ≤ 1 := Real.rpow_le_one hr₀.le hr₁ hξ
  have hz2 : 0 < z ^ 2 := sq_pos_of_ne_zero hz
  have htwo : 0 < 2 - r ^ ξ := by linarith
  rw [gmcPairVariance_def]
  exact mul_pos
    (mul_pos (div_pos (Real.exp_pos _) hz2)
      (add_pos hp₀ (mul_pos (Real.exp_pos _) htwo)))
    hp₀

/-- Monofractal reduction ($\gamma = 0, z = 1$) of `gmcPairVariance`:
$a_2^0(x_1, r) = 2 r^\xi$. -/
@[simp]
theorem gmcPairVariance_zero_intermittency (ξ : ℝ) (Y : ℝ → ℝ) (x₁ r : ℝ) :
    gmcPairVariance ξ 0 1 Y x₁ r = 2 * r ^ ξ := by
  rw [gmcPairVariance_def]
  ring_nf
  simp

/-- Monofractal reduction ($\gamma = 0, z = 1$) of `gmcPairGenerator` (line 255):
$\mathcal{L}_2^0 f(r) = r^\xi f''(r)$. -/
theorem gmcPairGenerator_zero_intermittency (ξ : ℝ) (Y : ℝ → ℝ) (x₁ : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    gmcPairGenerator ξ 0 1 Y x₁ f r = r ^ ξ * deriv (deriv f) r := by
  simp

/-- The quenched GMC pair generator $\mathcal{L}_2^Y$ is a Bakry–Émery diffusion operator on
$C^2(\mathbb{R})$. -/
theorem isDiffusionOperatorOn_gmcPairGenerator (ξ γ z : ℝ) (Y : ℝ → ℝ) (x₁ : ℝ) :
    ProbabilityTheory.IsDiffusionOperatorOn (gmcPairGenerator ξ γ z Y x₁)
      {f : ℝ → ℝ | ContDiff ℝ 2 f} := by
  rw [show gmcPairGenerator ξ γ z Y x₁ =
      ProbabilityTheory.diffusionGenerator 0 (gmcPairVariance ξ γ z Y x₁) from
    funext fun f ↦ gmcPairGenerator_def ξ γ z Y x₁ f]
  exact ProbabilityTheory.isDiffusionOperatorOn_diffusionGenerator 0
    (gmcPairVariance ξ γ z Y x₁)

/-- Annealed two-point expectation of the quenched GMC pair generator (illustrating why
averaging $\mathcal{L}_2^Y$ alone without the coupling to $T_1^Y$ yields exponent $\xi$):
when $(Y(x_1), Y(x_1 + r))$ has centered joint Gaussian law with marginal variance $v \ge 0$ and
correlation $\rho \in [-1, 1]$ normalized by $Z = e^{\gamma^2 v}$ and $r \ne 0$, the expected
generator equals $r^\xi f''(r)$. -/
theorem gmcPairGenerator_expected_eq_kraichnan {ξ γ v ρ x₁ r : ℝ}
    (hv : 0 ≤ v) (hρ : ρ ^ 2 ≤ 1) (hr : r ≠ 0) (f : ℝ → ℝ) :
    let Y₂ : ℝ × ℝ → ℝ → ℝ := fun z x ↦
      if x = x₁ then Real.sqrt v * z.1
      else Real.sqrt v * (ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2)
    ∫ z : ℝ × ℝ, gmcPairGenerator ξ γ (gmcNorm γ v) (Y₂ z) x₁ f r
        ∂((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)) =
      r ^ ξ * deriv (deriv f) r := by
  intro Y₂
  have hxne : x₁ + r ≠ x₁ := by
    intro h
    exact hr (by linarith)
  let e₁ : ℝ × ℝ → ℝ := fun z ↦ Real.exp (2 * γ * (Real.sqrt v * z.1))
  let e₂ : ℝ × ℝ → ℝ := fun z ↦
    Real.exp (2 * γ * (Real.sqrt v * (ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2)))
  let c₁ : ℝ := r ^ ξ * r ^ ξ / (2 * gmcNorm γ v ^ 2) * deriv (deriv f) r
  let c₂ : ℝ := (2 - r ^ ξ) * r ^ ξ / (2 * gmcNorm γ v ^ 2) * deriv (deriv f) r
  let P := (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)
  have hfun : (fun z : ℝ × ℝ ↦ gmcPairGenerator ξ γ (gmcNorm γ v) (Y₂ z) x₁ f r) =
      fun z : ℝ × ℝ ↦ c₁ * e₁ z + c₂ * e₂ z := by
    ext z
    have hy1 : Y₂ z x₁ = Real.sqrt v * z.1 := by simp [Y₂]
    have hy2 : Y₂ z (x₁ + r) = Real.sqrt v * (ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2) := by
      simp [Y₂, hxne]
    rw [gmcPairGenerator_def, ProbabilityTheory.diffusionGenerator_zero_drift,
      gmcPairVariance_eq_split, hy1, hy2]
    dsimp [c₁, c₂, e₁, e₂]
    ring
  have hint₁ : Integrable e₁ P := by
    have hconst : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (ProbabilityTheory.gaussianReal 0 1) :=
      integrable_const 1
    have hfst : Integrable (fun x : ℝ ↦ Real.exp (2 * γ * Real.sqrt v * x))
        (ProbabilityTheory.gaussianReal 0 1) :=
      ProbabilityTheory.integrable_exp_mul_gaussianReal _
    have hprod := hfst.mul_prod hconst
    refine hprod.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp [e₁]
    rw [mul_one]
    congr 1
    ring
  have hint₂ : Integrable e₂ P := by
    have h1 : Integrable (fun x : ℝ ↦ Real.exp (2 * γ * Real.sqrt v * ρ * x))
        (ProbabilityTheory.gaussianReal 0 1) :=
      ProbabilityTheory.integrable_exp_mul_gaussianReal _
    have h2 : Integrable (fun y : ℝ ↦ Real.exp (2 * γ * Real.sqrt v * Real.sqrt (1 - ρ ^ 2) * y))
        (ProbabilityTheory.gaussianReal 0 1) :=
      ProbabilityTheory.integrable_exp_mul_gaussianReal _
    have hprod := h1.mul_prod h2
    refine hprod.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp [e₂]
    rw [← Real.exp_add]
    congr 1
    ring
  have he₁ : ∫ z, e₁ z ∂P = gmcNorm γ v ^ 2 := by
    have h := gmc_two_point_mgf hv hρ (2 * γ) 0
    have heq : (fun z : ℝ × ℝ ↦ Real.exp ((2 * γ) * (Real.sqrt v * z.1) +
        0 * (Real.sqrt v * (ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2)))) = e₁ := by
      ext z
      dsimp [e₁]
      ring_nf
    rw [heq] at h
    rw [h, gmcNorm_sq]
    congr 1
    ring
  have he₂ : ∫ z, e₂ z ∂P = gmcNorm γ v ^ 2 := by
    have h := gmc_two_point_mgf hv hρ 0 (2 * γ)
    have heq : (fun z : ℝ × ℝ ↦ Real.exp (0 * (Real.sqrt v * z.1) +
        (2 * γ) * (Real.sqrt v * (ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2)))) = e₂ := by
      ext z
      dsimp [e₂]
      ring_nf
    rw [heq] at h
    rw [h, gmcNorm_sq]
    congr 1
    ring
  rw [hfun, integral_add (hint₁.const_mul c₁) (hint₂.const_mul c₂),
    integral_const_mul, integral_const_mul, he₁, he₂]
  have hzn : gmcNorm γ v ≠ 0 := (gmcNorm_pos γ v).ne'
  dsimp [c₁, c₂]
  field_simp [hzn]
  ring

/-! ### The $(\gamma\text{-BVP})$, Extremum Principles, Monotonicity, Positivity, and Uniqueness -/

/-- The quenched boundary-value problem $(\gamma\text{-BVP})$ on $[\eta, 1]$ (`eq:pb2`, lines
235–242): $\mathcal{L}_2^Y T = -1$ on $(\eta, 1)$ with absorbing Dirichlet condition $T(1) = 0$
and reflecting right-derivative Neumann condition $\partial_r^+ T(\eta) = 0$. -/
structure IsGmcSeparationBVP (ξ γ z η : ℝ) (Y : ℝ → ℝ) (x₁ : ℝ) (T : ℝ → ℝ) : Prop where
  /-- Continuity of $T$ on the closed interval $[\eta, 1]$. -/
  continuousOn : ContinuousOn T (Set.Icc η 1)
  /-- Differentiability of $T$ on the open interior $(\eta, 1)$. -/
  differentiableOn : DifferentiableOn ℝ T (Set.Ioo η 1)
  /-- Second-order differentiability of $T$ at every interior point $r \in (\eta, 1)$. -/
  deriv_differentiableAt : ∀ r ∈ Set.Ioo η 1, DifferentiableAt ℝ (deriv T) r
  /-- Differential equation $\mathcal{L}_2^Y T(r) = -1$ on $(\eta, 1)$. -/
  ode : ∀ r ∈ Set.Ioo η 1, gmcPairGenerator ξ γ z Y x₁ T r = -1
  /-- Absorbing exit boundary condition $T(1) = 0$. -/
  dirichlet_one : T 1 = 0
  /-- Reflecting inner boundary condition $\partial_r^+ T(\eta) = 0$. -/
  neumann_eta : HasDerivWithinAt T 0 (Set.Ici η) η

/-- Interior minimum principle for `gmcPairGenerator`: at a local minimum $r \in [0, 1]$ of a
globally differentiable function $f$ whose derivative is differentiable at $r$,
$\mathcal{L}_2^Y f(r) \ge 0$. -/
theorem gmcPairGenerator_nonneg_of_isLocalMin {ξ r : ℝ} (hξ : 0 ≤ ξ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (γ z : ℝ) (Y : ℝ → ℝ) (x₁ : ℝ) {f : ℝ → ℝ}
    (hf₁ : Differentiable ℝ f) (hf₂ : DifferentiableAt ℝ (deriv f) r) (hmin : IsLocalMin f r) :
    0 ≤ gmcPairGenerator ξ γ z Y x₁ f r :=
  ProbabilityTheory.diffusionGenerator_nonneg_of_isLocalMin 0 hf₁ hf₂ hmin
    (gmcPairVariance_nonneg hξ hr₀ hr₁ γ z Y x₁)

/-- Interior maximum principle for `gmcPairGenerator`: at a local maximum $r \in [0, 1]$ of a
globally differentiable function $f$ whose derivative is differentiable at $r$,
$\mathcal{L}_2^Y f(r) \le 0$. -/
theorem gmcPairGenerator_nonpos_of_isLocalMax {ξ r : ℝ} (hξ : 0 ≤ ξ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (γ z : ℝ) (Y : ℝ → ℝ) (x₁ : ℝ) {f : ℝ → ℝ}
    (hf₁ : Differentiable ℝ f) (hf₂ : DifferentiableAt ℝ (deriv f) r) (hmax : IsLocalMax f r) :
    gmcPairGenerator ξ γ z Y x₁ f r ≤ 0 :=
  ProbabilityTheory.diffusionGenerator_nonpos_of_isLocalMax 0 hf₁ hf₂ hmax
    (gmcPairVariance_nonneg hξ hr₀ hr₁ γ z Y x₁)

private lemma isGmcSeparationBVP_deriv_deriv_neg {ξ γ z η : ℝ} {Y : ℝ → ℝ} {x₁ : ℝ} {T : ℝ → ℝ}
    (hξ : 0 ≤ ξ) (hη₀ : 0 < η) (hz : z ≠ 0) (hT : IsGmcSeparationBVP ξ γ z η Y x₁ T)
    {r : ℝ} (hr : r ∈ Set.Ioo η 1) :
    deriv (deriv T) r < 0 := by
  have hvar : 0 < gmcPairVariance ξ γ z Y x₁ r :=
    gmcPairVariance_pos hξ (lt_trans hη₀ hr.1) hr.2.le hz γ Y x₁
  have hode := hT.ode r hr
  rw [gmcPairGenerator_def, ProbabilityTheory.diffusionGenerator_zero_drift] at hode
  nlinarith

/-- Any solution of $(\gamma\text{-BVP})$ has strictly negative second derivative on $(\eta, 1)$
and therefore cannot attain an interior local minimum in $(\eta, 1)$. -/
theorem not_isLocalMin_of_isGmcSeparationBVP {ξ γ z η : ℝ} {Y : ℝ → ℝ} {x₁ : ℝ} {T : ℝ → ℝ}
    (hξ : 0 ≤ ξ) (hη₀ : 0 < η) (hz : z ≠ 0) (hT : IsGmcSeparationBVP ξ γ z η Y x₁ T)
    {r : ℝ} (hr : r ∈ Set.Ioo η 1) :
    ¬ IsLocalMin T r := by
  intro hmin
  have hd0 : deriv T r = 0 := hmin.deriv_eq_zero
  have hd2_neg : deriv (deriv T) r < 0 :=
    isGmcSeparationBVP_deriv_deriv_neg hξ hη₀ hz hT hr
  have hev_deriv : ∀ᶠ y in 𝓝[>] r, deriv T y < 0 := by
    have hslope := (hT.deriv_differentiableAt r hr).hasDerivAt.tendsto_slope_zero_right
    have hev_slope := hslope.eventually (Iio_mem_nhds hd2_neg)
    rw [eventually_nhdsWithin_iff] at hev_slope ⊢
    obtain ⟨δ, hδ, hmem⟩ := Metric.eventually_nhds_iff.mp hev_slope
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun y hy hyr ↦ ?_⟩
    have hpos_t : 0 < y - r := sub_pos.mpr hyr
    have hdist : dist (y - r) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hpos_t]
      have hy' : |y - r| < δ := by simpa [Real.dist_eq] using hy
      linarith [le_abs_self (y - r)]
    have hs := hmem hdist hpos_t
    rw [add_sub_cancel, hd0, sub_zero, smul_eq_mul] at hs
    have hmul : (y - r) * ((y - r)⁻¹ * deriv T y) < 0 := mul_neg_of_pos_of_neg hpos_t hs
    rwa [← mul_assoc, mul_inv_cancel₀ hpos_t.ne', one_mul] at hmul
  rw [eventually_nhdsWithin_iff] at hev_deriv
  obtain ⟨δ₁, hδ₁, hneg_d⟩ := Metric.eventually_nhds_iff.mp hev_deriv
  obtain ⟨δ₂, hδ₂, hloc⟩ := Metric.eventually_nhds_iff.mp hmin
  have hIoo : Set.Ioo η 1 ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr
  obtain ⟨δ₃, hδ₃, hsub_Ioo⟩ := Metric.mem_nhds_iff.mp hIoo
  let ε : ℝ := min δ₁ (min δ₂ δ₃) / 2
  have hε_pos : 0 < ε := by positivity
  have hε₁ : ε < δ₁ := (half_lt_self (lt_min hδ₁ (lt_min hδ₂ hδ₃))).trans_le (min_le_left _ _)
  have hε₂ : ε < δ₂ :=
    (half_lt_self (lt_min hδ₁ (lt_min hδ₂ hδ₃))).trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
  have hε₃ : ε < δ₃ :=
    (half_lt_self (lt_min hδ₁ (lt_min hδ₂ hδ₃))).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
  have hIcc_sub : Set.Icc r (r + ε) ⊆ Set.Ioo η 1 := by
    intro y hy
    apply hsub_Ioo
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
    linarith [hy.2]
  have hcont : ContinuousOn T (Set.Icc r (r + ε)) :=
    (hT.differentiableOn.mono hIcc_sub).continuousOn
  have hderiv_neg : ∀ y ∈ interior (Set.Icc r (r + ε)), deriv T y < 0 := by
    intro y hy
    rw [interior_Icc] at hy
    have hdist : dist y r < δ₁ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
      linarith [hy.2]
    exact hneg_d hdist hy.1
  have hanti : StrictAntiOn T (Set.Icc r (r + ε)) :=
    strictAntiOn_of_deriv_neg (convex_Icc r (r + ε)) hcont hderiv_neg
  have hlt : T (r + ε) < T r := hanti (left_mem_Icc.mpr (by linarith))
    (right_mem_Icc.mpr (by linarith)) (by linarith)
  have hle : T r ≤ T (r + ε) := hloc (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]
    exact hε₂)
  linarith

/-- Any solution $T$ of $(\gamma\text{-BVP})$ with $z \ne 0$ and $\eta > 0$ has strictly negative
first derivative throughout $(\eta, 1)$. -/
theorem isGmcSeparationBVP_deriv_neg {ξ γ z η : ℝ} {Y : ℝ → ℝ} {x₁ : ℝ} {T : ℝ → ℝ}
    (hξ : 0 ≤ ξ) (hη₀ : 0 < η) (hz : z ≠ 0) (hT : IsGmcSeparationBVP ξ γ z η Y x₁ T)
    {r : ℝ} (hr : r ∈ Set.Ioo η 1) :
    deriv T r < 0 := by
  have hd_cont : ContinuousOn (deriv T) (Set.Ioo η 1) := by
    intro y hy
    exact (hT.deriv_differentiableAt y hy).continuousAt.continuousWithinAt
  have hd_anti : StrictAntiOn (deriv T) (Set.Ioo η 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo η 1) hd_cont
    intro y hy
    rw [interior_Ioo] at hy
    exact isGmcSeparationBVP_deriv_deriv_neg hξ hη₀ hz hT hy
  by_contra hnonneg
  push Not at hnonneg
  let r₀ : ℝ := (η + r) / 2
  have hr₀_mem : r₀ ∈ Set.Ioo η 1 := by
    dsimp [r₀]
    exact ⟨by linarith [hr.1], by linarith [hr.1, hr.2]⟩
  have hr₀_lt : r₀ < r := by dsimp [r₀]; linarith [hr.1]
  have hd_r₀_pos : 0 < deriv T r₀ := lt_of_le_of_lt hnonneg (hd_anti hr₀_mem hr hr₀_lt)
  have hslope_gt : ∀ x ∈ Set.Ioo η r₀, deriv T r₀ < slope T η x := by
    intro x hx
    have hIcc : Set.Icc η x ⊆ Set.Icc η 1 :=
      Set.Icc_subset_Icc_right (hx.2.le.trans hr₀_mem.2.le)
    have hIoo : Set.Ioo η x ⊆ Set.Ioo η 1 :=
      Set.Ioo_subset_Ioo_right (hx.2.le.trans hr₀_mem.2.le)
    obtain ⟨c, hc, hcmvt⟩ :=
      exists_deriv_eq_slope T hx.1 (hT.continuousOn.mono hIcc) (hT.differentiableOn.mono hIoo)
    have hc_mem : c ∈ Set.Ioo η 1 := hIoo hc
    have hlt_c : c < r₀ := lt_trans hc.2 hx.2
    rw [← slope_def_field] at hcmvt
    rw [← hcmvt]
    exact hd_anti hc_mem hr₀_mem hlt_c
  have htend : Tendsto (slope T η) (𝓝[>] η) (𝓝 0) := by
    have hs := hasDerivWithinAt_iff_tendsto_slope.mp hT.neumann_eta
    have hset : Set.Ici η \ {η} = Set.Ioi η := by
      ext x
      simp [lt_iff_le_and_ne]
    rwa [hset] at hs
  have hev : ∀ᶠ x in 𝓝[>] η, deriv T r₀ ≤ slope T η x :=
    Filter.Eventually.mono (Ioo_mem_nhdsGT hr₀_mem.1) fun x hx ↦ (hslope_gt x hx).le
  have hle0 : deriv T r₀ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend hev
  linarith

/-- Any solution $T$ of $(\gamma\text{-BVP})$ with $z \ne 0$ and $\eta > 0$ is strictly
decreasing on $[\eta, 1]$. -/
theorem isGmcSeparationBVP_strictAntiOn {ξ γ z η : ℝ} {Y : ℝ → ℝ} {x₁ : ℝ} {T : ℝ → ℝ}
    (hξ : 0 ≤ ξ) (hη₀ : 0 < η) (hz : z ≠ 0) (hT : IsGmcSeparationBVP ξ γ z η Y x₁ T) :
    StrictAntiOn T (Set.Icc η 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc η 1) hT.continuousOn
  intro r hr
  rw [interior_Icc] at hr
  exact isGmcSeparationBVP_deriv_neg hξ hη₀ hz hT hr

/-- Any solution $T$ of $(\gamma\text{-BVP})$ with $z \ne 0$ and $0 < \eta < 1$ is strictly
positive on $[\eta, 1)$. -/
theorem isGmcSeparationBVP_pos {ξ γ z η : ℝ} {Y : ℝ → ℝ} {x₁ : ℝ} {T : ℝ → ℝ}
    (hξ : 0 ≤ ξ) (hη₀ : 0 < η) (hz : z ≠ 0) (hT : IsGmcSeparationBVP ξ γ z η Y x₁ T)
    {r : ℝ} (hr : r ∈ Set.Ico η 1) :
    0 < T r := by
  have hanti := isGmcSeparationBVP_strictAntiOn hξ hη₀ hz hT
  have h1 : (1 : ℝ) ∈ Set.Icc η 1 := ⟨hr.1.trans hr.2.le, le_rfl⟩
  rw [← hT.dirichlet_one]
  exact hanti ⟨hr.1, hr.2.le⟩ h1 hr.2

/-- Uniqueness of solutions to $(\gamma\text{-BVP})$ on $[\eta, 1]$ for $0 \le \xi$,
$0 < \eta < 1$, and $z \ne 0$. -/
theorem isGmcSeparationBVP_unique {ξ γ z η : ℝ} {Y : ℝ → ℝ} {x₁ : ℝ} {T₁ T₂ : ℝ → ℝ}
    (hξ : 0 ≤ ξ) (hη₀ : 0 < η) (hη₁ : η < 1) (hz : z ≠ 0)
    (hT₁ : IsGmcSeparationBVP ξ γ z η Y x₁ T₁)
    (hT₂ : IsGmcSeparationBVP ξ γ z η Y x₁ T₂) :
    ∀ r ∈ Set.Icc η 1, T₁ r = T₂ r := by
  let u : ℝ → ℝ := T₁ - T₂
  have hu_cont : ContinuousOn u (Set.Icc η 1) := hT₁.continuousOn.sub hT₂.continuousOn
  have hu_diff : DifferentiableOn ℝ u (Set.Ioo η 1) :=
    hT₁.differentiableOn.sub hT₂.differentiableOn
  have hdu_eq : Set.EqOn (deriv u) (fun r ↦ deriv T₁ r - deriv T₂ r) (Set.Ioo η 1) := by
    intro r hr
    have hd1 : DifferentiableAt ℝ T₁ r :=
      (hT₁.differentiableOn r hr).differentiableAt (isOpen_Ioo.mem_nhds hr)
    have hd2 : DifferentiableAt ℝ T₂ r :=
      (hT₂.differentiableOn r hr).differentiableAt (isOpen_Ioo.mem_nhds hr)
    exact deriv_sub hd1 hd2
  have hdu_ev : ∀ r ∈ Set.Ioo η 1, deriv u =ᶠ[𝓝 r] fun y ↦ deriv T₁ y - deriv T₂ y := by
    intro r hr
    filter_upwards [isOpen_Ioo.mem_nhds hr] with y hy
    exact hdu_eq hy
  have hdu_diff : DifferentiableOn ℝ (deriv u) (Set.Ioo η 1) := by
    intro r hr
    have hd12 : DifferentiableAt ℝ (fun y ↦ deriv T₁ y - deriv T₂ y) r :=
      (hT₁.deriv_differentiableAt r hr).sub (hT₂.deriv_differentiableAt r hr)
    exact (hd12.congr_of_eventuallyEq (hdu_ev r hr)).differentiableWithinAt
  have hdu_deriv_zero : Set.EqOn (deriv (deriv u)) (fun _ ↦ 0) (Set.Ioo η 1) := by
    intro r hr
    have hev_deriv : deriv (deriv u) r = deriv (fun y ↦ deriv T₁ y - deriv T₂ y) r :=
      (hdu_ev r hr).deriv_eq
    have hd_sub : deriv (fun y ↦ deriv T₁ y - deriv T₂ y) r =
        deriv (deriv T₁) r - deriv (deriv T₂) r :=
      deriv_sub (hT₁.deriv_differentiableAt r hr) (hT₂.deriv_differentiableAt r hr)
    have hvar_pos : 0 < gmcPairVariance ξ γ z Y x₁ r :=
      gmcPairVariance_pos hξ (lt_trans hη₀ hr.1) hr.2.le hz γ Y x₁
    have hode₁ := hT₁.ode r hr
    have hode₂ := hT₂.ode r hr
    rw [gmcPairGenerator_def, ProbabilityTheory.diffusionGenerator_zero_drift] at hode₁ hode₂
    have heq2 : deriv (deriv T₁) r = deriv (deriv T₂) r := by
      have hmul : gmcPairVariance ξ γ z Y x₁ r * (deriv (deriv T₁) r - deriv (deriv T₂) r) = 0 := by
        linarith
      rcases mul_eq_zero.mp hmul with h0 | hdiff
      · exact absurd h0 hvar_pos.ne'
      · exact sub_eq_zero.mp hdiff
    rw [hev_deriv, hd_sub, heq2, sub_self]
  obtain ⟨C, hC⟩ :=
    isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo η 1).isPreconnected hdu_diff
      hdu_deriv_zero
  have hu_neu : HasDerivWithinAt u 0 (Set.Ici η) η := by
    simpa [u, sub_zero] using hT₁.neumann_eta.sub hT₂.neumann_eta
  have htend0 : Tendsto (slope u η) (𝓝[>] η) (𝓝 0) := by
    have hs := hasDerivWithinAt_iff_tendsto_slope.mp hu_neu
    have hset : Set.Ici η \ {η} = Set.Ioi η := by
      ext x
      simp [lt_iff_le_and_ne]
    rwa [hset] at hs
  have htendC : Tendsto (slope u η) (𝓝[>] η) (𝓝 C) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hη₁] with x hx
    have hIcc : Set.Icc η x ⊆ Set.Icc η 1 := Set.Icc_subset_Icc_right hx.2.le
    have hIoo : Set.Ioo η x ⊆ Set.Ioo η 1 := Set.Ioo_subset_Ioo_right hx.2.le
    obtain ⟨c, hc, hcmvt⟩ :=
      exists_deriv_eq_slope u hx.1 (hu_cont.mono hIcc) (hu_diff.mono hIoo)
    rw [← slope_def_field] at hcmvt
    rw [← hcmvt, hC c (hIoo hc)]
  have hC0 : C = 0 := tendsto_nhds_unique htendC htend0
  have hdu0 : Set.EqOn (deriv u) (fun _ ↦ 0) (Set.Ioo η 1) := by
    intro r hr
    rw [hC r hr, hC0]
  obtain ⟨K, hK⟩ :=
    isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo η 1).isPreconnected hu_diff hdu0
  have hu_eq_K : Set.EqOn u (fun _ ↦ K) (Set.Icc η 1) := by
    intro r hr
    have hr_cl : r ∈ closure (Set.Ioo η 1) := by
      rwa [closure_Ioo hη₁.ne]
    have : (𝓝[Set.Ioo η 1] r).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hr_cl
    have ht1 : Tendsto u (𝓝[Set.Ioo η 1] r) (𝓝 (u r)) :=
      (hu_cont r hr).tendsto.mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self)
    have ht2 : Tendsto u (𝓝[Set.Ioo η 1] r) (𝓝 K) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun y hy ↦ (hK y hy).symm)
    exact tendsto_nhds_unique ht1 ht2
  have hK0 : K = 0 := by
    have h1 := hu_eq_K (right_mem_Icc.mpr hη₁.le)
    have hu1 : u 1 = 0 := by simp [u, hT₁.dirichlet_one, hT₂.dirichlet_one]
    linarith
  intro r hr
  have hur : u r = 0 := by rw [hu_eq_K hr, hK0]
  exact sub_eq_zero.mp hur

/-- Exact closed-form solution of $(\gamma\text{-BVP})$ in the monofractal Kraichnan regime
$\gamma = 0, z = 1$ for $0 < \xi < 1$:
$T_1^0(r) = \frac{1}{1 - \xi} \bigl(\frac{1 - r^{2 - \xi}}{2 - \xi} - \eta^{1 - \xi}(1 - r)\bigr)$.
-/
noncomputable def monofractalSeparationTime (ξ η r : ℝ) : ℝ :=
  ((1 - r ^ (2 - ξ)) / (2 - ξ) - η ^ (1 - ξ) * (1 - r)) / (1 - ξ)

/-- Defining equation for `monofractalSeparationTime`. -/
theorem monofractalSeparationTime_def (ξ η r : ℝ) :
    monofractalSeparationTime ξ η r =
      ((1 - r ^ (2 - ξ)) / (2 - ξ) - η ^ (1 - ξ) * (1 - r)) / (1 - ξ) := by rfl

/-- Non-vacuity and existence witness for $(\gamma\text{-BVP})$: in the monofractal case
$\gamma = 0, z = 1$ with $0 < \xi < 1$ and $0 < \eta < 1$, `monofractalSeparationTime ξ η`
satisfies `IsGmcSeparationBVP ξ 0 1 η Y x₁` for any field realization $Y$ and position $x_1$. -/
theorem isGmcSeparationBVP_monofractal {ξ η : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ < 1) (hη₀ : 0 < η)
    (Y : ℝ → ℝ) (x₁ : ℝ) :
    IsGmcSeparationBVP ξ 0 1 η Y x₁ (monofractalSeparationTime ξ η) := by
  have h1ξ : 1 - ξ ≠ 0 := sub_ne_zero.mpr hξ₁.ne'
  have h2ξ : 2 - ξ ≠ 0 := by linarith
  let g : ℝ → ℝ := fun r ↦ (η ^ (1 - ξ) - r ^ (1 - ξ)) / (1 - ξ)
  have hderiv_pos : ∀ r : ℝ, 0 < r → HasDerivAt (monofractalSeparationTime ξ η) (g r) r := by
    intro r hr
    have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ (2 - ξ)) ((2 - ξ) * r ^ (2 - ξ - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    have hnum : HasDerivAt (fun x : ℝ ↦ (1 - x ^ (2 - ξ)) / (2 - ξ) - η ^ (1 - ξ) * (1 - x))
        ((0 - (2 - ξ) * r ^ (2 - ξ - 1)) / (2 - ξ) - η ^ (1 - ξ) * (0 - 1)) r := by
      exact (((hasDerivAt_const r (1 : ℝ)).sub hrpow).div_const (2 - ξ)).sub
        (((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).const_mul (η ^ (1 - ξ)))
    have hfull := hnum.div_const (1 - ξ)
    refine hfull.congr_deriv ?_
    have hexp : 2 - ξ - 1 = 1 - ξ := by ring
    rw [hexp]
    dsimp [g]
    field_simp [h1ξ, h2ξ]
    ring
  refine
    { continuousOn := ?_
      differentiableOn := ?_
      deriv_differentiableAt := ?_
      ode := ?_
      dirichlet_one := ?_
      neumann_eta := ?_ }
  · intro r hr
    exact (hderiv_pos r (lt_of_lt_of_le hη₀ hr.1)).continuousAt.continuousWithinAt
  · intro r hr
    exact (hderiv_pos r (lt_trans hη₀ hr.1)).differentiableAt.differentiableWithinAt
  · intro r hr
    have hr_pos : 0 < r := lt_trans hη₀ hr.1
    have hev : deriv (monofractalSeparationTime ξ η) =ᶠ[𝓝 r] g := by
      filter_upwards [Ioi_mem_nhds hr_pos] with y hy
      exact (hderiv_pos y hy).deriv
    have hg_deriv : HasDerivAt g (-r ^ (-ξ)) r := by
      have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ (1 - ξ)) ((1 - ξ) * r ^ (1 - ξ - 1)) r :=
        Real.hasDerivAt_rpow_const (Or.inl hr_pos.ne')
      have hdiv := ((hasDerivAt_const r (η ^ (1 - ξ))).sub hrpow).div_const (1 - ξ)
      refine hdiv.congr_deriv ?_
      have hexp : 1 - ξ - 1 = -ξ := by ring
      rw [hexp]
      field_simp [h1ξ]
      ring
    exact (hg_deriv.congr_of_eventuallyEq hev).differentiableAt
  · intro r hr
    have hr_pos : 0 < r := lt_trans hη₀ hr.1
    have hev : deriv (monofractalSeparationTime ξ η) =ᶠ[𝓝 r] g := by
      filter_upwards [Ioi_mem_nhds hr_pos] with y hy
      exact (hderiv_pos y hy).deriv
    have hg_deriv : HasDerivAt g (-r ^ (-ξ)) r := by
      have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ (1 - ξ)) ((1 - ξ) * r ^ (1 - ξ - 1)) r :=
        Real.hasDerivAt_rpow_const (Or.inl hr_pos.ne')
      have hdiv := ((hasDerivAt_const r (η ^ (1 - ξ))).sub hrpow).div_const (1 - ξ)
      refine hdiv.congr_deriv ?_
      have hexp : 1 - ξ - 1 = -ξ := by ring
      rw [hexp]
      field_simp [h1ξ]
      ring
    have hd2 : deriv (deriv (monofractalSeparationTime ξ η)) r = -r ^ (-ξ) :=
      (hg_deriv.congr_of_eventuallyEq hev).deriv
    rw [gmcPairGenerator_zero_intermittency, hd2, mul_neg, ← Real.rpow_add hr_pos, add_neg_cancel,
      Real.rpow_zero]
  · simp [monofractalSeparationTime_def]
  · have hη_deriv := hderiv_pos η hη₀
    have hgη : g η = 0 := by simp [g]
    rw [hgη] at hη_deriv
    exact hη_deriv.hasDerivWithinAt

/-! ### Mean-Field Operator $\mathcal{L}_2^*$ and Effective Kraichnan Operator -/

/-- Effective driving Hurst exponent $\xi_\gamma = \xi + 4 \gamma^2$ (`eq:xigamma`, line 278). -/
noncomputable def effectiveHurst (ξ γ : ℝ) : ℝ :=
  ξ + 4 * γ ^ 2

/-- Defining equation for `effectiveHurst`. -/
theorem effectiveHurst_def (ξ γ : ℝ) : effectiveHurst ξ γ = ξ + 4 * γ ^ 2 := by rfl

/-- At vanishing intermittency $\gamma = 0$, `effectiveHurst` reduces to $\xi$. -/
@[simp]
theorem effectiveHurst_zero_intermittency (ξ : ℝ) : effectiveHurst ξ 0 = ξ := by
  simp [effectiveHurst_def]

/-- Even symmetry of `effectiveHurst` in $\gamma$. -/
@[simp]
theorem effectiveHurst_neg (ξ γ : ℝ) : effectiveHurst ξ (-γ) = effectiveHurst ξ γ := by
  simp [effectiveHurst_def]

/-- Nonzero intermittency $\gamma \ne 0$ strictly increases the effective driving Hurst exponent:
$\xi_\gamma > \xi$. -/
theorem effectiveHurst_gt {ξ γ : ℝ} (hγ : γ ≠ 0) : ξ < effectiveHurst ξ γ := by
  rw [effectiveHurst_def]
  have hpos : 0 < 4 * γ ^ 2 := by positivity
  linarith

/-- Weak monotonicity $\xi \le \xi_\gamma$ for all $\xi, \gamma \in \mathbb{R}$. -/
theorem effectiveHurst_le (ξ γ : ℝ) : ξ ≤ effectiveHurst ξ γ := by
  rw [effectiveHurst_def]
  have hnonneg : 0 ≤ 4 * γ ^ 2 := by positivity
  linarith

/-- Diffusion variance coefficient $2(1 - r^\xi / 2) r^{\xi_\gamma}$ of the mean-field operator
$\mathcal{L}_2^*$ (`eq:op3`, line 270). -/
noncomputable def meanFieldVariance (ξ γ r : ℝ) : ℝ :=
  2 * (1 - r ^ ξ / 2) * r ^ effectiveHurst ξ γ

/-- Defining equation for `meanFieldVariance`. -/
theorem meanFieldVariance_def (ξ γ r : ℝ) :
    meanFieldVariance ξ γ r = 2 * (1 - r ^ ξ / 2) * r ^ effectiveHurst ξ γ := by rfl

/-- Mean-field separation diffusion generator
$\mathcal{L}_2^*(r) = (1 - r^\xi / 2) r^{\xi + 4\gamma^2} \partial_{rr}$ (`eq:op3`, line 270),
realized via `ProbabilityTheory.diffusionGenerator 0 (meanFieldVariance ξ γ)`. -/
noncomputable def meanFieldGenerator (ξ γ : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ProbabilityTheory.diffusionGenerator 0 (meanFieldVariance ξ γ) f r

/-- Defining equation for `meanFieldGenerator`. -/
theorem meanFieldGenerator_def (ξ γ : ℝ) (f : ℝ → ℝ) :
    meanFieldGenerator ξ γ f =
      ProbabilityTheory.diffusionGenerator 0 (meanFieldVariance ξ γ) f := by rfl

/-- Pointwise evaluation of the mean-field separation generator $\mathcal{L}_2^*$ (`eq:op3`). -/
@[simp]
theorem meanFieldGenerator_apply (ξ γ : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    meanFieldGenerator ξ γ f r =
      (1 - r ^ ξ / 2) * r ^ effectiveHurst ξ γ * deriv (deriv f) r := by
  rw [meanFieldGenerator_def, ProbabilityTheory.diffusionGenerator_zero_drift,
    meanFieldVariance_def]
  ring

/-- Nonnegativity of `meanFieldVariance` for $0 \le \xi$ and $0 \le r \le 1$. -/
theorem meanFieldVariance_nonneg {ξ γ r : ℝ} (hξ : 0 ≤ ξ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    0 ≤ meanFieldVariance ξ γ r := by
  have hp₁ : r ^ ξ ≤ 1 := Real.rpow_le_one hr₀ hr₁ hξ
  have heff : 0 ≤ r ^ effectiveHurst ξ γ := Real.rpow_nonneg hr₀ _
  rw [meanFieldVariance_def]
  nlinarith

/-- Strict positivity of `meanFieldVariance` for $0 \le \xi$ and $0 < r \le 1$. -/
theorem meanFieldVariance_pos {ξ γ r : ℝ} (hξ : 0 ≤ ξ) (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    0 < meanFieldVariance ξ γ r := by
  have hp₁ : r ^ ξ ≤ 1 := Real.rpow_le_one hr₀.le hr₁ hξ
  have heff : 0 < r ^ effectiveHurst ξ γ := Real.rpow_pos_of_pos hr₀ _
  rw [meanFieldVariance_def]
  nlinarith

/-- Factor-of-two bounds on `meanFieldVariance` (line 275, $(1 - r^\xi / 2) \in [1/2, 1]$):
for $0 \le \xi$ and $0 \le r \le 1$,
$r^{\xi_\gamma} \le \mathrm{meanFieldVariance}(\xi, \gamma, r) \le 2 r^{\xi_\gamma}$. -/
theorem meanFieldVariance_bounds {ξ γ r : ℝ} (hξ : 0 ≤ ξ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    r ^ effectiveHurst ξ γ ≤ meanFieldVariance ξ γ r ∧
      meanFieldVariance ξ γ r ≤ 2 * r ^ effectiveHurst ξ γ := by
  have hp₀ : 0 ≤ r ^ ξ := Real.rpow_nonneg hr₀ ξ
  have hp₁ : r ^ ξ ≤ 1 := Real.rpow_le_one hr₀ hr₁ hξ
  have heff : 0 ≤ r ^ effectiveHurst ξ γ := Real.rpow_nonneg hr₀ _
  rw [meanFieldVariance_def]
  constructor
  · nlinarith
  · nlinarith

/-- The mean-field generator $\mathcal{L}_2^*$ is a Bakry–Émery diffusion operator on
$C^2(\mathbb{R})$. -/
theorem isDiffusionOperatorOn_meanFieldGenerator (ξ γ : ℝ) :
    ProbabilityTheory.IsDiffusionOperatorOn (meanFieldGenerator ξ γ)
      {f : ℝ → ℝ | ContDiff ℝ 2 f} := by
  rw [show meanFieldGenerator ξ γ =
      ProbabilityTheory.diffusionGenerator 0 (meanFieldVariance ξ γ) from
    funext fun f ↦ meanFieldGenerator_def ξ γ f]
  exact ProbabilityTheory.isDiffusionOperatorOn_diffusionGenerator 0 (meanFieldVariance ξ γ)

/-- Pure Kraichnan driving diffusion generator $r^{\xi_{\mathrm{eff}}} \partial_{rr}$
with effective Hurst exponent $\xi_{\mathrm{eff}}$ (lines 255, 275, 310). -/
noncomputable def kraichnanEffectiveGenerator (ξ_eff : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ProbabilityTheory.diffusionGenerator 0 (fun s ↦ 2 * s ^ ξ_eff) f r

/-- Defining equation for `kraichnanEffectiveGenerator`. -/
theorem kraichnanEffectiveGenerator_def (ξ_eff : ℝ) (f : ℝ → ℝ) :
    kraichnanEffectiveGenerator ξ_eff f =
      ProbabilityTheory.diffusionGenerator 0 (fun s ↦ 2 * s ^ ξ_eff) f := by rfl

/-- Pointwise evaluation of `kraichnanEffectiveGenerator`. -/
@[simp]
theorem kraichnanEffectiveGenerator_apply (ξ_eff : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    kraichnanEffectiveGenerator ξ_eff f r = r ^ ξ_eff * deriv (deriv f) r := by
  rw [kraichnanEffectiveGenerator_def, ProbabilityTheory.diffusionGenerator_zero_drift]
  ring

/-- At vanishing intermittency $\gamma = 0$ and unit normalization $z = 1$, the quenched GMC pair
generator `gmcPairGenerator` coincides identically with `kraichnanEffectiveGenerator ξ`. -/
theorem gmcPairGenerator_zero_intermittency_eq_kraichnan (ξ : ℝ) (Y : ℝ → ℝ) (x₁ : ℝ)
    (f : ℝ → ℝ) (r : ℝ) :
    gmcPairGenerator ξ 0 1 Y x₁ f r = kraichnanEffectiveGenerator ξ f r := by
  simp

/-- The effective Kraichnan generator is a Bakry–Émery diffusion operator on $C^2(\mathbb{R})$. -/
theorem isDiffusionOperatorOn_kraichnanEffectiveGenerator (ξ_eff : ℝ) :
    ProbabilityTheory.IsDiffusionOperatorOn (kraichnanEffectiveGenerator ξ_eff)
      {f : ℝ → ℝ | ContDiff ℝ 2 f} := by
  rw [show kraichnanEffectiveGenerator ξ_eff =
      ProbabilityTheory.diffusionGenerator 0 (fun s ↦ 2 * s ^ ξ_eff) from
    funext fun f ↦ kraichnanEffectiveGenerator_def ξ_eff f]
  exact ProbabilityTheory.isDiffusionOperatorOn_diffusionGenerator 0 (fun s ↦ 2 * s ^ ξ_eff)

/-- Operator comparison between `meanFieldGenerator ξ γ` and
`kraichnanEffectiveGenerator (effectiveHurst ξ γ)` on concave observables ($f''(r) \le 0$) for
$0 \le \xi$ and $0 \le r \le 1$:
$r^{\xi_\gamma} f''(r) \le \mathcal{L}_2^* f(r) \le \frac{1}{2} r^{\xi_\gamma} f''(r)$. -/
theorem meanFieldGenerator_bounds_of_deriv_deriv_nonpos {ξ γ r : ℝ} (hξ : 0 ≤ ξ) (hr₀ : 0 ≤ r)
    (hr₁ : r ≤ 1) {f : ℝ → ℝ} (hf2 : deriv (deriv f) r ≤ 0) :
    kraichnanEffectiveGenerator (effectiveHurst ξ γ) f r ≤ meanFieldGenerator ξ γ f r ∧
      meanFieldGenerator ξ γ f r ≤
        (1 / 2 : ℝ) * kraichnanEffectiveGenerator (effectiveHurst ξ γ) f r := by
  have hvar := meanFieldVariance_bounds (γ := γ) hξ hr₀ hr₁
  rw [kraichnanEffectiveGenerator_apply, meanFieldGenerator_def,
    ProbabilityTheory.diffusionGenerator_zero_drift]
  have h1 : (1 / 2 : ℝ) * (2 * r ^ effectiveHurst ξ γ) = r ^ effectiveHurst ξ γ := by ring
  have h2 : (1 / 2 : ℝ) * r ^ effectiveHurst ξ γ * deriv (deriv f) r =
      (1 / 2 : ℝ) * (r ^ effectiveHurst ξ γ * deriv (deriv f) r) := by ring
  constructor
  · have hmul := mul_le_mul_of_nonpos_right hvar.2 hf2
    nlinarith
  · have hmul := mul_le_mul_of_nonpos_right hvar.1 hf2
    nlinarith

end Papers.arxiv_2305_09839

end

