module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max-Olivier Hongler, Daniele Rinaldo,
   "Skew-Normal Diffusions", arXiv:2301.09225 (v4), https://arxiv.org/abs/2301.09225. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.DoobTransform
public import PaperLib.Probability.Distributions.ExtendedSkewNormal
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Independence.CondExp

/-!
# Time-Reversed Doob $h$-Transforms and Time-Varying Skew-Normal Diffusions

This module formalizes Sections 2, 3.1, and 4.3 (Doob $h$-transforms, Proposition 1, Remark 1,
hidden truncation, and Eq. (35)) of Max-Olivier Hongler and Daniele Rinaldo,
*Skew-Normal Diffusions* (`arXiv:2301.09225 (v4)`, dated 2025-11-19), under standard Lean axioms.

## Main declarations

- **Section 2**: `kolmogorovForwardUnitOp_const_mul`,
  `kolmogorovForwardUnitOp_div_const_mul_eq_zero`, `gaussianPDFReal_kfe_zero`,
  `timeReversedBrownianCDF_eq_timeVarDoobH`, `timeVarDoobH_backwardHeat`,
  `timeReversedBrownian_hTransform_kfe`.
- **Proposition 1 (Eqs. (14)–(16))**:
  - `timeVarSkewness`, `timeVarDoobH`, `timeVarDrift`, `timeVarTPD`,
    `hasDerivAt_log_timeVarDoobH`, `timeVarTPD_kfe`, `timeVarTPD_eq_extendedSkewNormalPDF`,
    `integral_timeVarTPD_eq_one`.
  - Pathwise SDE existence, uniqueness, and adaptedness on $[0, T_0]$ for $0 \le T_0 < T$:
    `lipschitzWith_timeVarDrift`, `existsUnique_solvesTimeInhomogAdditiveSDE_timeVar`,
    `stronglyAdapted_timeInhomogSDESolution_timeVar`.
  - Exact martingale property on $[0, T)$: `integral_timeVarDoobH_ratio_eq_one`,
    `condExp_timeVarDoobH_ratio`, `martingale_timeVarDoobH_ratio`.
- **Remark 1 (Eq. (17)) & terminal half-normal limit**: `timeVarTPD_zero_eq_skewNormalPDF`,
  `timeVarTPD_zero_eq_tailIntegral`, `tendsto_timeVarTPD_nhdsWithin_Iio`,
  `tendsto_timeVarTPD_zero_nhdsWithin_Iio`.
- **KL variational optimality of the Doob $h$-transform**: `timeVarDoobMeasure`,
  `isProbabilityMeasure_timeVarDoobMeasure`, `map_timeVarDoobMeasure_eq`,
  `klDiv_timeVarDoobMeasure_le`.
- **Section 3.1 (Eqs. (19)–(21), (23))**:
  `bivariateGaussianPDF`, `bivariateGaussian_hiddenTruncation_eq_skewNormalPDF`,
  `bivariateGaussian_hiddenTruncation_timeVar`, `multivariateGaussianPDFReal_bivariate_eq`,
  `hasLaw_correlatedBrownian_bivariateGaussian`, `isPreBrownianReal_correlatedBrownian`,
  `staticCorrelatedBM_moments`, `integral_timeVarCorr_eq`.
- **Section 4.3 (Eqs. (35)–(36))**:
  `timeVarBernoulliWeight`, `timeVarBernoulliWeight_neg_add_pos`,
  `timeVarBernoulliWeight_mem_Ioo`, `timeVarBernoulliWeight_zero`, `timeVarTPD_superposition`,
  `timeVarDoobMeasure_superposition`, `timeVarExtendedSkewNormalMeasure_superposition`,
  `timeVarBernoulliMixture_snd`.

## Source correspondence

- `skn_new_version_final.tex` (`arXiv:2301.09225 (v4)`,
  2025-11-19):
  - Sections 2 and 2.1: 1D unit-diffusivity $h$-transform
    intertwining and time-reversed Brownian $h$-transform specialization.
  - Section 2, Proposition 1 (Eqs. (14)–(16)): PDEs,
    extended skew-normal transition density, pathwise SDE well-posedness, and martingale property.
  - Section 2, Remark 1 (Eq. (17)): zero-start skew-normal reduction and terminal
    $t \nearrow T$ truncated / half-normal limit, plus Kullback–Leibler variational optimality of
    the Doob $h$-transform measure.
  - Section 3.1 (Eqs. (19)–(21), (23)):
    bivariate Gaussian hidden-truncation representation and statically correlated Brownian motion
    law.
  - Section 4.3 (Eqs. (35)–(36)): Markov-function
    superposition of opposite-skew diffusions recovering the Gaussian density and Wiener measure.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability (IsFilteredPreBrownianReal multivariateGaussianPDFReal)
open scoped ENNReal NNReal Topology RealInnerProductSpace InnerProductSpace MatrixOrder

namespace Papers.arxiv_2301_09225

/-! ### Definitions for time-varying skew-normal diffusions -/

section Definitions

/-- Time-dependent skewness parameter $\alpha_t = 1 / \sqrt{T - t}$ for horizon $T$ and $t$. -/
@[expose] def timeVarSkewness (T t : ℝ) : ℝ := 1 / Real.sqrt (T - t)

/-- Definitional formula for `timeVarSkewness`. -/
theorem timeVarSkewness_def (T t : ℝ) : timeVarSkewness T t = 1 / Real.sqrt (T - t) := rfl

/-- Strict positivity of `timeVarSkewness T t` when $t < T$. -/
theorem timeVarSkewness_pos {T t : ℝ} (ht : t < T) : 0 < timeVarSkewness T t :=
  one_div_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr ht))

/-- Doob $h$-transform harmonic function $h^\pm(t, x) = \Phi(\mathrm{sgn} \cdot \alpha_t x)$. -/
@[expose]
def timeVarDoobH (sgn T t x : ℝ) : ℝ := stdGaussianCDF (sgn * timeVarSkewness T t * x)

/-- Definitional formula for `timeVarDoobH`. -/
theorem timeVarDoobH_def (sgn T t x : ℝ) :
    timeVarDoobH sgn T t x = stdGaussianCDF (sgn * timeVarSkewness T t * x) := rfl

/-- Unnormalized tail-integral bridge for `timeVarDoobH`. -/
theorem timeVarDoobH_eq_inv_sqrt_two_pi_mul_tailIntegral (sgn T t x : ℝ) :
    timeVarDoobH sgn T t x =
      (Real.sqrt (2 * Real.pi))⁻¹ * gaussianTailIntegral (sgn * timeVarSkewness T t * x) := by
  have hc : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [timeVarDoobH_def, gaussianTailIntegral_eq_sqrt_two_pi_mul_stdGaussianCDF, ← mul_assoc,
    inv_mul_cancel₀ hc.ne', one_mul]

/-- Strict positivity of `timeVarDoobH`. -/
theorem timeVarDoobH_pos (sgn T t x : ℝ) : 0 < timeVarDoobH sgn T t x := stdGaussianCDF_pos _

/-- Nonnegativity of `timeVarDoobH`. -/
theorem timeVarDoobH_nonneg (sgn T t x : ℝ) : 0 ≤ timeVarDoobH sgn T t x := stdGaussianCDF_nonneg _

/-- `timeVarDoobH` is nowhere zero. -/
theorem timeVarDoobH_ne_zero (sgn T t x : ℝ) : timeVarDoobH sgn T t x ≠ 0 :=
  stdGaussianCDF_ne_zero _

/-- Strict upper bound `timeVarDoobH sgn T t x < 1`. -/
theorem timeVarDoobH_lt_one (sgn T t x : ℝ) : timeVarDoobH sgn T t x < 1 := stdGaussianCDF_lt_one _

/-- Measurability of `timeVarDoobH sgn T t`. -/
@[fun_prop] theorem measurable_timeVarDoobH (sgn T t : ℝ) : Measurable (timeVarDoobH sgn T t) := by
  rw [show timeVarDoobH sgn T t = fun x ↦ stdGaussianCDF (sgn * timeVarSkewness T t * x) from rfl]
  fun_prop

/-- Time-inhomogeneous inverse-Mills drift
$\mu^\pm(t, x) = \mathrm{sgn} \cdot \alpha_t \cdot r(\mathrm{sgn} \cdot \alpha_t x)$. -/
@[expose] def timeVarDrift (sgn T t x : ℝ) : ℝ :=
  sgn * timeVarSkewness T t * inverseMillsRatio (sgn * timeVarSkewness T t * x)

/-- Definitional formula for `timeVarDrift`. -/
theorem timeVarDrift_def (sgn T t x : ℝ) : timeVarDrift sgn T t x =
    sgn * timeVarSkewness T t * inverseMillsRatio (sgn * timeVarSkewness T t * x) := rfl

/-- Unnormalized tail-integral ratio formula for `timeVarDrift`. -/
theorem timeVarDrift_eq_div_gaussianTailIntegral (sgn T t x : ℝ) : timeVarDrift sgn T t x =
    sgn * timeVarSkewness T t * Real.exp (-(sgn * timeVarSkewness T t * x) ^ 2 / 2) /
      gaussianTailIntegral (sgn * timeVarSkewness T t * x) := by
  rw [timeVarDrift_def, inverseMillsRatio_eq_exp_div_gaussianTailIntegral, mul_div_assoc]

/-- Transition probability density of the time-varying skew-normal diffusion:
$Q^\pm(x, t \mid x_0, 0) = \phi_{x_0, t}(x)\, h^\pm(t, x) / h^\pm(0, x_0)$. -/
@[expose] def timeVarTPD (sgn T x₀ t x : ℝ) : ℝ :=
  gaussianPDFReal x₀ t.toNNReal x * (timeVarDoobH sgn T t x / timeVarDoobH sgn T 0 x₀)

/-- Definitional formula for `timeVarTPD`. -/
theorem timeVarTPD_def (sgn T x₀ t x : ℝ) : timeVarTPD sgn T x₀ t x =
    gaussianPDFReal x₀ t.toNNReal x * (timeVarDoobH sgn T t x / timeVarDoobH sgn T 0 x₀) := rfl

/-- Explicit exponential and tail-integral formula for `timeVarTPD` when $t > 0$. -/
theorem timeVarTPD_eq_of_pos (sgn T x₀ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    timeVarTPD sgn T x₀ t x =
      (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(x - x₀) ^ 2 / (2 * t)) *
        (gaussianTailIntegral (sgn * timeVarSkewness T t * x) /
          gaussianTailIntegral (sgn * timeVarSkewness T 0 * x₀)) := by
  have hc_ne := inv_ne_zero (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne'
  rw [timeVarTPD_def, gaussianPDFReal_def, Real.coe_toNNReal t ht.le,
    timeVarDoobH_eq_inv_sqrt_two_pi_mul_tailIntegral sgn T t x,
    timeVarDoobH_eq_inv_sqrt_two_pi_mul_tailIntegral sgn T 0 x₀]
  field_simp [hc_ne, gaussianTailIntegral_ne_zero _]

/-- Nonnegativity of `timeVarTPD`. -/
theorem timeVarTPD_nonneg (sgn T x₀ t x : ℝ) : 0 ≤ timeVarTPD sgn T x₀ t x :=
  mul_nonneg (gaussianPDFReal_nonneg _ _ _)
    (div_nonneg (timeVarDoobH_nonneg _ _ _ _) (timeVarDoobH_nonneg _ _ _ _))

/-- Measurability of `timeVarTPD sgn T x₀ t`. -/
@[fun_prop] theorem measurable_timeVarTPD (sgn T x₀ t : ℝ) :
    Measurable (timeVarTPD sgn T x₀ t) := by
  rw [show timeVarTPD sgn T x₀ t = fun x ↦ gaussianPDFReal x₀ t.toNNReal x *
      (timeVarDoobH sgn T t x / timeVarDoobH sgn T 0 x₀) from rfl]
  fun_prop

end Definitions

/-! ### Section 2: 1D unit-diffusivity $h$-transform intertwining and time-reversed Brownian $h$ -/

section Section2HTransform

/-- Scaling a solution $q$ of the unit-diffusivity Kolmogorov forward equation by a constant $c$
preserves the PDE at $(t, x)$ under local differentiability. -/
theorem kolmogorovForwardUnitOp_const_mul {μ q : ℝ → ℝ → ℝ} {t x : ℝ} (c : ℝ)
    (hqt : DifferentiableAt ℝ (fun s ↦ q s x) t)
    (hq_flux : DifferentiableAt ℝ (fun y ↦ μ t y * q t y) x)
    (hqx_d2 : DifferentiableAt ℝ (deriv (q t)) x)
    (hq_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (q t) y)
    (hq_kfe : kolmogorovForwardUnitOp μ q t x = 0) :
    kolmogorovForwardUnitOp μ (fun s y ↦ c * q s y) t x = 0 := by
  have ht_eq : deriv (fun s ↦ c * q s x) t = c * deriv (fun s ↦ q s x) t := by
    simpa only [mul_comm] using (hqt.hasDerivAt.const_mul c).deriv
  have hflux_eq : deriv (fun y ↦ μ t y * (c * q t y)) x = c * deriv (fun y ↦ μ t y * q t y) x := by
    rw [show (fun y ↦ μ t y * (c * q t y)) = fun y ↦ c * (μ t y * q t y) from
      funext fun y ↦ by ring]; exact (hq_flux.hasDerivAt.const_mul c).deriv
  have hqxx_eq : deriv (deriv (fun y ↦ c * q t y)) x = c * deriv (deriv (q t)) x := by
    have h1 : deriv (fun y ↦ c * q t y) =ᶠ[𝓝 x] fun y ↦ c * deriv (q t) y :=
      hq_nhds.mono fun _ hy ↦ (hy.hasDerivAt.const_mul c).deriv
    rw [h1.deriv_eq]; exact (hqx_d2.hasDerivAt.const_mul c).deriv
  rw [kolmogorovForwardUnitOp_apply, ht_eq, hflux_eq, hqxx_eq]
  rw [kolmogorovForwardUnitOp_apply] at hq_kfe; linear_combination c * hq_kfe

/-- Scaled Doob $h$-transform intertwining for $q(s, y) = p(s, y)\, h(s, y) / h_0$: applies
`kolmogorovForwardUnitOp_mul_eq_zero` to $p h$ and divides by $h_0 \ne 0$. -/
theorem kolmogorovForwardUnitOp_div_const_mul_eq_zero {b₀ : ℝ → ℝ} {p h : ℝ → ℝ → ℝ}
    {t x h₀ pt px pxx ht hx hxx b₀x : ℝ}
    (hpt : HasDerivAt (fun s ↦ p s x) pt t) (hht : HasDerivAt (fun s ↦ h s x) ht t)
    (hpx : HasDerivAt (p t) px x) (hhx : HasDerivAt (h t) hx x)
    (hpxx : HasDerivAt (deriv (p t)) pxx x) (hhxx : HasDerivAt (deriv (h t)) hxx x)
    (hp_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (p t) y)
    (hh_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (h t) y)
    (hb₀x : HasDerivAt b₀ b₀x x) (hh_ne : h t x ≠ 0)
    (hp_kfe : kolmogorovForwardUnitOp (fun _ y ↦ b₀ y) p t x = 0)
    (hh_bke : backwardDiffusionOp (fun _ y ↦ b₀ y) (fun _ _ ↦ 1) h t x = 0) :
    kolmogorovForwardUnitOp (fun s y ↦ b₀ y + deriv (fun z ↦ Real.log (h s z)) y)
      (fun s y ↦ p s y * (h s y / h₀)) t x = 0 := by
  have hmul := kolmogorovForwardUnitOp_mul_eq_zero hpt hht hpx hhx hpxx hhxx hp_nhds hh_nhds hb₀x
    hh_ne hp_kfe hh_bke
  rw [show (fun s y ↦ p s y * (h s y / h₀)) = fun s y ↦ h₀⁻¹ * (p s y * h s y) from
    funext fun s ↦ funext fun y ↦ by ring]
  have hflux_eq : (fun y ↦ (b₀ y + deriv (fun z ↦ Real.log (h t z)) y) * (p t y * h t y)) =ᶠ[𝓝 x]
      fun y ↦ b₀ y * (p t y * h t y) + p t y * deriv (h t) y := by
    filter_upwards [hh_nhds, hhx.continuousAt.eventually_ne hh_ne] with y hyh hy_ne
    rw [(hyh.hasDerivAt.log hy_ne).deriv]; field_simp [hy_ne]
  have hprod_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ p t z * h t z) y :=
    hp_nhds.mp (hh_nhds.mono fun _ hyh hyp ↦ hyp.mul hyh)
  have hprod_d1 : deriv (fun z ↦ p t z * h t z) =ᶠ[𝓝 x]
      fun y ↦ deriv (p t) y * h t y + p t y * deriv (h t) y :=
    hp_nhds.mp (hh_nhds.mono fun _ hyh hyp ↦ deriv_fun_mul hyp hyh)
  exact kolmogorovForwardUnitOp_const_mul h₀⁻¹ (hpt.mul hht).differentiableAt
    (DifferentiableAt.congr_of_eventuallyEq
      ((hb₀x.mul (hpx.mul hhx)).add (hpx.mul hhxx)).differentiableAt hflux_eq)
    (DifferentiableAt.congr_of_eventuallyEq
      ((hpxx.mul hhx).add (hpx.mul hhxx)).differentiableAt hprod_d1) hprod_nhds hmul

private lemma hasDerivAt_gaussianPDFReal_time (x₀ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ gaussianPDFReal x₀ s.toNNReal x)
      (((x - x₀) ^ 2 / (2 * t ^ 2) - 1 / (2 * t)) * gaussianPDFReal x₀ t.toNNReal x) t := by
  let p₀ : ℝ → ℝ := fun s ↦ (Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp ((-(x - x₀) ^ 2 / 2) * s⁻¹)
  have h_eq : (fun s ↦ gaussianPDFReal x₀ s.toNNReal x) =ᶠ[𝓝 t] p₀ := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    simp only [p₀, gaussianPDFReal, Real.coe_toNNReal s hs.le]; congr 2; ring
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t :=
    ((hasDerivAt_id' t).const_mul (2 * Real.pi)).congr_deriv (mul_one _)
  have hc : HasDerivAt (fun s : ℝ ↦ Real.sqrt (2 * Real.pi * s))
      ((2 * Real.pi) / (2 * Real.sqrt (2 * Real.pi * t))) t :=
    (hlin.sqrt (by positivity)).congr_deriv (by ring)
  have hcinv : HasDerivAt (fun s ↦ (Real.sqrt (2 * Real.pi * s))⁻¹)
      (-(1 / (2 * t)) * (Real.sqrt (2 * Real.pi * t))⁻¹) t := by
    refine (hc.inv (Real.sqrt_pos.mpr (by positivity)).ne').congr_deriv ?_
    have hsq : Real.sqrt (2 * Real.pi * t) ^ 2 = 2 * Real.pi * t := Real.sq_sqrt (by positivity)
    field_simp [(Real.sqrt_pos.mpr (by positivity)).ne']; rw [hsq]
  have hp₀ : HasDerivAt p₀ (((x - x₀) ^ 2 / (2 * t ^ 2) - 1 / (2 * t)) * p₀ t) t :=
    (hcinv.mul ((hasDerivAt_inv ht.ne').const_mul (-(x - x₀) ^ 2 / 2)).exp).congr_deriv
      (by dsimp only [p₀]; field_simp [ht.ne']; ring)
  rw [show p₀ t = gaussianPDFReal x₀ t.toNNReal x from by
    simp only [p₀, gaussianPDFReal, Real.coe_toNNReal t ht.le]; congr 2; ring] at hp₀
  exact hp₀.congr_of_eventuallyEq h_eq

private lemma hasDerivAt_deriv_gaussianPDFReal_space (x₀ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (deriv (gaussianPDFReal x₀ t.toNNReal))
      (((x - x₀) ^ 2 / t ^ 2 - 1 / t) * gaussianPDFReal x₀ t.toNNReal x) x := by
  have ht_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
  rw [show deriv (gaussianPDFReal x₀ t.toNNReal) = fun y ↦ -((y - x₀) / t) *
      gaussianPDFReal x₀ t.toNNReal y from funext fun y ↦ by simpa only [ht_coe, neg_div] using
        (TauCeti.Probability.hasDerivAt_gaussianPDFReal x₀ t.toNNReal y).deriv]
  have h1 : HasDerivAt (fun y ↦ -((y - x₀) / t)) (-(1 / t)) x :=
    (((hasDerivAt_id x).sub_const x₀).div_const t).neg
  have h2 : HasDerivAt (gaussianPDFReal x₀ t.toNNReal)
      (-((x - x₀) / t) * gaussianPDFReal x₀ t.toNNReal x) x := by
    simpa only [ht_coe, neg_div] using
      TauCeti.Probability.hasDerivAt_gaussianPDFReal x₀ t.toNNReal x
  refine (h1.mul h2).congr_deriv ?_; field_simp [ht.ne']; ring

/-- The 1D Gaussian heat kernel $p(t, x) = \phi_{x_0, t}(x)$ solves the free unit-diffusivity
Kolmogorov forward equation $\mathcal{K}_0 p(t, x) = 0$ for every $t > 0$. -/
theorem gaussianPDFReal_kfe_zero (x₀ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    kolmogorovForwardUnitOp (fun _ _ ↦ 0) (fun s y ↦ gaussianPDFReal x₀ s.toNNReal y) t x = 0 := by
  rw [kolmogorovForwardUnitOp_apply, (hasDerivAt_gaussianPDFReal_time x₀ ht x).deriv,
    show deriv (fun y ↦ (0 : ℝ) * gaussianPDFReal x₀ t.toNNReal y) x = 0 from by simp,
    (hasDerivAt_deriv_gaussianPDFReal_space x₀ ht x).deriv]; ring

/-- The time-reversed Brownian lower tail integral
$\int_{-\infty}^{\mathrm{sgn} \cdot x} \phi_{0, T - t}(y)\,dy$ equals `timeVarDoobH sgn T t x`
for all $t < T$ when `sgn = 1 ∨ sgn = -1`. -/
theorem timeReversedBrownianCDF_eq_timeVarDoobH {sgn T t : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ht : t < T) (x : ℝ) :
    ∫ y in Set.Iic (sgn * x), gaussianPDFReal 0 (T - t).toNNReal y = timeVarDoobH sgn T t x := by
  have hTt : 0 < T - t := sub_pos.mpr ht
  have hv_ne : (T - t).toNNReal ≠ 0 := by
    rw [← NNReal.coe_ne_zero, Real.coe_toNNReal _ hTt.le]; exact hTt.ne'
  have hmass : ∫ y in Set.Iic (sgn * x), gaussianPDFReal 0 (T - t).toNNReal y =
      cdf (gaussianReal 0 (T - t).toNNReal) (sgn * x) := by
    rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 hv_ne,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun _ _ ↦
        gaussianPDFReal_nonneg _ _ _)]
  rw [hmass, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne, ← stdGaussianCDF_def,
    Real.coe_toNNReal _ hTt.le, sub_zero, timeVarDoobH_def, timeVarSkewness_def]
  congr 1; rcases hsgn with rfl | rfl <;> ring

private lemma hasDerivAt_timeVarSkewness {T t : ℝ} (ht : t < T) :
    HasDerivAt (fun s ↦ timeVarSkewness T s) ((1 / 2 : ℝ) * (timeVarSkewness T t) ^ 3) t := by
  have hTt : 0 < T - t := sub_pos.mpr ht
  have hsub : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t := by
    rw [show (fun s : ℝ ↦ T - s) = (fun _ ↦ T) - id from rfl]
    exact ((hasDerivAt_const t T).sub (hasDerivAt_id t)).congr_deriv (zero_sub 1)
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (T - s)) ((-1) / (2 * Real.sqrt (T - t))) t :=
    (hsub.sqrt hTt.ne').congr_deriv (by ring)
  rw [show (fun s ↦ timeVarSkewness T s) = fun s ↦ (Real.sqrt (T - s))⁻¹ from
    funext fun s ↦ by rw [timeVarSkewness_def, one_div]]
  refine (hsqrt.inv (Real.sqrt_pos.mpr hTt).ne').congr_deriv ?_
  have hne := (Real.sqrt_pos.mpr hTt).ne'; rw [timeVarSkewness_def, sq]; field_simp [hne]

private lemma hasDerivAt_timeVarDoobH_time (sgn T : ℝ) {t : ℝ} (ht : t < T) (x : ℝ) :
    HasDerivAt (fun s ↦ timeVarDoobH sgn T s x) (((1 / 2 : ℝ) * sgn * (timeVarSkewness T t) ^ 3 *
      x) * stdGaussianPDF (sgn * timeVarSkewness T t * x)) t :=
  ((hasDerivAt_stdGaussianCDF _).comp t
    (((hasDerivAt_timeVarSkewness ht).const_mul sgn).mul_const x)).congr_deriv (by ring)

private lemma hasDerivAt_timeVarDoobH_space (sgn T t x : ℝ) : HasDerivAt (timeVarDoobH sgn T t)
    (sgn * timeVarSkewness T t * stdGaussianPDF (sgn * timeVarSkewness T t * x)) x :=
  ((hasDerivAt_stdGaussianCDF _).comp x (((hasDerivAt_id' x).const_mul
    (sgn * timeVarSkewness T t)).congr_deriv (mul_one _))).congr_deriv (by ring)

private lemma hasDerivAt_deriv_timeVarDoobH_space (sgn T t x : ℝ) :
    HasDerivAt (deriv (timeVarDoobH sgn T t)) (-sgn ^ 3 * (timeVarSkewness T t) ^ 3 * x *
      stdGaussianPDF (sgn * timeVarSkewness T t * x)) x := by
  rw [show deriv (timeVarDoobH sgn T t) = fun y ↦ sgn * timeVarSkewness T t *
      stdGaussianPDF (sgn * timeVarSkewness T t * y) from
    funext fun y ↦ (hasDerivAt_timeVarDoobH_space sgn T t y).deriv]
  have harg := ((hasDerivAt_id' x).const_mul (sgn * timeVarSkewness T t)).congr_deriv (mul_one _)
  exact (((hasDerivAt_stdGaussianPDF (sgn * timeVarSkewness T t * x)).comp x harg).const_mul
    (sgn * timeVarSkewness T t)).congr_deriv (by ring)

/-- `timeVarDoobH` is a classical solution of the backward heat equation
$(\partial_t + \frac{1}{2} \partial_{xx}) h^\pm(t, x) = 0$ for all $t < T$. -/
theorem timeVarDoobH_backwardHeat {sgn T t : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ht : t < T) (x : ℝ) :
    backwardDiffusionOp (fun _ _ ↦ 0) (fun _ _ ↦ 1) (timeVarDoobH sgn T) t x = 0 := by
  have hsgn3 : sgn ^ 3 = sgn := by rcases hsgn with rfl | rfl <;> norm_num
  rw [backwardDiffusionOp_apply, (hasDerivAt_timeVarDoobH_time sgn T ht x).deriv,
    (hasDerivAt_deriv_timeVarDoobH_space sgn T t x).deriv, zero_mul, add_zero, mul_one, hsgn3]; ring

/-- Time-reversed Brownian $h$-transform specialization: for
$p(s, y) = \phi_{x_0, s}(y)$ and $H(s, y) = \int_{-\infty}^{\mathrm{sgn} \cdot y}
\phi_{0, T - s}(z)\,dz$, $p(s, y) H(s, y) / H(0, x_0)$ solves the $H$-transformed
Kolmogorov forward equation for all $0 < t < T$. -/
theorem timeReversedBrownian_hTransform_kfe {sgn T x₀ t : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ht0 : 0 < t) (htT : t < T) (x : ℝ) :
    let p : ℝ → ℝ → ℝ := fun s y ↦ gaussianPDFReal x₀ s.toNNReal y
    let H : ℝ → ℝ → ℝ := fun s y ↦ ∫ z in Set.Iic (sgn * y), gaussianPDFReal 0 (T - s).toNNReal z
    kolmogorovForwardUnitOp (fun s y ↦ deriv (fun z ↦ Real.log (H s z)) y)
      (fun s y ↦ p s y * (H s y / H 0 x₀)) t x = 0 := by
  intro p H
  have hH_eq : ∀ s < T, ∀ y, H s y = timeVarDoobH sgn T s y := fun s hs y ↦
    timeReversedBrownianCDF_eq_timeVarDoobH hsgn hs y
  have hHt_eq : H t = timeVarDoobH sgn T t := funext (hH_eq t htT)
  have hht := (hasDerivAt_timeVarDoobH_time sgn T htT x).congr_of_eventuallyEq
    ((eventually_lt_nhds htT).mono fun s hs ↦ hH_eq s hs x)
  have hhx : HasDerivAt (H t) _ x := hHt_eq ▸ hasDerivAt_timeVarDoobH_space sgn T t x
  have hhxx : HasDerivAt (deriv (H t)) _ x := hHt_eq ▸ hasDerivAt_deriv_timeVarDoobH_space sgn T t x
  have hbke : backwardDiffusionOp (fun _ _ ↦ 0) (fun _ _ ↦ 1) H t x = 0 := by
    have hsgn3 : sgn ^ 3 = sgn := by rcases hsgn with rfl | rfl <;> norm_num
    rw [backwardDiffusionOp_apply, hht.deriv, hhxx.deriv, zero_mul, add_zero, mul_one, hsgn3]; ring
  have hpx : HasDerivAt (p t) (-((x - x₀) / t) * gaussianPDFReal x₀ t.toNNReal x) x := by
    simpa only [Real.coe_toNNReal t ht0.le, neg_div] using
      TauCeti.Probability.hasDerivAt_gaussianPDFReal x₀ t.toNNReal x
  have hp_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (p t) y := Eventually.of_forall fun y ↦
    (TauCeti.Probability.hasDerivAt_gaussianPDFReal x₀ t.toNNReal y).differentiableAt
  have hh_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (H t) y := hHt_eq ▸ Eventually.of_forall fun y ↦
    (hasDerivAt_timeVarDoobH_space sgn T t y).differentiableAt
  simpa only [zero_add] using kolmogorovForwardUnitOp_div_const_mul_eq_zero (h₀ := H 0 x₀)
    (hasDerivAt_gaussianPDFReal_time x₀ ht0 x) hht hpx hhx
    (hasDerivAt_deriv_gaussianPDFReal_space x₀ ht0 x) hhxx hp_nhds hh_nhds
    (hasDerivAt_const x (0 : ℝ)) (by rw [hH_eq t htT x]; exact timeVarDoobH_ne_zero sgn T t x)
    (gaussianPDFReal_kfe_zero x₀ ht0 x) hbke

end Section2HTransform

/-! ### Proposition 1: Drift identity, KFE, extended skew-normal TPD, and normalization -/

section Prop1PDEAndDensity

/-- Space derivative of $\log h^\pm(t, x)$ equals the inverse-Mills drift `timeVarDrift`. -/
theorem hasDerivAt_log_timeVarDoobH (sgn T t x : ℝ) :
    HasDerivAt (fun y ↦ Real.log (timeVarDoobH sgn T t y)) (timeVarDrift sgn T t x) x := by
  refine ((hasDerivAt_timeVarDoobH_space sgn T t x).log
    (timeVarDoobH_ne_zero sgn T t x)).congr_deriv ?_
  rw [timeVarDrift_def, inverseMillsRatio_def, timeVarDoobH_def]; ring

/-- Space derivative of $\log \int_{-\infty}^{\pm \alpha_t x} e^{-s^2/2}\,ds$ equals
`timeVarDrift`. -/
theorem hasDerivAt_log_gaussianTailIntegral_timeVar (sgn T t x : ℝ) :
    HasDerivAt (fun y ↦ Real.log (gaussianTailIntegral (sgn * timeVarSkewness T t * y)))
      (timeVarDrift sgn T t x) x := by
  rw [show (fun y ↦ Real.log (gaussianTailIntegral (sgn * timeVarSkewness T t * y))) =
      fun y ↦ Real.log (Real.sqrt (2 * Real.pi)) + Real.log (timeVarDoobH sgn T t y) from
    funext fun y ↦ by rw [gaussianTailIntegral_eq_sqrt_two_pi_mul_stdGaussianCDF,
      ← timeVarDoobH_def, Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne'
      (timeVarDoobH_ne_zero sgn T t y)]]
  exact ((hasDerivAt_const x (Real.log (Real.sqrt (2 * Real.pi)))).add
    (hasDerivAt_log_timeVarDoobH sgn T t x)).congr_deriv (by ring)

/-- Pointwise `deriv` formula $\partial_x \log h^\pm(t, x) = \mu^\pm(t, x)$. -/
@[simp] theorem deriv_log_timeVarDoobH (sgn T t x : ℝ) :
    deriv (fun y ↦ Real.log (timeVarDoobH sgn T t y)) x = timeVarDrift sgn T t x :=
  (hasDerivAt_log_timeVarDoobH sgn T t x).deriv

/-- `timeVarTPD` solves the unit-diffusivity Kolmogorov forward equation with drift
`timeVarDrift` for all $0 < t < T$. -/
theorem timeVarTPD_kfe {sgn T x₀ t : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ht0 : 0 < t) (htT : t < T) (x : ℝ) :
    kolmogorovForwardUnitOp (fun s y ↦ timeVarDrift sgn T s y) (timeVarTPD sgn T x₀) t x = 0 := by
  have hpx : HasDerivAt (fun y ↦ gaussianPDFReal x₀ t.toNNReal y)
      (-((x - x₀) / t) * gaussianPDFReal x₀ t.toNNReal x) x := by
    simpa only [Real.coe_toNNReal t ht0.le, neg_div] using
      TauCeti.Probability.hasDerivAt_gaussianPDFReal x₀ t.toNNReal x
  have hp_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ gaussianPDFReal x₀ t.toNNReal z) y :=
    Eventually.of_forall fun y ↦
      (TauCeti.Probability.hasDerivAt_gaussianPDFReal x₀ t.toNNReal y).differentiableAt
  have hh_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (timeVarDoobH sgn T t) y :=
    Eventually.of_forall fun y ↦ (hasDerivAt_timeVarDoobH_space sgn T t y).differentiableAt
  have hres := kolmogorovForwardUnitOp_div_const_mul_eq_zero (h₀ := timeVarDoobH sgn T 0 x₀)
    (hasDerivAt_gaussianPDFReal_time x₀ ht0 x) (hasDerivAt_timeVarDoobH_time sgn T htT x)
    hpx (hasDerivAt_timeVarDoobH_space sgn T t x)
    (hasDerivAt_deriv_gaussianPDFReal_space x₀ ht0 x)
    (hasDerivAt_deriv_timeVarDoobH_space sgn T t x) hp_nhds hh_nhds (hasDerivAt_const x 0)
    (timeVarDoobH_ne_zero sgn T t x)
    (gaussianPDFReal_kfe_zero x₀ ht0 x) (timeVarDoobH_backwardHeat hsgn htT x)
  rwa [show (fun s y ↦ (0 : ℝ) + deriv (fun z ↦ Real.log (timeVarDoobH sgn T s z)) y) =
      fun s y ↦ timeVarDrift sgn T s y from
    funext fun s ↦ funext fun y ↦ by rw [zero_add, deriv_log_timeVarDoobH]] at hres

/-- Exact identification of `timeVarTPD` as Azzalini's extended skew-normal density
$\mathrm{ESN}(x_0, t, \mathrm{sgn}\sqrt{t/(T-t)}, \mathrm{sgn}\,x_0/\sqrt{T})$
for $0 < t < T$. -/
theorem timeVarTPD_eq_extendedSkewNormalPDF {sgn T x₀ t : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ht0 : 0 < t) (htT : t < T) (x : ℝ) :
    timeVarTPD sgn T x₀ t x = extendedSkewNormalPDF x₀ (Real.sqrt t)
      (sgn * Real.sqrt (t / (T - t))) (sgn * x₀ / Real.sqrt T) x := by
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hTt : 0 < T - t := sub_pos.mpr htT
  have hT : 0 < T := lt_trans ht0 htT; have hω : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  rw [timeVarTPD_def, extendedSkewNormalPDF_of_pos hω,
    TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one,
    Real.coe_toNNReal t ht0.le, ← stdGaussianPDF_def]
  have h1α : 1 + (sgn * Real.sqrt (t / (T - t))) ^ 2 = T / (T - t) := by
    rw [mul_pow, hsgn2, one_mul, Real.sq_sqrt (div_nonneg ht0.le hTt.le)]
    field_simp [hTt.ne']; ring
  have hnum : sgn * timeVarSkewness T t * x =
      sgn * Real.sqrt (t / (T - t)) * ((x - x₀) / Real.sqrt t) +
        (sgn * x₀ / Real.sqrt T) * Real.sqrt (1 + (sgn * Real.sqrt (t / (T - t))) ^ 2) := by
    rw [h1α, Real.sqrt_div hT.le, Real.sqrt_div ht0.le, timeVarSkewness_def]
    field_simp [hω.ne', (Real.sqrt_pos.mpr hT).ne', (Real.sqrt_pos.mpr hTt).ne']; ring
  rw [timeVarDoobH_def, timeVarDoobH_def, hnum,
    show sgn * timeVarSkewness T 0 * x₀ = sgn * x₀ / Real.sqrt T by
      rw [timeVarSkewness_def, sub_zero]; ring]; ring

/-- Normalization: $\int_{\mathbb{R}} Q^\pm(x, t \mid x_0, 0)\,dx = 1$ for $0 < t < T$. -/
theorem integral_timeVarTPD_eq_one {sgn T x₀ t : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ht0 : 0 < t) (htT : t < T) : ∫ x, timeVarTPD sgn T x₀ t x = 1 := by
  rw [show timeVarTPD sgn T x₀ t =
      extendedSkewNormalPDF x₀ (Real.sqrt t) (sgn * Real.sqrt (t / (T - t)))
        (sgn * x₀ / Real.sqrt T) from funext (timeVarTPD_eq_extendedSkewNormalPDF hsgn ht0 htT)]
  exact integral_extendedSkewNormalPDF_eq_one (Real.sqrt_pos.mpr ht0)

end Prop1PDEAndDensity

/-! ### Proposition 1: Pathwise SDE existence, uniqueness, and adaptedness on $[0, T_0]$ -/

section Prop1SDE

/-- Joint continuity of $(s, y) \mapsto \mu^\pm(s, y)$ on $[0, T_0] \times \mathbb{R}$ for
$T_0 < T$. -/
theorem continuousOn_timeVarDrift (sgn T T₀ : ℝ) (hT₀ : T₀ < T) :
    ContinuousOn (Function.uncurry (timeVarDrift sgn T)) (Icc 0 T₀ ×ˢ univ) := by
  have hsq_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sqrt (T - p.1)) (Icc 0 T₀ ×ˢ univ) :=
    (Real.continuous_sqrt.comp (continuous_const.sub continuous_fst)).continuousOn
  have hsq_ne : ∀ p ∈ Icc 0 T₀ ×ˢ (univ : Set ℝ), Real.sqrt (T - p.1) ≠ 0 := fun p hp ↦
    (Real.sqrt_pos.mpr (sub_pos.mpr (lt_of_le_of_lt hp.1.2 hT₀))).ne'
  have hsk_cont : ContinuousOn (fun p : ℝ × ℝ ↦ timeVarSkewness T p.1) (Icc 0 T₀ ×ˢ univ) :=
    ((continuousOn_const (c := (1 : ℝ))).div hsq_cont hsq_ne).congr fun p _ ↦ by
      simp only [Pi.div_apply, timeVarSkewness_def]
  exact (continuousOn_const.mul hsk_cont).mul (continuous_inverseMillsRatio.comp_continuousOn
    ((continuousOn_const.mul hsk_cont).mul continuous_snd.continuousOn))

/-- Uniform spatial Lipschitz constant $(T - T_0)^{-1} = \alpha_{T_0}^2$ for `timeVarDrift sgn T s`
over $s \in [0, T_0]$ when $T_0 < T$. -/
theorem lipschitzWith_timeVarDrift {sgn T T₀ : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (hT₀ : T₀ < T)
    {s : ℝ} (hs : s ∈ Icc 0 T₀) :
    LipschitzWith ⟨(timeVarSkewness T T₀) ^ 2, sq_nonneg _⟩ (timeVarDrift sgn T s) := by
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsk_le : timeVarSkewness T s ≤ timeVarSkewness T T₀ := by
    rw [timeVarSkewness_def, timeVarSkewness_def]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (sub_pos.mpr hT₀))
      (Real.sqrt_le_sqrt (by linarith [hs.2]))
  have hsk_nn := (timeVarSkewness_pos (lt_of_le_of_lt hs.2 hT₀)).le
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, timeVarDrift_def, timeVarDrift_def, ← mul_sub, abs_mul]
  calc |sgn * timeVarSkewness T s| * |inverseMillsRatio (sgn * timeVarSkewness T s * y₁) -
        inverseMillsRatio (sgn * timeVarSkewness T s * y₂)|
      ≤ |sgn * timeVarSkewness T s| * |(sgn * timeVarSkewness T s * y₁) -
          (sgn * timeVarSkewness T s * y₂)| :=
        mul_le_mul_of_nonneg_left (abs_inverseMillsRatio_sub_le _ _) (abs_nonneg _)
    _ = (timeVarSkewness T s) ^ 2 * |y₁ - y₂| := by
        rw [← mul_sub, abs_mul, abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_nonneg hsk_nn]; ring
    _ ≤ (timeVarSkewness T T₀) ^ 2 * |y₁ - y₂| :=
        mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hsk_le) (abs_nonneg _)

/-- Pathwise existence and uniqueness of the time-varying skew-normal SDE on $[0, T_0]$ for every
$0 \le T_0 < T$. -/
theorem existsUnique_solvesTimeInhomogAdditiveSDE_timeVar {sgn T T₀ x₀ : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) (hT₀_nn : 0 ≤ T₀) (hT₀ : T₀ < T)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 T₀)) :
    ∃ Y : ℝ → ℝ, SolvesTimeInhomogAdditiveSDE (timeVarDrift sgn T) T₀ x₀ w Y ∧
      ∀ Y' : ℝ → ℝ, SolvesTimeInhomogAdditiveSDE (timeVarDrift sgn T) T₀ x₀ w Y' →
        EqOn Y' Y (Icc 0 T₀) :=
  existsUnique_solvesTimeInhomogAdditiveSDE hT₀_nn (continuousOn_timeVarDrift sgn T T₀ hT₀)
    (fun _ hs ↦ lipschitzWith_timeVarDrift hsgn hT₀ hs) hw

/-- Strong filtration adaptedness of the canonical Picard solution to the time-varying skew-normal
SDE on $[0, T_0]$ for every $0 \le T_0 < T$. -/
theorem stronglyAdapted_timeInhomogSDESolution_timeVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {sgn T x₀ : ℝ} {T₀ : ℝ≥0}
    (hsgn : sgn = 1 ∨ sgn = -1) (hT₀ : (T₀ : ℝ) < T) {w : ℝ≥0 → Ω → ℝ} (hw_adap : Adapted ℱ w)
    (hw_cont : ∀ ω, ContinuousOn (fun s : ℝ ↦ w s.toNNReal ω) (Icc 0 (T₀ : ℝ)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (T₀ : ℝ)) :
    Measurable[ℱ t.toNNReal] (fun ω ↦ timeInhomogSDESolution (timeVarDrift sgn T)
      (T₀ : ℝ) x₀ (fun s ↦ w s.toNNReal ω) t) :=
  stronglyAdapted_timeInhomogSDESolution (continuousOn_timeVarDrift sgn T T₀ hT₀)
    (fun _ hs ↦ lipschitzWith_timeVarDrift hsgn hT₀ hs) hw_adap hw_cont ht

end Prop1SDE

/-! ### Proposition 1: Exact martingale property of $h^\pm(t, x_0 + W_t) / h^\pm(0, x_0)$ -/

section Prop1Martingale

private lemma integral_timeVarDoobH_add_gaussianReal {sgn T s t : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hst : s ≤ t) (ht : t < T) (x : ℝ) :
    ∫ y, timeVarDoobH sgn T t (x + y) ∂gaussianReal 0 ⟨t - s, sub_nonneg.mpr hst⟩ =
      timeVarDoobH sgn T s x := by
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hTt : 0 < T - t := sub_pos.mpr ht
  have hTs : 0 < T - s := sub_pos.mpr (lt_of_le_of_lt hst ht)
  let σ : ℝ := Real.sqrt (t - s); let μ : Measure ℝ := gaussianReal 0 1
  have hmap_law : μ.map (fun z : ℝ ↦ σ * z) = gaussianReal 0 ⟨t - s, sub_nonneg.mpr hst⟩ := by
    rw [gaussianReal_map_const_mul]; congr 1
    · ring
    · apply NNReal.coe_injective; change σ ^ 2 * 1 = t - s
      rw [mul_one]; exact Real.sq_sqrt (sub_nonneg.mpr hst)
  have hint_z : ∫ y, timeVarDoobH sgn T t (x + y) ∂gaussianReal 0 ⟨t - s, sub_nonneg.mpr hst⟩ =
      ∫ z, stdGaussianCDF (sgn * timeVarSkewness T t * (x + σ * z)) ∂μ := by
    have hasm : AEStronglyMeasurable (fun y ↦ timeVarDoobH sgn T t (x + y))
        (μ.map (fun z : ℝ ↦ σ * z)) := ((measurable_timeVarDoobH sgn T t).comp
      (measurable_const.add measurable_id)).stronglyMeasurable.aestronglyMeasurable
    rw [← hmap_law, integral_map (by fun_prop) hasm]; rfl
  let a : ℝ := Real.sqrt ((T - t) / (T - s)); let b : ℝ := -(sgn * Real.sqrt ((t - s) / (T - s)))
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp only [a, b]; rw [neg_sq, mul_pow, hsgn2, one_mul, Real.sq_sqrt (div_nonneg hTt.le hTs.le),
      Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hst) hTs.le)]; field_simp [hTs.ne']; ring
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | a * p.1 + b * p.2 ≤ sgn * timeVarSkewness T s * x}
  have hS_meas : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hS_iff : ∀ p : ℝ × ℝ, p ∈ S ↔ p.1 ≤ sgn * timeVarSkewness T t * (x + σ * p.2) := by
    intro p; simp only [S, Set.mem_ofPred_eq, a, b, σ, timeVarSkewness_def,
      Real.sqrt_div hTt.le, Real.sqrt_div (sub_nonneg.mpr hst)]
    have h1 := Real.sqrt_pos.mpr hTt; have h2 := Real.sqrt_pos.mpr hTs
    have hdiv : Real.sqrt (T - t) / Real.sqrt (T - s) * p.1 +
        -(sgn * (Real.sqrt (t - s) / Real.sqrt (T - s))) * p.2 -
        sgn * (1 / Real.sqrt (T - s)) * x = (Real.sqrt (T - t) / Real.sqrt (T - s)) *
          (p.1 - sgn * (1 / Real.sqrt (T - t)) * (x + Real.sqrt (t - s) * p.2)) := by
      field_simp [h1.ne', h2.ne']; ring
    rw [← sub_nonpos, hdiv]
    exact ⟨fun h ↦ sub_nonpos.mp (nonpos_of_mul_nonpos_right h (div_pos h1 h2)),
      fun h ↦ mul_nonpos_of_nonneg_of_nonpos (div_pos h1 h2).le (sub_nonpos.mpr h)⟩
  have hmap : timeVarDoobH sgn T s x = (μ.prod μ).real S := by
    rw [timeVarDoobH_def, stdGaussianCDF_def, cdf_eq_real,
      ← TauCeti.Probability.gaussianReal_map_linear_combination a b hab,
      map_measureReal_apply (by fun_prop) measurableSet_Iic]; rfl
  have hFubini :
      (μ.prod μ).real S = ∫ z, stdGaussianCDF (sgn * timeVarSkewness T t * (x + σ * z)) ∂μ := by
    rw [← integral_indicator_one hS_meas,
      show ∫ z : ℝ × ℝ, S.indicator (1 : ℝ × ℝ → ℝ) z ∂(μ.prod μ) =
        ∫ z : ℝ × ℝ, (fun p : ℝ × ℝ ↦ S.indicator (1 : ℝ × ℝ → ℝ) p) z ∂(μ.prod μ) from rfl,
      integral_prod_symm (fun p : ℝ × ℝ ↦ S.indicator (1 : ℝ × ℝ → ℝ) p)
        ((integrable_const (1 : ℝ)).indicator hS_meas)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
    have hslice : (fun u : ℝ ↦ S.indicator (1 : ℝ × ℝ → ℝ) (u, z)) =
        (Set.Iic (sgn * timeVarSkewness T t * (x + σ * z))).indicator (1 : ℝ → ℝ) := by
      ext u; simp only [Set.indicator_apply, Pi.one_apply, Set.mem_Iic, hS_iff]
    rw [hslice, integral_indicator_one measurableSet_Iic, ← cdf_eq_real, ← stdGaussianCDF_def]
  rw [hint_z, hmap, hFubini]

/-- Exact unit expectation $\mathbb{E}[h^\pm(t, x_0 + W_t) / h^\pm(0, x_0)] = 1$ for every
$0 \le t < T$ under a pre-Brownian motion $W$. -/
theorem integral_timeVarDoobH_ratio_eq_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    {sgn T : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ) {t : ℝ≥0} (ht : (t : ℝ) < T) :
    ∫ ω, timeVarDoobH sgn T (t : ℝ) (x₀ + W t ω) / timeVarDoobH sgn T 0 x₀ ∂P = 1 := by
  have hasm : AEStronglyMeasurable (fun y : ℝ ↦ timeVarDoobH sgn T (t : ℝ) (x₀ + y))
      (gaussianReal 0 t) := ((measurable_timeVarDoobH sgn T (t : ℝ)).comp
    (measurable_const.add measurable_id)).stronglyMeasurable.aestronglyMeasurable
  have h_int : ∫ ω, timeVarDoobH sgn T (t : ℝ) (x₀ + W t ω) ∂P = timeVarDoobH sgn T 0 x₀ := by
    rw [show (fun ω ↦ timeVarDoobH sgn T (t : ℝ) (x₀ + W t ω)) =
        (fun y ↦ timeVarDoobH sgn T (t : ℝ) (x₀ + y)) ∘ W t from rfl,
      (hW.hasLaw_eval t).integral_comp hasm]
    have ht_eq : (⟨(t : ℝ), NNReal.coe_nonneg t⟩ : ℝ≥0) = t := rfl
    have h0 := integral_timeVarDoobH_add_gaussianReal hsgn (NNReal.coe_nonneg t) ht x₀
    simpa only [sub_zero, ht_eq] using h0
  rw [integral_div, h_int, div_self (timeVarDoobH_ne_zero sgn T 0 x₀)]

/-- Integrability of the bounded Doob $h$-transform ratio $h^\pm(t, x_0 + W_t) / h^\pm(0, x_0)$. -/
theorem integrable_timeVarDoobH_ratio {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (sgn T x₀ : ℝ) (t : ℝ≥0) :
    Integrable (fun ω ↦ timeVarDoobH sgn T (t : ℝ) (x₀ + W t ω) / timeVarDoobH sgn T 0 x₀) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine Integrable.of_mem_Icc (0 : ℝ) (timeVarDoobH sgn T 0 x₀)⁻¹
    (((measurable_timeVarDoobH sgn T t).comp_aemeasurable
      (aemeasurable_const.add (hW.aemeasurable t))).div_const _) (ae_of_all _ fun ω ↦ ?_)
  refine ⟨div_nonneg (timeVarDoobH_nonneg _ _ _ _) (timeVarDoobH_nonneg _ _ _ _), ?_⟩
  rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.mpr (timeVarDoobH_nonneg _ _ _ _))
    (timeVarDoobH_lt_one _ _ _ _).le

/-- Exact conditional-expectation martingale identity
$P[M_t \mid \mathcal{F}_s] =^{P\text{-a.e.}} M_s$ for $M_t = h^\pm(t, x_0 + W_t) / h^\pm(0, x_0)$
and $0 \le s \le t < T$. -/
theorem condExp_timeVarDoobH_ratio {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {sgn T : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (x₀ : ℝ) {s t : ℝ≥0} (hst : s ≤ t) (ht : (t : ℝ) < T) :
    P[fun ω ↦ timeVarDoobH sgn T (t : ℝ) (x₀ + W t ω) / timeVarDoobH sgn T 0 x₀ | ℱ s] =ᵐ[P]
      fun ω ↦ timeVarDoobH sgn T (s : ℝ) (x₀ + W s ω) / timeVarDoobH sgn T 0 x₀ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let X : Ω → ℝ := fun ω ↦ x₀ + W s ω; let Y : Ω → ℝ := W t - W s
  let f : ℝ × ℝ → ℝ := fun p ↦ timeVarDoobH sgn T (t : ℝ) (p.1 + p.2) / timeVarDoobH sgn T 0 x₀
  have hf : StronglyMeasurable f := ((continuous_stdGaussianCDF.comp (continuous_const.mul
    (continuous_fst.add continuous_snd))).div_const _).stronglyMeasurable
  have hfun : (fun ω ↦ timeVarDoobH sgn T (t : ℝ) (x₀ + W t ω) / timeVarDoobH sgn T 0 x₀) =
      fun ω ↦ f (X ω, Y ω) := by ext ω; simp only [f, X, Y, Pi.sub_apply, add_assoc, add_sub_cancel]
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (ℱ.le s) (measurable_const.add (hW.adapted s))
    (((hW.adapted t).mono (ℱ.le t) le_rfl).sub ((hW.adapted s).mono (ℱ.le s) le_rfl))
    (hW.indep_sub hst) hf (hfun ▸ integrable_timeVarDoobH_ratio hW.toIsPreBrownianReal sgn T x₀ t)
  rw [hfun]; filter_upwards [hcond] with ω hω; dsimp only [Pi.add_apply] at hω
  rw [hω, (hW.hasLaw_sub_of_le hst).map_eq,
    show (fun y : ℝ ↦ f (X ω, y)) = fun y ↦ (timeVarDoobH sgn T 0 x₀)⁻¹ *
      timeVarDoobH sgn T (t : ℝ) (X ω + y) from funext fun y ↦ by simp only [f, div_eq_inv_mul],
    integral_const_mul, show (t - s : ℝ≥0) = ⟨(t : ℝ) - (s : ℝ), sub_nonneg.mpr
      (by exact_mod_cast hst)⟩ from NNReal.eq (NNReal.coe_sub hst),
    integral_timeVarDoobH_add_gaussianReal hsgn (by exact_mod_cast hst) ht (X ω), inv_mul_eq_div]

/-- Bundled `Martingale` instance for $M_t = h^\pm(t, x_0 + W_t) / h^\pm(0, x_0)$ over the
pre-horizon index $\{t : \mathbb{R}_{\ge 0} \mid t < T\}$. -/
theorem martingale_timeVarDoobH_ratio {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {sgn T : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ) :
    Martingale (fun (t : {t : ℝ≥0 // (t : ℝ) < T}) ω ↦
        timeVarDoobH sgn T (t.1 : ℝ) (x₀ + W t.1 ω) / timeVarDoobH sgn T 0 x₀)
      (⟨fun t ↦ ℱ t.1, fun _ _ h ↦ ℱ.mono h, fun t ↦ ℱ.le t.1⟩ :
        Filtration {t : ℝ≥0 // (t : ℝ) < T} mΩ) P :=
  ⟨fun t ↦ (((measurable_timeVarDoobH sgn T t.1).comp
    (measurable_const.add (hW.adapted t.1))).div_const _).stronglyMeasurable,
    fun _ t hst ↦ condExp_timeVarDoobH_ratio hW hsgn x₀ hst t.2⟩

end Prop1Martingale

/-! ### Remark 1: Zero-start skew-normal reduction and terminal half-normal limit -/

section Remark1

/-- At $x_0 = 0$, `timeVarTPD` reduces to Azzalini's canonical skew-normal density
`TauCeti.Probability.skewNormalPDFReal 0 (√t) (sgn * √(t/(T-t)))` for $0 < t < T$. -/
theorem timeVarTPD_zero_eq_skewNormalPDF {sgn T t : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ht0 : 0 < t) (htT : t < T) (x : ℝ) : timeVarTPD sgn T 0 t x =
      TauCeti.Probability.skewNormalPDFReal 0 (Real.sqrt t) (sgn * Real.sqrt (t / (T - t))) x := by
  rw [timeVarTPD_eq_extendedSkewNormalPDF hsgn ht0 htT x, mul_zero, zero_div,
    extendedSkewNormalPDF_zero_tau]

/-- Explicit unnormalized tail-integral formula at $x_0 = 0$. -/
theorem timeVarTPD_zero_eq_tailIntegral (sgn T : ℝ) {t : ℝ} (ht0 : 0 < t) (x : ℝ) :
    timeVarTPD sgn T 0 t x = (Real.pi * Real.sqrt t)⁻¹ * Real.exp (-x ^ 2 / (2 * t)) *
        gaussianTailIntegral (sgn * timeVarSkewness T t * x) := by
  rw [timeVarTPD_eq_of_pos sgn T 0 ht0 x, mul_zero, gaussianTailIntegral_zero, sub_zero]
  have hprod : Real.sqrt (2 * Real.pi * t) * Real.sqrt (Real.pi / 2) = Real.pi * Real.sqrt t := by
    rw [show 2 * Real.pi * t = (2 * Real.pi) * t by ring, Real.sqrt_mul (by positivity),
      mul_right_comm, ← Real.sqrt_mul (by positivity),
      show (2 * Real.pi) * (Real.pi / 2) = Real.pi ^ 2 by ring, Real.sqrt_sq Real.pi_pos.le]
  have hinv : (Real.sqrt (2 * Real.pi * t))⁻¹ * (Real.sqrt (Real.pi / 2))⁻¹ =
      (Real.pi * Real.sqrt t)⁻¹ := by rw [← mul_inv, hprod]
  rw [div_eq_mul_inv, ← hinv]; ring

/-- Terminal convergence as $t \nearrow T$: for $T > 0$ and $x \ne 0$, `timeVarTPD sgn T x₀ t x`
converges to the one-sided truncated Gaussian limit. -/
theorem tendsto_timeVarTPD_nhdsWithin_Iio {sgn T x₀ x : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hT : 0 < T) (hx : x ≠ 0) : Tendsto (fun t ↦ timeVarTPD sgn T x₀ t x) (𝓝[<] T)
      (𝓝 (gaussianPDFReal x₀ ⟨T, hT.le⟩ x *
        if 0 < sgn * x then (stdGaussianCDF (sgn * x₀ / Real.sqrt T))⁻¹ else 0)) := by
  have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
  have hgauss : Tendsto (fun t : ℝ ↦ gaussianPDFReal x₀ t.toNNReal x) (𝓝[<] T)
      (𝓝 (gaussianPDFReal x₀ ⟨T, hT.le⟩ x)) := by
    let p₀ : ℝ → ℝ := fun t ↦ (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(x - x₀) ^ 2 / (2 * t))
    have hp₀_cont : ContinuousAt p₀ T :=
      ((Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousAt.inv₀
        (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) hT)).ne').mul
        (Real.continuous_exp.continuousAt.comp (continuousAt_const.div
          (continuous_const.mul continuous_id).continuousAt (mul_pos two_pos hT).ne'))
    have heq : (fun t : ℝ ↦ gaussianPDFReal x₀ t.toNNReal x) =ᶠ[𝓝[<] T] p₀ := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hT)] with t ht_pos
      simp only [p₀, gaussianPDFReal, Real.coe_toNNReal t (le_of_lt ht_pos)]
    exact (hp₀_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm
  have hsqrt_lim : Tendsto (fun t : ℝ ↦ Real.sqrt (T - t)) (𝓝[<] T) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_mem_nhdsWithin.mono fun t ht ↦ Real.sqrt_pos.mpr (sub_pos.mpr ht)⟩
    have hsub : Tendsto (fun t : ℝ ↦ T - t) (𝓝[<] T) (𝓝 (T - T)) :=
      ((tendsto_const_nhds (x := T)).sub tendsto_id).mono_left nhdsWithin_le_nhds
    rw [sub_self] at hsub
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsub
  have hsk_lim : Tendsto (fun t : ℝ ↦ timeVarSkewness T t) (𝓝[<] T) atTop := by
    rw [show (fun t : ℝ ↦ timeVarSkewness T t) = fun t ↦ (Real.sqrt (T - t))⁻¹ from
      funext fun t ↦ by rw [timeVarSkewness_def, one_div]]
    exact tendsto_inv_nhdsGT_zero.comp hsqrt_lim
  have hdoob_lim : Tendsto (fun t : ℝ ↦ timeVarDoobH sgn T t x) (𝓝[<] T)
      (𝓝 (if 0 < sgn * x then 1 else 0)) := by
    rw [show (fun t : ℝ ↦ timeVarDoobH sgn T t x) = fun t ↦
      stdGaussianCDF ((sgn * x) * timeVarSkewness T t) from
      funext fun t ↦ by rw [timeVarDoobH_def, mul_right_comm]]
    rcases lt_or_gt_of_ne (mul_ne_zero hsgn_ne hx) with hneg | hpos
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg.not_gt]
      exact tendsto_stdGaussianCDF_atBot.comp (hsk_lim.const_mul_atTop_of_neg hneg)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
      exact tendsto_stdGaussianCDF_atTop.comp (hsk_lim.const_mul_atTop hpos)
  have hratio_lim :
      Tendsto (fun t : ℝ ↦ timeVarDoobH sgn T t x / timeVarDoobH sgn T 0 x₀) (𝓝[<] T)
        (𝓝 (if 0 < sgn * x then (stdGaussianCDF (sgn * x₀ / Real.sqrt T))⁻¹ else 0)) := by
    rw [show timeVarDoobH sgn T 0 x₀ = stdGaussianCDF (sgn * x₀ / Real.sqrt T) from by
      rw [timeVarDoobH_def, timeVarSkewness_def, sub_zero]; ring_nf]
    convert (hdoob_lim.div_const (stdGaussianCDF (sgn * x₀ / Real.sqrt T))) using 2
    split_ifs <;> simp [div_eq_mul_inv]
  exact hgauss.mul hratio_lim

/-- At $x_0 = 0$, the terminal limit as $t \nearrow T$ is the half-normal density. -/
theorem tendsto_timeVarTPD_zero_nhdsWithin_Iio {sgn T x : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hT : 0 < T) (hx : x ≠ 0) : Tendsto (fun t ↦ timeVarTPD sgn T 0 t x) (𝓝[<] T)
      (𝓝 (if 0 < sgn * x then 2 * gaussianPDFReal 0 ⟨T, hT.le⟩ x else 0)) := by
  convert tendsto_timeVarTPD_nhdsWithin_Iio (x₀ := 0) hsgn hT hx using 2
  rw [mul_zero, zero_div, stdGaussianCDF_zero, one_div, inv_inv]; split_ifs <;> ring

end Remark1

/-! ### Kullback–Leibler variational optimality of the Doob $h$-transform -/

section DoobKLOptimality

/-- Doob-tilted measure $Q = P.\mathrm{withDensity}\bigl(h^\pm(t, x_0 + W_t) / h^\pm(0, x_0)\bigr)$
on $\Omega$. -/
@[expose] def timeVarDoobMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (sgn T x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : Measure Ω := P.withDensity fun ω ↦
  ENNReal.ofReal (timeVarDoobH sgn T (t : ℝ) (x₀ + W t ω) / timeVarDoobH sgn T 0 x₀)

/-- Definitional formula for `timeVarDoobMeasure`. -/
theorem timeVarDoobMeasure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (sgn T x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    timeVarDoobMeasure P sgn T x₀ W t = P.withDensity fun ω ↦
      ENNReal.ofReal (timeVarDoobH sgn T (t : ℝ) (x₀ + W t ω) / timeVarDoobH sgn T 0 x₀) := rfl

/-- `timeVarDoobMeasure P sgn T x₀ W t` is a probability measure whenever $t < T$ and
`sgn = 1 ∨ sgn = -1`. -/
theorem isProbabilityMeasure_timeVarDoobMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    {sgn T : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ) {t : ℝ≥0} (ht : (t : ℝ) < T) :
    IsProbabilityMeasure (timeVarDoobMeasure P sgn T x₀ W t) where
  measure_univ := by
    rw [timeVarDoobMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_timeVarDoobH_ratio hW sgn T x₀ t)
        (ae_of_all _ fun _ ↦ div_nonneg (timeVarDoobH_nonneg _ _ _ _)
          (timeVarDoobH_nonneg _ _ _ _)),
      integral_timeVarDoobH_ratio_eq_one hW hsgn x₀ ht, ENNReal.ofReal_one]

/-- Pushforward law of $x_0 + W_t$ under `timeVarDoobMeasure` has density `timeVarTPD` and
coincides with `extendedSkewNormalMeasure`. -/
theorem map_timeVarDoobMeasure_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    {sgn T : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ) {t : ℝ≥0}
    (ht0 : 0 < t) (htT : (t : ℝ) < T) (hWt : Measurable (W t)) :
    (timeVarDoobMeasure P sgn T x₀ W t).map (fun ω ↦ x₀ + W t ω) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (timeVarTPD sgn T x₀ (t : ℝ) x)) ∧
    (timeVarDoobMeasure P sgn T x₀ W t).map (fun ω ↦ x₀ + W t ω) =
      extendedSkewNormalMeasure x₀ (Real.sqrt (t : ℝ)) (sgn * Real.sqrt ((t : ℝ) /
        (T - (t : ℝ)))) (sgn * x₀ / Real.sqrt T) := by
  let X : Ω → ℝ := fun ω ↦ x₀ + W t ω
  let φ : ℝ → ℝ := fun x ↦ timeVarDoobH sgn T (t : ℝ) x / timeVarDoobH sgn T 0 x₀
  have hX : Measurable X := measurable_const.add hWt
  have hφ : Measurable φ := (measurable_timeVarDoobH sgn T (t : ℝ)).div_const _
  have hmap_P : P.map X = gaussianReal x₀ t := by
    simpa only [X, zero_add] using (gaussianReal_const_add (hW.hasLaw_eval t) x₀).map_eq
  have hmap_Q : (timeVarDoobMeasure P sgn T x₀ W t).map X =
      (P.map X).withDensity (fun x ↦ ENNReal.ofReal (φ x)) := by
    rw [timeVarDoobMeasure_def]
    change (P.withDensity ((fun x ↦ ENNReal.ofReal (φ x)) ∘ X)).map X = _
    exact Measure.map_withDensity_comp hX hφ.ennreal_ofReal
  have hdens : (timeVarDoobMeasure P sgn T x₀ W t).map X =
      volume.withDensity (fun x ↦ ENNReal.ofReal (timeVarTPD sgn T x₀ (t : ℝ) x)) := by
    rw [hmap_Q, hmap_P, gaussianReal_of_var_ne_zero x₀ ht0.ne',
      ← withDensity_mul _ (measurable_gaussianPDF x₀ t) hφ.ennreal_ofReal]
    congr 1; ext x; simp only [Pi.mul_apply, gaussianPDF_def, timeVarTPD_def, Real.toNNReal_coe]
    exact (ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)).symm
  refine ⟨hdens, ?_⟩; rw [hdens, extendedSkewNormalMeasure_def]; congr 1; ext x
  exact congrArg ENNReal.ofReal
    (timeVarTPD_eq_extendedSkewNormalPDF hsgn (NNReal.coe_pos.mpr ht0) htT x)

/-- **KL variational optimality**: for $t < T$, `timeVarDoobMeasure` attains minimum relative
entropy against $P$ among all laws sharing the pushforward of $x_0 + W_t$. -/
theorem klDiv_timeVarDoobMeasure_le {Ω : Type*} [MeasurableSpace Ω]
    {P Q' : Measure Ω} [IsProbabilityMeasure Q'] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W P) {sgn T : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (x₀ : ℝ) {t : ℝ≥0} (htT : (t : ℝ) < T) (hWt : Measurable (W t))
    (hmap : Q'.map (fun ω ↦ x₀ + W t ω) =
      (timeVarDoobMeasure P sgn T x₀ W t).map (fun ω ↦ x₀ + W t ω)) (hkl : klDiv Q' P ≠ ⊤) :
    klDiv (timeVarDoobMeasure P sgn T x₀ W t) P =
        ENNReal.ofReal (∫ ω, Real.log (timeVarDoobH sgn T (t : ℝ) (x₀ + W t ω) /
          timeVarDoobH sgn T 0 x₀) ∂(timeVarDoobMeasure P sgn T x₀ W t)) ∧
      klDiv (timeVarDoobMeasure P sgn T x₀ W t) P ≤ klDiv Q' P ∧
      (klDiv (timeVarDoobMeasure P sgn T x₀ W t) P = klDiv Q' P ↔
        Q' = timeVarDoobMeasure P sgn T x₀ W t) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let X : Ω → ℝ := fun ω ↦ x₀ + W t ω
  let φ : ℝ → ℝ := fun x ↦ timeVarDoobH sgn T (t : ℝ) x / timeVarDoobH sgn T 0 x₀
  have hX : Measurable X := measurable_const.add hWt
  have hφ : Measurable φ := (measurable_timeVarDoobH sgn T (t : ℝ)).div_const _
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (timeVarDoobH sgn T 0 x₀)⁻¹)).image
    Real.continuous_mul_log |>.isBounded.exists_norm_le
  have hφlog_int : Integrable (fun ω ↦ Real.log (φ (X ω)) * φ (X ω)) P := by
    refine Integrable.of_bound ((hφ.comp hX).log.mul (hφ.comp hX)).aestronglyMeasurable B
      (ae_of_all _ fun ω ↦ ?_)
    have hmem : φ (X ω) ∈ Icc 0 (timeVarDoobH sgn T 0 x₀)⁻¹ := by
      refine ⟨div_nonneg (timeVarDoobH_nonneg _ _ _ _) (timeVarDoobH_nonneg _ _ _ _), ?_⟩
      rw [show φ (X ω) = timeVarDoobH sgn T (t : ℝ) (X ω) * (timeVarDoobH sgn T 0 x₀)⁻¹ from
        div_eq_mul_inv _ _]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (timeVarDoobH_nonneg _ _ _ _))
        (timeVarDoobH_lt_one _ _ _ _).le
    rw [mul_comm]; exact hB _ ⟨φ (X ω), hmem, rfl⟩
  have hQ_eq : timeVarDoobMeasure P sgn T x₀ W t = P.withDensity fun ω ↦
      ENNReal.ofReal (φ (X ω)) := by rw [timeVarDoobMeasure_def]
  rw [hQ_eq]
  exact klDiv_withDensity_le_of_map_eq hX hφ (fun _ ↦ div_pos (timeVarDoobH_pos _ _ _ _)
    (timeVarDoobH_pos _ _ _ _)) (integrable_timeVarDoobH_ratio hW sgn T x₀ t)
    (integral_timeVarDoobH_ratio_eq_one hW hsgn x₀ htT) hφlog_int (hQ_eq ▸ hmap) hkl

/-- Filtered-Brownian specialization of `klDiv_timeVarDoobMeasure_le`. -/
theorem klDiv_timeVarDoobMeasure_le_of_filtered {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P Q' : Measure Ω} [IsProbabilityMeasure Q'] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {sgn T : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (x₀ : ℝ) {t : ℝ≥0} (htT : (t : ℝ) < T)
    (hmap : Q'.map (fun ω ↦ x₀ + W t ω) =
      (timeVarDoobMeasure P sgn T x₀ W t).map (fun ω ↦ x₀ + W t ω)) (hkl : klDiv Q' P ≠ ⊤) :
    klDiv (timeVarDoobMeasure P sgn T x₀ W t) P =
        ENNReal.ofReal (∫ ω, Real.log (timeVarDoobH sgn T (t : ℝ) (x₀ + W t ω) /
          timeVarDoobH sgn T 0 x₀) ∂(timeVarDoobMeasure P sgn T x₀ W t)) ∧
      klDiv (timeVarDoobMeasure P sgn T x₀ W t) P ≤ klDiv Q' P ∧
      (klDiv (timeVarDoobMeasure P sgn T x₀ W t) P = klDiv Q' P ↔
        Q' = timeVarDoobMeasure P sgn T x₀ W t) :=
  klDiv_timeVarDoobMeasure_le hW.toIsPreBrownianReal hsgn x₀ htT
    ((hW.adapted t).mono (ℱ.le t) le_rfl) hmap hkl

end DoobKLOptimality

/-! ### Section 3.1: Hidden truncation and correlated Brownian motion -/

section HiddenTruncation

/-- Centered bivariate Gaussian density $p_{t, t, \rho}(x, y)$ with equal variances $t$ and
correlation $\rho$. -/
@[expose] def bivariateGaussianPDF (t ρ x y : ℝ) : ℝ :=
  (2 * Real.pi * t * Real.sqrt (1 - ρ ^ 2))⁻¹ *
    Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * t * (1 - ρ ^ 2)))

/-- Definitional formula for `bivariateGaussianPDF`. -/
theorem bivariateGaussianPDF_def (t ρ x y : ℝ) : bivariateGaussianPDF t ρ x y =
    (2 * Real.pi * t * Real.sqrt (1 - ρ ^ 2))⁻¹ *
      Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * t * (1 - ρ ^ 2))) := rfl

/-- Bivariate Gaussian hidden-truncation identity: $2 \int_0^\infty p_{t, t, \rho}(x, y)\,dy$
equals both the explicit tail-integral form and
`TauCeti.Probability.skewNormalPDFReal 0 (√t) (ρ / √(1 - ρ^2)) x`. -/
theorem bivariateGaussian_hiddenTruncation_eq_skewNormalPDF {t ρ : ℝ}
    (ht : 0 < t) (hρ : |ρ| < 1) (x : ℝ) :
    2 * ∫ y in Set.Ici 0, bivariateGaussianPDF t ρ x y =
      (Real.pi * Real.sqrt t)⁻¹ * Real.exp (-x ^ 2 / (2 * t)) *
        gaussianTailIntegral ((x / Real.sqrt t) * (ρ / Real.sqrt (1 - ρ ^ 2))) ∧
    2 * ∫ y in Set.Ici 0, bivariateGaussianPDF t ρ x y =
      TauCeti.Probability.skewNormalPDFReal 0 (Real.sqrt t) (ρ / Real.sqrt (1 - ρ ^ 2)) x := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by have := abs_lt.mp hρ; nlinarith [this.1, this.2]
  have hintegrand_eq : (fun y ↦ bivariateGaussianPDF t ρ x y) = fun y ↦
      (2 * Real.pi * Real.sqrt (t * t * (1 - ρ ^ 2)))⁻¹ * Real.exp (-(x ^ 2 / t -
        2 * ρ * x * y / Real.sqrt (t * t) + y ^ 2 / t) / (2 * (1 - ρ ^ 2))) := by
    ext y; rw [bivariateGaussianPDF_def, Real.sqrt_mul (mul_nonneg ht.le ht.le),
      Real.sqrt_mul_self ht.le, mul_assoc (2 * Real.pi) t (Real.sqrt (1 - ρ ^ 2))]
    congr 2; field_simp [ht.ne', h1ρ.ne']
  have hhidden := bivariateGaussian_hiddenTruncation_density ht ht hρ x
  rw [← hintegrand_eq] at hhidden; refine ⟨?_, hhidden⟩
  rw [hhidden, TauCeti.Probability.skewNormalPDFReal_of_pos (Real.sqrt_pos.mpr ht), sub_zero,
    ← stdGaussianPDF_def, ← stdGaussianCDF_def, stdGaussianPDF_eq,
    gaussianTailIntegral_eq_sqrt_two_pi_mul_stdGaussianCDF]
  have hsq_2pi : (Real.sqrt (2 * Real.pi)) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  rw [div_pow, Real.sq_sqrt ht.le, mul_comm (ρ / Real.sqrt (1 - ρ ^ 2)) (x / Real.sqrt t)]
  field_simp [(Real.sqrt_pos.mpr ht).ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
  rw [hsq_2pi]

/-- Specializing $\rho = \mathrm{sgn} \sqrt{t / T}$ ($0 < t < T$) in the hidden-truncation
integral recovers `timeVarTPD sgn T 0 t x`. -/
theorem bivariateGaussian_hiddenTruncation_timeVar {sgn T t : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ht0 : 0 < t) (htT : t < T) (x : ℝ) :
    2 * ∫ y in Set.Ici 0, bivariateGaussianPDF t (sgn * Real.sqrt (t / T)) x y =
      timeVarTPD sgn T 0 t x := by
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hT := lt_trans ht0 htT; have hTt := sub_pos.mpr htT
  have hρ_abs : |sgn * Real.sqrt (t / T)| < 1 := by
    rw [abs_mul, hsgn_abs, one_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_lt' one_pos,
      one_pow]; exact (div_lt_one hT).mpr htT
  have h1ρ : 1 - (sgn * Real.sqrt (t / T)) ^ 2 = (T - t) / T := by
    rw [mul_pow, hsgn2, one_mul, Real.sq_sqrt (div_nonneg ht0.le hT.le)]; field_simp [hT.ne']
  have hshape : (sgn * Real.sqrt (t / T)) / Real.sqrt (1 - (sgn * Real.sqrt (t / T)) ^ 2) =
      sgn * Real.sqrt (t / (T - t)) := by
    rw [h1ρ, Real.sqrt_div ht0.le, Real.sqrt_div hTt.le]
    field_simp [(Real.sqrt_pos.mpr hT).ne', (Real.sqrt_pos.mpr hTt).ne']
    rw [mul_assoc, ← Real.sqrt_mul hTt.le, mul_div_cancel₀ _ hTt.ne']
  rw [(bivariateGaussian_hiddenTruncation_eq_skewNormalPDF ht0 hρ_abs x).2, hshape,
    timeVarTPD_zero_eq_skewNormalPDF hsgn ht0 htT x]

/-- Identification of TauCeti's `multivariateGaussianPDFReal` on $\mathbb{R}^2$ with
`bivariateGaussianPDF t ρ x y` for $t > 0$ and $|\rho| < 1$. -/
theorem multivariateGaussianPDFReal_bivariate_eq {t ρ : ℝ} (ht : 0 < t) (hρ : |ρ| < 1) (x y : ℝ) :
    multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin 2)) (Matrix.of fun i j : Fin 2 ↦
      if i = j then t else ρ * t) (WithLp.toLp 2 ![x, y]) = bivariateGaussianPDF t ρ x y := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by have := abs_lt.mp hρ; nlinarith [this.1, this.2]
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then t else ρ * t
  let Sinv : Matrix (Fin 2) (Fin 2) ℝ := (t * (1 - ρ ^ 2))⁻¹ •
    Matrix.of fun i j ↦ if i = j then 1 else -ρ
  have hS_mul : S * Sinv = 1 := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [S, Sinv, Matrix.mul_apply, Fin.sum_univ_two] <;> · field_simp [ht.ne', h1ρ.ne']; ring
  have hdet : S.det = t ^ 2 * (1 - ρ ^ 2) := by simp [S, Matrix.det_fin_two]; ring
  have hdet_rpow : S.det ^ (-(1 : ℝ) / 2) = (t * Real.sqrt (1 - ρ ^ 2))⁻¹ := by
    rw [hdet, Real.rpow_div_two_eq_sqrt _ (by positivity), Real.rpow_neg (by positivity),
      Real.rpow_one, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  have hinner : ⟪WithLp.toLp 2 ![x, y] - 0, S⁻¹.toEuclideanLin (WithLp.toLp 2 ![x, y] - 0)⟫ =
      (x ^ 2 - 2 * ρ * x * y + y ^ 2) / (t * (1 - ρ ^ 2)) := by
    rw [sub_zero, Matrix.inv_eq_right_inv hS_mul, EuclideanSpace.inner_eq_star_dotProduct,
      Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
    simp only [star_trivial, Sinv, Fin.sum_univ_two, Matrix.mulVec, dotProduct, Fin.isValue,
      Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ↓reduceIte, zero_ne_one, one_ne_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [ht.ne', h1ρ.ne']; ring
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
  rw [Fintype.card_fin, show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, hdet_rpow,
    hinner, bivariateGaussianPDF_def, ← mul_inv, ← mul_assoc]; congr 2; field_simp [ht.ne', h1ρ.ne']

private lemma posSemidef_bivariateCov (t ρ : ℝ) (ht : 0 ≤ t) (hρ : |ρ| ≤ 1) :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then t else ρ * t).PosSemidef := by
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by have := abs_le.mp hρ; nlinarith [this.1, this.2]
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 1 else 0) else
      (if j = 0 then ρ else Real.sqrt (1 - ρ ^ 2))
  have hAA : A * 1 * A.conjTranspose = Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else ρ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [A, mul_one, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply,
      Matrix.of_apply, Fin.mk_zero, Fin.mk_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    · norm_num
    · ring
    · ring
    · rw [Real.mul_self_sqrt h1ρ]; ring
  have hsmul : t • (Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else ρ) =
      Matrix.of fun i j : Fin 2 ↦ if i = j then t else ρ * t := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
  rw [← hsmul, ← hAA]; exact (Matrix.PosSemidef.one.mul_mul_conjTranspose_same A).smul ht

private lemma cov_linear_comb_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ Y₁ Y₂ : Ω → ℝ} (hX₁ : HasGaussianLaw X₁ P) (hX₂ : HasGaussianLaw X₂ P)
    (hY₁ : HasGaussianLaw Y₁ P) (hY₂ : HasGaussianLaw Y₂ P) (h12 : cov[X₁, Y₂; P] = 0)
    (h21 : cov[X₂, Y₁; P] = 0) (a b c d : ℝ) :
    cov[fun ω ↦ a * X₁ ω + b * X₂ ω, fun ω ↦ c * Y₁ ω + d * Y₂ ω; P] =
      a * c * cov[X₁, Y₁; P] + b * d * cov[X₂, Y₂; P] := by
  have := hX₁.isProbabilityMeasure
  have hm1 := hX₁.memLp_two.const_mul a; have hm2 := hX₂.memLp_two.const_mul b
  have hm3 := hY₁.memLp_two.const_mul c; have hm4 := hY₂.memLp_two.const_mul d
  change cov[(fun ω ↦ a * X₁ ω) + (fun ω ↦ b * X₂ ω),
    (fun ω ↦ c * Y₁ ω) + (fun ω ↦ d * Y₂ ω); P] = _
  rw [covariance_add_left hm1 hm2 (hm3.add hm4), covariance_add_right hm1 hm3 hm4,
    covariance_add_right hm2 hm3 hm4, covariance_const_mul_left, covariance_const_mul_right,
    covariance_const_mul_left, covariance_const_mul_right, covariance_const_mul_left,
    covariance_const_mul_right, covariance_const_mul_left, covariance_const_mul_right, h12, h21]
  ring

/-- For constant correlation $|\rho| \le 1$, the correlated Brownian pair
$(W_{1, t}, \rho W_{1, t} + \sqrt{1 - \rho^2} W_{2, t})$ of independent pre-Brownian motions
has the bivariate Gaussian law $\mathcal{N}(0, \begin{pmatrix} t & \rho t \\ \rho t & t
\end{pmatrix})$. -/
theorem hasLaw_correlatedBrownian_bivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsPreBrownianReal W₁ P) (hW₂ : IsPreBrownianReal W₂ P)
    (t : ℝ≥0) (hind : IndepFun (W₁ t) (W₂ t) P) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    HasLaw (fun ω ↦ WithLp.toLp 2 ![W₁ t ω, ρ * W₁ t ω + Real.sqrt (1 - ρ ^ 2) * W₂ t ω])
      (multivariateGaussian 0 (Matrix.of fun i j : Fin 2 ↦
        if i = j then (t : ℝ) else ρ * (t : ℝ))) P := by
  have := (hW₁.hasLaw_eval 0).isProbabilityMeasure
  let c : ℝ := Real.sqrt (1 - ρ ^ 2); let tr : ℝ := (t : ℝ)
  have hc2 : c ^ 2 = 1 - ρ ^ 2 := by
    have := abs_le.mp hρ; exact Real.sq_sqrt (by nlinarith [this.1, this.2])
  have hg₁ := hW₁.isGaussianProcess.hasGaussianLaw_eval t
  have hg₂ := hW₂.isGaussianProcess.hasGaussianLaw_eval t
  have hpair : HasGaussianLaw (fun ω ↦ (W₁ t ω, W₂ t ω)) P := hind.hasGaussianLaw hg₁ hg₂
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, ρ]
  let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, c]
  let L : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v₁ + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v₂
  let Z : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ L (W₁ t ω, W₂ t ω)
  have hZ_eq : Z = fun ω ↦ WithLp.toLp 2 ![W₁ t ω, ρ * W₁ t ω + c * W₂ t ω] := by
    ext ω i; fin_cases i <;> simp [Z, L, v₁, v₂, mul_comm]
  have hZ : HasGaussianLaw Z P := hpair.map_fun L
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then tr else ρ * tr
  rw [← hZ_eq]; refine ⟨hZ.aemeasurable, ?_⟩
  have hG : IsGaussian (P.map Z) := hZ.isGaussian_map
  apply IsGaussian.ext
  · change ∫ x : EuclideanSpace ℝ (Fin 2), id x ∂(P.map Z) =
      ∫ x : EuclideanSpace ℝ (Fin 2), x ∂multivariateGaussian 0 S
    rw [integral_map hZ.aemeasurable aestronglyMeasurable_id, integral_id_multivariateGaussian]
    ext i; have hLi := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).integral_comp_comm
      hZ.integrable
    change (EuclideanSpace.proj i) (∫ x, Z x ∂P) = 0; rw [← hLi]; fin_cases i
    · simp [hZ_eq, hW₁.integral_eval]
    · simp [hZ_eq, integral_add (hg₁.integrable.const_mul ρ) (hg₂.integrable.const_mul c),
        integral_const_mul, hW₁.integral_eval, hW₂.integral_eval]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_of_isSymm isPosSemidef_covarianceBilin.isSymm
      isPosSemidef_covarianceBilin.isSymm fun u ↦ ?_
    simp only [ContinuousLinearMap.toBilinForm_apply]
    rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian (posSemidef_bivariateCov tr ρ t.coe_nonneg hρ),
      covariance_map (by fun_prop) (by fun_prop) hZ.aemeasurable]
    have hcov0 : cov[W₁ t, W₂ t; P] = 0 := hind.covariance_eq_zero hg₁.memLp_two hg₂.memLp_two
    have hvt₁ : cov[W₁ t, W₁ t; P] = tr := by rw [hW₁.covariance_eval t t, min_self]
    have hvt₂ : cov[W₂ t, W₂ t; P] = tr := by rw [hW₂.covariance_eval t t, min_self]
    let u0 : ℝ := u.ofLp 0; let u1 : ℝ := u.ofLp 1
    have hproj : (fun ω ↦ ⟪u, Z ω⟫) = fun ω ↦ (u0 + ρ * u1) * W₁ t ω + (c * u1) * W₂ t ω := by
      ext ω; rw [hZ_eq, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Fin.sum_univ_two, star_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]; dsimp only [u0, u1]; ring
    dsimp only [Function.comp_def]
    rw [hproj, cov_linear_comb_indep hg₁ hg₂ hg₁ hg₂ hcov0 (covariance_comm (W₂ t) (W₁ t) ▸ hcov0),
      hvt₁, hvt₂]
    have hs_inner : u.ofLp ⬝ᵥ S.mulVec u.ofLp =
        u0 ^ 2 * tr + 2 * ρ * u0 * u1 * tr + u1 ^ 2 * tr := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, S, Matrix.of_apply, Fin.isValue,
        ↓reduceIte, zero_ne_one, one_ne_zero]
      dsimp only [u0, u1]; ring
    rw [hs_inner]
    linear_combination u1 ^ 2 * tr * hc2

/-- For independent pre-Brownian motions $W_1, W_2$ and constant correlation $|\rho| \le 1$, the
combined process $Y_t = \rho W_{1,t} + \sqrt{1 - \rho^2} W_{2,t}$ is a pre-Brownian motion. -/
theorem isPreBrownianReal_correlatedBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsPreBrownianReal W₁ P) (hW₂ : IsPreBrownianReal W₂ P)
    (hind : IndepFun (fun ω s ↦ W₁ s ω) (fun ω s ↦ W₂ s ω) P) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    IsPreBrownianReal (fun t ω ↦ ρ * W₁ t ω + Real.sqrt (1 - ρ ^ 2) * W₂ t ω) P := by
  have := (hW₁.hasLaw_eval 0).isProbabilityMeasure
  let c : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hc2 : c ^ 2 = 1 - ρ ^ 2 := by
    have := abs_le.mp hρ; exact Real.sq_sqrt (by nlinarith [this.1, this.2])
  have hgp : IsGaussianProcess (fun t ω ↦ ρ * W₁ t ω + c * W₂ t ω) P := by
    refine ⟨fun I ↦ ?_⟩
    have hindI := hind.comp (by fun_prop : Measurable fun (w : ℝ≥0 → ℝ) ↦ I.restrict w)
      (by fun_prop : Measurable fun (w : ℝ≥0 → ℝ) ↦ I.restrict w)
    exact (hindI.hasGaussianLaw (hW₁.isGaussianProcess.hasGaussianLaw I)
      (hW₂.isGaussianProcess.hasGaussianLaw I)).map_fun
      (ρ • ContinuousLinearMap.fst ℝ (I → ℝ) (I → ℝ) +
        c • ContinuousLinearMap.snd ℝ (I → ℝ) (I → ℝ))
  refine hgp.isPreBrownianReal_of_covariance (fun t ↦ ?_) (fun s t hst ↦ ?_)
  · rw [integral_add ((hW₁.integrable_eval t).const_mul ρ) ((hW₂.integrable_eval t).const_mul c),
      integral_const_mul, integral_const_mul, hW₁.integral_eval, hW₂.integral_eval, mul_zero,
      mul_zero, add_zero]
  · have hcov12 (u v : ℝ≥0) : cov[W₁ u, W₂ v; P] = 0 :=
      (hind.comp (measurable_pi_apply u) (measurable_pi_apply v)).covariance_eq_zero
        (hW₁.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
        (hW₂.isGaussianProcess.hasGaussianLaw_eval v).memLp_two
    rw [cov_linear_comb_indep (hW₁.isGaussianProcess.hasGaussianLaw_eval s)
      (hW₂.isGaussianProcess.hasGaussianLaw_eval s) (hW₁.isGaussianProcess.hasGaussianLaw_eval t)
      (hW₂.isGaussianProcess.hasGaussianLaw_eval t) (hcov12 s t)
      (covariance_comm (W₂ s) (W₁ t) ▸ hcov12 t s), hW₁.covariance_eval s t,
      hW₂.covariance_eval s t, min_eq_left hst]; linear_combination (s : ℝ) * hc2

/-- Exact second moments, covariance, and correlation $\rho$ of the statically correlated
Brownian pair $(W_{1,t}, \rho W_{1,t} + \sqrt{1 - \rho^2} W_{2,t})$. -/
theorem staticCorrelatedBM_moments {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsPreBrownianReal W₁ P) (hW₂ : IsPreBrownianReal W₂ P)
    (t : ℝ≥0) (hind : IndepFun (W₁ t) (W₂ t) P) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    let Y := fun ω ↦ ρ * W₁ t ω + Real.sqrt (1 - ρ ^ 2) * W₂ t ω
    Var[W₁ t; P] = t ∧ Var[Y; P] = t ∧ cov[W₁ t, Y; P] = ρ * t ∧
      (0 < t → cov[W₁ t, Y; P] / Real.sqrt (Var[W₁ t; P] * Var[Y; P]) = ρ) := by
  intro Y; have := (hW₁.hasLaw_eval 0).isProbabilityMeasure
  let c : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hc2 : c ^ 2 = 1 - ρ ^ 2 := by
    have := abs_le.mp hρ; exact Real.sq_sqrt (by nlinarith [this.1, this.2])
  have hg₁ := hW₁.isGaussianProcess.hasGaussianLaw_eval t
  have hg₂ := hW₂.isGaussianProcess.hasGaussianLaw_eval t
  have hvar1 : Var[W₁ t; P] = t := by rw [(hW₁.hasLaw_eval t).variance_eq, variance_id_gaussianReal]
  have hvar2 : Var[W₂ t; P] = t := by rw [(hW₂.hasLaw_eval t).variance_eq, variance_id_gaussianReal]
  have hcov0 : cov[W₁ t, W₂ t; P] = 0 := hind.covariance_eq_zero hg₁.memLp_two hg₂.memLp_two
  have hcovY : cov[W₁ t, Y; P] = ρ * t := by
    rw [show W₁ t = fun ω ↦ 1 * W₁ t ω + 0 * W₂ t ω from funext fun ω ↦ by ring,
      cov_linear_comb_indep hg₁ hg₂ hg₁ hg₂ hcov0 (covariance_comm (W₂ t) (W₁ t) ▸ hcov0),
      covariance_self (hW₁.aemeasurable t), hvar1]; ring
  have hvarY : Var[Y; P] = t := by
    rw [show Y = (fun ω ↦ ρ * W₁ t ω) + (fun ω ↦ c * W₂ t ω) from rfl,
      ← covariance_self ((hg₁.memLp_two.aestronglyMeasurable.const_mul ρ).add
        (hg₂.memLp_two.aestronglyMeasurable.const_mul c)).aemeasurable]
    change cov[fun ω ↦ ρ * W₁ t ω + c * W₂ t ω, fun ω ↦ ρ * W₁ t ω + c * W₂ t ω; P] = t
    rw [cov_linear_comb_indep hg₁ hg₂ hg₁ hg₂ hcov0 (covariance_comm (W₂ t) (W₁ t) ▸ hcov0),
      covariance_self (hW₁.aemeasurable t), covariance_self (hW₂.aemeasurable t), hvar1, hvar2]
    linear_combination (t : ℝ) * hc2
  refine ⟨hvar1, hvarY, hcovY, fun ht0 ↦ ?_⟩
  rw [hcovY, hvar1, hvarY, Real.sqrt_mul_self t.coe_nonneg]
  exact mul_div_cancel_right₀ ρ (by exact_mod_cast ht0 : (0 : ℝ) < t).ne'

/-- Exact value $\int_0^t \mathrm{sgn}\sqrt{s / T}\,ds = \frac{2}{3}\mathrm{sgn}\,t\sqrt{t/T}$. -/
theorem integral_timeVarCorr_eq (sgn : ℝ) {T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, sgn * Real.sqrt (s / T) = (2 / 3 : ℝ) * (sgn * t * Real.sqrt (t / T)) := by
  rw [show (fun s : ℝ ↦ sgn * Real.sqrt (s / T)) = fun s ↦ (sgn / Real.sqrt T) *
      (s ^ (1 / 2 : ℝ)) from funext fun s ↦ by rw [Real.sqrt_div' s hT, Real.sqrt_eq_rpow]; ring,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 1 / 2)),
    Real.zero_rpow (by norm_num), sub_zero, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
    show t ^ (3 / 2 : ℝ) = t * Real.sqrt t by rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add' ht (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow],
    Real.sqrt_div' t hT]; ring

end HiddenTruncation

/-! ### Section 4.3: Markov-function superposition of opposite-skew diffusions -/

section Superposition

/-- Bernoulli mixing weight $p_\pm(x_0) = \Phi(\mathrm{sgn} \cdot x_0 / \sqrt{T})$ for the
symmetric Markov-function superposition. -/
@[expose]
def timeVarBernoulliWeight (sgn T x₀ : ℝ) : ℝ := stdGaussianCDF (sgn * x₀ / Real.sqrt T)

/-- Definitional formula for `timeVarBernoulliWeight`. -/
theorem timeVarBernoulliWeight_def (sgn T x₀ : ℝ) :
    timeVarBernoulliWeight sgn T x₀ = stdGaussianCDF (sgn * x₀ / Real.sqrt T) := rfl

/-- Equality with the initial Doob value `timeVarDoobH sgn T 0 x₀`. -/
theorem timeVarBernoulliWeight_eq_timeVarDoobH (sgn T x₀ : ℝ) :
    timeVarBernoulliWeight sgn T x₀ = timeVarDoobH sgn T 0 x₀ := by
  rw [timeVarBernoulliWeight_def, timeVarDoobH_def, timeVarSkewness_def, sub_zero]; ring_nf

private lemma timeVarDoobH_neg_add_pos (T t x : ℝ) :
    timeVarDoobH (-1) T t x + timeVarDoobH 1 T t x = 1 := by
  rw [timeVarDoobH_def, timeVarDoobH_def,
    show (-1 : ℝ) * timeVarSkewness T t * x = -(1 * timeVarSkewness T t * x) by ring, add_comm]
  exact stdGaussianCDF_add_neg _

/-- Normalization of the Bernoulli weights: $p_-(x_0) + p_+(x_0) = 1$. -/
theorem timeVarBernoulliWeight_neg_add_pos (T x₀ : ℝ) :
    timeVarBernoulliWeight (-1) T x₀ + timeVarBernoulliWeight 1 T x₀ = 1 := by
  rw [timeVarBernoulliWeight_eq_timeVarDoobH, timeVarBernoulliWeight_eq_timeVarDoobH]
  exact timeVarDoobH_neg_add_pos T 0 x₀

/-- The Bernoulli weights lie strictly inside $(0, 1)$. -/
theorem timeVarBernoulliWeight_mem_Ioo (sgn T x₀ : ℝ) :
    timeVarBernoulliWeight sgn T x₀ ∈ Set.Ioo 0 1 := ⟨stdGaussianCDF_pos _, stdGaussianCDF_lt_one _⟩

/-- At $x_0 = 0$, both Bernoulli weights equal $1 / 2$. -/
@[simp, grind =] theorem timeVarBernoulliWeight_zero (sgn T : ℝ) :
    timeVarBernoulliWeight sgn T 0 = 1 / 2 := by
  rw [timeVarBernoulliWeight_def, mul_zero, zero_div, stdGaussianCDF_zero]

/-- Density-level Markov-function superposition:
$p_-(x_0)\, Q^-(x, t \mid x_0, 0) + p_+(x_0)\, Q^+(x, t \mid x_0, 0) = \phi_{x_0, t}(x)$. -/
theorem timeVarTPD_superposition (T x₀ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    timeVarBernoulliWeight (-1) T x₀ * timeVarTPD (-1) T x₀ t x +
        timeVarBernoulliWeight 1 T x₀ * timeVarTPD 1 T x₀ t x =
      gaussianPDFReal x₀ ⟨t, ht.le⟩ x := by
  let v : ℝ≥0 := ⟨t, ht.le⟩
  have hv : t.toNNReal = v := NNReal.coe_injective (Real.coe_toNNReal t ht.le)
  rw [timeVarBernoulliWeight_eq_timeVarDoobH, timeVarBernoulliWeight_eq_timeVarDoobH,
    timeVarTPD_def, timeVarTPD_def, hv]
  have h1 : timeVarDoobH (-1) T 0 x₀ * (gaussianPDFReal x₀ v x * (timeVarDoobH (-1) T t x /
      timeVarDoobH (-1) T 0 x₀)) = gaussianPDFReal x₀ v x * timeVarDoobH (-1) T t x := by
    field_simp [timeVarDoobH_ne_zero (-1) T 0 x₀]
  have h2 : timeVarDoobH 1 T 0 x₀ * (gaussianPDFReal x₀ v x * (timeVarDoobH 1 T t x /
      timeVarDoobH 1 T 0 x₀)) = gaussianPDFReal x₀ v x * timeVarDoobH 1 T t x := by
    field_simp [timeVarDoobH_ne_zero 1 T 0 x₀]
  rw [h1, h2, ← mul_add, timeVarDoobH_neg_add_pos, mul_one]

/-- Path-space measure superposition: mixing the left- and right-skewed Doob measures with the
Bernoulli weights $p_-(x_0), p_+(x_0)$ recovers the original Wiener measure $P$. -/
theorem timeVarDoobMeasure_superposition {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (hWt : Measurable (W t)) :
    ENNReal.ofReal (timeVarBernoulliWeight (-1) T x₀) • timeVarDoobMeasure P (-1) T x₀ W t +
        ENNReal.ofReal (timeVarBernoulliWeight 1 T x₀) • timeVarDoobMeasure P 1 T x₀ W t = P := by
  let f (s : ℝ) : Ω → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal (timeVarDoobH s T (t : ℝ) (x₀ + W t ω) / timeVarDoobH s T 0 x₀)
  have hf (s : ℝ) : Measurable (f s) := (((measurable_timeVarDoobH s T (t : ℝ)).comp
    (measurable_const.add hWt)).div_const _).ennreal_ofReal
  have hpNeg := (timeVarBernoulliWeight_mem_Ioo (-1) T x₀).1.le
  have hpPos := (timeVarBernoulliWeight_mem_Ioo 1 T x₀).1.le
  rw [timeVarDoobMeasure_def, timeVarDoobMeasure_def, ← withDensity_smul _ (hf (-1)),
    ← withDensity_smul _ (hf 1), ← withDensity_add_left ((hf (-1)).const_smul _)]
  have hsum : ENNReal.ofReal (timeVarBernoulliWeight (-1) T x₀) • f (-1) +
      ENNReal.ofReal (timeVarBernoulliWeight 1 T x₀) • f 1 = 1 := by
    ext ω; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, f]
    rw [← ENNReal.ofReal_mul hpNeg, ← ENNReal.ofReal_mul hpPos,
      ← ENNReal.ofReal_add (mul_nonneg hpNeg (div_nonneg (timeVarDoobH_nonneg _ _ _ _)
        (timeVarDoobH_nonneg _ _ _ _))) (mul_nonneg hpPos (div_nonneg
        (timeVarDoobH_nonneg _ _ _ _) (timeVarDoobH_nonneg _ _ _ _))),
      timeVarBernoulliWeight_eq_timeVarDoobH, timeVarBernoulliWeight_eq_timeVarDoobH,
      mul_div_cancel₀ _ (timeVarDoobH_ne_zero (-1) T 0 x₀),
      mul_div_cancel₀ _ (timeVarDoobH_ne_zero 1 T 0 x₀),
      timeVarDoobH_neg_add_pos, ENNReal.ofReal_one]
  rw [hsum, withDensity_one]

/-- Marginal extended skew-normal measure superposition on $\mathbb{R}$ recovering
`gaussianReal x₀ ⟨t, ht0.le⟩` for $0 < t < T$. -/
theorem timeVarExtendedSkewNormalMeasure_superposition {T x₀ t : ℝ} (ht0 : 0 < t) (htT : t < T) :
    ENNReal.ofReal (timeVarBernoulliWeight (-1) T x₀) •
        extendedSkewNormalMeasure x₀ (Real.sqrt t) (-Real.sqrt (t / (T - t)))
          (-x₀ / Real.sqrt T) +
      ENNReal.ofReal (timeVarBernoulliWeight 1 T x₀) •
        extendedSkewNormalMeasure x₀ (Real.sqrt t) (Real.sqrt (t / (T - t)))
          (x₀ / Real.sqrt T) = gaussianReal x₀ ⟨t, ht0.le⟩ := by
  let v : ℝ≥0 := ⟨t, ht0.le⟩
  have hv_ne : v ≠ 0 := by rw [← NNReal.coe_ne_zero]; exact ht0.ne'
  have hpNeg := (timeVarBernoulliWeight_mem_Ioo (-1) T x₀).1.le
  have hpPos := (timeVarBernoulliWeight_mem_Ioo 1 T x₀).1.le
  let g (s : ℝ) : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal
    (extendedSkewNormalPDF x₀ (Real.sqrt t) (s * Real.sqrt (t / (T - t))) (s * x₀ / Real.sqrt T) x)
  have hg (s : ℝ) : Measurable (g s) := (measurable_extendedSkewNormalPDF _ _ _ _).ennreal_ofReal
  rw [extendedSkewNormalMeasure_def, extendedSkewNormalMeasure_def,
    show (fun x ↦ ENNReal.ofReal (extendedSkewNormalPDF x₀ (Real.sqrt t)
      (-Real.sqrt (t / (T - t))) (-x₀ / Real.sqrt T) x)) = g (-1) from by simp [g],
    show (fun x ↦ ENNReal.ofReal (extendedSkewNormalPDF x₀ (Real.sqrt t)
      (Real.sqrt (t / (T - t))) (x₀ / Real.sqrt T) x)) = g 1 from by simp [g],
    ← withDensity_smul _ (hg (-1)), ← withDensity_smul _ (hg 1),
    ← withDensity_add_left ((hg (-1)).const_smul _), gaussianReal_of_var_ne_zero x₀ hv_ne]
  congr 1; ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, g, gaussianPDF_def]
  rw [← ENNReal.ofReal_mul hpNeg, ← ENNReal.ofReal_mul hpPos,
    ← ENNReal.ofReal_add (mul_nonneg hpNeg (extendedSkewNormalPDF_nonneg _ _ _ _ _))
      (mul_nonneg hpPos (extendedSkewNormalPDF_nonneg _ _ _ _ _)),
    ← timeVarTPD_eq_extendedSkewNormalPDF (Or.inr rfl) ht0 htT x,
    ← timeVarTPD_eq_extendedSkewNormalPDF (Or.inl rfl) ht0 htT x,
    timeVarTPD_superposition T x₀ ht0 x]

/-- Extended-space Bernoulli mixture on $\mathrm{Bool} \times \Omega$ coupling the sign choice
with the corresponding Doob-tilted measure. -/
@[expose] def timeVarBernoulliMixture {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : Measure (Bool × Ω) :=
  (ENNReal.ofReal (timeVarBernoulliWeight (-1) T x₀) • Measure.dirac false).prod
      (timeVarDoobMeasure P (-1) T x₀ W t) +
    (ENNReal.ofReal (timeVarBernoulliWeight 1 T x₀) • Measure.dirac true).prod
      (timeVarDoobMeasure P 1 T x₀ W t)

/-- Definitional formula for `timeVarBernoulliMixture`. -/
theorem timeVarBernoulliMixture_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : timeVarBernoulliMixture P T x₀ W t =
    (ENNReal.ofReal (timeVarBernoulliWeight (-1) T x₀) • Measure.dirac false).prod
        (timeVarDoobMeasure P (-1) T x₀ W t) +
      (ENNReal.ofReal (timeVarBernoulliWeight 1 T x₀) • Measure.dirac true).prod
        (timeVarDoobMeasure P 1 T x₀ W t) := rfl

/-- The $\Omega$-marginal of `timeVarBernoulliMixture` equals the original Wiener measure $P$,
so the mixture projection recovers the filtered pre-Brownian motion $W$. -/
theorem timeVarBernoulliMixture_snd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {T : ℝ} (x₀ : ℝ) {t : ℝ≥0} (ht : (t : ℝ) < T) :
    (timeVarBernoulliMixture P T x₀ W t).map Prod.snd = P ∧
      IsFilteredPreBrownianReal ℱ W ((timeVarBernoulliMixture P T x₀ W t).map Prod.snd) := by
  have := isProbabilityMeasure_timeVarDoobMeasure hW.toIsPreBrownianReal (Or.inr rfl) x₀ ht
  have := isProbabilityMeasure_timeVarDoobMeasure hW.toIsPreBrownianReal (Or.inl rfl) x₀ ht
  have hsnd : (timeVarBernoulliMixture P T x₀ W t).map Prod.snd = P := by
    rw [timeVarBernoulliMixture_def, Measure.map_add _ _ measurable_snd, Measure.map_snd_prod,
      Measure.map_snd_prod, smul_apply, Measure.dirac_apply_of_mem (mem_univ false), smul_apply,
      Measure.dirac_apply_of_mem (mem_univ true), smul_eq_mul, mul_one, smul_eq_mul, mul_one]
    exact timeVarDoobMeasure_superposition P T x₀ W t ((hW.adapted t).mono (ℱ.le t) le_rfl)
  exact ⟨hsnd, by rwa [hsnd]⟩

end Superposition
end Papers.arxiv_2301_09225
end
