module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Åsmund Hausken Sande, "Convex Environmental
   Contours for Non-Stationary Processes", arXiv:2305.09239, https://arxiv.org/abs/2305.09239.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.GeneralizedGamma.Relations
import TauCeti.Probability.Distributions.Weibull.Scaling

/-!
# Three-Parameter Weibull and Conditional Log-Normal Sea-State Calibration

Formalization of the univariate and bivariate sea-state distribution models, transformation laws,
moment calibration identities, and directional projection densities from Section 7.2 and Section 7.3
of Åsmund Hausken Sande, *Convex Environmental Contours for Non-Stationary Processes*
(`arXiv:2305.09239`).

## Main declarations

* `shiftedWeibullPDFReal` and `shiftedWeibullMeasure`: the three-parameter location-shifted Weibull
  density and law with shape `k`, scale `lam`, and location `theta`.
* `cdf_shiftedWeibullMeasure_eq` and `strictAnti_tail_shiftedWeibullMeasure_scale`: closed
  cumulative distribution function of the shifted Weibull law and strict antitonicity in the scale
  parameter above the location threshold.
* `map_sub_div_shiftedWeibullMeasure` and `map_sub_rpow_shiftedWeibullMeasure`: standardized
  scaling and power transformation identities for the shifted Weibull law.
* `shiftedWeibull_moment_ratio_eq` and `integral_scaled_rpow_shiftedWeibullMeasure`: moment-ratio
  shape calibration identity and scaled fractional-moment calibration identity, together with the
  counterexample `shiftedWeibull_scaled_rpow_ne_inverted_gamma`.
* `chiSqOneLogMoment`, `integrable_log_sq_gaussianReal`, `integral_log_logNormalMeasure`, and
  `integral_log_sq_sub_logNormalMeasure`: log-moment integrability for a chi-squared variable of
  one degree of freedom and conditional log-normal wave-period calibration identities.
* `seaStatePDFReal`, `seaStateMeasure`, `seaStateQuadrant`, and `seaStateProjPDFReal`: the
  bivariate Weibull / conditional log-normal sea-state density and law on
  `EuclideanSpace ℝ (Fin 2)`, its equivalence with the conditional `Measure.compProd` construction,
  its open convex support quadrant, and the Lebesgue density and connected support of its
  directional projections.

## Source correspondence

* Section 7.2, three-parameter Weibull model for significant wave height $H_t$ and conditional
  log-normal model for wave period $P_t$: `shiftedWeibullPDFReal`, `shiftedWeibullMeasure`,
  `seaStatePDFReal`, `seaStateMeasure`, `map_compProd_eq_seaStateMeasure`.
* Section 7.2, scaling and power transformations of $H_t - \theta$:
  `map_sub_div_shiftedWeibullMeasure`, `map_sub_rpow_shiftedWeibullMeasure`.
* Section 7.2, shape moment-ratio equation and scale power-moment calibration:
  `shiftedWeibull_moment_ratio_eq`, `integral_scaled_rpow_shiftedWeibullMeasure`,
  `integral_scaled_rpow_div_gamma_shiftedWeibullMeasure`.
* Section 7.2, conditional log-normal mean and log-squared-residual calibration:
  `chiSqOneLogMoment`, `integrable_log_sq_gaussianReal`, `integral_log_logNormalMeasure`,
  `integral_log_sq_sub_logNormalMeasure`.
* Section 7.3, Remark on joint sea-state support and connected directional projection density
  support, and Cases 1–3 scale monotonicity: `seaStateQuadrant`, `seaStateProjPDFReal`,
  `map_inner_seaStateMeasure_eq_withDensity`, `seaStateProjPDFReal_pos_iff`,
  `strictAnti_tail_shiftedWeibullMeasure_scale`.

## Formalization notes

* In Section 7.2 (`arXiv:2305.09239`, lines 1032–1035), the display for the scaled fractional
  moment writes $l_t^{k'_t} \Gamma(1 + k_t / k'_t)$ with an inverted Gamma ratio, whereas the
  immediately following spline regression display on line 1038 uses the true factor
  $\Gamma(1 + k'_t / k_t)$. The theorem `integral_scaled_rpow_shiftedWeibullMeasure` proves the
  exact identity with $\Gamma(1 + k' / k)$, and `shiftedWeibull_scaled_rpow_ne_inverted_gamma`
  exhibits a concrete valid parameter tuple refuting the inverted ratio $\Gamma(1 + k / k')$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2305_09239

/-! ### 1. Three-parameter location-shifted Weibull distribution -/

section ShiftedWeibull

variable {k lam theta x b lam₁ lam₂ : ℝ}

/-- Real-valued probability density function of the three-parameter location-shifted Weibull law
with shape `k`, scale `lam`, and location `theta`.

Following `TauCeti.Probability.weibullPDFReal`, the shape parameter `k` comes first and the scale
parameter `lam` second; in Section 7.2 of Sande (`arXiv:2305.09239`), $W(\lambda, k, \theta)$
lists scale before shape. -/
def shiftedWeibullPDFReal (k lam theta x : ℝ) : ℝ :=
  TauCeti.Probability.weibullPDFReal k lam (x - theta)

/-- Defining equation for `shiftedWeibullPDFReal` in terms of `weibullPDFReal`. -/
theorem shiftedWeibullPDFReal_def (k lam theta x : ℝ) :
    shiftedWeibullPDFReal k lam theta x =
      TauCeti.Probability.weibullPDFReal k lam (x - theta) := by
  rfl

@[simp, grind =]
theorem shiftedWeibullPDFReal_zero_loc (k lam x : ℝ) :
    shiftedWeibullPDFReal k lam 0 x = TauCeti.Probability.weibullPDFReal k lam x := by
  simp [shiftedWeibullPDFReal]

/-- The shifted Weibull density is everywhere nonnegative. -/
theorem shiftedWeibullPDFReal_nonneg (k lam theta x : ℝ) :
    0 ≤ shiftedWeibullPDFReal k lam theta x :=
  TauCeti.Probability.weibullPDFReal_nonneg k lam (x - theta)

/-- For positive shape `k` and positive scale `lam`, the shifted Weibull density is strictly
positive above the location threshold `theta`. -/
theorem shiftedWeibullPDFReal_pos (hk : 0 < k) (hlam : 0 < lam) (hx : theta < x) :
    0 < shiftedWeibullPDFReal k lam theta x :=
  (TauCeti.Probability.weibullPDFReal_pos_iff hk hlam).mpr (sub_pos.mpr hx)

/-- At or below the location threshold `theta`, the shifted Weibull density vanishes. -/
@[simp, grind =]
theorem shiftedWeibullPDFReal_of_le (hx : x ≤ theta) (k lam : ℝ) :
    shiftedWeibullPDFReal k lam theta x = 0 :=
  TauCeti.Probability.weibullPDFReal_of_nonpos (sub_nonpos.mpr hx) k lam

/-- Above the location threshold `theta`, at positive shape `k` and scale `lam`, the shifted
Weibull density is given by its closed formula. -/
theorem shiftedWeibullPDFReal_of_gt (hk : 0 < k) (hlam : 0 < lam) (hx : theta < x) :
    shiftedWeibullPDFReal k lam theta x =
      (k / lam) * ((x - theta) / lam) ^ (k - 1) * Real.exp (-((x - theta) / lam) ^ k) :=
  TauCeti.Probability.weibullPDFReal_of_pos hk hlam (sub_pos.mpr hx)

/-- Exact positivity characterization of `shiftedWeibullPDFReal` for positive shape and scale. -/
@[simp, grind =]
theorem shiftedWeibullPDFReal_pos_iff (hk : 0 < k) (hlam : 0 < lam) :
    0 < shiftedWeibullPDFReal k lam theta x ↔ theta < x := by
  rw [shiftedWeibullPDFReal, TauCeti.Probability.weibullPDFReal_pos_iff hk hlam, sub_pos]

/-- Measurability of `shiftedWeibullPDFReal` in the sample coordinate. -/
@[fun_prop]
theorem measurable_shiftedWeibullPDFReal (k lam theta : ℝ) :
    Measurable (shiftedWeibullPDFReal k lam theta) :=
  (TauCeti.Probability.measurable_weibullPDFReal k lam).comp (measurable_id.sub_const theta)

/-- Three-parameter location-shifted Weibull measure on `ℝ` with shape `k`, scale `lam`, and
location `theta`, defined as the pushforward of `TauCeti.Probability.weibullMeasure k lam` under
translation by `theta`.

Note parameter order: shape `k` is first, scale `lam` is second, and location `theta` is third. -/
def shiftedWeibullMeasure (k lam theta : ℝ) : Measure ℝ :=
  (TauCeti.Probability.weibullMeasure k lam).map (· + theta)

/-- Defining equation for `shiftedWeibullMeasure` as the location pushforward of
`weibullMeasure k lam`. -/
theorem shiftedWeibullMeasure_def (k lam theta : ℝ) :
    shiftedWeibullMeasure k lam theta =
      (TauCeti.Probability.weibullMeasure k lam).map (· + theta) := by
  rfl

/-- At zero location `theta = 0`, `shiftedWeibullMeasure` reduces to `weibullMeasure`. -/
@[simp, grind =]
theorem shiftedWeibullMeasure_zero_loc (k lam : ℝ) :
    shiftedWeibullMeasure k lam 0 = TauCeti.Probability.weibullMeasure k lam := by
  simp [shiftedWeibullMeasure]

/-- Pushing `shiftedWeibullMeasure k lam theta` forward by subtracting `theta` recovers the
centered two-parameter `weibullMeasure k lam`. -/
@[simp, grind =]
theorem map_sub_const_shiftedWeibullMeasure (k lam theta : ℝ) :
    (shiftedWeibullMeasure k lam theta).map (· - theta) =
      TauCeti.Probability.weibullMeasure k lam := by
  rw [shiftedWeibullMeasure, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((· - theta) ∘ (· + theta) : ℝ → ℝ) = id := by
    funext y
    exact add_sub_cancel_right y theta
  rw [hcomp, Measure.map_id]

/-- For positive shape `k` and positive scale `lam`, `shiftedWeibullMeasure k lam theta` is a
probability measure. -/
theorem isProbabilityMeasure_shiftedWeibullMeasure (hk : 0 < k) (hlam : 0 < lam) (theta : ℝ) :
    IsProbabilityMeasure (shiftedWeibullMeasure k lam theta) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure k lam) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hk hlam
  rw [shiftedWeibullMeasure]
  infer_instance

/-- Every location-shifted Weibull measure is finite (including the zero measure at invalid
shape or scale parameters). -/
instance instIsFiniteMeasureShiftedWeibullMeasure (k lam theta : ℝ) :
    IsFiniteMeasure (shiftedWeibullMeasure k lam theta) := by
  rw [shiftedWeibullMeasure]
  infer_instance

/-- The shifted Weibull law is Lebesgue measure weighted by `shiftedWeibullPDFReal`. -/
theorem shiftedWeibullMeasure_eq_withDensity (k lam theta : ℝ) :
    shiftedWeibullMeasure k lam theta =
      volume.withDensity (ENNReal.ofReal ∘ shiftedWeibullPDFReal k lam theta) := by
  rw [shiftedWeibullMeasure, TauCeti.Probability.weibullMeasure_def,
    Measure.map_add_right_withDensity]
  congr 1
  funext x
  rw [Function.comp_apply, shiftedWeibullPDFReal, TauCeti.Probability.weibullPDF_eq_ofReal]

/-- Almost every draw from a shifted Weibull law exceeds the location parameter `theta`. -/
theorem ae_gt_shiftedWeibullMeasure (k lam theta : ℝ) :
    ∀ᵐ x ∂shiftedWeibullMeasure k lam theta, theta < x := by
  rw [shiftedWeibullMeasure,
    ae_map_iff (f := fun x ↦ x + theta) (by fun_prop) measurableSet_Ioi]
  filter_upwards [TauCeti.Probability.ae_pos_weibullMeasure k lam] with y hy
  change theta < y + theta
  linarith

/-- Closed cumulative distribution function of the three-parameter shifted Weibull law for
positive shape `k` and positive scale `lam`. -/
theorem cdf_shiftedWeibullMeasure_eq (hk : 0 < k) (hlam : 0 < lam) (theta x : ℝ) :
    cdf (shiftedWeibullMeasure k lam theta) x =
      if x ≤ theta then 0 else 1 - Real.exp (-((x - theta) / lam) ^ k) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure k lam) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hk hlam
  let _ : IsProbabilityMeasure (shiftedWeibullMeasure k lam theta) :=
    isProbabilityMeasure_shiftedWeibullMeasure hk hlam theta
  have hpre : (· + theta) ⁻¹' Iic x = Iic (x - theta) := by
    ext y
    simp [le_sub_iff_add_le]
  rw [cdf_eq_real, shiftedWeibullMeasure,
    map_measureReal_apply (f := fun y ↦ y + theta) (by fun_prop) measurableSet_Iic,
    hpre, ← cdf_eq_real,
    TauCeti.Probability.cdf_weibullMeasure_eq hk hlam (x - theta)]
  exact if_congr sub_nonpos rfl rfl

/-- Increasing the positive scale parameter strictly decreases the shifted Weibull cumulative
distribution function (and hence strictly increases the upper tail probability) at every threshold
`b > theta`. -/
theorem strictAnti_tail_shiftedWeibullMeasure_scale
    (hb : theta < b) (hk : 0 < k) (hlam₁ : 0 < lam₁) (hlam : lam₁ < lam₂) :
    cdf (shiftedWeibullMeasure k lam₂ theta) b <
      cdf (shiftedWeibullMeasure k lam₁ theta) b := by
  have hlam₂ : 0 < lam₂ := hlam₁.trans hlam
  have hsub : 0 < b - theta := sub_pos.mpr hb
  rw [cdf_shiftedWeibullMeasure_eq hk hlam₂ theta b,
    cdf_shiftedWeibullMeasure_eq hk hlam₁ theta b,
    ite_eq_right hb.not_ge, ite_eq_right hb.not_ge]
  have hdiv : (b - theta) / lam₂ < (b - theta) / lam₁ :=
    div_lt_div_of_pos_left hsub hlam₁ hlam
  have hrpow : ((b - theta) / lam₂) ^ k < ((b - theta) / lam₁) ^ k :=
    Real.rpow_lt_rpow (div_nonneg hsub.le hlam₂.le) hdiv hk
  have hexp : Real.exp (-((b - theta) / lam₁) ^ k) < Real.exp (-((b - theta) / lam₂) ^ k) :=
    Real.exp_lt_exp.mpr (neg_lt_neg hrpow)
  linarith

/-! ### 2. Weibull scaling and power transformations -/

/-- Subtracting the location `theta` and dividing by a positive factor `lam'` transforms
`shiftedWeibullMeasure k lam theta` into the zero-location Weibull law with shape `k` and rescaled
scale `lam / lam'`. -/
theorem map_sub_div_shiftedWeibullMeasure {lam' : ℝ}
    (hk : 0 < k) (hlam : 0 < lam) (hlam' : 0 < lam') (theta : ℝ) :
    (shiftedWeibullMeasure k lam theta).map (fun h ↦ (h - theta) / lam') =
      shiftedWeibullMeasure k (lam / lam') 0 := by
  let _ : IsProbabilityMeasure (shiftedWeibullMeasure k lam theta) :=
    isProbabilityMeasure_shiftedWeibullMeasure hk hlam theta
  rw [shiftedWeibullMeasure_zero_loc, shiftedWeibullMeasure,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : (fun h : ℝ ↦ (h - theta) / lam') ∘ (· + theta) = fun y ↦ lam'⁻¹ * y := by
    funext y
    simp [div_eq_inv_mul]
  rw [hcomp, TauCeti.Probability.weibullMeasure_map_const_mul (inv_pos.mpr hlam'), inv_mul_eq_div]

/-- Corollary of `map_sub_div_shiftedWeibullMeasure` written directly in terms of
`TauCeti.Probability.weibullMeasure`. -/
theorem map_sub_div_shiftedWeibullMeasure_eq_weibullMeasure {lam' : ℝ}
    (hk : 0 < k) (hlam : 0 < lam) (hlam' : 0 < lam') (theta : ℝ) :
    (shiftedWeibullMeasure k lam theta).map (fun h ↦ (h - theta) / lam') =
      TauCeti.Probability.weibullMeasure k (lam / lam') := by
  rw [map_sub_div_shiftedWeibullMeasure hk hlam hlam' theta, shiftedWeibullMeasure_zero_loc]

/-- Raising the centered variable `h - theta` to a positive power `k'` transforms
`shiftedWeibullMeasure k lam theta` into the zero-location Weibull law with shape `k / k'` and
scale `lam ^ k'`. -/
theorem map_sub_rpow_shiftedWeibullMeasure {k' : ℝ}
    (hk : 0 < k) (hlam : 0 < lam) (hk' : 0 < k') (theta : ℝ) :
    (shiftedWeibullMeasure k lam theta).map (fun h ↦ (h - theta) ^ k') =
      shiftedWeibullMeasure (k / k') (lam ^ k') 0 := by
  have hkk' : 0 < k / k' := div_pos hk hk'
  have hlamk' : 0 < lam ^ k' := Real.rpow_pos_of_pos hlam k'
  rw [shiftedWeibullMeasure_zero_loc, shiftedWeibullMeasure,
    Measure.map_map (by fun_prop) (by fun_prop),
    ← TauCeti.Probability.generalizedGammaMeasure_one_shape_eq_weibullMeasure hk,
    ← TauCeti.Probability.generalizedGammaMeasure_one_shape_eq_weibullMeasure hkk',
    TauCeti.Probability.generalizedGammaMeasure_of_valid zero_lt_one hk.ne' hlam,
    TauCeti.Probability.generalizedGammaMeasure_of_valid zero_lt_one hkk'.ne' hlamk',
    Measure.map_map (by fun_prop) (by fun_prop)]
  refine Measure.map_congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure 1 1] with y hy
  simp only [Function.comp_apply, add_sub_cancel_right]
  rw [Real.mul_rpow hlam.le (Real.rpow_nonneg hy.le _), ← Real.rpow_mul hy.le, inv_div]
  ring_nf

/-- Corollary of `map_sub_rpow_shiftedWeibullMeasure` written directly in terms of
`TauCeti.Probability.weibullMeasure`. -/
theorem map_sub_rpow_shiftedWeibullMeasure_eq_weibullMeasure {k' : ℝ}
    (hk : 0 < k) (hlam : 0 < lam) (hk' : 0 < k') (theta : ℝ) :
    (shiftedWeibullMeasure k lam theta).map (fun h ↦ (h - theta) ^ k') =
      TauCeti.Probability.weibullMeasure (k / k') (lam ^ k') := by
  rw [map_sub_rpow_shiftedWeibullMeasure hk hlam hk' theta, shiftedWeibullMeasure_zero_loc]

/-! ### 3. Weibull moment-ratio and power-moment calibration identities -/

/-- Centered natural moments of `shiftedWeibullMeasure k lam theta` agree with the raw moments of
`weibullMeasure k lam`. -/
theorem integral_sub_pow_shiftedWeibullMeasure (hk : 0 < k) (hlam : 0 < lam) (theta : ℝ) (n : ℕ) :
    ∫ h, (h - theta) ^ n ∂shiftedWeibullMeasure k lam theta =
      lam ^ n * Real.Gamma (1 + (n : ℝ) / k) := by
  have hmap : ∫ h, (h - theta) ^ n ∂shiftedWeibullMeasure k lam theta =
      ∫ y, y ^ n ∂(shiftedWeibullMeasure k lam theta).map (· - theta) :=
    (integral_map (φ := fun h : ℝ ↦ h - theta) (f := fun y : ℝ ↦ y ^ n)
      (by fun_prop) ((continuous_pow n).measurable.aestronglyMeasurable)).symm
  rw [hmap, map_sub_const_shiftedWeibullMeasure,
    TauCeti.Probability.integral_pow_weibullMeasure hk hlam n]

/-- Centered real-power moments of `shiftedWeibullMeasure k lam theta` for exponents `q > -k`. -/
theorem integral_sub_rpow_shiftedWeibullMeasure
    (hk : 0 < k) (hlam : 0 < lam) {q : ℝ} (hq : -k < q) (theta : ℝ) :
    ∫ h, (h - theta) ^ q ∂shiftedWeibullMeasure k lam theta =
      lam ^ q * Real.Gamma (1 + q / k) := by
  have hmap : ∫ h, (h - theta) ^ q ∂shiftedWeibullMeasure k lam theta =
      ∫ y, y ^ q ∂(shiftedWeibullMeasure k lam theta).map (· - theta) :=
    (integral_map (φ := fun h : ℝ ↦ h - theta) (f := fun y : ℝ ↦ y ^ q)
      (by fun_prop) (by fun_prop)).symm
  rw [hmap, map_sub_const_shiftedWeibullMeasure,
    TauCeti.Probability.integral_rpow_weibullMeasure hk hlam hq]

/-- Shape calibration moment-ratio identity (Section 7.2): the ratio of the squared first centered
moment to the second centered moment eliminates the scale `lam` and equals
$\Gamma(1 + 1/k)^2 / \Gamma(1 + 2/k)$. -/
theorem shiftedWeibull_moment_ratio_eq (hk : 0 < k) (hlam : 0 < lam) (theta : ℝ) :
    Real.Gamma (1 + 1 / k) ^ 2 / Real.Gamma (1 + 2 / k) =
      (∫ h, (h - theta) ∂shiftedWeibullMeasure k lam theta) ^ 2 /
        (∫ h, (h - theta) ^ 2 ∂shiftedWeibullMeasure k lam theta) := by
  have h1 := integral_sub_pow_shiftedWeibullMeasure hk hlam theta 1
  have h2 := integral_sub_pow_shiftedWeibullMeasure hk hlam theta 2
  simp only [pow_one, Nat.cast_one] at h1
  simp only [Nat.cast_ofNat] at h2
  rw [h1, h2]
  have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam.ne'
  field_simp [hlam.ne', hlam2]

/-- Repaired power-moment calibration identity (Section 7.2, lines 1032–1035): for scale
$\lambda = (c_1 + c_2 t) l$ with $c_1 + c_2 t > 0$ and $l > 0$, the expected scaled power
$\mathbb{E}[(H - \theta)^{k'} / (c_1 + c_2 t)^{k'}]$ equals $l^{k'} \Gamma(1 + k' / k)$. -/
theorem integral_scaled_rpow_shiftedWeibullMeasure {k' c₁ c₂ t l : ℝ}
    (hk : 0 < k) (hk' : 0 < k') (hc : 0 < c₁ + c₂ * t) (hl : 0 < l) (theta : ℝ) :
    ∫ h, (h - theta) ^ k' / (c₁ + c₂ * t) ^ k'
        ∂shiftedWeibullMeasure k ((c₁ + c₂ * t) * l) theta =
      l ^ k' * Real.Gamma (1 + k' / k) := by
  have hlam : 0 < (c₁ + c₂ * t) * l := mul_pos hc hl
  have hq : -k < k' := by linarith
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, integral_sub_rpow_shiftedWeibullMeasure hk hlam hq theta,
    Real.mul_rpow hc.le hl.le]
  have hcpow : (c₁ + c₂ * t) ^ k' ≠ 0 := (Real.rpow_pos_of_pos hc k').ne'
  field_simp [hcpow]

/-- Unbiasedness of the smoothing-spline target in Section 7.2 (line 1038): dividing by
$(c_1 + c_2 t)^{k'} \Gamma(1 + k' / k)$ recovers $l^{k'}$ in expectation. -/
theorem integral_scaled_rpow_div_gamma_shiftedWeibullMeasure {k' c₁ c₂ t l : ℝ}
    (hk : 0 < k) (hk' : 0 < k') (hc : 0 < c₁ + c₂ * t) (hl : 0 < l) (theta : ℝ) :
    ∫ h, (h - theta) ^ k' / ((c₁ + c₂ * t) ^ k' * Real.Gamma (1 + k' / k))
        ∂shiftedWeibullMeasure k ((c₁ + c₂ * t) * l) theta =
      l ^ k' := by
  have hgpos : 0 < Real.Gamma (1 + k' / k) := Real.Gamma_pos_of_pos (by positivity)
  have hdiv : ∀ h : ℝ,
      (h - theta) ^ k' / ((c₁ + c₂ * t) ^ k' * Real.Gamma (1 + k' / k)) =
        ((h - theta) ^ k' / (c₁ + c₂ * t) ^ k') / Real.Gamma (1 + k' / k) := fun h ↦ by
    rw [div_div]
  simp_rw [hdiv]
  rw [integral_div, integral_scaled_rpow_shiftedWeibullMeasure hk hk' hc hl theta,
    mul_div_cancel_right₀ _ hgpos.ne']

/-- Concrete valid counterexample refuting the inverted Gamma ratio $\Gamma(1 + k / k')$ printed on
line 1034 of Section 7.2: at $k = 2$, $k' = 4$, $c_1 = 1$, $c_2 = 0$, $t = 0$, $l = 1$, and
$\theta = 0$, all positivity hypotheses hold, the true expectation is $\Gamma(3) = 2$, whereas
$l^{k'} \Gamma(1 + k / k') = \Gamma(3 / 2) = \sqrt{\pi} / 2 \neq 2$. -/
theorem shiftedWeibull_scaled_rpow_ne_inverted_gamma :
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 4 ∧ (0 : ℝ) < 1 + 0 * 0 ∧ (0 : ℝ) < 1 ∧
      ∫ h, (h - 0) ^ (4 : ℝ) / (1 + 0 * 0) ^ (4 : ℝ)
          ∂shiftedWeibullMeasure 2 ((1 + 0 * 0) * 1) 0 ≠
        (1 : ℝ) ^ (4 : ℝ) * Real.Gamma (1 + (2 : ℝ) / 4) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [integral_scaled_rpow_shiftedWeibullMeasure (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 0]
  have hlhs : (1 : ℝ) ^ (4 : ℝ) * Real.Gamma (1 + (4 : ℝ) / 2) = 2 := by
    have hnum : (1 : ℝ) + (4 : ℝ) / 2 = (3 : ℝ) := by norm_num
    rw [Real.one_rpow, one_mul, hnum, show (3 : ℝ) = (2 : ℕ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial 2]
    norm_num
  have hrhs : (1 : ℝ) ^ (4 : ℝ) * Real.Gamma (1 + (2 : ℝ) / 4) = Real.sqrt Real.pi / 2 := by
    have hnum : (1 : ℝ) + (2 : ℝ) / 4 = (1 / 2 : ℝ) + 1 := by ring
    rw [Real.one_rpow, one_mul, hnum, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  rw [hlhs, hrhs]
  have hsqrt_lt : Real.sqrt Real.pi < 2 := by
    have h4 : (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq zero_le_two).symm
    rw [h4]
    exact Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_lt_four])
  linarith

end ShiftedWeibull

/-! ### 4. Conditional log-normal wave-period calibration -/

section LogNormalCalibration

/-- Expected logarithm $L = \mathbb{E}[\log(Z^2)]$ of a chi-squared random variable $Z^2$ with one
degree of freedom, where $Z \sim \mathcal{N}(0, 1)$. -/
def chiSqOneLogMoment : ℝ :=
  ∫ z, Real.log (z ^ 2) ∂gaussianReal 0 1

/-- Defining equation for `chiSqOneLogMoment`. -/
theorem chiSqOneLogMoment_def :
    chiSqOneLogMoment = ∫ z, Real.log (z ^ 2) ∂gaussianReal 0 1 := by
  rfl

/-- `Real.log (z ^ 2)` is integrable under the standard normal law `gaussianReal 0 1`. -/
theorem integrable_log_sq_gaussianReal :
    Integrable (fun z : ℝ ↦ Real.log (z ^ 2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  have hpdf_meas : Measurable (gaussianPDFReal 0 1) := measurable_gaussianPDFReal 0 1
  have hpdf_nn : 0 ≤ᵐ[volume] gaussianPDFReal 0 1 :=
    ae_of_all _ (gaussianPDFReal_nonneg 0 1)
  have hdens : gaussianPDF 0 1 = fun z ↦ ENNReal.ofReal (gaussianPDFReal 0 1 z) :=
    funext fun z ↦ rfl
  rw [hdens, TauCeti.Probability.integrable_withDensity_ofReal_iff hpdf_meas.aemeasurable hpdf_nn]
  simp_rw [smul_eq_mul]
  let s : Set ℝ := Icc (-1 : ℝ) 1
  have hs : MeasurableSet s := measurableSet_Icc
  -- On `[-1, 1]`, `gaussianPDFReal 0 1 z ≤ 1` and `log (z ^ 2) = 2 * log z` is Lebesgue integrable.
  have h_in : IntegrableOn (fun z : ℝ ↦ gaussianPDFReal 0 1 z * Real.log (z ^ 2)) s volume := by
    have hlog_int : IntegrableOn (fun z : ℝ ↦ (2 : ℝ) * |Real.log z|) s volume := by
      have hint_ivl : IntervalIntegrable Real.log volume (-1) 1 :=
        intervalIntegral.intervalIntegrable_log'
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hint_ivl
      exact hint_ivl.norm.const_mul 2
    have hpdf_le_one : ∀ z : ℝ, gaussianPDFReal 0 1 z ≤ 1 := by
      intro z
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      have hden : 1 ≤ Real.sqrt (2 * Real.pi) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
      have hexp : Real.exp (-z ^ 2 / 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
        linarith
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2)
          ≤ 1 * 1 := mul_le_mul (inv_le_one_of_one_le₀ hden) hexp (Real.exp_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    refine hlog_int.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem hs] with z _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 z),
      Real.log_pow, Nat.cast_ofNat, abs_mul, abs_of_pos two_pos]
    calc gaussianPDFReal 0 1 z * (2 * |Real.log z|)
        ≤ 1 * (2 * |Real.log z|) :=
          mul_le_mul_of_nonneg_right (hpdf_le_one z) (by positivity)
      _ = 2 * |Real.log z| := one_mul _
  -- Outside `[-1, 1]`, `1 ≤ z ^ 2`, so `0 ≤ log (z ^ 2) ≤ z ^ 2`, which is Gaussian integrable.
  have h_out : IntegrableOn (fun z : ℝ ↦ gaussianPDFReal 0 1 z * Real.log (z ^ 2)) sᶜ volume := by
    have hsq_gauss : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) := by
      simpa using (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).integrable_sq
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, hdens,
      TauCeti.Probability.integrable_withDensity_ofReal_iff hpdf_meas.aemeasurable hpdf_nn]
      at hsq_gauss
    simp_rw [smul_eq_mul] at hsq_gauss
    refine hsq_gauss.integrableOn.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem hs.compl] with z hz
    have hz1 : 1 < |z| := by
      rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hz
      rcases hz with hlt | hgt
      · rw [abs_of_neg (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
        exact hgt
    have hzsq1 : 1 ≤ z ^ 2 := by
      have h1 : (1 : ℝ) ^ 2 ≤ |z| ^ 2 := pow_le_pow_left₀ zero_le_one hz1.le 2
      simpa [sq_abs] using h1
    have hlog_nn : 0 ≤ Real.log (z ^ 2) := Real.log_nonneg hzsq1
    have hlog_le : Real.log (z ^ 2) ≤ z ^ 2 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 z),
      abs_of_nonneg hlog_nn]
    exact mul_le_mul_of_nonneg_left hlog_le (gaussianPDFReal_nonneg 0 1 z)
  rw [← integrableOn_univ, ← union_compl_self s]
  exact h_in.union h_out

/-- `Real.log` is integrable under every log-normal law `logNormalMeasure μ v`, including the
degenerate variance boundary `v = 0`. -/
theorem integrable_log_logNormalMeasure (μ : ℝ) (v : ℝ≥0) :
    Integrable Real.log (TauCeti.Probability.logNormalMeasure μ v) := by
  rw [TauCeti.Probability.logNormalMeasure_map_exp,
    integrable_map_measure Real.measurable_log.aestronglyMeasurable
      Real.measurable_exp.aemeasurable]
  have hcomp : Real.log ∘ Real.exp = (id : ℝ → ℝ) := funext Real.log_exp
  rw [hcomp]
  exact (memLp_id_gaussianReal' (μ := μ) (v := v) 1 ENNReal.one_ne_top).integrable le_rfl

/-- Mean log wave-period identity: $\mathbb{E}[\log P] = \mu$ for
$P \sim \mathrm{LogNormal}(\mu, v)$ at every log-mean `μ` and nonnegative log-variance `v : ℝ≥0`. -/
@[simp, grind =]
theorem integral_log_logNormalMeasure (μ : ℝ) (v : ℝ≥0) :
    ∫ p, Real.log p ∂TauCeti.Probability.logNormalMeasure μ v = μ := by
  rw [TauCeti.Probability.logNormalMeasure_map_exp,
    integral_map Real.measurable_exp.aemeasurable Real.measurable_log.aestronglyMeasurable]
  simp_rw [Real.log_exp]
  exact integral_id_gaussianReal

/-- Additive mean wave-period calibration identity (Section 7.2, line 1077): when
$\mu(t, h) = m(t) + f_\mu(h)$, the conditional expectation of $\log P_t$ given $H_t = h$ equals
$m(t) + f_\mu(h)$. -/
theorem integral_log_logNormalMeasure_add (m fμ : ℝ) (v : ℝ≥0) :
    ∫ p, Real.log p ∂TauCeti.Probability.logNormalMeasure (m + fμ) v = m + fμ :=
  integral_log_logNormalMeasure (m + fμ) v

/-- Log-squared-residual wave-period scale calibration identity (Section 7.2, line 1080): for
nonzero $s$ and $f_\sigma$,
$\mathbb{E}[\log((\log P - \mu)^2)] = L + \log(s^2) + \log(f_\sigma^2)$,
where $L = \text{`chiSqOneLogMoment`}$. -/
theorem integral_log_sq_sub_logNormalMeasure (μ_val : ℝ) {s fσ : ℝ} (hs : s ≠ 0) (hfσ : fσ ≠ 0) :
    ∫ p, Real.log ((Real.log p - μ_val) ^ 2)
        ∂TauCeti.Probability.logNormalMeasure μ_val ⟨(s * fσ) ^ 2, sq_nonneg _⟩ =
      chiSqOneLogMoment + Real.log (s ^ 2) + Real.log (fσ ^ 2) := by
  let σ : ℝ := s * fσ
  let vσ : ℝ≥0 := ⟨(s * fσ) ^ 2, sq_nonneg _⟩
  have hgauss_map :
      gaussianReal μ_val vσ = (gaussianReal 0 1).map (fun z ↦ σ * z + μ_val) := by
    have hmul : (gaussianReal 0 1).map (fun x ↦ σ * x) = gaussianReal (σ * 0) (vσ * 1) :=
      gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) σ
    have hadd : (gaussianReal (σ * 0) (vσ * 1)).map (fun x ↦ x + μ_val) =
        gaussianReal (σ * 0 + μ_val) (vσ * 1) :=
      gaussianReal_map_add_const (μ := σ * 0) (v := vσ * 1) μ_val
    rw [← hmul, Measure.map_map (by fun_prop) (by fun_prop)] at hadd
    have hparam : gaussianReal (σ * 0 + μ_val) (vσ * 1) = gaussianReal μ_val vσ := by
      rw [mul_zero, zero_add, mul_one]
    rw [hparam] at hadd
    exact hadd.symm
  change ∫ p, Real.log ((Real.log p - μ_val) ^ 2)
      ∂TauCeti.Probability.logNormalMeasure μ_val vσ = _
  have hm_outer : Measurable (fun p : ℝ ↦ Real.log ((Real.log p - μ_val) ^ 2)) :=
    Real.measurable_log.comp ((Real.measurable_log.sub_const μ_val).pow_const 2)
  have hm_mid : Measurable (fun x : ℝ ↦ Real.log ((Real.log (Real.exp x) - μ_val) ^ 2)) :=
    hm_outer.comp Real.measurable_exp
  rw [TauCeti.Probability.logNormalMeasure_map_exp, hgauss_map,
    integral_map Real.measurable_exp.aemeasurable hm_outer.aestronglyMeasurable,
    integral_map (by fun_prop) hm_mid.aestronglyMeasurable]
  have hae_ne : ∀ᵐ z ∂gaussianReal 0 1, z ≠ 0 := by
    let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    rw [ae_iff]
    simpa only [not_ne_iff, ofPred_eq_eq_singleton] using
      measure_singleton (μ := gaussianReal 0 1) (0 : ℝ)
  have hcongr : (fun z : ℝ ↦ Real.log ((Real.log (Real.exp (σ * z + μ_val)) - μ_val) ^ 2))
      =ᵐ[gaussianReal 0 1]
      fun z : ℝ ↦ Real.log (z ^ 2) + (Real.log (s ^ 2) + Real.log (fσ ^ 2)) := by
    filter_upwards [hae_ne] with z hz
    rw [Real.log_exp, add_sub_cancel_right]
    have hsq : (σ * z) ^ 2 = z ^ 2 * (s ^ 2 * fσ ^ 2) := by
      dsimp only [σ]
      ring
    rw [hsq, Real.log_mul (pow_ne_zero 2 hz) (mul_ne_zero (pow_ne_zero 2 hs) (pow_ne_zero 2 hfσ)),
      Real.log_mul (pow_ne_zero 2 hs) (pow_ne_zero 2 hfσ)]
  rw [integral_congr_ae hcongr,
    integral_add integrable_log_sq_gaussianReal (integrable_const _),
    integral_const, probReal_univ, one_smul, chiSqOneLogMoment_def, ← add_assoc]

end LogNormalCalibration

/-! ### 5. Bivariate sea-state law and directional projections on `EuclideanSpace ℝ (Fin 2)` -/

section SeaStateLaw

/-- Joint real-valued density of the bivariate sea-state vector $V = (P, H)$ on
`EuclideanSpace ℝ (Fin 2)` (`v 0 = P`, `v 1 = H`), where significant wave height $H$ follows the
three-parameter Weibull law with shape `k`, scale `lam`, and location `theta`, and wave period $P$
given $H = h$ follows a conditional log-normal law with log-mean `μ h` and log-variance
`(σ h) ^ 2`. -/
def seaStatePDFReal (k lam theta : ℝ) (μ σ : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  TauCeti.Probability.logNormalPDFReal (μ (v 1)) ⟨(σ (v 1)) ^ 2, sq_nonneg _⟩ (v 0) *
    shiftedWeibullPDFReal k lam theta (v 1)

/-- Defining equation for `seaStatePDFReal`. -/
theorem seaStatePDFReal_def (k lam theta : ℝ) (μ σ : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    seaStatePDFReal k lam theta μ σ v =
      TauCeti.Probability.logNormalPDFReal (μ (v 1)) ⟨(σ (v 1)) ^ 2, sq_nonneg _⟩ (v 0) *
        shiftedWeibullPDFReal k lam theta (v 1) := by
  rfl

/-- The bivariate sea-state density is everywhere nonnegative. -/
theorem seaStatePDFReal_nonneg (k lam theta : ℝ) (μ σ : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ seaStatePDFReal k lam theta μ σ v :=
  mul_nonneg (TauCeti.Probability.logNormalPDFReal_nonneg _ _ _)
    (shiftedWeibullPDFReal_nonneg k lam theta _)

/-- Joint measurability of `seaStatePDFReal` when the conditional parameter functions `μ` and `σ`
are measurable. -/
@[fun_prop]
theorem measurable_seaStatePDFReal (k lam theta : ℝ) {μ σ : ℝ → ℝ}
    (hμ : Measurable μ) (hσ : Measurable σ) :
    Measurable (seaStatePDFReal k lam theta μ σ) := by
  have hm0 : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
  have hm1 : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  have hln : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦
      TauCeti.Probability.logNormalPDFReal (μ (v 1)) ⟨(σ (v 1)) ^ 2, sq_nonneg _⟩ (v 0)) := by
    have heq : (fun v : EuclideanSpace ℝ (Fin 2) ↦
        TauCeti.Probability.logNormalPDFReal (μ (v 1)) ⟨(σ (v 1)) ^ 2, sq_nonneg _⟩ (v 0)) =
        fun v ↦ if v 0 ≤ 0 then 0 else
          (v 0 * Real.sqrt (2 * Real.pi * (σ (v 1)) ^ 2))⁻¹ *
            Real.exp (-(Real.log (v 0) - μ (v 1)) ^ 2 / (2 * (σ (v 1)) ^ 2)) := by
      funext v
      let vσ : ℝ≥0 := ⟨(σ (v 1)) ^ 2, sq_nonneg _⟩
      rcases le_or_gt (v 0) 0 with hv0 | hv0
      · rw [ite_eq_left hv0]
        exact TauCeti.Probability.logNormalPDFReal_of_nonpos hv0 (μ (v 1)) vσ
      · rw [ite_eq_right hv0.not_ge]
        exact TauCeti.Probability.logNormalPDFReal_of_pos hv0 (μ (v 1)) vσ
    rw [heq]
    exact Measurable.ite (measurableSet_le hm0 measurable_const) measurable_const (by fun_prop)
  exact hln.mul ((measurable_shiftedWeibullPDFReal k lam theta).comp hm1)

/-- Bivariate sea-state measure on `EuclideanSpace ℝ (Fin 2)`, defined as Lebesgue measure weighted
by `seaStatePDFReal`. -/
def seaStateMeasure (k lam theta : ℝ) (μ σ : ℝ → ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.withDensity (fun v ↦ ENNReal.ofReal (seaStatePDFReal k lam theta μ σ v))

/-- Defining equation for `seaStateMeasure`. -/
theorem seaStateMeasure_def (k lam theta : ℝ) (μ σ : ℝ → ℝ) :
    seaStateMeasure k lam theta μ σ =
      volume.withDensity (fun v ↦ ENNReal.ofReal (seaStatePDFReal k lam theta μ σ v)) := by
  rfl

/-- Conditional Markov kernel assigning to each significant wave height `h : ℝ` the conditional
log-normal wave-period law `logNormalMeasure (μ h) ⟨(σ h) ^ 2, sq_nonneg _⟩`. -/
def seaStateCondKernel {μ σ : ℝ → ℝ} (hμ : Measurable μ) (hσ : Measurable σ) : Kernel ℝ ℝ :=
  Kernel.mk (fun h ↦ TauCeti.Probability.logNormalMeasure (μ h) ⟨(σ h) ^ 2, sq_nonneg _⟩) <| by
    have hparam : Measurable (fun h : ℝ ↦ (μ h, (⟨(σ h) ^ 2, sq_nonneg _⟩ : ℝ≥0))) :=
      hμ.prodMk ((hσ.pow_const 2).subtype_mk)
    exact TauCeti.Probability.measurable_logNormalMeasure.comp hparam

@[simp, grind =]
theorem seaStateCondKernel_apply {μ σ : ℝ → ℝ} (hμ : Measurable μ) (hσ : Measurable σ) (h : ℝ) :
    seaStateCondKernel hμ hσ h =
      TauCeti.Probability.logNormalMeasure (μ h) ⟨(σ h) ^ 2, sq_nonneg _⟩ := by
  rfl

/-- `seaStateCondKernel` is a Markov kernel on `ℝ` (every fiber is a log-normal probability
measure, including at zero variance where it reduces to a Dirac mass). -/
instance instIsMarkovKernelSeaStateCondKernel {μ σ : ℝ → ℝ}
    (hμ : Measurable μ) (hσ : Measurable σ) :
    IsMarkovKernel (seaStateCondKernel hμ hσ) where
  isProbabilityMeasure h := by
    rw [seaStateCondKernel_apply]
    exact TauCeti.Probability.isProbabilityMeasure_logNormalMeasure (μ h)
      (⟨(σ h) ^ 2, sq_nonneg _⟩ : ℝ≥0)

/-- Coordinate embedding mapping a height-period pair `(h, p) : ℝ × ℝ` to the bivariate sea-state
vector `!₂[p, h] : EuclideanSpace ℝ (Fin 2)` with first coordinate `p` (wave period) and second
coordinate `h` (significant wave height). -/
def seaStatePairEquiv : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.prodComm).trans
    ((MeasurableEquiv.finTwoArrow.symm).trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

@[simp, grind =]
theorem seaStatePairEquiv_apply (hp : ℝ × ℝ) :
    seaStatePairEquiv hp = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![hp.2, hp.1] := by
  ext i
  fin_cases i <;> rfl

@[grind =]
theorem seaStatePairEquiv_apply_zero (hp : ℝ × ℝ) :
    seaStatePairEquiv hp 0 = hp.2 := by
  rfl

@[grind =]
theorem seaStatePairEquiv_apply_one (hp : ℝ × ℝ) :
    seaStatePairEquiv hp 1 = hp.1 := by
  rfl

@[simp, grind =]
theorem seaStatePairEquiv_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    seaStatePairEquiv.symm v = (v 1, v 0) := by
  rfl

private lemma measurePreserving_seaStatePairEquiv :
    MeasurePreserving seaStatePairEquiv (volume : Measure (ℝ × ℝ))
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  refine (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).trans ?_
  exact (volume_preserving_finTwoArrow ℝ).symm.trans (PiLp.volume_preserving_toLp (Fin 2))

/-- Equivalence between `seaStateMeasure` and the conditional composition-product (`compProd`)
construction: when `0 < k`, `0 < lam`, `μ` and `σ` are measurable, and `σ h ≠ 0` for all
`h > theta`, pushing `shiftedWeibullMeasure k lam theta ⊗ₘ seaStateCondKernel hμ hσ` forward along
`(h, p) ↦ !₂[p, h]` yields `seaStateMeasure k lam theta μ σ`. -/
theorem map_compProd_eq_seaStateMeasure {k lam theta : ℝ} {μ σ : ℝ → ℝ}
    (hk : 0 < k) (hlam : 0 < lam) (hμ : Measurable μ) (hσ : Measurable σ)
    (hσ_ne : ∀ h > theta, σ h ≠ 0) :
    ((shiftedWeibullMeasure k lam theta) ⊗ₘ seaStateCondKernel hμ hσ).map
        (fun hp : ℝ × ℝ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![hp.2, hp.1]) =
      seaStateMeasure k lam theta μ σ := by
  let _ : IsProbabilityMeasure (shiftedWeibullMeasure k lam theta) :=
    isProbabilityMeasure_shiftedWeibullMeasure hk hlam theta
  let g : ℝ → ℝ → ℝ≥0∞ := fun h p ↦
    ENNReal.ofReal (TauCeti.Probability.logNormalPDFReal (μ h) ⟨(σ h) ^ 2, sq_nonneg _⟩ p)
  have hg_uncurry : Measurable (Function.uncurry g) := by
    have heq : Function.uncurry g = fun hp : ℝ × ℝ ↦ ENNReal.ofReal
        (if hp.2 ≤ 0 then 0 else
          (hp.2 * Real.sqrt (2 * Real.pi * (σ hp.1) ^ 2))⁻¹ *
            Real.exp (-(Real.log hp.2 - μ hp.1) ^ 2 / (2 * (σ hp.1) ^ 2))) := by
      funext hp
      let vσ : ℝ≥0 := ⟨(σ hp.1) ^ 2, sq_nonneg _⟩
      dsimp only [Function.uncurry, g]
      congr 1
      rcases le_or_gt hp.2 0 with hp2 | hp2
      · rw [ite_eq_left hp2]
        exact TauCeti.Probability.logNormalPDFReal_of_nonpos hp2 (μ hp.1) vσ
      · rw [ite_eq_right hp2.not_ge]
        exact TauCeti.Probability.logNormalPDFReal_of_pos hp2 (μ hp.1) vσ
    rw [heq]
    exact (Measurable.ite (measurableSet_le measurable_snd measurable_const)
      measurable_const (by fun_prop)).ennreal_ofReal
  let η : Kernel ℝ ℝ := Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ)) g
  have _ : IsSFiniteKernel η :=
    Kernel.IsSFiniteKernel.withDensity (Kernel.const ℝ (volume : Measure ℝ))
      (fun _ _ ↦ ENNReal.ofReal_ne_top)
  have hker_ae : seaStateCondKernel hμ hσ =ᵐ[shiftedWeibullMeasure k lam theta] η := by
    filter_upwards [ae_gt_shiftedWeibullMeasure k lam theta] with h hh
    let vσ : ℝ≥0 := ⟨(σ h) ^ 2, sq_nonneg _⟩
    have hvσ_ne : vσ ≠ 0 := by
      intro hzero
      have hsq0 : (σ h) ^ 2 = 0 := congrArg NNReal.toReal hzero
      exact hσ_ne h hh (sq_eq_zero_iff.mp hsq0)
    rw [seaStateCondKernel_apply, Kernel.withDensity_apply _ hg_uncurry, Kernel.const_apply]
    change TauCeti.Probability.logNormalMeasure (μ h) vσ = volume.withDensity (g h)
    rw [TauCeti.Probability.logNormalMeasure_eq_withDensity (μ h) hvσ_ne]
    congr 1
    funext p
    exact TauCeti.Probability.logNormalPDF_eq_ofReal (μ h) vσ p
  have hcomp_eq :
      (shiftedWeibullMeasure k lam theta) ⊗ₘ seaStateCondKernel hμ hσ =
        (volume : Measure (ℝ × ℝ)).withDensity (fun hp ↦
          ENNReal.ofReal (shiftedWeibullPDFReal k lam theta hp.1) * g hp.1 hp.2) := by
    let fW : ℝ → ℝ≥0∞ := ENNReal.ofReal ∘ shiftedWeibullPDFReal k lam theta
    have hfW : Measurable fW := (measurable_shiftedWeibullPDFReal k lam theta).ennreal_ofReal
    rw [Measure.compProd_congr hker_ae, shiftedWeibullMeasure_eq_withDensity]
    change (volume.withDensity fW) ⊗ₘ η = _
    rw [Measure.withDensity_compProd_withDensity hfW hg_uncurry, Measure.compProd_const]
    rfl
  have hfun_eq : (fun hp : ℝ × ℝ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![hp.2, hp.1]) =
      ⇑seaStatePairEquiv :=
    funext fun hp ↦ (seaStatePairEquiv_apply hp).symm
  rw [hfun_eq, hcomp_eq, MeasurableEquiv.map_withDensity,
    measurePreserving_seaStatePairEquiv.map_eq, seaStateMeasure]
  congr 1
  funext v
  simp only [seaStatePairEquiv_symm_apply, g, seaStatePDFReal]
  rw [← ENNReal.ofReal_mul (shiftedWeibullPDFReal_nonneg k lam theta (v 1)), mul_comm]

/-- Under valid Weibull parameters (`0 < k`, `0 < lam`), measurable conditional parameter functions
`μ` and `σ`, and positive conditional scale (`∀ h > theta, σ h ≠ 0`), `seaStateMeasure` is a
probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isProbabilityMeasure_seaStateMeasure {k lam theta : ℝ} {μ σ : ℝ → ℝ}
    (hk : 0 < k) (hlam : 0 < lam) (hμ : Measurable μ) (hσ : Measurable σ)
    (hσ_ne : ∀ h > theta, σ h ≠ 0) :
    IsProbabilityMeasure (seaStateMeasure k lam theta μ σ) := by
  let _ : IsProbabilityMeasure (shiftedWeibullMeasure k lam theta) :=
    isProbabilityMeasure_shiftedWeibullMeasure hk hlam theta
  rw [← map_compProd_eq_seaStateMeasure hk hlam hμ hσ hσ_ne]
  infer_instance

/-- The second coordinate marginal `v ↦ v 1` (significant wave height $H_t$) of `seaStateMeasure`
equals `shiftedWeibullMeasure k lam theta`. -/
theorem map_snd_seaStateMeasure {k lam theta : ℝ} {μ σ : ℝ → ℝ}
    (hk : 0 < k) (hlam : 0 < lam) (hμ : Measurable μ) (hσ : Measurable σ)
    (hσ_ne : ∀ h > theta, σ h ≠ 0) :
    (seaStateMeasure k lam theta μ σ).map (fun v ↦ v 1) =
      shiftedWeibullMeasure k lam theta := by
  have hm1 : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  have hm_emb : Measurable (fun hp : ℝ × ℝ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![hp.2, hp.1]) := by
    have hfun_eq : (fun hp : ℝ × ℝ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![hp.2, hp.1]) =
        ⇑seaStatePairEquiv :=
      funext fun hp ↦ (seaStatePairEquiv_apply hp).symm
    rw [hfun_eq]
    exact seaStatePairEquiv.measurable
  rw [← map_compProd_eq_seaStateMeasure hk hlam hμ hσ hσ_ne,
    Measure.map_map hm1 hm_emb]
  have hcomp : (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ∘
      (fun hp : ℝ × ℝ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![hp.2, hp.1]) = Prod.fst :=
    funext fun _ ↦ rfl
  rw [hcomp]
  exact Measure.fst_compProd (shiftedWeibullMeasure k lam theta) (seaStateCondKernel hμ hσ)

/-! #### Open convex support quadrant -/

/-- Open quadrant $\{v \in \mathbb{R}^2 : v_0 > 0 \text{ and } v_1 > \theta\}$ on which the
bivariate sea-state density `seaStatePDFReal` is strictly positive. -/
def seaStateQuadrant (theta : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | 0 < v 0 ∧ theta < v 1}

/-- Defining equation for `seaStateQuadrant`. -/
theorem seaStateQuadrant_def (theta : ℝ) :
    seaStateQuadrant theta = {v | 0 < v 0 ∧ theta < v 1} := by
  rfl

@[simp, grind =]
theorem mem_seaStateQuadrant_iff {theta : ℝ} {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ seaStateQuadrant theta ↔ 0 < v 0 ∧ theta < v 1 := by
  rfl

/-- `seaStateQuadrant theta` is an open subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_seaStateQuadrant (theta : ℝ) : IsOpen (seaStateQuadrant theta) := by
  rw [seaStateQuadrant]
  exact (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)

/-- `seaStateQuadrant theta` is convex over `ℝ`. -/
theorem convex_seaStateQuadrant (theta : ℝ) : Convex ℝ (seaStateQuadrant theta) := by
  intro x hx y hy a b ha hb hab
  rw [mem_seaStateQuadrant_iff] at hx hy ⊢
  constructor
  · have hx0 : 0 ≤ a * x 0 := mul_nonneg ha hx.1.le
    have hy0 : 0 ≤ b * y 0 := mul_nonneg hb hy.1.le
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab
      subst hab
      simpa using hy.1
    · have hax : 0 < a * x 0 := mul_pos ha_pos hx.1
      change 0 < a * x 0 + b * y 0
      linarith
  · change theta < a * x 1 + b * y 1
    have htheta : theta = a * theta + b * theta := by
      rw [← add_mul, hab, one_mul]
    rw [htheta]
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab
      subst hab
      simpa using hy.2
    · have hax : a * theta < a * x 1 := mul_lt_mul_of_pos_left hx.2 ha_pos
      have hby : b * theta ≤ b * y 1 := mul_le_mul_of_nonneg_left hy.2.le hb
      linarith

/-- `seaStateQuadrant theta` is nonempty for every location `theta`. -/
theorem nonempty_seaStateQuadrant (theta : ℝ) : (seaStateQuadrant theta).Nonempty := by
  refine ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, theta + 1], ?_⟩
  rw [mem_seaStateQuadrant_iff]
  exact ⟨zero_lt_one, lt_add_one theta⟩

/-- On `seaStateQuadrant theta`, `seaStatePDFReal` is strictly positive whenever `0 < k`,
`0 < lam`, and `σ h ≠ 0` for `h > theta`. -/
theorem seaStatePDFReal_pos_of_mem_seaStateQuadrant {k lam theta : ℝ} {μ σ : ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin 2)} (hk : 0 < k) (hlam : 0 < lam) (hσ_ne : ∀ h > theta, σ h ≠ 0)
    (hv : v ∈ seaStateQuadrant theta) :
    0 < seaStatePDFReal k lam theta μ σ v := by
  rw [mem_seaStateQuadrant_iff] at hv
  let vσ : ℝ≥0 := ⟨(σ (v 1)) ^ 2, sq_nonneg _⟩
  have hvσ_ne : vσ ≠ 0 := by
    intro hzero
    have hsq0 : (σ (v 1)) ^ 2 = 0 := congrArg NNReal.toReal hzero
    exact hσ_ne (v 1) hv.2 (sq_eq_zero_iff.mp hsq0)
  rw [seaStatePDFReal]
  exact mul_pos (TauCeti.Probability.logNormalPDFReal_pos (μ (v 1)) hvσ_ne hv.1)
    (shiftedWeibullPDFReal_pos hk hlam hv.2)

/-- Outside `seaStateQuadrant theta`, `seaStatePDFReal` vanishes identically. -/
theorem seaStatePDFReal_eq_zero_of_notMem_seaStateQuadrant {k lam theta : ℝ} {μ σ : ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∉ seaStateQuadrant theta) :
    seaStatePDFReal k lam theta μ σ v = 0 := by
  rw [mem_seaStateQuadrant_iff, not_and_or, not_lt, not_lt] at hv
  rw [seaStatePDFReal]
  rcases hv with hv0 | hv1
  · let vσ : ℝ≥0 := ⟨(σ (v 1)) ^ 2, sq_nonneg _⟩
    change TauCeti.Probability.logNormalPDFReal (μ (v 1)) vσ (v 0) *
      shiftedWeibullPDFReal k lam theta (v 1) = 0
    rw [TauCeti.Probability.logNormalPDFReal_of_nonpos hv0, zero_mul]
  · rw [shiftedWeibullPDFReal_of_le hv1, mul_zero]

/-- Exact characterization of positivity of `seaStatePDFReal`: under valid Weibull parameters and
nonvanishing conditional scale above `theta`, `0 < seaStatePDFReal k lam theta μ σ v` holds if and
only if `v ∈ seaStateQuadrant theta`. -/
@[simp, grind =]
theorem seaStatePDFReal_pos_iff {k lam theta : ℝ} {μ σ : ℝ → ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (hk : 0 < k) (hlam : 0 < lam) (hσ_ne : ∀ h > theta, σ h ≠ 0) :
    0 < seaStatePDFReal k lam theta μ σ v ↔ v ∈ seaStateQuadrant theta := by
  refine ⟨fun hpos ↦ ?_, seaStatePDFReal_pos_of_mem_seaStateQuadrant hk hlam hσ_ne⟩
  by_contra hv
  rw [seaStatePDFReal_eq_zero_of_notMem_seaStateQuadrant hv] at hpos
  exact lt_irrefl 0 hpos

/-! #### Directional projection density and connected support -/

/-- Counterclockwise $90^\circ$ rotation `!₂[-u 1, u 0]` on `EuclideanSpace ℝ (Fin 2)`, orthogonal
to `u` and of equal Euclidean norm. -/
def perpVec (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-u 1, u 0]

/-- Defining equation for `perpVec`. -/
theorem perpVec_def (u : EuclideanSpace ℝ (Fin 2)) :
    perpVec u = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-u 1, u 0] := by
  rfl

@[simp, grind =]
theorem perpVec_apply_zero (u : EuclideanSpace ℝ (Fin 2)) : perpVec u 0 = -u 1 := by
  rfl

@[simp, grind =]
theorem perpVec_apply_one (u : EuclideanSpace ℝ (Fin 2)) : perpVec u 1 = u 0 := by
  rfl

@[simp, grind =]
theorem inner_self_perpVec (u : EuclideanSpace ℝ (Fin 2)) : ⟪u, perpVec u⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [perpVec_apply_zero, perpVec_apply_one, RCLike.inner_apply, conj_trivial]
  ring

@[simp, grind =]
theorem inner_perpVec_self (u : EuclideanSpace ℝ (Fin 2)) : ⟪perpVec u, u⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_self_perpVec]

@[simp, grind =]
theorem norm_perpVec (u : EuclideanSpace ℝ (Fin 2)) : ‖perpVec u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [perpVec_apply_zero, perpVec_apply_one]
  ring

/-- Orthogonal coordinate equivalence `(b, s) ↦ b • u + s • perpVec u` between
`EuclideanSpace ℝ (Fin 2)` and the rotated frame spanned by a unit vector `u` and `perpVec u`. -/
private def orthoFrameEquiv {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ Metric.sphere 0 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := x 0 • u + x 1 • perpVec u
  map_add' x y := by
    simp only [PiLp.add_apply, add_smul]
    abel
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]
  invFun v := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![⟪v, u⟫_ℝ, ⟪v, perpVec u⟫_ℝ]
  left_inv x := by
    have hu_norm : ‖u‖ = 1 := by simpa using hu
    have hu_inner : ⟪u, u⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    have hp_inner : ⟪perpVec u, perpVec u⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_perpVec, hu_norm, one_pow]
    ext i
    fin_cases i
    · change ⟪x 0 • u + x 1 • perpVec u, u⟫_ℝ = x 0
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        hu_inner, inner_perpVec_self]
      ring
    · change ⟪x 0 • u + x 1 • perpVec u, perpVec u⟫_ℝ = x 1
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_self_perpVec, hp_inner]
      ring
  right_inv v := by
    have hu1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have hu_norm : ‖u‖ = 1 := by simpa using hu
      have hsq : ‖u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq
      exact hsq
    ext i
    fin_cases i
    · change ⟪v, u⟫_ℝ * u 0 + ⟪v, perpVec u⟫_ℝ * (-u 1) = v 0
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, perpVec_apply_zero, perpVec_apply_one]
      linear_combination v 0 * hu1
    · change ⟪v, u⟫_ℝ * u 1 + ⟪v, perpVec u⟫_ℝ * u 0 = v 1
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, perpVec_apply_zero, perpVec_apply_one]
      linear_combination v 1 * hu1
  norm_map' x := by
    change ‖x 0 • u + x 1 • perpVec u‖ = ‖x‖
    have hu_norm : ‖u‖ = 1 := by simpa using hu
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      @norm_add_sq_real (EuclideanSpace ℝ (Fin 2)),
      norm_smul, norm_smul, hu_norm, norm_perpVec, hu_norm,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one,
      sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, inner_self_perpVec,
      mul_zero, mul_zero, mul_zero, add_zero,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Measurable equivalence `(b, s) ↦ b • u + s • perpVec u` from `ℝ × ℝ` onto
`EuclideanSpace ℝ (Fin 2)` for a unit vector `u`. -/
private def orthoProdEquiv {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ Metric.sphere 0 1) :
    (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.finTwoArrow.symm).trans
    ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).trans (orthoFrameEquiv hu).toHomeomorph.toMeasurableEquiv)

private lemma orthoProdEquiv_apply {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ Metric.sphere 0 1)
    (bs : ℝ × ℝ) :
    orthoProdEquiv hu bs = bs.1 • u + bs.2 • perpVec u := by
  rfl

private lemma orthoProdEquiv_symm_fst {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ Metric.sphere 0 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ((orthoProdEquiv hu).symm v).1 = ⟪v, u⟫_ℝ := by
  rfl

private lemma orthoProdEquiv_symm_snd {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ Metric.sphere 0 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ((orthoProdEquiv hu).symm v).2 = ⟪v, perpVec u⟫_ℝ := by
  rfl

private lemma measurePreserving_orthoProdEquiv {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ Metric.sphere 0 1) :
    MeasurePreserving (orthoProdEquiv hu) (volume : Measure (ℝ × ℝ))
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  refine (volume_preserving_finTwoArrow ℝ).symm.trans ?_
  exact (PiLp.volume_preserving_toLp (Fin 2)).trans (orthoFrameEquiv hu).measurePreserving

/-- Extended-real orthogonal line integral of `seaStatePDFReal` along
`s ↦ b • u + s • perpVec u`. -/
def seaStateProjPDF (k lam theta : ℝ) (μ σ : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) (b : ℝ) : ℝ≥0∞ :=
  ∫⁻ s : ℝ, ENNReal.ofReal (seaStatePDFReal k lam theta μ σ (b • u + s • perpVec u))

/-- Defining equation for `seaStateProjPDF`. -/
theorem seaStateProjPDF_def (k lam theta : ℝ) (μ σ : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) (b : ℝ) :
    seaStateProjPDF k lam theta μ σ u b =
      ∫⁻ s : ℝ, ENNReal.ofReal (seaStatePDFReal k lam theta μ σ (b • u + s • perpVec u)) := by
  rfl

/-- Measurability of the extended-real orthogonal slice density `seaStateProjPDF`. -/
@[fun_prop]
theorem measurable_seaStateProjPDF (k lam theta : ℝ) {μ σ : ℝ → ℝ}
    (hμ : Measurable μ) (hσ : Measurable σ) (u : EuclideanSpace ℝ (Fin 2)) :
    Measurable (seaStateProjPDF k lam theta μ σ u) := by
  have hjoint : Measurable (fun bs : ℝ × ℝ ↦
      ENNReal.ofReal (seaStatePDFReal k lam theta μ σ (bs.1 • u + bs.2 • perpVec u))) := by
    have hlin : Continuous (fun bs : ℝ × ℝ ↦ bs.1 • u + bs.2 • perpVec u) :=
      (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
    exact ((measurable_seaStatePDFReal k lam theta hμ hσ).comp hlin.measurable).ennreal_ofReal
  exact hjoint.lintegral_prod_right'

/-- Real-valued Lebesgue density of the directional projection `v ↦ ⟪v, u⟫_ℝ` of `seaStateMeasure`
along a unit direction `u : EuclideanSpace ℝ (Fin 2)`, defined by evaluating the orthogonal line
integral `seaStateProjPDF k lam theta μ σ u b` in `ℝ` (sending the Lebesgue-null singular value `⊤`,
should an arbitrary measurable `σ` approach `0` precipitously along a single line, to `1` so that
strict positivity faithfully tracks positive slice mass at every `b : ℝ`). -/
def seaStateProjPDFReal (k lam theta : ℝ) (μ σ : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) (b : ℝ) : ℝ :=
  if seaStateProjPDF k lam theta μ σ u b = ⊤ then 1
  else (seaStateProjPDF k lam theta μ σ u b).toReal

/-- Defining equation for `seaStateProjPDFReal`. -/
theorem seaStateProjPDFReal_def (k lam theta : ℝ) (μ σ : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) (b : ℝ) :
    seaStateProjPDFReal k lam theta μ σ u b =
      if seaStateProjPDF k lam theta μ σ u b = ⊤ then 1
      else (seaStateProjPDF k lam theta μ σ u b).toReal := by
  rfl

/-- Whenever the orthogonal line integral `seaStateProjPDF` is finite (which holds at Lebesgue-a.e.
`b : ℝ`), `seaStateProjPDFReal` equals `(seaStateProjPDF k lam theta μ σ u b).toReal`. -/
theorem seaStateProjPDFReal_of_ne_top {k lam theta : ℝ} {μ σ : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin 2)} {b : ℝ} (hb : seaStateProjPDF k lam theta μ σ u b ≠ ⊤) :
    seaStateProjPDFReal k lam theta μ σ u b =
      (∫⁻ s : ℝ,
        ENNReal.ofReal (seaStatePDFReal k lam theta μ σ (b • u + s • perpVec u))).toReal := by
  rw [seaStateProjPDFReal, ite_eq_right hb, seaStateProjPDF]

/-- `seaStateProjPDFReal` is everywhere nonnegative. -/
theorem seaStateProjPDFReal_nonneg (k lam theta : ℝ) (μ σ : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) (b : ℝ) :
    0 ≤ seaStateProjPDFReal k lam theta μ σ u b := by
  rw [seaStateProjPDFReal]
  split_ifs
  · exact zero_le_one
  · exact ENNReal.toReal_nonneg

/-- Measurability of the directional projection density `seaStateProjPDFReal`. -/
@[fun_prop]
theorem measurable_seaStateProjPDFReal (k lam theta : ℝ) {μ σ : ℝ → ℝ}
    (hμ : Measurable μ) (hσ : Measurable σ) (u : EuclideanSpace ℝ (Fin 2)) :
    Measurable (seaStateProjPDFReal k lam theta μ σ u) := by
  have hm := measurable_seaStateProjPDF k lam theta hμ hσ u
  rw [funext (seaStateProjPDFReal_def k lam theta μ σ u)]
  exact Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_const hm.ennreal_toReal

/-- Pushing an arbitrary weighted Lebesgue measure on `EuclideanSpace ℝ (Fin 2)` forward along
`v ↦ ⟪v, u⟫_ℝ` for a unit vector `u` yields Lebesgue measure on `ℝ` weighted by the orthogonal
slice Lebesgue integral. -/
private lemma map_inner_withDensity_eq {F : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞}
    (hF : Measurable F) {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ Metric.sphere 0 1) :
    ((volume : Measure (EuclideanSpace ℝ (Fin 2))).withDensity F).map (fun v ↦ ⟪v, u⟫_ℝ) =
      (volume : Measure ℝ).withDensity (fun b ↦ ∫⁻ s : ℝ, F (b • u + s • perpVec u)) := by
  let e := orthoProdEquiv hu
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 2))) = (volume : Measure (ℝ × ℝ)).map e :=
    (measurePreserving_orthoProdEquiv hu).map_eq.symm
  have hpull : ((volume : Measure (ℝ × ℝ)).withDensity (F ∘ e)).map e =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).withDensity F := by
    rw [MeasurableEquiv.map_withDensity, ← hvol]
    congr 1
    funext v
    simp [Function.comp_apply]
  have hm_inner : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, u⟫_ℝ) :=
    (continuous_id.inner continuous_const).measurable
  rw [← hpull, Measure.map_map hm_inner e.measurable]
  have hcomp : (fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, u⟫_ℝ) ∘ e = Prod.fst := by
    funext bs
    have hsymm : e.symm (e bs) = bs := e.symm_apply_apply bs
    have hfst := congrArg Prod.fst hsymm
    rw [orthoProdEquiv_symm_fst hu (e bs)] at hfst
    exact hfst
  rw [hcomp]
  ext A hA
  rw [Measure.map_apply measurable_fst hA, withDensity_apply _ (measurable_fst hA),
    withDensity_apply _ hA, ← lintegral_indicator (measurable_fst hA),
    ← lintegral_indicator hA]
  have hind_meas : Measurable ((Prod.fst ⁻¹' A).indicator (F ∘ e)) :=
    (hF.comp e.measurable).indicator (measurable_fst hA)
  change ∫⁻ bs : ℝ × ℝ, (Prod.fst ⁻¹' A).indicator (F ∘ e) bs ∂(volume.prod volume) = _
  rw [lintegral_prod _ hind_meas.aemeasurable]
  refine lintegral_congr fun b ↦ ?_
  by_cases hb : b ∈ A
  · rw [indicator_of_mem hb]
    refine lintegral_congr fun s ↦ ?_
    have hbs : (b, s) ∈ Prod.fst ⁻¹' A := hb
    rw [indicator_of_mem hbs]
    rfl
  · rw [indicator_of_notMem hb]
    have hzero : ∀ s : ℝ, (Prod.fst ⁻¹' A).indicator (F ∘ e) (b, s) = 0 := fun s ↦ by
      have hbs : (b, s) ∉ Prod.fst ⁻¹' A := hb
      exact indicator_of_notMem hbs (F ∘ e)
    simp [hzero]

private lemma ae_seaStateProjPDF_lt_top {k lam theta : ℝ} {μ σ : ℝ → ℝ}
    (hk : 0 < k) (hlam : 0 < lam) (hμ : Measurable μ) (hσ : Measurable σ)
    (hσ_ne : ∀ h > theta, σ h ≠ 0) {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ Metric.sphere 0 1) :
    ∀ᵐ b ∂(volume : Measure ℝ), seaStateProjPDF k lam theta μ σ u b < ⊤ := by
  let F : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    fun v ↦ ENNReal.ofReal (seaStatePDFReal k lam theta μ σ v)
  have hF : Measurable F := (measurable_seaStatePDFReal k lam theta hμ hσ).ennreal_ofReal
  let _ : IsProbabilityMeasure (seaStateMeasure k lam theta μ σ) :=
    isProbabilityMeasure_seaStateMeasure hk hlam hμ hσ hσ_ne
  have hfin : ((seaStateMeasure k lam theta μ σ).map (fun v ↦ ⟪v, u⟫_ℝ)) univ < ⊤ :=
    measure_lt_top _ univ
  rw [seaStateMeasure, map_inner_withDensity_eq hF hu,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hfin
  exact ae_lt_top (measurable_seaStateProjPDF k lam theta hμ hσ u) hfin.ne

/-- For every unit direction `u ∈ S¹`, the directional projection `v ↦ ⟪v, u⟫_ℝ` of
`seaStateMeasure k lam theta μ σ` is absolutely continuous with respect to Lebesgue measure on `ℝ`
with density `seaStateProjPDFReal k lam theta μ σ u`. -/
theorem map_inner_seaStateMeasure_eq_withDensity {k lam theta : ℝ} {μ σ : ℝ → ℝ}
    (hk : 0 < k) (hlam : 0 < lam) (hμ : Measurable μ) (hσ : Measurable σ)
    (hσ_ne : ∀ h > theta, σ h ≠ 0) {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ Metric.sphere 0 1) :
    (seaStateMeasure k lam theta μ σ).map (fun v ↦ ⟪v, u⟫_ℝ) =
      (volume : Measure ℝ).withDensity
        (ENNReal.ofReal ∘ seaStateProjPDFReal k lam theta μ σ u) := by
  let F : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    fun v ↦ ENNReal.ofReal (seaStatePDFReal k lam theta μ σ v)
  have hF : Measurable F := (measurable_seaStatePDFReal k lam theta hμ hσ).ennreal_ofReal
  rw [seaStateMeasure, map_inner_withDensity_eq hF hu]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_seaStateProjPDF_lt_top hk hlam hμ hσ hσ_ne hu] with b hb
  rw [Function.comp_apply, seaStateProjPDFReal_of_ne_top hb.ne]
  exact (ENNReal.ofReal_toReal hb.ne).symm

/-- Exact characterization of strict positivity of the directional projection density
`seaStateProjPDFReal` for every unit direction `u ∈ S¹` and every threshold `b : ℝ`:
`0 < seaStateProjPDFReal k lam theta μ σ u b` holds if and only if `b` belongs to the projected open
quadrant `(fun v ↦ ⟪v, u⟫_ℝ) '' seaStateQuadrant theta`. -/
theorem seaStateProjPDFReal_pos_iff {k lam theta : ℝ} {μ σ : ℝ → ℝ}
    (hk : 0 < k) (hlam : 0 < lam) (hμ : Measurable μ) (hσ : Measurable σ)
    (hσ_ne : ∀ h > theta, σ h ≠ 0) {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ Metric.sphere 0 1)
    (b : ℝ) :
    0 < seaStateProjPDFReal k lam theta μ σ u b ↔
      b ∈ (fun v ↦ ⟪v, u⟫_ℝ) '' seaStateQuadrant theta := by
  have hpos_equiv :
      0 < seaStateProjPDFReal k lam theta μ σ u b ↔
        0 < seaStateProjPDF k lam theta μ σ u b := by
    rw [seaStateProjPDFReal]
    split_ifs with htop
    · rw [htop]
      exact ⟨fun _ ↦ ENNReal.zero_lt_top, fun _ ↦ zero_lt_one⟩
    · rw [ENNReal.toReal_pos_iff, lt_top_iff_ne_top]
      exact and_iff_left htop
  rw [hpos_equiv, seaStateProjPDF]
  have hslice_meas : Measurable (fun s : ℝ ↦
      ENNReal.ofReal (seaStatePDFReal k lam theta μ σ (b • u + s • perpVec u))) := by
    have hcont : Continuous (fun s : ℝ ↦ b • u + s • perpVec u) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact ((measurable_seaStatePDFReal k lam theta hμ hσ).comp hcont.measurable).ennreal_ofReal
  rw [lintegral_pos_iff_support hslice_meas]
  have hsupp : Function.support (fun s : ℝ ↦
      ENNReal.ofReal (seaStatePDFReal k lam theta μ σ (b • u + s • perpVec u))) =
      {s : ℝ | b • u + s • perpVec u ∈ seaStateQuadrant theta} := by
    ext s
    rw [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le,
      seaStatePDFReal_pos_iff hk hlam hσ_ne]
    rfl
  rw [hsupp]
  constructor
  · intro hmeas
    obtain ⟨s, hs⟩ := nonempty_of_measure_ne_zero hmeas.ne'
    refine ⟨b • u + s • perpVec u, hs, ?_⟩
    have hu_norm : ‖u‖ = 1 := by simpa using hu
    have hu_inner : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    change ⟪b • u + s • perpVec u, u⟫_ℝ = b
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hu_inner, inner_perpVec_self]
    ring
  · rintro ⟨v, hv, rfl⟩
    let s₀ : ℝ := ⟪v, perpVec u⟫_ℝ
    have hv_decomp : ⟪v, u⟫_ℝ • u + s₀ • perpVec u = v := (orthoFrameEquiv hu).right_inv v
    have hopen : IsOpen {s : ℝ | ⟪v, u⟫_ℝ • u + s • perpVec u ∈ seaStateQuadrant theta} :=
      (isOpen_seaStateQuadrant theta).preimage
        (continuous_const.add (continuous_id.smul continuous_const))
    have hs₀_mem : s₀ ∈ {s : ℝ | ⟪v, u⟫_ℝ • u + s • perpVec u ∈ seaStateQuadrant theta} := by
      change ⟪v, u⟫_ℝ • u + s₀ • perpVec u ∈ seaStateQuadrant theta
      rwa [hv_decomp]
    exact hopen.measure_pos volume ⟨s₀, hs₀_mem⟩

/-- The directional projection image `(fun v ↦ ⟪v, u⟫_ℝ) '' seaStateQuadrant theta` of the open
sea-state quadrant is a connected subset of `ℝ` (hence an interval), formalizing the
connected-support remark of Section 7.3 (`arXiv:2305.09239`, lines 1127–1130). -/
theorem isConnected_image_inner_seaStateQuadrant (theta : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    IsConnected ((fun v ↦ ⟪v, u⟫_ℝ) '' seaStateQuadrant theta) :=
  ((convex_seaStateQuadrant theta).isConnected (nonempty_seaStateQuadrant theta)).image _
    (continuous_id.inner continuous_const).continuousOn

end SeaStateLaw

end Papers.arxiv_2305_09239

end
