module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aojun Li, Keying Ye, Min Wang, "Objective
   Bayesian analysis for the generalized exponential distribution", arXiv:2309.13432 (v1),
   https://arxiv.org/abs/2309.13432. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Density

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Generalized Exponential Distribution and Objective Bayesian Posterior Kernels

This module formalizes the two-parameter generalized exponential distribution, the independence
Jeffreys and structured vague priors, and the joint, conditional, and marginal posterior density
kernels from Aojun Li, Keying Ye, and Min Wang, *Objective Bayesian analysis for the generalized
exponential distribution* (`arXiv:2309.13432v1`).

## Main declarations

- `Papers.arxiv_2309_13432.geCDF`, `Papers.arxiv_2309_13432.gePDFReal`,
  `Papers.arxiv_2309_13432.gePDF`, `Papers.arxiv_2309_13432.geMeasure`:
  cumulative distribution function, real and `ℝ≥0∞`-valued probability density functions, and
  probability measure of the two-parameter generalized exponential distribution
  $\mathrm{GE}(\alpha, \lambda)$.
- `Papers.arxiv_2309_13432.hasDerivAt_geCDF`,
  `Papers.arxiv_2309_13432.integrableOn_gePDFReal_Ioi`,
  `Papers.arxiv_2309_13432.integral_gePDFReal_Ioi`,
  `Papers.arxiv_2309_13432.integral_gePDFReal_Ioc`,
  `Papers.arxiv_2309_13432.lintegral_gePDF_eq_one`,
  `Papers.arxiv_2309_13432.isProbabilityMeasure_geMeasure`,
  `Papers.arxiv_2309_13432.hasPDF_geMeasure`,
  `Papers.arxiv_2309_13432.cdf_geMeasure_eq`,
  `Papers.arxiv_2309_13432.geMeasure_one_eq_expMeasure`:
  fundamental calculus, normalization, density, and CDF characterization of
  $\mathrm{GE}(\alpha, \lambda)$, plus specialization at $\alpha = 1$ to
  `ProbabilityTheory.expMeasure` / `ProbabilityTheory.exponentialPDFReal`.
- `Papers.arxiv_2309_13432.indepJeffreysPrior`, `Papers.arxiv_2309_13432.vaguePrior`:
  independence Jeffreys prior $\pi_{IJ}(\alpha, \lambda) = (\alpha\lambda)^{-1}$ and structured
  vague prior family $\pi_p(\alpha, \lambda) = \alpha^{-a}\lambda^{-b}$.
- `Papers.arxiv_2309_13432.geLikelihood`, `Papers.arxiv_2309_13432.jointPosterior`,
  `Papers.arxiv_2309_13432.posteriorAlphaRate`, `Papers.arxiv_2309_13432.marginalPosterior`:
  sample likelihood, unnormalized joint posterior kernel $\pi(\alpha, \lambda \mid \bm{X})$,
  conditional rate parameter $-\sum_{i=1}^n \ln(1 - e^{-\lambda x_i})$, and marginal posterior
  kernel $\pi(\lambda \mid \bm{X})$.
- `Papers.arxiv_2309_13432.jointPosterior_eq_marginalPosterior_mul_gammaPDFReal`,
  `Papers.arxiv_2309_13432.integral_jointPosterior_alpha`,
  `Papers.arxiv_2309_13432.condPosteriorAlpha_eq_gammaPDFReal`:
  exact factorization showing that the conditional posterior distribution of $\alpha$ given
  $\lambda$ and $\bm{X}$ is $\mathrm{Gamma}(n - a + 1, -\sum_{i=1}^n \ln(1 - e^{-\lambda x_i}))$
  and that integrating $\pi(\alpha, \lambda \mid \bm{X})$ over $\alpha \in (0, \infty)$ yields
  $\pi(\lambda \mid \bm{X})$.

## Source correspondence

- `Version_1.tex` (`arXiv:2309.13432v1`):
  - Eq. (1): `geCDF`, `geCDF_def`, `geCDF_of_pos`, `geCDF_of_nonpos`, `geCDF_pos`,
    `geCDF_nonneg`, `geCDF_le_one`, `tendsto_geCDF_atTop`, `cdf_geMeasure_eq`.
  - Eq. (2): `gePDFReal`, `gePDFReal_def`, `gePDFReal_of_pos`, `gePDFReal_of_nonpos`,
    `gePDFReal_pos`, `gePDFReal_nonneg`, `gePDFReal_one_eq_exponentialPDFReal`,
    `gePDFReal_one_ae_eq_exponentialPDFReal`, `hasDerivAt_geCDF`, `gePDF`, `geMeasure`,
    `integrableOn_gePDFReal_Ioi`, `integral_gePDFReal_Ioi`, `integral_gePDFReal_Ioc`,
    `lintegral_gePDF_eq_one`, `isProbabilityMeasure_geMeasure`, `hasPDF_geMeasure`,
    `pdf_geMeasure_ae_eq`, `geMeasure_one_eq_expMeasure`.
  - Eq. (3): `indepJeffreysPrior`, `indepJeffreysPrior_def`, `indepJeffreysPrior_eq_mul`.
  - Eq. (4): `vaguePrior`, `vaguePrior_def`, `vaguePrior_one_one`.
  - Eq. (5): `geLikelihood`, `jointPosterior`, `jointPosterior_def`,
    `jointPosterior_pos`, `geLikelihood_mul_vaguePrior_eq_jointPosterior`.
  - Eqs. (6) and (7): `posteriorAlphaRate`,
    `posteriorAlphaRate_pos`, `marginalPosterior`, `marginalPosterior_pos`,
    `jointPosterior_eq_marginalPosterior_mul_gammaPDFReal`, `integrableOn_jointPosterior_alpha`,
    `integral_jointPosterior_alpha`, `condPosteriorAlpha_eq_gammaPDFReal`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_13432

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Section 1: Generalized exponential distribution (CDF, PDF, and probability measure) -/

/-- Cumulative distribution function of the two-parameter generalized exponential distribution
$\mathrm{GE}(\alpha, \lambda)$: $F(x; \alpha, \lambda) = (1 - e^{-\lambda x})^\alpha$ for $x > 0$
and $0$ for $x \le 0$. -/
def geCDF (α lam x : ℝ) : ℝ :=
  if 0 < x then (1 - exp (-lam * x)) ^ α else 0

theorem geCDF_def (α lam x : ℝ) :
    geCDF α lam x = if 0 < x then (1 - exp (-lam * x)) ^ α else 0 := (rfl)

@[simp, grind =]
theorem geCDF_of_pos {α lam x : ℝ} (hx : 0 < x) :
    geCDF α lam x = (1 - exp (-lam * x)) ^ α := by
  simp [geCDF_def, hx]

@[simp, grind =]
theorem geCDF_of_nonpos {α lam x : ℝ} (hx : x ≤ 0) :
    geCDF α lam x = 0 := by
  simp [geCDF_def, not_lt.mpr hx]

/-- On $[0, \infty)$, `geCDF α lam x` agrees with $(1 - e^{-\lambda x})^\alpha$ when $\alpha > 0$.
-/
theorem geCDF_of_nonneg {α lam x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    geCDF α lam x = (1 - exp (-lam * x)) ^ α := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [zero_rpow hα.ne']
  · exact geCDF_of_pos hx_pos

/-- For $\lambda > 0$ and $x > 0$, $0 < 1 - e^{-\lambda x}$. -/
theorem one_sub_exp_neg_mul_pos {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) :
    0 < 1 - exp (-lam * x) := by
  have hneg : -lam * x < 0 := by nlinarith
  exact sub_pos.mpr (exp_lt_one_iff.mpr hneg)

/-- For all $\lambda, x \in \mathbb{R}$, $1 - e^{-\lambda x} < 1$. -/
theorem one_sub_exp_neg_mul_lt_one (lam x : ℝ) :
    1 - exp (-lam * x) < 1 :=
  sub_lt_self 1 (exp_pos (-lam * x))

/-- The GE cumulative distribution function is strictly positive for $\lambda > 0$ and $x > 0$. -/
theorem geCDF_pos {α lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) :
    0 < geCDF α lam x := by
  rw [geCDF_of_pos hx]
  exact rpow_pos_of_pos (one_sub_exp_neg_mul_pos hlam hx) α

/-- The GE cumulative distribution function is nonnegative for all $x \in \mathbb{R}$ when
$\lambda > 0$. -/
theorem geCDF_nonneg {α lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    0 ≤ geCDF α lam x := by
  by_cases hx : 0 < x
  · exact (geCDF_pos hlam hx).le
  · rw [geCDF_of_nonpos (not_lt.mp hx)]

/-- For $\alpha > 0$ and $\lambda > 0$, $F(x; \alpha, \lambda) \le 1$ for all $x \in \mathbb{R}$. -/
theorem geCDF_le_one {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) (x : ℝ) :
    geCDF α lam x ≤ 1 := by
  by_cases hx : 0 < x
  · rw [geCDF_of_pos hx]
    exact rpow_le_one (one_sub_exp_neg_mul_pos hlam hx).le
      (one_sub_exp_neg_mul_lt_one lam x).le hα.le
  · rw [geCDF_of_nonpos (not_lt.mp hx)]
    exact zero_le_one

/-- For $\alpha > 0$, `geCDF α lam` is continuous on $[0, \infty)$. -/
theorem continuousOn_geCDF_Ici {α lam : ℝ} (hα : 0 < α) :
    ContinuousOn (geCDF α lam) (Ici 0) := by
  have h_cont : ContinuousOn (fun x : ℝ ↦ (1 - exp (-lam * x)) ^ α) (Ici 0) :=
    ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr hα.le
  exact h_cont.congr fun x hx ↦ geCDF_of_nonneg hα hx

/-- Probability density function of the two-parameter generalized exponential distribution
$\mathrm{GE}(\alpha, \lambda)$:
$f(x; \alpha, \lambda) = \alpha \lambda (1 - e^{-\lambda x})^{\alpha - 1} e^{-\lambda x}$ for
$x > 0$ and $0$ for $x \le 0$. -/
def gePDFReal (α lam x : ℝ) : ℝ :=
  if 0 < x then α * lam * (1 - exp (-lam * x)) ^ (α - 1) * exp (-lam * x) else 0

theorem gePDFReal_def (α lam x : ℝ) :
    gePDFReal α lam x =
      if 0 < x then α * lam * (1 - exp (-lam * x)) ^ (α - 1) * exp (-lam * x) else 0 := (rfl)

@[simp, grind =]
theorem gePDFReal_of_pos {α lam x : ℝ} (hx : 0 < x) :
    gePDFReal α lam x = α * lam * (1 - exp (-lam * x)) ^ (α - 1) * exp (-lam * x) := by
  simp [gePDFReal_def, hx]

@[simp, grind =]
theorem gePDFReal_of_nonpos {α lam x : ℝ} (hx : x ≤ 0) :
    gePDFReal α lam x = 0 := by
  simp [gePDFReal_def, not_lt.mpr hx]

/-- The GE probability density function is strictly positive for $\alpha > 0$, $\lambda > 0$,
and $x > 0$. -/
theorem gePDFReal_pos {α lam x : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hx : 0 < x) :
    0 < gePDFReal α lam x := by
  rw [gePDFReal_of_pos hx]
  have h1 : 0 < 1 - exp (-lam * x) := one_sub_exp_neg_mul_pos hlam hx
  positivity

/-- The GE probability density function is nonnegative on $\mathbb{R}$ for $\alpha > 0$ and
$\lambda > 0$. -/
theorem gePDFReal_nonneg {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) (x : ℝ) :
    0 ≤ gePDFReal α lam x := by
  by_cases hx : 0 < x
  · exact (gePDFReal_pos hα hlam hx).le
  · rw [gePDFReal_of_nonpos (not_lt.mp hx)]

/-- The GE probability density function is measurable. -/
@[fun_prop]
theorem measurable_gePDFReal (α lam : ℝ) : Measurable (gePDFReal α lam) := by
  unfold gePDFReal
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  fun_prop

/-- When $\alpha = 1$, the GE probability density function on $(0, \infty)$ reduces to the
exponential probability density function `ProbabilityTheory.exponentialPDFReal`. -/
theorem gePDFReal_one_eq_exponentialPDFReal {lam x : ℝ} (hx : 0 < x) :
    gePDFReal 1 lam x = exponentialPDFReal lam x := by
  rw [gePDFReal_of_pos hx, exponentialPDFReal, gammaPDFReal, ite_eq_left hx.le]
  simp [neg_mul]

/-- For $x > 0$ and $\lambda > 0$, the derivative of $F(x; \alpha, \lambda)$ with respect to $x$
is $f(x; \alpha, \lambda)$. -/
theorem hasDerivAt_geCDF {α lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) :
    HasDerivAt (geCDF α lam) (gePDFReal α lam x) x := by
  have h1 : 0 < 1 - exp (-lam * x) := one_sub_exp_neg_mul_pos hlam hx
  have h_inner : HasDerivAt (fun t : ℝ ↦ 1 - exp (-lam * t)) (lam * exp (-lam * x)) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -lam * t) (-lam) x := by
      simpa using (hasDerivAt_id x).const_mul (-lam)
    convert (hlin.exp.const_sub 1) using 1
    ring
  have h_rpow : HasDerivAt (fun t : ℝ ↦ (1 - exp (-lam * t)) ^ α) (gePDFReal α lam x) x := by
    rw [gePDFReal_of_pos hx]
    convert h_inner.rpow_const (Or.inl h1.ne') using 1
    ring
  refine h_rpow.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact geCDF_of_pos ht

/-- As $x \to \infty$, the GE cumulative distribution function $F(x; \alpha, \lambda)$ tends to $1$
for $\alpha > 0$ and $\lambda > 0$. -/
theorem tendsto_geCDF_atTop {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Tendsto (geCDF α lam) atTop (𝓝 1) := by
  have h_exp : Tendsto (fun x : ℝ ↦ exp (-lam * x)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_id)
  have h_one_sub : Tendsto (fun x : ℝ ↦ 1 - exp (-lam * x)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub h_exp
  have h_rpow : Tendsto (fun x : ℝ ↦ (1 - exp (-lam * x)) ^ α) atTop (𝓝 1) := by
    simpa using h_one_sub.rpow_const (Or.inr hα.le)
  refine h_rpow.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (geCDF_of_pos hx).symm

/-- For $\alpha > 0$ and $\lambda > 0$, `gePDFReal α lam` is integrable on $(0, \infty)$. -/
theorem integrableOn_gePDFReal_Ioi {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    IntegrableOn (gePDFReal α lam) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg
    ((continuousOn_geCDF_Ici hα) 0 self_mem_Ici)
    (fun _ hx ↦ hasDerivAt_geCDF hlam hx)
    (fun x _ ↦ gePDFReal_nonneg hα hlam x)
    (tendsto_geCDF_atTop hα hlam)

/-- For $\alpha > 0$ and $\lambda > 0$, the integral of `gePDFReal α lam` over $(0, \infty)$
equals $1$. -/
theorem integral_gePDFReal_Ioi {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    ∫ x in Ioi 0, gePDFReal α lam x = 1 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg
    ((continuousOn_geCDF_Ici hα) 0 self_mem_Ici)
    (fun _ hx ↦ hasDerivAt_geCDF hlam hx)
    (fun x _ ↦ gePDFReal_nonneg hα hlam x)
    (tendsto_geCDF_atTop hα hlam)
  simpa [geCDF_of_nonpos le_rfl] using h

/-- For $\alpha > 0$, $\lambda > 0$, and $x \ge 0$, `gePDFReal α lam` is integrable on $(0, x]$. -/
theorem integrableOn_gePDFReal_Ioc {α lam x : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    IntegrableOn (gePDFReal α lam) (Ioc 0 x) :=
  (integrableOn_gePDFReal_Ioi hα hlam).mono_set Ioc_subset_Ioi_self

/-- On any interval $(0, x]$ with $x \ge 0$, the integral of $f(t; \alpha, \lambda)$ equals
$(1 - e^{-\lambda x})^\alpha$. -/
theorem integral_gePDFReal_Ioc {α lam x : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hx : 0 ≤ x) :
    ∫ t in Ioc 0 x, gePDFReal α lam t = (1 - exp (-lam * x)) ^ α := by
  rw [← intervalIntegral.integral_of_le hx]
  have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
    ((continuousOn_geCDF_Ici hα).mono Icc_subset_Ici_self)
    (fun t ht ↦ hasDerivAt_geCDF hlam ht.1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr (integrableOn_gePDFReal_Ioc hα hlam))
  rw [h_ftc, geCDF_of_nonneg hα hx, geCDF_of_nonpos le_rfl, sub_zero]

/-- `ℝ≥0∞`-valued probability density function of $\mathrm{GE}(\alpha, \lambda)$. -/
def gePDF (α lam x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (gePDFReal α lam x)

/-- Definitional unfolding of `gePDF`. -/
theorem gePDF_def (α lam x : ℝ) :
    gePDF α lam x = ENNReal.ofReal (gePDFReal α lam x) := (rfl)

/-- Evaluation of `gePDF` on nonpositive arguments $x \le 0$. -/
@[simp, grind =]
theorem gePDF_of_nonpos {α lam x : ℝ} (hx : x ≤ 0) :
    gePDF α lam x = 0 := by
  simp [gePDF_def, gePDFReal_of_nonpos hx]

/-- Probability measure on $\mathbb{R}$ with density `gePDF α lam`. -/
def geMeasure (α lam : ℝ) : Measure ℝ :=
  volume.withDensity (gePDF α lam)

/-- Definitional unfolding of `geMeasure`. -/
theorem geMeasure_def (α lam : ℝ) :
    geMeasure α lam = volume.withDensity (gePDF α lam) := (rfl)

/-- The Lebesgue integral of `gePDF α lam` over $\mathbb{R}$ equals $1$ for $\alpha > 0$ and
$\lambda > 0$. -/
@[simp]
theorem lintegral_gePDF_eq_one {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    ∫⁻ x, gePDF α lam x = 1 := by
  have h_left : ∫⁻ x in Iic 0, gePDF α lam x = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Iic (fun x (hx : x ≤ 0) ↦ gePDF_of_nonpos hx),
      lintegral_zero]
  rw [← lintegral_add_compl _ measurableSet_Ioi, compl_Ioi, h_left, add_zero]
  change ∫⁻ x in Ioi 0, ENNReal.ofReal (gePDFReal α lam x) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_gePDFReal_Ioi hα hlam)
    (ae_of_all _ fun x ↦ gePDFReal_nonneg hα hlam x),
    integral_gePDFReal_Ioi hα hlam, ENNReal.ofReal_one]

/-- For $\alpha > 0$ and $\lambda > 0$, `geMeasure α lam` is a probability measure on
$\mathbb{R}$. -/
theorem isProbabilityMeasure_geMeasure {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    IsProbabilityMeasure (geMeasure α lam) where
  measure_univ := by simp [geMeasure_def, lintegral_gePDF_eq_one hα hlam]

/-- For $\alpha > 0$ and $\lambda > 0$, the cumulative distribution function `ProbabilityTheory.cdf`
of `geMeasure α lam` coincides with `geCDF α lam` everywhere on $\mathbb{R}$. -/
theorem cdf_geMeasure_eq {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) (x : ℝ) :
    cdf (geMeasure α lam) x = geCDF α lam x := by
  have : IsProbabilityMeasure (geMeasure α lam) := isProbabilityMeasure_geMeasure hα hlam
  rw [cdf_eq_real, geMeasure_def, measureReal_def, withDensity_apply _ measurableSet_Iic]
  by_cases hx : 0 < x
  · have h_split : Iic x = Iic 0 ∪ Ioc 0 x := (Iic_union_Ioc_eq_Iic hx.le).symm
    rw [h_split, lintegral_union measurableSet_Ioc (Iic_disjoint_Ioc le_rfl)]
    have h_neg : ∫⁻ t in Iic 0, gePDF α lam t = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Iic
        (fun t (ht : t ≤ 0) ↦ gePDF_of_nonpos ht), lintegral_zero]
    rw [h_neg, zero_add, geCDF_of_pos hx, ← integral_gePDFReal_Ioc hα hlam hx.le]
    symm
    exact integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun t ↦ gePDFReal_nonneg hα hlam t)
      (measurable_gePDFReal α lam).aestronglyMeasurable
  · have hx_le : x ≤ 0 := not_lt.mp hx
    rw [geCDF_of_nonpos hx_le]
    have h_zero : ∫⁻ t in Iic x, gePDF α lam t = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Iic
        (fun t (ht : t ≤ x) ↦ gePDF_of_nonpos (ht.trans hx_le)), lintegral_zero]
    simp [h_zero]

/-- For any $\alpha, \lambda \in \mathbb{R}$, `gePDF α lam` is measurable. -/
@[fun_prop]
theorem measurable_gePDF (α lam : ℝ) : Measurable (gePDF α lam) :=
  (measurable_gePDFReal α lam).ennreal_ofReal

/-- For $\alpha > 0$ and $\lambda > 0$, `geMeasure α lam` admits a Lebesgue density (`HasPDF`). -/
theorem hasPDF_geMeasure {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    HasPDF id (geMeasure α lam) volume := by
  have : IsProbabilityMeasure (geMeasure α lam) := isProbabilityMeasure_geMeasure hα hlam
  exact TauCeti.Probability.hasPDF_of_hasLaw_withDensity (measurable_gePDF α lam).aemeasurable
    ⟨aemeasurable_id, Measure.map_id⟩

/-- The Lebesgue Radon–Nikodym density of `geMeasure α lam` coincides almost everywhere with
`gePDF α lam`. -/
theorem pdf_geMeasure_ae_eq {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    pdf id (geMeasure α lam) volume =ᵐ[volume] gePDF α lam := by
  have : IsProbabilityMeasure (geMeasure α lam) := isProbabilityMeasure_geMeasure hα hlam
  exact TauCeti.Probability.pdf_eq_of_hasLaw_withDensity (measurable_gePDF α lam).aemeasurable
    ⟨aemeasurable_id, Measure.map_id⟩

/-- When $\alpha = 1$, `gePDFReal 1 lam` agrees with `ProbabilityTheory.exponentialPDFReal lam`
almost everywhere with respect to Lebesgue measure. -/
theorem gePDFReal_one_ae_eq_exponentialPDFReal (lam : ℝ) :
    gePDFReal 1 lam =ᵐ[volume] exponentialPDFReal lam := by
  filter_upwards [(volume : Measure ℝ).ae_ne (0 : ℝ)] with x hx
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · rw [gePDFReal_of_nonpos hx_neg.le, exponentialPDFReal, gammaPDFReal,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx_neg)]
  · exact gePDFReal_one_eq_exponentialPDFReal hx_pos

/-- When $\alpha = 1$, the GE probability measure `geMeasure 1 lam` coincides with Mathlib's
exponential distribution `ProbabilityTheory.expMeasure lam` for every rate $\lambda \in \mathbb{R}$.
-/
theorem geMeasure_one_eq_expMeasure (lam : ℝ) :
    geMeasure 1 lam = expMeasure lam := by
  rw [geMeasure_def, TauCeti.Probability.expMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  filter_upwards [gePDFReal_one_ae_eq_exponentialPDFReal lam] with x hx
  change ENNReal.ofReal (gePDFReal 1 lam x) = ENNReal.ofReal (exponentialPDFReal lam x)
  rw [hx]

/-! ### Section 2: Independence Jeffreys prior, vague priors, and joint posterior kernel -/

/-- Independence Jeffreys prior kernel $\pi_{IJ}(\alpha, \lambda) = \frac{1}{\alpha \lambda}$. -/
def indepJeffreysPrior (α lam : ℝ) : ℝ :=
  1 / (α * lam)

/-- Definitional unfolding of `indepJeffreysPrior`. -/
theorem indepJeffreysPrior_def (α lam : ℝ) :
    indepJeffreysPrior α lam = 1 / (α * lam) := (rfl)

/-- The independence Jeffreys prior factors as the product of the single-parameter Jeffreys priors
$\pi_{IJ}(\alpha) = 1/\alpha$ and $\pi_{IJ}(\lambda) = 1/\lambda$. -/
theorem indepJeffreysPrior_eq_mul (α lam : ℝ) :
    indepJeffreysPrior α lam = (1 / α) * (1 / lam) := by
  rw [indepJeffreysPrior_def]
  ring

/-- Family of structured vague priors $\pi_p(\alpha, \lambda) = \frac{1}{\alpha^a \lambda^b}$
for hyperparameters $a, b \in \mathbb{R}$. -/
def vaguePrior (a b α lam : ℝ) : ℝ :=
  1 / (α ^ a * lam ^ b)

/-- Definitional unfolding of `vaguePrior`. -/
theorem vaguePrior_def (a b α lam : ℝ) :
    vaguePrior a b α lam = 1 / (α ^ a * lam ^ b) := (rfl)

/-- At $(a, b) = (1, 1)$, the vague prior family $\pi_p(\alpha, \lambda)$ coincides with the
independence Jeffreys prior $\pi_{IJ}(\alpha, \lambda)$. -/
@[simp, grind =]
theorem vaguePrior_one_one (α lam : ℝ) :
    vaguePrior 1 1 α lam = indepJeffreysPrior α lam := by
  rw [vaguePrior_def, indepJeffreysPrior_def, rpow_one, rpow_one]

/-- Sample likelihood $L(\alpha, \lambda \mid \bm{X}) = \prod_{i=1}^n f(x_i; \alpha, \lambda)$ for
an observed sample $\bm{X} : \mathrm{Fin}\,n \to \mathbb{R}$. -/
def geLikelihood {n : ℕ} (x : Fin n → ℝ) (α lam : ℝ) : ℝ :=
  ∏ i, gePDFReal α lam (x i)

/-- Definitional unfolding of `geLikelihood`. -/
theorem geLikelihood_def {n : ℕ} (x : Fin n → ℝ) (α lam : ℝ) :
    geLikelihood x α lam = ∏ i, gePDFReal α lam (x i) := (rfl)

/-- Unnormalized joint posterior density kernel $\pi(\alpha, \lambda \mid \bm{X})$ under the vague
prior $\pi_p(\alpha, \lambda) = 1/(\alpha^a \lambda^b)$:
$$\pi(\alpha, \lambda \mid \bm{X}) = \alpha^{n - a} \lambda^{n - b}
  \left(\prod_{i=1}^n (1 - e^{-\lambda x_i})^{\alpha - 1}\right)
  e^{-\lambda \sum_{i=1}^n x_i}.$$ -/
def jointPosterior {n : ℕ} (x : Fin n → ℝ) (a b α lam : ℝ) : ℝ :=
  α ^ ((n : ℝ) - a) * lam ^ ((n : ℝ) - b) *
    (∏ i, (1 - exp (-lam * x i)) ^ (α - 1)) * exp (-lam * ∑ i, x i)

/-- Definitional unfolding of `jointPosterior`. -/
theorem jointPosterior_def {n : ℕ} (x : Fin n → ℝ) (a b α lam : ℝ) :
    jointPosterior x a b α lam =
      α ^ ((n : ℝ) - a) * lam ^ ((n : ℝ) - b) *
        (∏ i, (1 - exp (-lam * x i)) ^ (α - 1)) * exp (-lam * ∑ i, x i) := (rfl)

/-- The joint posterior kernel $\pi(\alpha, \lambda \mid \bm{X})$ is strictly positive for
$\alpha > 0$, $\lambda > 0$, and $x_i > 0$. -/
theorem jointPosterior_pos {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) :
    0 < jointPosterior x a b α lam := by
  rw [jointPosterior_def]
  have h_prod : 0 < ∏ i, (1 - exp (-lam * x i)) ^ (α - 1) :=
    Finset.prod_pos fun i _ ↦ rpow_pos_of_pos (one_sub_exp_neg_mul_pos hlam (hx i)) (α - 1)
  positivity

/-- For any sample $x_i > 0$ and parameters $\alpha > 0, \lambda > 0$, the product of the sample
likelihood $L(\alpha, \lambda \mid \bm{X})$ and the vague prior $\pi_p(\alpha, \lambda)$ equals the
joint posterior kernel $\pi(\alpha, \lambda \mid \bm{X})$. -/
theorem geLikelihood_mul_vaguePrior_eq_jointPosterior {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (a b : ℝ) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    geLikelihood x α lam * vaguePrior a b α lam = jointPosterior x a b α lam := by
  rw [geLikelihood_def, vaguePrior_def, jointPosterior_def]
  have h_pdf : ∀ i, gePDFReal α lam (x i) =
      (α * lam) * ((1 - exp (-lam * x i)) ^ (α - 1) * exp (-lam * x i)) := by
    intro i
    rw [gePDFReal_of_pos (hx i)]
    ring
  simp_rw [h_pdf]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.prod_const, Finset.card_fin, ← exp_sum, ← Finset.mul_sum]
  have hα_pow : (α ^ n : ℝ) / α ^ a = α ^ ((n : ℝ) - a) := by
    rw [← rpow_natCast α n, ← rpow_sub hα]
  have hlam_pow : (lam ^ n : ℝ) / lam ^ b = lam ^ ((n : ℝ) - b) := by
    rw [← rpow_natCast lam n, ← rpow_sub hlam]
  calc
    α ^ n * lam ^ n *
        ((∏ i, (1 - exp (-lam * x i)) ^ (α - 1)) * exp (-lam * ∑ i, x i)) *
        (1 / (α ^ a * lam ^ b))
      = ((α ^ n : ℝ) / α ^ a) * ((lam ^ n : ℝ) / lam ^ b) *
          (∏ i, (1 - exp (-lam * x i)) ^ (α - 1)) * exp (-lam * ∑ i, x i) := by ring
    _ = α ^ ((n : ℝ) - a) * lam ^ ((n : ℝ) - b) *
          (∏ i, (1 - exp (-lam * x i)) ^ (α - 1)) * exp (-lam * ∑ i, x i) := by
        rw [hα_pow, hlam_pow]

/-! ### Section 3: Conditional Gamma posterior for $\alpha$ and marginal posterior for $\lambda$ -/

/-- Rate parameter of the conditional Gamma posterior distribution of $\alpha$ given $\lambda$ and
$\bm{X}$:
$$R(\lambda, \bm{X}) = -\sum_{i=1}^n \ln(1 - e^{-\lambda x_i}).$$ -/
def posteriorAlphaRate {n : ℕ} (x : Fin n → ℝ) (lam : ℝ) : ℝ :=
  -∑ i, log (1 - exp (-lam * x i))

/-- Definitional unfolding of `posteriorAlphaRate`. -/
theorem posteriorAlphaRate_def {n : ℕ} (x : Fin n → ℝ) (lam : ℝ) :
    posteriorAlphaRate x lam = -∑ i, log (1 - exp (-lam * x i)) := (rfl)

/-- Alternative form of `posteriorAlphaRate` as a sum of positive terms
$\sum_{i=1}^n (-\ln(1 - e^{-\lambda x_i}))$. -/
theorem posteriorAlphaRate_eq_sum_neg_log {n : ℕ} (x : Fin n → ℝ) (lam : ℝ) :
    posteriorAlphaRate x lam = ∑ i, -log (1 - exp (-lam * x i)) := by
  rw [posteriorAlphaRate_def, Finset.sum_neg_distrib]

/-- For $\lambda > 0$ and $x_i > 0$, each term $-\ln(1 - e^{-\lambda x_i})$ is strictly positive. -/
theorem neg_log_one_sub_exp_neg_mul_pos {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) :
    0 < -log (1 - exp (-lam * x)) :=
  neg_pos.mpr (log_neg (one_sub_exp_neg_mul_pos hlam hx) (one_sub_exp_neg_mul_lt_one lam x))

/-- For $n \ge 1$, $\lambda > 0$, and $x_i > 0$, the conditional Gamma rate parameter
`posteriorAlphaRate x lam` is strictly positive. -/
theorem posteriorAlphaRate_pos {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {lam : ℝ} (hlam : 0 < lam) :
    0 < posteriorAlphaRate x lam := by
  rw [posteriorAlphaRate_eq_sum_neg_log]
  exact Finset.sum_pos (fun i _ ↦ neg_log_one_sub_exp_neg_mul_pos hlam (hx i))
    Finset.univ_nonempty

/-- Marginal posterior density kernel of $\lambda$ given the data $\bm{X}$:
$$\pi(\lambda \mid \bm{X}) = \lambda^{n - b} e^{-\lambda \sum_{i=1}^n x_i}
  \left(\prod_{i=1}^n (1 - e^{-\lambda x_i})^{-1}\right)
  \frac{\Gamma(n - a + 1)}{\left\{-\sum_{i=1}^n \ln(1 - e^{-\lambda x_i})\right\}^{n - a + 1}}.$$
-/
def marginalPosterior {n : ℕ} (x : Fin n → ℝ) (a b lam : ℝ) : ℝ :=
  lam ^ ((n : ℝ) - b) * exp (-lam * ∑ i, x i) *
    (∏ i, (1 - exp (-lam * x i))⁻¹) *
    (Gamma ((n : ℝ) - a + 1) / (posteriorAlphaRate x lam) ^ ((n : ℝ) - a + 1))

/-- Definitional unfolding of `marginalPosterior`. -/
theorem marginalPosterior_def {n : ℕ} (x : Fin n → ℝ) (a b lam : ℝ) :
    marginalPosterior x a b lam =
      lam ^ ((n : ℝ) - b) * exp (-lam * ∑ i, x i) *
        (∏ i, (1 - exp (-lam * x i))⁻¹) *
        (Gamma ((n : ℝ) - a + 1) / (posteriorAlphaRate x lam) ^ ((n : ℝ) - a + 1)) := (rfl)

/-- For $n \ge 1$, $x_i > 0$, $n - a + 1 > 0$, and $\lambda > 0$, the marginal posterior kernel
$\pi(\lambda \mid \bm{X})$ is strictly positive. -/
theorem marginalPosterior_pos {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {a b lam : ℝ} (hna : 0 < (n : ℝ) - a + 1) (hlam : 0 < lam) :
    0 < marginalPosterior x a b lam := by
  rw [marginalPosterior_def]
  have h_rate : 0 < posteriorAlphaRate x lam := posteriorAlphaRate_pos hx hlam
  have h_gamma : 0 < Gamma ((n : ℝ) - a + 1) := Gamma_pos_of_pos hna
  have h_prod : 0 < ∏ i, (1 - exp (-lam * x i))⁻¹ :=
    Finset.prod_pos fun i _ ↦ inv_pos.mpr (one_sub_exp_neg_mul_pos hlam (hx i))
  positivity

/-- Algebraic identity expressing $\prod_{i=1}^n (1 - e^{-\lambda x_i})^{\alpha - 1}$ in terms of
`posteriorAlphaRate x lam`. -/
theorem prod_one_sub_exp_rpow_sub_one {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (α : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (∏ i, (1 - exp (-lam * x i)) ^ (α - 1)) =
      (∏ i, (1 - exp (-lam * x i))⁻¹) * exp (-(posteriorAlphaRate x lam * α)) := by
  have h_term : ∀ i, (1 - exp (-lam * x i)) ^ (α - 1) =
      (1 - exp (-lam * x i))⁻¹ * exp (α * log (1 - exp (-lam * x i))) := by
    intro i
    have hpos : 0 < 1 - exp (-lam * x i) := one_sub_exp_neg_mul_pos hlam (hx i)
    rw [rpow_sub hpos, rpow_one, div_eq_inv_mul, rpow_def_of_pos hpos, mul_comm (log _)]
  simp_rw [h_term, Finset.prod_mul_distrib, ← exp_sum, ← Finset.mul_sum, posteriorAlphaRate_def]
  congr 2
  ring

/-- Exact conditional-marginal factorization of the joint posterior kernel: for $\alpha > 0$,
$\lambda > 0$, $x_i > 0$, and $n - a + 1 > 0$,
$$\pi(\alpha, \lambda \mid \bm{X}) = \pi(\lambda \mid \bm{X}) \cdot
  \mathrm{gammaPDFReal}\left(n - a + 1, -\sum_{i=1}^n \ln(1 - e^{-\lambda x_i}), \alpha\right).$$
-/
theorem jointPosterior_eq_marginalPosterior_mul_gammaPDFReal {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b α lam : ℝ}
    (hna : 0 < (n : ℝ) - a + 1) (hα : 0 < α) (hlam : 0 < lam) :
    jointPosterior x a b α lam =
      marginalPosterior x a b lam *
        gammaPDFReal ((n : ℝ) - a + 1) (posteriorAlphaRate x lam) α := by
  rw [jointPosterior_def, marginalPosterior_def,
    prod_one_sub_exp_rpow_sub_one hx α hlam, gammaPDFReal, ite_eq_left hα.le]
  have h_rate : (posteriorAlphaRate x lam) ^ ((n : ℝ) - a + 1) ≠ 0 :=
    (rpow_pos_of_pos (posteriorAlphaRate_pos hx hlam) _).ne'
  have h_gamma : Gamma ((n : ℝ) - a + 1) ≠ 0 := (Gamma_pos_of_pos hna).ne'
  have h_sub : (n : ℝ) - a + 1 - 1 = (n : ℝ) - a := by ring
  rw [h_sub]
  field_simp [h_rate, h_gamma]

/-- For $s > 0$ and $r > 0$, `gammaPDFReal s r` is integrable on $(0, \infty)$. -/
theorem integrableOn_gammaPDFReal_Ioi {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    IntegrableOn (gammaPDFReal s r) (Ioi 0) := by
  have h_int : Integrable (gammaPDFReal s r) := by
    refine ⟨(measurable_gammaPDFReal s r).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have h_eq : (fun α : ℝ ↦ ‖gammaPDFReal s r α‖ₑ) = gammaPDF s r := by
      ext α
      rw [gammaPDF, Real.eNorm_eq_ofReal (gammaPDFReal_nonneg hs hr α)]
    rw [h_eq, lintegral_gammaPDF_eq_one hs hr]
    exact ENNReal.one_lt_top
  exact h_int.integrableOn

/-- For $s > 0$ and $r > 0$, $\int_0^\infty \mathrm{gammaPDFReal}(s, r, \alpha)\,d\alpha = 1$. -/
theorem integral_gammaPDFReal_Ioi {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    ∫ α in Ioi 0, gammaPDFReal s r α = 1 := by
  have h_congr : ∫ α in Ioi 0, gammaPDFReal s r α =
      ∫ α in Ioi 0, (r ^ s / Gamma s) * (α ^ (s - 1) * exp (-(r * α))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun α (hα : 0 < α) ↦ ?_
    rw [gammaPDFReal, ite_eq_left hα.le, mul_assoc]
  rw [h_congr, integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi hs hr]
  have h1 : r ^ s ≠ 0 := (rpow_pos_of_pos hr s).ne'
  have h2 : Gamma s ≠ 0 := (Gamma_pos_of_pos hs).ne'
  rw [div_rpow zero_le_one hr.le, one_rpow]
  field_simp

/-- For fixed $\lambda > 0$ and $n - a + 1 > 0$, the joint posterior kernel
$\alpha \mapsto \pi(\alpha, \lambda \mid \bm{X})$ is integrable on $(0, \infty)$. -/
theorem integrableOn_jointPosterior_alpha {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {a b lam : ℝ} (hna : 0 < (n : ℝ) - a + 1) (hlam : 0 < lam) :
    IntegrableOn (fun α : ℝ ↦ jointPosterior x a b α lam) (Ioi 0) := by
  have h_rate : 0 < posteriorAlphaRate x lam := posteriorAlphaRate_pos hx hlam
  have h_gamma : IntegrableOn (fun α : ℝ ↦
      marginalPosterior x a b lam *
        gammaPDFReal ((n : ℝ) - a + 1) (posteriorAlphaRate x lam) α) (Ioi 0) :=
    (integrableOn_gammaPDFReal_Ioi hna h_rate).const_mul (marginalPosterior x a b lam)
  refine h_gamma.congr_fun ?_ measurableSet_Ioi
  intro α hα
  exact (jointPosterior_eq_marginalPosterior_mul_gammaPDFReal hx hna hα hlam).symm

/-- Integrating the joint posterior kernel $\pi(\alpha, \lambda \mid \bm{X})$ over
$\alpha \in (0, \infty)$ yields the marginal posterior kernel $\pi(\lambda \mid \bm{X})$. -/
theorem integral_jointPosterior_alpha {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {a b lam : ℝ} (hna : 0 < (n : ℝ) - a + 1) (hlam : 0 < lam) :
    ∫ α in Ioi 0, jointPosterior x a b α lam = marginalPosterior x a b lam := by
  have h_rate : 0 < posteriorAlphaRate x lam := posteriorAlphaRate_pos hx hlam
  have h_congr :
      ∫ α in Ioi 0, jointPosterior x a b α lam =
        ∫ α in Ioi 0, marginalPosterior x a b lam *
          gammaPDFReal ((n : ℝ) - a + 1) (posteriorAlphaRate x lam) α :=
    setIntegral_congr_fun measurableSet_Ioi fun α hα ↦
      jointPosterior_eq_marginalPosterior_mul_gammaPDFReal hx hna hα hlam
  rw [h_congr, integral_const_mul, integral_gammaPDFReal_Ioi hna h_rate, mul_one]

/-- The normalized conditional posterior density of $\alpha$ given $\lambda$ and $\bm{X}$ is the
$\mathrm{Gamma}(n - a + 1, -\sum_{i=1}^n \ln(1 - e^{-\lambda x_i}))$ density
`ProbabilityTheory.gammaPDFReal`. -/
theorem condPosteriorAlpha_eq_gammaPDFReal {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {a b α lam : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    (hα : 0 < α) (hlam : 0 < lam) :
    jointPosterior x a b α lam / (∫ α' in Ioi 0, jointPosterior x a b α' lam) =
      gammaPDFReal ((n : ℝ) - a + 1) (posteriorAlphaRate x lam) α := by
  rw [integral_jointPosterior_alpha hx hna hlam,
    jointPosterior_eq_marginalPosterior_mul_gammaPDFReal hx hna hα hlam,
    mul_div_cancel_left₀ _ (marginalPosterior_pos hx hna hlam).ne']

end Papers.arxiv_2309_13432
