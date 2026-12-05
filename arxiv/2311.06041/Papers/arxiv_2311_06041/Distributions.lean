module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Jokić, Edgar van Boven, Ioannis
   Manolopoulos, Trivik Verma, Gert Buiten, Frank Pijpers, Hans van Hooff, Piet Van Mieghem,
   "Time Dynamics of the Dutch Municipality Network", arXiv:2311.06041 (v1),
   https://arxiv.org/abs/2311.06041. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Pareto
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.Logistic.Basic
public import TauCeti.Probability.Distributions.Pareto.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Probability Distributions and Tail Analysis

Formalization of the probability distribution formulas, moments, and logarithmic tail asymptotics
from Jokić et al., *Time Dynamics of the Dutch Municipality Network* (`arXiv:2311.06041v1`), using
canonical `Mathlib` and `TauCeti` distribution carriers under standard Lean axioms:

- **Power-law / Pareto distribution** (Section 2.3.2, Eqs. (6)–(7)): complementary CDF, PDF,
  differentiation relation `dF_P/dp = -f_P(p)`, and formal disproof of the omitted minus sign in
  the paper's derivative formula `f_P(p) = dF_P(p)/dp`.
- **Normal distribution** (Appendix E.1, Eqs. (28)–(29)): PDF, integral form of the CDF,
  derivative of the CDF, mean, and variance.
- **Lognormal distribution** (Appendix E.2, Eqs. (30)–(32)): CDF reduction to the normal CDF,
  integral form of the CDF, PDF, derivative of the CDF, mean, and variance.
- **Tail distributions and errata** (Appendix E.5, Eqs. (38)–(40)): exact exponential form,
  log-PDF, and right-tail linear asymptotic of the logistic distribution; formal disproofs of the
  spurious factor `1/4` (and `-log(4s)` intercept) in the logistic tail equations; exact normal
  log-PDF and formal disproof of the typographical denominator `2π²` in place of `2σ²`.
-/

namespace Papers.arxiv_2311_06041

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter Topology

section PowerLaw

private lemma hasDerivAt_powerLaw_ccdf_formula {p_min τ p : ℝ} (hpmin : 0 < p_min) (hτ : 1 < τ)
    (hp : p_min < p) :
    HasDerivAt (fun x => (x / p_min) ^ (-(τ - 1)))
      (-(((τ - 1) * p_min ^ (τ - 1)) * p ^ (-τ))) p := by
  have hp_pos : 0 < p := hpmin.trans hp
  have hdiv_pos : 0 < p / p_min := div_pos hp_pos hpmin
  have h1 : HasDerivAt (fun x => x / p_min) (1 / p_min) p :=
    (hasDerivAt_id p).div_const p_min
  have h2 := h1.rpow_const (p := -(τ - 1)) (Or.inl hdiv_pos.ne')
  convert h2 using 1
  have hexp : -(τ - 1) - 1 = -τ := by ring
  rw [hexp, Real.div_rpow hp_pos.le hpmin.le, Real.rpow_neg hpmin.le]
  have hpmin_pow : p_min ^ (τ - 1) = p_min ^ τ / p_min := by
    rw [Real.rpow_sub hpmin, Real.rpow_one]
  rw [hpmin_pow]
  have hpmin_ne : p_min ≠ 0 := hpmin.ne'
  have hpmin_rpow_ne : p_min ^ τ ≠ 0 := (Real.rpow_pos_of_pos hpmin τ).ne'
  field_simp [hpmin_ne, hpmin_rpow_ne]

/-- Complementary CDF of a Pareto (power-law) distribution with minimum threshold `p_min > 0`
and exponent `τ > 1` on `p ≥ p_min`. -/
theorem powerLaw_ccdf {p_min τ p : ℝ} (hpmin : 0 < p_min) (hτ : 1 < τ) (hp : p_min ≤ p) :
    1 - cdf (paretoMeasure p_min (τ - 1)) p = (p / p_min) ^ (-(τ - 1)) := by
  have hr : 0 < τ - 1 := sub_pos.mpr hτ
  rw [cdf_paretoMeasure_eq hpmin hr p, ite_eq_right_iff.mpr (fun h => absurd hp (not_le.mpr h))]
  have hdiv_nonneg : 0 ≤ p / p_min := div_nonneg (hpmin.le.trans hp) hpmin.le
  rw [sub_sub_cancel, Real.rpow_neg hdiv_nonneg, ← Real.inv_rpow hdiv_nonneg, inv_div]

/-- Probability density function of a Pareto (power-law) distribution with minimum threshold
`p_min > 0` and exponent `τ > 1` on `p ≥ p_min`. -/
theorem powerLaw_pdf {p_min τ p : ℝ} (hpmin : 0 < p_min) (hτ : 1 < τ) (hp : p_min ≤ p) :
    paretoPDFReal p_min (τ - 1) p = ((τ - 1) * p_min ^ (τ - 1)) * p ^ (-τ) := by
  have hnonneg : 0 ≤ ((τ - 1) * p_min ^ (τ - 1)) * p ^ (-τ) := by
    have hτ' : 0 ≤ τ - 1 := (sub_pos.mpr hτ).le
    have hp_pos : 0 < p := hpmin.trans_le hp
    positivity
  have hpdf_nonneg : 0 ≤ paretoPDFReal p_min (τ - 1) p :=
    paretoPDFReal_nonneg hpmin.le (sub_pos.mpr hτ).le p
  have h_ofReal :
      ENNReal.ofReal (paretoPDFReal p_min (τ - 1) p) =
        ENNReal.ofReal (((τ - 1) * p_min ^ (τ - 1)) * p ^ (-τ)) := by
    have h1 : ENNReal.ofReal (paretoPDFReal p_min (τ - 1) p) = paretoPDF p_min (τ - 1) p := rfl
    rw [h1, paretoPDF_of_le hp]
    congr 1
    have hexp : -((τ - 1) + 1) = -τ := by ring
    rw [hexp]
  exact (ENNReal.ofReal_eq_ofReal_iff hpdf_nonneg hnonneg).mp h_ofReal

/-- On `p > p_min`, the derivative of the Pareto complementary CDF `1 - cdf` equals `-f_P(p)`. -/
theorem hasDerivAt_powerLaw_ccdf {p_min τ p : ℝ} (hpmin : 0 < p_min) (hτ : 1 < τ)
    (hp : p_min < p) :
    HasDerivAt (fun x => 1 - cdf (paretoMeasure p_min (τ - 1)) x)
      (-paretoPDFReal p_min (τ - 1) p) p := by
  have hderiv : HasDerivAt (fun x => (x / p_min) ^ (-(τ - 1)))
      (-paretoPDFReal p_min (τ - 1) p) p := by
    rw [powerLaw_pdf hpmin hτ hp.le]
    exact hasDerivAt_powerLaw_ccdf_formula hpmin hτ hp
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hp] with x hx
  exact powerLaw_ccdf hpmin hτ (le_of_lt hx)

/-- On `p > p_min`, the derivative of the Pareto CDF equals its density `f_P(p)`. -/
theorem hasDerivAt_powerLaw_cdf {p_min τ p : ℝ} (hpmin : 0 < p_min) (hτ : 1 < τ)
    (hp : p_min < p) :
    HasDerivAt (cdf (paretoMeasure p_min (τ - 1))) (paretoPDFReal p_min (τ - 1) p) p := by
  have hsub := (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_powerLaw_ccdf hpmin hτ hp)
  convert hsub using 1
  · ext x
    simp
  · ring

/-- Disproof of the sign error in differentiating the power-law complementary CDF:
the derivative of `(p / p_min) ^ (-(τ - 1))` equals `-f_P(p)` and is strictly distinct from
`f_P(p)` for all `0 < p_min < p` and `1 < τ`. -/
theorem erratum_powerLaw_deriv_sign {p_min τ p : ℝ} (hpmin : 0 < p_min) (hτ : 1 < τ)
    (hp : p_min < p) :
    deriv (fun x => (x / p_min) ^ (-(τ - 1))) p = -paretoPDFReal p_min (τ - 1) p ∧
      deriv (fun x => (x / p_min) ^ (-(τ - 1))) p ≠ paretoPDFReal p_min (τ - 1) p := by
  have hderiv : deriv (fun x => (x / p_min) ^ (-(τ - 1))) p =
      -paretoPDFReal p_min (τ - 1) p := by
    rw [powerLaw_pdf hpmin hτ hp.le]
    exact (hasDerivAt_powerLaw_ccdf_formula hpmin hτ hp).deriv
  refine ⟨hderiv, ?_⟩
  rw [hderiv]
  have hpos : 0 < paretoPDFReal p_min (τ - 1) p :=
    paretoPDFReal_pos hpmin (sub_pos.mpr hτ) hp.le
  linarith

end PowerLaw

section NormalDistribution

private lemma variance_nnreal_ne_zero {σ : ℝ} (hσ : 0 < σ) :
    (⟨σ ^ 2, sq_nonneg σ⟩ : NNReal) ≠ 0 := by
  intro h
  have h0 : σ ^ 2 = 0 := congrArg NNReal.toReal h
  exact (sq_pos_of_pos hσ).ne' h0

private lemma sqrt_two_pi_mul_sq {σ : ℝ} (hσ : 0 < σ) :
    Real.sqrt (2 * Real.pi * ((⟨σ ^ 2, sq_nonneg σ⟩ : NNReal) : ℝ)) =
      σ * Real.sqrt (2 * Real.pi) := by
  change Real.sqrt (2 * Real.pi * σ ^ 2) = σ * Real.sqrt (2 * Real.pi)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le, mul_comm]

/-- Standard formula for the probability density function of a normal distribution
`N(μ, σ²)` with `σ > 0`. -/
theorem normal_pdf {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x =
      Real.exp (-((x - μ) ^ 2 / (2 * σ ^ 2))) / (σ * Real.sqrt (2 * Real.pi)) := by
  have hdef : gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x =
      (Real.sqrt (2 * Real.pi * ((⟨σ ^ 2, sq_nonneg σ⟩ : NNReal) : ℝ)))⁻¹ *
        Real.exp (-(x - μ) ^ 2 / (2 * ((⟨σ ^ 2, sq_nonneg σ⟩ : NNReal) : ℝ))) :=
    congrFun (gaussianPDFReal_def μ ⟨σ ^ 2, sq_nonneg σ⟩) x
  rw [hdef, sqrt_two_pi_mul_sq hσ, inv_mul_eq_div]
  change Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2)) / (σ * Real.sqrt (2 * Real.pi)) = _
  rw [neg_div]

/-- Integral representation of the cumulative distribution function of a normal distribution
`N(μ, σ²)` with `σ > 0`. -/
theorem normal_cdf_integral {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    cdf (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) x =
      (1 / (σ * Real.sqrt (2 * Real.pi))) *
        ∫ t in Set.Iic x, Real.exp (-((t - μ) ^ 2 / (2 * σ ^ 2))) := by
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : NNReal) ≠ 0 := variance_nnreal_ne_zero hσ
  rw [cdf_gaussianReal_eq μ hv x, ← integral_Iic_gaussianPDFReal μ hv x]
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Iic (fun t _ => ?_)
  rw [normal_pdf hσ t, one_div_mul_eq_div]

/-- The derivative of the normal CDF equals the normal PDF everywhere. -/
theorem hasDerivAt_normal_cdf {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    HasDerivAt (cdf (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩))
      (gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x) x :=
  hasDerivAt_cdf_gaussianReal μ (variance_nnreal_ne_zero hσ) x

/-- The mean of a normal distribution `N(μ, σ²)` equals `μ`. -/
theorem normal_mean (μ σ : ℝ) :
    ∫ x, x ∂gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ = μ :=
  integral_id_gaussianReal

/-- The variance of a normal distribution `N(μ, σ²)` equals `σ²`. -/
theorem normal_variance (μ σ : ℝ) :
    Var[id; gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩] = σ ^ 2 :=
  variance_id_gaussianReal

end NormalDistribution

section LogNormalDistribution

/-- For `y > 0`, the lognormal CDF at `y` equals the underlying normal CDF at `log y`. -/
theorem logNormal_cdf_eq_normal_cdf {μ σ y : ℝ} (hσ : 0 < σ) (hy : 0 < y) :
    cdf (logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) y =
      cdf (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) (Real.log y) := by
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : NNReal) ≠ 0 := variance_nnreal_ne_zero hσ
  rw [cdf_logNormalMeasure_eq μ hv y, cdf_gaussianReal_eq μ hv (Real.log y),
    ite_eq_right_iff.mpr (fun h => absurd hy (not_lt.mpr h))]

/-- Integral representation of the lognormal CDF for `σ > 0` and `y > 0`. -/
theorem logNormal_cdf_integral {μ σ y : ℝ} (hσ : 0 < σ) (hy : 0 < y) :
    cdf (logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) y =
      (1 / (σ * Real.sqrt (2 * Real.pi))) *
        ∫ t in Set.Iic (Real.log y), Real.exp (-((t - μ) ^ 2 / (2 * σ ^ 2))) := by
  rw [logNormal_cdf_eq_normal_cdf hσ hy, normal_cdf_integral hσ (Real.log y)]

/-- Closed-form probability density function of a lognormal distribution for `σ > 0` and `y > 0`. -/
theorem logNormal_pdf {μ σ y : ℝ} (hσ : 0 < σ) (hy : 0 < y) :
    logNormalPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ y =
      Real.exp (-((Real.log y - μ) ^ 2 / (2 * σ ^ 2))) /
        (σ * Real.sqrt (2 * Real.pi) * y) := by
  rw [logNormalPDFReal_eq_gaussianPDFReal hy μ ⟨σ ^ 2, sq_nonneg σ⟩, normal_pdf hσ (Real.log y)]
  ring

/-- On `y > 0`, the derivative of the lognormal CDF equals the lognormal PDF. -/
theorem hasDerivAt_logNormal_cdf {μ σ y : ℝ} (hσ : 0 < σ) (hy : 0 < y) :
    HasDerivAt (cdf (logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩))
      (logNormalPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ y) y := by
  have hcomp : HasDerivAt (fun t => cdf (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) (Real.log t))
      (gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ (Real.log y) * y⁻¹) y :=
    (hasDerivAt_normal_cdf hσ (Real.log y)).comp y (Real.hasDerivAt_log hy.ne')
  have hval : gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ (Real.log y) * y⁻¹ =
      logNormalPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ y := by
    rw [logNormalPDFReal_eq_gaussianPDFReal hy μ ⟨σ ^ 2, sq_nonneg σ⟩, mul_comm]
  rw [hval] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hy] with t ht
  exact logNormal_cdf_eq_normal_cdf hσ ht

/-- Mean of a lognormal distribution with parameters `(μ, σ²)`. -/
theorem logNormal_mean (μ σ : ℝ) :
    ∫ y, y ∂logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ = Real.exp (μ + σ ^ 2 / 2) :=
  integral_id_logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩

/-- Variance of a lognormal distribution with parameters `(μ, σ²)`. -/
theorem logNormal_variance (μ σ : ℝ) :
    Var[id; logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩] =
      (Real.exp (σ ^ 2) - 1) * Real.exp (2 * μ + σ ^ 2) :=
  variance_id_logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩

end LogNormalDistribution

section TailDistributions

/-- Exact exponential form of the logistic probability density function for `s > 0`,
repairing the spurious factor `1/4` in the tail derivation. -/
theorem logistic_pdf_exp_form {μ s : ℝ} (hs : 0 < s) (z : ℝ) :
    logisticPDFReal μ s z =
      (1 / s) * (Real.exp ((z - μ) / s) / (Real.exp ((z - μ) / s) + 1) ^ 2) := by
  rw [logisticPDFReal_of_pos hs μ z, Real.exp_neg]
  have he : Real.exp ((z - μ) / s) ≠ 0 := (Real.exp_pos _).ne'
  have h1 : Real.exp ((z - μ) / s) + 1 ≠ 0 := by positivity
  have h2 : 1 + (Real.exp ((z - μ) / s))⁻¹ ≠ 0 := by positivity
  field_simp [hs.ne', he, h1, h2]

/-- Exact logarithm of the logistic probability density function for `s > 0`. -/
theorem logistic_log_pdf {μ s : ℝ} (hs : 0 < s) (z : ℝ) :
    Real.log (logisticPDFReal μ s z) =
      -Real.log s + (z - μ) / s - 2 * Real.log (Real.exp ((z - μ) / s) + 1) := by
  rw [logistic_pdf_exp_form hs z]
  have h1 : (1 : ℝ) / s ≠ 0 := by positivity
  have h2 : Real.exp ((z - μ) / s) ≠ 0 := (Real.exp_pos _).ne'
  have h3 : Real.exp ((z - μ) / s) + 1 ≠ 0 := by positivity
  have h4 : Real.exp ((z - μ) / s) / (Real.exp ((z - μ) / s) + 1) ^ 2 ≠ 0 := by positivity
  rw [Real.log_mul h1 h4, Real.log_div one_ne_zero hs.ne', Real.log_one, zero_sub,
    Real.log_div h2 (pow_ne_zero 2 h3), Real.log_exp, Real.log_pow]
  push_cast
  ring

/-- Exact right-tail asymptotic of the logistic log-PDF as `z → +∞`. -/
theorem logistic_log_pdf_tail_tendsto {μ s : ℝ} (hs : 0 < s) :
    Tendsto (fun z => Real.log (logisticPDFReal μ s z) - (μ / s - Real.log s - z / s))
      atTop (nhds 0) := by
  have heq : (fun z => Real.log (logisticPDFReal μ s z) - (μ / s - Real.log s - z / s)) =
      fun z => -2 * Real.log (1 + Real.exp (-((z - μ) / s))) := by
    ext z
    rw [logistic_log_pdf hs z]
    have hexp_pos : 0 < Real.exp ((z - μ) / s) := Real.exp_pos _
    have hsum_pos : 0 < Real.exp ((z - μ) / s) + 1 := by positivity
    have hrewrite : 1 + Real.exp (-((z - μ) / s)) =
        (Real.exp ((z - μ) / s) + 1) / Real.exp ((z - μ) / s) := by
      rw [Real.exp_neg]
      field_simp [hexp_pos.ne']
    rw [hrewrite, Real.log_div hsum_pos.ne' hexp_pos.ne', Real.log_exp]
    ring
  rw [heq]
  have hu : Tendsto (fun z : ℝ => (z - μ) / s) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hs
  have hneg : Tendsto (fun z : ℝ => -((z - μ) / s)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hu
  have hexp : Tendsto (fun z : ℝ => Real.exp (-((z - μ) / s))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hadd : Tendsto (fun z : ℝ => 1 + Real.exp (-((z - μ) / s))) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add hexp
  rw [add_zero] at hadd
  have hlog : Tendsto (fun z : ℝ => Real.log (1 + Real.exp (-((z - μ) / s))))
      atTop (nhds (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp hadd
  rw [Real.log_one] at hlog
  simpa using hlog.const_mul (-2 : ℝ)

/-- Exact right-tail asymptotic of the logistic log-PDF in the logarithmic variable `z = log p`
as `p → +∞`. -/
theorem logistic_log_pdf_log_p_tail_tendsto {μ s : ℝ} (hs : 0 < s) :
    Tendsto
      (fun p => Real.log (logisticPDFReal μ s (Real.log p)) -
        (μ / s - Real.log s - (1 / s) * Real.log p))
      atTop (nhds 0) := by
  have hcomp := (logistic_log_pdf_tail_tendsto (μ := μ) hs).comp Real.tendsto_log_atTop
  refine hcomp.congr (fun p => ?_)
  simp only [Function.comp_apply, one_div_mul_eq_div]

/-- Disproof of the spurious factor `1/4` in the logistic PDF exponential form:
the true density is `4` times larger everywhere, hence never equals the claimed formula. -/
theorem erratum_logistic_tail_pdf_quarter {μ s : ℝ} (hs : 0 < s) (z : ℝ) :
    logisticPDFReal μ s z ≠
      (1 / (4 * s)) * (Real.exp ((z - μ) / s) / (Real.exp ((z - μ) / s) + 1) ^ 2) := by
  rw [logistic_pdf_exp_form hs z]
  set r := (1 / (4 * s)) * (Real.exp ((z - μ) / s) / (Real.exp ((z - μ) / s) + 1) ^ 2)
  have hr_pos : 0 < r := by positivity
  have h4 : (1 / s) * (Real.exp ((z - μ) / s) / (Real.exp ((z - μ) / s) + 1) ^ 2) = 4 * r := by
    simp only [r]
    field_simp [hs.ne']
  rw [h4]
  linarith

/-- Disproof of the `-log(4s)` intercept in the logistic tail equation: the residual against
`μ / s - log(4s) - (1 / s) log p` converges to `log 4 ≠ 0` rather than `0`. -/
theorem erratum_logistic_tail_log_intercept {μ s : ℝ} (hs : 0 < s) :
    Tendsto
      (fun p => Real.log (logisticPDFReal μ s (Real.log p)) -
        (μ / s - Real.log (4 * s) - (1 / s) * Real.log p))
      atTop (nhds (Real.log 4)) := by
  have hbase := (logistic_log_pdf_log_p_tail_tendsto (μ := μ) hs).add_const (Real.log 4)
  rw [zero_add] at hbase
  refine hbase.congr (fun p => ?_)
  rw [Real.log_mul (by norm_num) hs.ne']
  ring

/-- The residual against the claimed `-log(4s)` logistic tail formula does not converge to `0`. -/
theorem erratum_logistic_tail_log_intercept_not_tendsto_zero {μ s : ℝ} (hs : 0 < s) :
    ¬ Tendsto
        (fun p => Real.log (logisticPDFReal μ s (Real.log p)) -
          (μ / s - Real.log (4 * s) - (1 / s) * Real.log p))
        atTop (nhds 0) := by
  intro h0
  have hlog4 : Real.log 4 = 0 :=
    tendsto_nhds_unique (erratum_logistic_tail_log_intercept (μ := μ) hs) h0
  have hpos : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  linarith

/-- Exact logarithm of the normal probability density function for `σ > 0`,
repairing the typographical denominator `2π²` to `2σ²`. -/
theorem normal_log_pdf {μ σ : ℝ} (hσ : 0 < σ) (z : ℝ) :
    Real.log (gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ z) =
      -Real.log (σ * Real.sqrt (2 * Real.pi)) - (z - μ) ^ 2 / (2 * σ ^ 2) := by
  rw [normal_pdf hσ z]
  have hnum : Real.exp (-((z - μ) ^ 2 / (2 * σ ^ 2))) ≠ 0 := (Real.exp_pos _).ne'
  have hden : σ * Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  rw [Real.log_div hnum hden, Real.log_exp]
  ring

/-- Exact logarithm of the normal probability density function evaluated at `z = log p`. -/
theorem normal_log_pdf_log_p {μ σ : ℝ} (hσ : 0 < σ) (p : ℝ) :
    Real.log (gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ (Real.log p)) =
      -Real.log (σ * Real.sqrt (2 * Real.pi)) - (Real.log p - μ) ^ 2 / (2 * σ ^ 2) :=
  normal_log_pdf hσ (Real.log p)

/-- Disproof of the typographical denominator `2π²` in the normal tail log-PDF:
for every `σ > 0` with `σ ≠ π` and every `z ≠ μ`, the exact log-PDF disagrees with the
`2π²` formula. -/
theorem erratum_normal_tail_pi_vs_sigma {μ σ z : ℝ} (hσ : 0 < σ) (hσ_ne : σ ≠ Real.pi)
    (hz : z ≠ μ) :
    Real.log (gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ z) ≠
      -Real.log (σ * Real.sqrt (2 * Real.pi)) - (z - μ) ^ 2 / (2 * Real.pi ^ 2) := by
  rw [normal_log_pdf hσ z]
  intro heq
  have hdiv : (z - μ) ^ 2 / (2 * σ ^ 2) = (z - μ) ^ 2 / (2 * Real.pi ^ 2) := by linarith
  have hnum : (z - μ) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hz)
  have hden1 : 2 * σ ^ 2 ≠ 0 := by positivity
  have hden2 : 2 * Real.pi ^ 2 ≠ 0 := by positivity
  have hmul : (z - μ) ^ 2 * (2 * Real.pi ^ 2) = (z - μ) ^ 2 * (2 * σ ^ 2) := by
    have h := (div_eq_div_iff hden1 hden2).mp hdiv
    exact h
  have hsq : σ ^ 2 = Real.pi ^ 2 := by
    have h2 : 2 * Real.pi ^ 2 = 2 * σ ^ 2 := mul_left_cancel₀ hnum hmul
    linarith
  exact hσ_ne ((sq_eq_sq₀ hσ.le Real.pi_pos.le).mp hsq)

/-- Concrete counterexample witnessing the `2π²` vs `2σ²` normal tail erratum at
`μ = 0`, `σ = 1`, `z = 1`. -/
theorem erratum_normal_tail_witness :
    Real.log (gaussianPDFReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ 1) ≠
      -Real.log ((1 : ℝ) * Real.sqrt (2 * Real.pi)) -
        ((1 : ℝ) - 0) ^ 2 / (2 * Real.pi ^ 2) := by
  refine erratum_normal_tail_pi_vs_sigma zero_lt_one ?_ one_ne_zero
  linarith [Real.pi_gt_three]

/-- Concrete counterexample witnessing the `2π²` vs `2σ²` normal tail erratum in the `z = log p`
parametrization at `μ = 0`, `σ = 1`, `p = exp 1`. -/
theorem erratum_normal_tail_log_p_witness :
    Real.log (gaussianPDFReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ (Real.log (Real.exp 1))) ≠
      -Real.log ((1 : ℝ) * Real.sqrt (2 * Real.pi)) -
        (Real.log (Real.exp 1) - 0) ^ 2 / (2 * Real.pi ^ 2) := by
  rw [Real.log_exp]
  exact erratum_normal_tail_witness

end TailDistributions

end

end Papers.arxiv_2311_06041
