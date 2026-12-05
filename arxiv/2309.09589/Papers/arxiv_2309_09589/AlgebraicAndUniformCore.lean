module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin F. Maier, "Maximum-likelihood fits
   of piece-wise Pareto distributions with finite and non-zero core", arXiv:2309.09589 (v1),
   https://arxiv.org/abs/2309.09589. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09589.PiecewisePareto
public import TauCeti.Probability.Quantile
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Monotone.Union

/-!
# Algebraic-Core, Forced Algebraic-Core, Uniform-Core, and Santa Fe Models

Formalizes the algebraic-core (`alg-Pareto`, Section 3.3.1, Eqs. (40)–(45)), forced
algebraic-core ($\beta = \alpha$, Section 3.3.2, Eqs. (46)–(48)), uniform-core (`uni-Pareto`,
Section 3.4, Eqs. (49)–(58)), algebraic-core distributional properties (Appendix A,
Eqs. (49)–(54)), and Santa Fe contact distribution maximum-likelihood estimators (Appendix D,
Eqs. (60)–(64)) from Benjamin F. Maier, *Maximum-likelihood fits of piece-wise Pareto
distributions with finite and non-zero core* (`arXiv:2309.09589v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_09589.algCore`, `algParetoPDFReal`, `algParetoMeasure`: algebraic-core
  kernel $\gamma(x, x_{\min}, \beta) = 2 - (x / x_{\min})^\beta$, normalization constant,
  probability measure, log-likelihood derivatives, fixed-$(\beta, x_{\min})$ estimator
  $\hat{\alpha}$, and repaired $x_{\min}$-derivative with counterexample to the missing $\beta$
  factor.
* `Papers.arxiv_2309_09589.normalizationConst_algCore_self`, `hasDerivAt_algParetoPDFReal_self`:
  forced algebraic-core ($\beta = \alpha$) normalization, $C^1$ smoothness at $x = x_{\min}$,
  and $\alpha$-score derivative.
* `Papers.arxiv_2309_09589.uniCore`, `uniParetoPDFReal`, `uniParetoMeasure`,
  `uniParetoAlphaHat`: uniform-core ($\beta = 0$) normalization, $\alpha$-estimator, critical
  point $(\hat{\alpha}, \hat{x}_{\min})$, and Hessian saddle-point determinant.
* `Papers.arxiv_2309_09589.integral_algParetoMeasure`, `integral_sq_algParetoMeasure`,
  `algParetoCDF`, `algParetoTailInvCDF`, `algParetoCorePhi`: first two moments, CDF, tail
  quantile function, and core inverse-CDF root uniqueness for `alg-Pareto`.
* `Papers.arxiv_2309_09589.santaFePropensity`, `santaFePropensity_var_coeff_sum`,
  `santaFeProb`, `santaFeThreshold`, `santaFeLogLikelihood`, `santaFeRhoHat`, `santaFeTHat`:
  Santa Fe contact propensity variance normalization, log-likelihood (with sign repair and
  counterexample), and closed-form joint MLE.

## Source correspondence

* `main.tex` lines 486–649 (Sections 3.3–3.4), lines 851–884
  (Appendix A), and lines 964–1002 (Appendix D).

## Formalization Notes

* Line 530 (Eq. (44)): omits the factor $\beta$ in the core term of $\partial \ln \mathcal{L} /
  \partial x_{\min}$; formalized via `hasDerivAt_algParetoLogLikelihood_xm` and
  `algPareto_dLdxm_missing_beta_counterexample`.
* Line 989 (Eq. (62)): writes $-n t \langle y_k \rangle \sqrt{1 - \rho} / \rho$ instead of
  $+n t \langle y_k \rangle \sqrt{1 - \rho} / \rho$ when summing $\ln p_k$; formalized via
  `sum_log_santaFeProb_eq` and `santaFe_logL_sign_typo_counterexample`.
-/

public section

open scoped ENNReal NNReal BigOperators Topology
open MeasureTheory Real Set Filter

namespace Papers.arxiv_2309_09589

/-! ### General algebraic-core (`alg-Pareto`) distribution -/

/-- Algebraic-core kernel $\gamma(x, x_{\min}, \beta) = 2 - (x / x_{\min})^\beta$. -/
noncomputable def algCore (x xm β : ℝ) : ℝ := 2 - (x / xm) ^ β

lemma algCore_def (x xm β : ℝ) : algCore x xm β = 2 - (x / xm) ^ β := by rw [algCore]

/-- Real-valued probability density function of the algebraic-core piece-wise Pareto
distribution. -/
noncomputable def algParetoPDFReal (α xm β x : ℝ) : ℝ := piecewiseParetoPDFReal algCore α xm β x

lemma algParetoPDFReal_def (α xm β x : ℝ) :
    algParetoPDFReal α xm β x = piecewiseParetoPDFReal algCore α xm β x := by rw [algParetoPDFReal]

/-- Canonical probability measure of the algebraic-core piece-wise Pareto distribution. -/
noncomputable def algParetoMeasure (α xm β : ℝ) : Measure ℝ := piecewiseParetoMeasure algCore α xm β

lemma algParetoMeasure_def (α xm β : ℝ) :
    algParetoMeasure α xm β = piecewiseParetoMeasure algCore α xm β := by rw [algParetoMeasure]

private lemma continuous_algCore {xm β : ℝ} (hβ : 0 < β) : Continuous (fun x ↦ algCore x xm β) := by
  unfold algCore
  exact continuous_const.sub ((continuous_id.div_const xm).rpow_const fun _ ↦ Or.inr (le_of_lt hβ))

private lemma intervalIntegrable_algCore {xm β : ℝ} (hβ : 0 < β) :
    IntervalIntegrable (fun x ↦ algCore x xm β) volume 0 xm :=
  (continuous_algCore hβ).intervalIntegrable 0 xm

private lemma algCore_nonneg_of_mem_Icc {xm β x : ℝ} (hβ : 0 < β) (hxm : 0 < xm)
    (hx : x ∈ Icc 0 xm) : 0 ≤ algCore x xm β := by
  rw [algCore_def]
  have hpow : (x / xm) ^ β ≤ 1 :=
    rpow_le_one (div_nonneg hx.1 (le_of_lt hxm)) ((div_le_one hxm).mpr hx.2) (le_of_lt hβ)
  linarith

private lemma integral_algCore_zero_to {xm β x : ℝ} (hβ : 0 < β) (hxm : 0 < xm) (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, algCore t xm β = x * ((2 * β + 2 - (x / xm) ^ β) / (β + 1)) := by
  have hcongr : EqOn (fun t ↦ algCore t xm β) (fun t ↦ 2 - xm ^ (-β) * t ^ β) (uIcc 0 x) := by
    intro t ht
    rw [uIcc_of_le hx] at ht
    dsimp only
    rw [algCore_def, div_rpow ht.1 (le_of_lt hxm), rpow_neg (le_of_lt hxm), div_eq_mul_inv]; ring
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), zero_rpow (by linarith), sub_zero]
  have hpow : xm ^ (-β) * x ^ (β + 1) = x * (x / xm) ^ β := by
    rw [div_rpow hx (le_of_lt hxm), rpow_neg (le_of_lt hxm), rpow_add' hx (by linarith), rpow_one]
    ring
  have hβ1 : β + 1 ≠ 0 := by linarith
  calc
    x * 2 - xm ^ (-β) * (x ^ (β + 1) / (β + 1))
      = x * 2 - (xm ^ (-β) * x ^ (β + 1)) / (β + 1) := by ring
    _ = x * 2 - (x * (x / xm) ^ β) / (β + 1) := by rw [hpow]
    _ = x * ((2 * β + 2 - (x / xm) ^ β) / (β + 1)) := by field_simp [hβ1]

private lemma integral_algCore {xm β : ℝ} (hβ : 0 < β) (hxm : 0 < xm) :
    ∫ x in (0 : ℝ)..xm, algCore x xm β = xm * ((2 * β + 1) / (β + 1)) := by
  rw [integral_algCore_zero_to hβ hxm (le_of_lt hxm), div_self (ne_of_gt hxm), one_rpow]
  congr 1; ring

private lemma algCore_denom_pos {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) : 0 < 2 * α * β - β + α := by
  nlinarith

/-- Normalization constant for the algebraic-core piece-wise Pareto distribution. -/
theorem normalizationConst_algCore {α xm β : ℝ} (hα : 1 < α) (hβ : 0 < β) (hxm : 0 < xm) :
    normalizationConst algCore α xm β = (1 / xm) * (((α - 1) * (β + 1)) / (2 * α * β - β + α)) := by
  have hα1 : α - 1 ≠ 0 := by linarith
  have hβ1 : β + 1 ≠ 0 := by linarith
  have hden : 2 * α * β - β + α ≠ 0 := ne_of_gt (algCore_denom_pos hα hβ)
  rw [normalizationConst_def, integral_algCore hβ hxm]
  have hsum : xm / (α - 1) + xm * ((2 * β + 1) / (β + 1)) =
      xm * ((2 * α * β - β + α) / ((α - 1) * (β + 1))) := by field_simp [hα1, hβ1]; ring
  rw [hsum]; field_simp [ne_of_gt hxm, hα1, hβ1, hden]

/-- Strict positivity of the normalization constant for the algebraic-core distribution. -/
theorem normalizationConst_algCore_pos {α xm β : ℝ} (hα : 1 < α) (hβ : 0 < β) (hxm : 0 < xm) :
    0 < normalizationConst algCore α xm β := by
  rw [normalizationConst_algCore hα hβ hxm]
  exact mul_pos (one_div_pos.mpr hxm)
    (div_pos (mul_pos (by linarith) (by linarith)) (algCore_denom_pos hα hβ))

/-- `algParetoMeasure α xm β` is a probability measure for `1 < α`, `0 < β`, and `0 < xm`. -/
theorem isProbabilityMeasure_algParetoMeasure {α xm β : ℝ}
    (hα : 1 < α) (hβ : 0 < β) (hxm : 0 < xm) :
    IsProbabilityMeasure (algParetoMeasure α xm β) := by
  rw [algParetoMeasure_def]
  refine isProbabilityMeasure_piecewiseParetoMeasure hα hxm (intervalIntegrable_algCore hβ)
    (fun x hx ↦ algCore_nonneg_of_mem_Icc hβ hxm hx) ?_
  have hpos := normalizationConst_algCore_pos hα hβ hxm
  rw [normalizationConst_def] at hpos
  exact inv_pos.mp hpos

/-- Derivative of the algebraic-core log-likelihood with respect to the tail exponent $\alpha$. -/
theorem hasDerivAt_algParetoLogLikelihood_alpha {ι : Type*} [Fintype ι]
    {α xm β : ℝ} (hα : 1 < α) (hβ : 0 < β) (hxm : 0 < xm) (x : ι → ℝ) :
    HasDerivAt (fun a ↦ piecewiseParetoLogLikelihood algCore a xm β x)
      (-((tailSet x xm).card : ℝ) * sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x +
        (Fintype.card ι : ℝ) * ((β + 1) / ((α - 1) * (2 * α * β - β + α)))) α := by
  have hev : ∀ᶠ a in 𝓝 α,
      piecewiseParetoLogLikelihood algCore a xm β x =
        (Fintype.card ι : ℝ) * (Real.log ((1 / xm) * (β + 1)) +
          Real.log (a - 1) - Real.log (2 * a * β - β + a)) -
        a * ((tailSet x xm).card : ℝ) * sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x +
        ((coreSet x xm).card : ℝ) *
          sampleMean (coreSet x xm) (fun t ↦ Real.log (algCore t xm β)) x := by
    filter_upwards [eventually_gt_nhds hα] with a ha
    rw [piecewiseParetoLogLikelihood_def, normalizationConst_algCore ha hβ hxm]
    have hc1 : 0 < (1 / xm) * (β + 1) := mul_pos (one_div_pos.mpr hxm) (by linarith)
    have ha1 : 0 < a - 1 := by linarith
    have hd : 0 < 2 * a * β - β + a := algCore_denom_pos ha hβ
    have heq : (1 / xm) * (((a - 1) * (β + 1)) / (2 * a * β - β + a)) =
        (((1 / xm) * (β + 1)) * (a - 1)) / (2 * a * β - β + a) := by ring
    rw [heq, Real.log_div (ne_of_gt (mul_pos hc1 ha1)) (ne_of_gt hd),
      Real.log_mul (ne_of_gt hc1) (ne_of_gt ha1)]
  have hd1 : HasDerivAt (fun a ↦ Real.log (a - 1)) (1 / (α - 1)) α :=
    ((hasDerivAt_id' α).sub_const 1).log (by linarith)
  have hd2 : HasDerivAt (fun a ↦ Real.log (2 * a * β - β + a))
      ((2 * β + 1) / (2 * α * β - β + α)) α := by
    have hlin : HasDerivAt (fun a ↦ 2 * a * β - β + a) ((2 * β + 1) * 1) α :=
      (((hasDerivAt_id' α).const_mul (2 * β + 1)).sub_const β).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun a ↦ by ring)
    exact (hlin.congr_deriv (mul_one _)).log (ne_of_gt (algCore_denom_pos hα hβ))
  have hdTail : HasDerivAt
      (fun a ↦ a * ((tailSet x xm).card : ℝ) *
        sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x)
      (((tailSet x xm).card : ℝ) * sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x) α := by
    simpa using ((hasDerivAt_id' α).mul_const _).mul_const _
  have hall :=
    ((((hd1.const_add (Real.log ((1 / xm) * (β + 1)))).sub hd2).const_mul
      (Fintype.card ι : ℝ)).sub hdTail).add_const
    (((coreSet x xm).card : ℝ) * sampleMean (coreSet x xm) (fun t ↦ Real.log (algCore t xm β)) x)
  refine (hall.congr_of_eventuallyEq hev).congr_deriv ?_
  have hdiff : (Fintype.card ι : ℝ) * (1 / (α - 1) - (2 * β + 1) / (2 * α * β - β + α)) =
      (Fintype.card ι : ℝ) * ((β + 1) / ((α - 1) * (2 * α * β - β + α))) := by
    have hα1 : α - 1 ≠ 0 := by linarith
    have hden : 2 * α * β - β + α ≠ 0 := ne_of_gt (algCore_denom_pos hα hβ)
    rw [div_sub_div _ _ hα1 hden,
      show 1 * (2 * α * β - β + α) - (α - 1) * (2 * β + 1) = β + 1 by ring]
  rw [hdiff]; ring

/-- Closed-form maximum-likelihood estimator $\hat{\alpha}$ for fixed $(\beta, x_{\min})$ in the
algebraic-core model, where $\lambda = (n_\Lambda / n)\langle \ln(x / x_{\min}) \rangle_\Lambda$. -/
noncomputable def algParetoAlphaHat (β lam : ℝ) : ℝ :=
  (3 * β + 1) / (4 * β + 2) +
    (1 / (4 * β + 2)) * Real.sqrt (((1 + β) * (4 + lam + β * (8 + lam))) / lam)

lemma algParetoAlphaHat_def (β lam : ℝ) :
    algParetoAlphaHat β lam =
      (3 * β + 1) / (4 * β + 2) +
        (1 / (4 * β + 2)) * Real.sqrt (((1 + β) * (4 + lam + β * (8 + lam))) / lam) := by
  rw [algParetoAlphaHat]

private lemma algPareto_discriminant_gt {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    (β + 1) ^ 2 < ((1 + β) * (4 + lam + β * (8 + lam))) / lam := by rw [lt_div_iff₀ hlam]; nlinarith

/-- For $\beta > 0$ and $\lambda > 0$, the estimator $\hat{\alpha}$ lies strictly in the valid
tail-exponent regime $\hat{\alpha} > 1$. -/
theorem one_lt_algParetoAlphaHat {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    1 < algParetoAlphaHat β lam := by
  have hsqrt : β + 1 < Real.sqrt (((1 + β) * (4 + lam + β * (8 + lam))) / lam) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ β + 1)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (algPareto_discriminant_gt hβ hlam)
  rw [algParetoAlphaHat_def]
  have h4 : 0 < 4 * β + 2 := by linarith
  rw [← sub_pos]
  have heq : (3 * β + 1) / (4 * β + 2) +
      (1 / (4 * β + 2)) * Real.sqrt (((1 + β) * (4 + lam + β * (8 + lam))) / lam) - 1 =
      (Real.sqrt (((1 + β) * (4 + lam + β * (8 + lam))) / lam) - (β + 1)) / (4 * β + 2) := by
    field_simp [ne_of_gt h4]; ring
  rw [heq]; exact div_pos (by linarith) h4

/-- The second quadratic root of the algebraic-core $\alpha$-score equation lies strictly below
$(3\beta + 1)/(4\beta + 2) < 1$ and is therefore outside the valid $\alpha > 1$ domain. -/
theorem algPareto_second_root_lt_one {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    (3 * β + 1) / (4 * β + 2) -
        (1 / (4 * β + 2)) * Real.sqrt (((1 + β) * (4 + lam + β * (8 + lam))) / lam) <
      (3 * β + 1) / (4 * β + 2) ∧ (3 * β + 1) / (4 * β + 2) < 1 := by
  have hdisc : 0 < ((1 + β) * (4 + lam + β * (8 + lam))) / lam :=
    lt_trans (sq_pos_of_pos (by linarith)) (algPareto_discriminant_gt hβ hlam)
  have h4 : 0 < 4 * β + 2 := by linarith
  refine ⟨?_, (div_lt_one h4).mpr (by linarith)⟩
  have hpos : 0 < (1 / (4 * β + 2)) * Real.sqrt (((1 + β) * (4 + lam + β * (8 + lam))) / lam) :=
    mul_pos (one_div_pos.mpr h4) (Real.sqrt_pos.mpr hdisc)
  linarith

/-- At $\alpha = \hat{\alpha}(\beta, \lambda)$ with $\lambda = (n_\Lambda / n) \langle
\ln(x / x_{\min}) \rangle_\Lambda > 0$, the algebraic-core $\alpha$-score derivative vanishes. -/
theorem hasDerivAt_algParetoLogLikelihood_alpha_eq_zero {ι : Type*} [Fintype ι]
    {xm β : ℝ} (hβ : 0 < β) (hxm : 0 < xm) (x : ι → ℝ)
    (hn : 0 < (Fintype.card ι : ℝ))
    (hlam : 0 < (((tailSet x xm).card : ℝ) / (Fintype.card ι : ℝ)) *
      sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x) :
    HasDerivAt (fun a ↦ piecewiseParetoLogLikelihood algCore a xm β x) 0
      (algParetoAlphaHat β ((((tailSet x xm).card : ℝ) / (Fintype.card ι : ℝ)) *
        sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x)) := by
  set lam := (((tailSet x xm).card : ℝ) / (Fintype.card ι : ℝ)) *
    sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x
  set α := algParetoAlphaHat β lam
  have hα : 1 < α := one_lt_algParetoAlphaHat hβ hlam
  refine (hasDerivAt_algParetoLogLikelihood_alpha hα hβ hxm x).congr_deriv ?_
  set S := Real.sqrt (((1 + β) * (4 + lam + β * (8 + lam))) / lam)
  have hdisc_nonneg : 0 ≤ ((1 + β) * (4 + lam + β * (8 + lam))) / lam :=
    le_of_lt (lt_trans (sq_pos_of_pos (by linarith)) (algPareto_discriminant_gt hβ hlam))
  have hsq : S ^ 2 = ((1 + β) * (4 + lam + β * (8 + lam))) / lam := Real.sq_sqrt hdisc_nonneg
  have h4 : 4 * β + 2 ≠ 0 := by linarith
  have hquad : lam * ((α - 1) * (2 * α * β - β + α)) = β + 1 := by
    have hα_eq : α = (3 * β + 1 + S) / (4 * β + 2) := by
      rw [show α = algParetoAlphaHat β lam from rfl, algParetoAlphaHat_def]; ring
    rw [hα_eq]
    calc
      lam * (((3 * β + 1 + S) / (4 * β + 2) - 1) *
          (2 * ((3 * β + 1 + S) / (4 * β + 2)) * β - β + (3 * β + 1 + S) / (4 * β + 2)))
        = (lam * (S ^ 2 - (β + 1) ^ 2)) / (4 * (2 * β + 1)) := by field_simp [h4]; ring
      _ = (lam * (((1 + β) * (4 + lam + β * (8 + lam))) / lam - (β + 1) ^ 2)) /
            (4 * (2 * β + 1)) := by rw [hsq]
      _ = β + 1 := by field_simp [ne_of_gt hlam, (show 2 * β + 1 ≠ 0 by linarith)]; ring
  set D := 2 * α * β - β + α
  have hD : D ≠ 0 := ne_of_gt (algCore_denom_pos hα hβ)
  have hα1 : α - 1 ≠ 0 := by linarith
  have htail : ((tailSet x xm).card : ℝ) *
      sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x = (Fintype.card ι : ℝ) * lam := by
    simp only [lam]; field_simp [ne_of_gt hn]
  rw [neg_mul, htail]
  calc
    -((Fintype.card ι : ℝ) * lam) + (Fintype.card ι : ℝ) * ((β + 1) / ((α - 1) * D))
      = (Fintype.card ι : ℝ) * (β + 1 - lam * ((α - 1) * D)) / ((α - 1) * D) := by
          field_simp [hα1, hD]; ring
    _ = 0 := by rw [hquad, sub_self, mul_zero, zero_div]

private lemma hasDerivAt_log_algCore_xm {t xm β : ℝ}
    (ht : 0 < t) (hxm : 0 < xm) (htxm : t < xm) (hβ : 0 < β) :
    HasDerivAt (fun u ↦ Real.log (2 - (t / u) ^ β))
      ((β / xm) * (1 / (2 * (xm / t) ^ β - 1))) xm := by
  have hdiv : HasDerivAt (fun u ↦ t / u) (-t / xm ^ 2) xm := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv (ne_of_gt hxm)).const_mul t
  have hpow : HasDerivAt (fun u ↦ (t / u) ^ β)
      ((-t / xm ^ 2) * β * (t / xm) ^ (β - 1)) xm :=
    hdiv.rpow_const (Or.inl (ne_of_gt (div_pos ht hxm)))
  have hlt1 : (t / xm) ^ β < 1 :=
    rpow_lt_one (div_nonneg (le_of_lt ht) (le_of_lt hxm)) ((div_lt_one hxm).mpr htxm) hβ
  have h2pos : 0 < 2 - (t / xm) ^ β := by linarith
  refine ((hpow.const_sub 2).log (ne_of_gt h2pos)).congr_deriv ?_
  have hpow_id : (t / xm) ^ (β - 1) * (t / xm) = (t / xm) ^ β := by
    conv_rhs => rw [← sub_add_cancel β 1, rpow_add (div_pos ht hxm), rpow_one]
  have hinv_pow : (t / xm) ^ β * (xm / t) ^ β = 1 := by
    rw [← mul_rpow (div_nonneg (le_of_lt ht) (le_of_lt hxm))
      (div_nonneg (le_of_lt hxm) (le_of_lt ht)),
      div_mul_div_cancel₀ (ne_of_gt hxm), div_self (ne_of_gt ht), one_rpow]
  have h2xm : 2 * (xm / t) ^ β - 1 ≠ 0 := by
    have hgt1 : 1 < (xm / t) ^ β := one_lt_rpow ((one_lt_div ht).mpr htxm) hβ
    linarith
  have hnum : -((-t / xm ^ 2) * β * (t / xm) ^ (β - 1)) = (β / xm) * (t / xm) ^ β := by
    calc
      -((-t / xm ^ 2) * β * (t / xm) ^ (β - 1))
        = (β / xm) * ((t / xm) ^ (β - 1) * (t / xm)) := by field_simp [ne_of_gt hxm]
      _ = (β / xm) * (t / xm) ^ β := by rw [hpow_id]
  rw [hnum]
  have hne : (xm / t) ^ β ≠ 0 := ne_of_gt (rpow_pos_of_pos (div_pos hxm ht) β)
  calc
    (β / xm) * (t / xm) ^ β * (2 - (t / xm) ^ β)⁻¹
      = ((β / xm) * ((t / xm) ^ β * (xm / t) ^ β)) /
          ((2 - (t / xm) ^ β) * (xm / t) ^ β) := by field_simp [ne_of_gt h2pos, hne]
    _ = (β / xm) * (1 / (2 * (xm / t) ^ β - 1)) := by
        have hexp : (2 - (t / xm) ^ β) * (xm / t) ^ β = 2 * (xm / t) ^ β - 1 := by
          calc
            (2 - (t / xm) ^ β) * (xm / t) ^ β
              = 2 * (xm / t) ^ β - (t / xm) ^ β * (xm / t) ^ β := by ring
            _ = 2 * (xm / t) ^ β - 1 := by rw [hinv_pow]
        rw [hinv_pow, hexp, mul_one, mul_one_div]

/-- Derivative of the algebraic-core log-likelihood with respect to $x_{\min}$ on any open
subinterval $(a, b) \subseteq (0, \infty)$ containing no sample points (restoring the factor
$\beta$ in the core average term). -/
theorem hasDerivAt_algParetoLogLikelihood_xm {ι : Type*} [Fintype ι]
    {α xm β a b : ℝ} (hα : 1 < α) (hβ : 0 < β) (ha0 : 0 < a) (ha : a < xm) (hb : xm < b)
    (x : ι → ℝ) (hcover : ∀ i, x i ≤ a ∨ b ≤ x i)
    (hxS : ∀ i ∈ coreSet x xm, 0 < x i) :
    HasDerivAt (fun u ↦ piecewiseParetoLogLikelihood algCore α u β x)
      (-(Fintype.card ι : ℝ) / xm + α * ((tailSet x xm).card : ℝ) / xm +
        (β * ((coreSet x xm).card : ℝ) / xm) *
          sampleMean (coreSet x xm) (fun t ↦ 1 / (2 * (xm / t) ^ β - 1)) x) xm := by
  classical
  have hxm : 0 < xm := lt_trans ha0 ha
  have hev : ∀ᶠ u in 𝓝 xm,
      piecewiseParetoLogLikelihood algCore α u β x =
        (Fintype.card ι : ℝ) * (-Real.log u +
          Real.log (((α - 1) * (β + 1)) / (2 * α * β - β + α))) -
        α * ((∑ i ∈ tailSet x xm, Real.log (x i)) - ((tailSet x xm).card : ℝ) * Real.log u) +
        ∑ i ∈ coreSet x xm, Real.log (2 - (x i / u) ^ β) := by
    filter_upwards [Ioo_mem_nhds ha hb] with u hu
    have hu0 : 0 < u := lt_trans ha0 hu.1
    have htail_eq : tailSet x u = tailSet x xm :=
      (tailSet_eq_of_mem_Ico hcover (le_of_lt hu.1) hu.2).trans
        (tailSet_eq_of_mem_Ico hcover (le_of_lt ha) hb).symm
    have hcore_eq : coreSet x u = coreSet x xm :=
      (coreSet_eq_of_mem_Ico hcover (le_of_lt hu.1) hu.2).trans
        (coreSet_eq_of_mem_Ico hcover (le_of_lt ha) hb).symm
    rw [piecewiseParetoLogLikelihood_def, normalizationConst_algCore hα hβ hu0]
    have hc1 : 0 < ((α - 1) * (β + 1)) / (2 * α * β - β + α) :=
      div_pos (mul_pos (by linarith) (by linarith)) (algCore_denom_pos hα hβ)
    rw [Real.log_mul (ne_of_gt (one_div_pos.mpr hu0)) (ne_of_gt hc1),
      one_div, Real.log_inv, htail_eq, hcore_eq]
    have htail_sum : ((tailSet x xm).card : ℝ) *
        sampleMean (tailSet x xm) (fun t ↦ Real.log (t / u)) x =
        (∑ i ∈ tailSet x xm, Real.log (x i)) - ((tailSet x xm).card : ℝ) * Real.log u := by
      rcases (tailSet x xm).eq_empty_or_nonempty with hemp | hne
      · simp [hemp, sampleMean_def]
      · rw [card_mul_sampleMean hne]
        have hcongr : ∀ i ∈ tailSet x xm, Real.log (x i / u) = Real.log (x i) - Real.log u :=
          fun i hi ↦ Real.log_div (ne_of_gt (lt_trans hxm (mem_tailSet.mp hi))) (ne_of_gt hu0)
        rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_comm]
    have hcore_sum : ((coreSet x xm).card : ℝ) *
        sampleMean (coreSet x xm) (fun t ↦ Real.log (algCore t u β)) x =
        ∑ i ∈ coreSet x xm, Real.log (2 - (x i / u) ^ β) := by
      rcases (coreSet x xm).eq_empty_or_nonempty with hemp | hne
      · simp [hemp, sampleMean_def]
      · rw [card_mul_sampleMean hne]; simp only [algCore_def]
    rw [mul_assoc α, htail_sum, hcore_sum]
  have hd1 : HasDerivAt (fun u ↦ (Fintype.card ι : ℝ) * (-Real.log u +
      Real.log (((α - 1) * (β + 1)) / (2 * α * β - β + α))))
      ((Fintype.card ι : ℝ) * (-xm⁻¹)) xm :=
    (((hasDerivAt_log (ne_of_gt hxm)).neg.add_const _).const_mul (Fintype.card ι : ℝ))
  have hd2 : HasDerivAt (fun u ↦ α * ((∑ i ∈ tailSet x xm, Real.log (x i)) -
      ((tailSet x xm).card : ℝ) * Real.log u))
      (α * (-(((tailSet x xm).card : ℝ) * xm⁻¹))) xm :=
    (((hasDerivAt_log (ne_of_gt hxm)).const_mul ((tailSet x xm).card : ℝ)).const_sub _).const_mul α
  have hd3 : HasDerivAt (fun u ↦ ∑ i ∈ coreSet x xm, Real.log (2 - (x i / u) ^ β))
      (∑ i ∈ coreSet x xm, (β / xm) * (1 / (2 * (xm / x i) ^ β - 1))) xm := by
    refine HasDerivAt.fun_sum fun i hi ↦ ?_
    have hxi_le_xm : x i ≤ xm := mem_coreSet.mp hi
    have hxi_le : x i ≤ a := (hcover i).elim id fun hge ↦ by linarith
    exact hasDerivAt_log_algCore_xm (hxS i hi) hxm (lt_of_le_of_lt hxi_le ha) hβ
  refine ((hd1.sub hd2).add hd3).congr_of_eventuallyEq hev |>.congr_deriv ?_
  have hcore_mean : ∑ i ∈ coreSet x xm, (β / xm) * (1 / (2 * (xm / x i) ^ β - 1)) =
      (β * ((coreSet x xm).card : ℝ) / xm) *
        sampleMean (coreSet x xm) (fun t ↦ 1 / (2 * (xm / t) ^ β - 1)) x := by
    rw [← Finset.mul_sum]
    rcases (coreSet x xm).eq_empty_or_nonempty with hemp | hne
    · simp [hemp, sampleMean_def]
    · rw [← card_mul_sampleMean hne (fun t ↦ 1 / (2 * (xm / t) ^ β - 1)) x]; ring
  rw [hcore_mean]; ring

/-- Repaired interior $x_{\min}$-stationarity equation for `alg-Pareto`
(`\label{eq:xmin_estimator}`, restoring both the factor $\beta$ on the core average and the
$+$ sign on $(n_\Lambda / n_S) \hat{\alpha}$). -/
theorem algPareto_xmin_estimator_iff {n nΛ nS xm α β coreAvg : ℝ}
    (hxm : xm ≠ 0) (hnS : nS ≠ 0) :
    -n / xm + α * nΛ / xm + (β * nS / xm) * coreAvg = 0 ↔
      β * coreAvg - n / nS + (nΛ / nS) * α = 0 := by
  have h1 : -n / xm + α * nΛ / xm + (β * nS / xm) * coreAvg =
      (-n + α * nΛ + β * nS * coreAvg) / xm := by ring
  have h2 : β * coreAvg - n / nS + (nΛ / nS) * α =
      (-n + α * nΛ + β * nS * coreAvg) / nS := by field_simp [hnS]; ring
  rw [h1, h2, div_eq_zero_iff, div_eq_zero_iff]
  simp [hxm, hnS]

/-- Counterexample showing both discrepancies in the compiled $x_{\min}$-derivative and
estimator equations (`main.tex` lines 530, 536–543): at $\alpha = 2, \beta = 2, x_{\min} = 1$ on
$x = (1/2, 2)$, the true derivative is $2 / 7$ rather than $1 / 7$, and the literal
`\label{eq:xmin_estimator}` LHS evaluates to $-27 / 7 \ne 0$. -/
theorem algPareto_dLdxm_missing_beta_counterexample :
    let x : Fin 2 → ℝ := ![1 / 2, 2]
    let coreAvg := sampleMean (coreSet x 1) (fun t ↦ 1 / (2 * (1 / t) ^ (2 : ℝ) - 1)) x
    let d_true : ℝ := -(Fintype.card (Fin 2) : ℝ) / 1 + 2 * ((tailSet x 1).card : ℝ) / 1 +
      (2 * ((coreSet x 1).card : ℝ) / 1) * coreAvg
    let d_paper : ℝ := -(Fintype.card (Fin 2) : ℝ) / 1 + 2 * ((tailSet x 1).card : ℝ) / 1 +
      (((coreSet x 1).card : ℝ) / 1) * coreAvg
    let eq45_paper : ℝ := coreAvg - (Fintype.card (Fin 2) : ℝ) / ((coreSet x 1).card : ℝ) -
      (((tailSet x 1).card : ℝ) / ((coreSet x 1).card : ℝ)) * 2
    HasDerivAt (fun u ↦ piecewiseParetoLogLikelihood algCore 2 u 2 x) d_true 1 ∧
      d_true ≠ d_paper ∧ eq45_paper ≠ 0 := by
  classical
  dsimp only
  let x : Fin 2 → ℝ := ![1 / 2, 2]
  have hcover : ∀ i : Fin 2, x i ≤ 1 / 2 ∨ 2 ≤ x i := by intro i; fin_cases i <;> simp [x]
  have htail_eq : tailSet x 1 = {1} := by
    ext i; fin_cases i
    · simp [x]; norm_num
    · simp [x]
  have hcore_eq : coreSet x 1 = {0} := by
    ext i; fin_cases i
    · simp [x]; norm_num
    · simp [x]
  have hxS : ∀ i ∈ coreSet x 1, 0 < x i := by
    intro i hi; rw [hcore_eq, Finset.mem_singleton] at hi; subst hi; norm_num [x]
  have hd := hasDerivAt_algParetoLogLikelihood_xm (α := 2) (xm := 1) (β := 2)
    (a := 1 / 2) (b := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) x hcover hxS
  refine ⟨hd, ?_, ?_⟩ <;>
    (simp only [htail_eq, hcore_eq, sampleMean_def, Finset.card_singleton, Nat.cast_one,
      Finset.sum_singleton, Fintype.card_fin, Nat.cast_ofNat, x, Matrix.cons_val_zero]; norm_num)

/-! ### Forced algebraic-core ($\beta = \alpha$) distribution -/

/-- Normalization constant for the forced algebraic-core distribution with $\beta = \alpha$. -/
theorem normalizationConst_algCore_self {α xm : ℝ} (hα : 1 < α) (hxm : 0 < xm) :
    normalizationConst algCore α xm α = (1 / xm) * ((α ^ 2 - 1) / (2 * α ^ 2)) := by
  rw [normalizationConst_algCore hα (by linarith) hxm]
  congr 1
  have hden : 2 * α * α - α + α ≠ 0 := by nlinarith
  have hden2 : 2 * α ^ 2 ≠ 0 := by nlinarith
  field_simp [hden, hden2]; ring

/-- Continuous differentiability ($C^1$ smoothness) of the forced algebraic-core density at the
transition threshold $x = x_{\min}$. -/
theorem hasDerivAt_algParetoPDFReal_self {α xm : ℝ} (hα : 1 < α) (hxm : 0 < xm) :
    HasDerivAt (algParetoPDFReal α xm α)
      (-(α * normalizationConst algCore α xm α) / xm) xm := by
  set C := normalizationConst algCore α xm α
  set f₁ : ℝ → ℝ := fun x ↦ C * (2 - (x / xm) ^ α)
  set f₂ : ℝ → ℝ := fun x ↦ C * (xm / x) ^ α
  have h1_deriv : HasDerivAt f₁ (-(α * C) / xm) xm := by
    have hdiv : HasDerivAt (fun x ↦ x / xm) (1 / xm) xm := by
      simpa using (hasDerivAt_id' xm).div_const xm
    have hpow : HasDerivAt (fun x ↦ (x / xm) ^ α) ((1 / xm) * α * (xm / xm) ^ (α - 1)) xm :=
      hdiv.rpow_const (Or.inl (ne_of_gt (div_pos hxm hxm)))
    refine (hpow.const_sub 2 |>.const_mul C).congr_deriv ?_
    rw [div_self (ne_of_gt hxm), one_rpow]; ring
  have h2_deriv : HasDerivAt f₂ (-(α * C) / xm) xm := by
    have hdiv : HasDerivAt (fun x ↦ xm / x) (-xm / xm ^ 2) xm := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv (ne_of_gt hxm)).const_mul xm
    have hpow : HasDerivAt (fun x ↦ (xm / x) ^ α) ((-xm / xm ^ 2) * α * (xm / xm) ^ (α - 1)) xm :=
      hdiv.rpow_const (Or.inl (ne_of_gt (div_pos hxm hxm)))
    refine (hpow.const_mul C).congr_deriv ?_
    rw [div_self (ne_of_gt hxm), one_rpow]
    field_simp [ne_of_gt hxm]
  have hleft : HasDerivWithinAt (algParetoPDFReal α xm α) (-(α * C) / xm) (Iic xm) xm := by
    refine h1_deriv.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · rw [eventuallyEq_nhdsWithin_iff]
      filter_upwards [Ioi_mem_nhds (half_lt_self hxm)] with x hx0 hx_le
      have hx_nonneg : 0 ≤ x := by linarith [mem_Ioi.mp hx0]
      rw [algParetoPDFReal_def, piecewiseParetoPDFReal_of_mem_Icc hx_nonneg hx_le, algCore_def]
    · dsimp only [f₁, C]
      rw [algParetoPDFReal_def, piecewiseParetoPDFReal_of_mem_Icc (le_of_lt hxm) le_rfl,
        algCore_def, div_self (ne_of_gt hxm), one_rpow]
  have hright : HasDerivWithinAt (algParetoPDFReal α xm α) (-(α * C) / xm) (Ici xm) xm := by
    refine h2_deriv.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · rw [eventuallyEq_nhdsWithin_iff]
      filter_upwards with x hx
      rcases eq_or_lt_of_le hx with rfl | hgt
      · dsimp only [f₂, C]
        rw [algParetoPDFReal_def, piecewiseParetoPDFReal_of_mem_Icc (le_of_lt hxm) le_rfl,
          algCore_def, div_self (ne_of_gt hxm), one_rpow]; ring
      · rw [algParetoPDFReal_def, piecewiseParetoPDFReal_of_gt hxm hgt]
    · dsimp only [f₂, C]
      rw [algParetoPDFReal_def, piecewiseParetoPDFReal_of_mem_Icc (le_of_lt hxm) le_rfl,
        algCore_def, div_self (ne_of_gt hxm), one_rpow]; ring
  have hunion := hleft.union hright
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion

/-- Continuity of the forced algebraic-core density at $x = x_{\min}$. -/
theorem continuousAt_algParetoPDFReal_self {α xm : ℝ} (hα : 1 < α) (hxm : 0 < xm) :
    ContinuousAt (algParetoPDFReal α xm α) xm :=
  (hasDerivAt_algParetoPDFReal_self hα hxm).continuousAt

/-- Expanded log-likelihood formula for the forced algebraic-core model ($\beta = \alpha$). -/
theorem forcedAlgParetoLogLikelihood_eq {ι : Type*} [Fintype ι]
    {α xm : ℝ} (hα : 1 < α) (hxm : 0 < xm) (x : ι → ℝ) :
    piecewiseParetoLogLikelihood algCore α xm α x =
      -(Fintype.card ι : ℝ) * Real.log xm +
        (Fintype.card ι : ℝ) * Real.log (α ^ 2 - 1) -
        (Fintype.card ι : ℝ) * (Real.log 2 + 2 * Real.log α) -
        α * ((tailSet x xm).card : ℝ) *
          sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x +
        ((coreSet x xm).card : ℝ) *
          sampleMean (coreSet x xm) (fun t ↦ Real.log (algCore t xm α)) x := by
  have hα0 : 0 < α := by linarith
  have hαsq : 0 < α ^ 2 - 1 := by nlinarith
  rw [piecewiseParetoLogLikelihood_def, normalizationConst_algCore_self hα hxm,
    Real.log_mul (ne_of_gt (one_div_pos.mpr hxm)) (ne_of_gt (div_pos hαsq (by positivity))),
    one_div, Real.log_inv, Real.log_div (ne_of_gt hαsq) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast; ring

private lemma hasDerivAt_log_algCore_self_alpha {t xm α : ℝ}
    (ht0 : 0 ≤ t) (htxm : t ≤ xm) (hxm : 0 < xm) (hα : 1 < α) :
    HasDerivAt (fun a ↦ Real.log (2 - (t / xm) ^ a))
      (-(Real.log (t / xm) / (2 * (t / xm) ^ (-α) - 1))) α := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · have hev : ∀ᶠ a in 𝓝 α, Real.log (2 - ((0 : ℝ) / xm) ^ a) = Real.log 2 := by
      filter_upwards [eventually_gt_nhds hα] with a ha
      rw [zero_div, zero_rpow (by linarith), sub_zero]
    refine ((hasDerivAt_const α (Real.log 2)).congr_of_eventuallyEq hev).congr_deriv ?_
    simp
  · have hq0 : 0 < t / xm := div_pos ht_pos hxm
    have hq1 : t / xm ≤ 1 := (div_le_one hxm).mpr htxm
    have hpow_lt : (t / xm) ^ α < 2 :=
      lt_of_le_of_lt (rpow_le_one (le_of_lt hq0) hq1 (by linarith)) (by norm_num)
    have hpow : HasDerivAt (fun a ↦ (t / xm) ^ a) (Real.log (t / xm) * 1 * (t / xm) ^ α) α :=
      (hasDerivAt_id' α).const_rpow hq0
    refine ((hpow.const_sub 2).log (by linarith)).congr_deriv ?_
    have hinv : (t / xm) ^ α * (t / xm) ^ (-α) = 1 := by
      rw [← rpow_add hq0, add_neg_cancel, rpow_zero]
    have hne : 2 * (t / xm) ^ (-α) - 1 ≠ 0 := by
      have hge1 : 1 ≤ (t / xm) ^ (-α) := by
        rw [rpow_neg (le_of_lt hq0)]
        exact (one_le_inv₀ (rpow_pos_of_pos hq0 α)).mpr
          (rpow_le_one (le_of_lt hq0) hq1 (by linarith))
      linarith
    have hpos_neg : (t / xm) ^ (-α) ≠ 0 := ne_of_gt (rpow_pos_of_pos hq0 (-α))
    calc
      -(Real.log (t / xm) * 1 * (t / xm) ^ α) / (2 - (t / xm) ^ α)
        = -(((t / xm) ^ α * (t / xm) ^ (-α)) * Real.log (t / xm)) /
            ((2 - (t / xm) ^ α) * (t / xm) ^ (-α)) := by
          field_simp [hne, hpos_neg, (show 2 - (t / xm) ^ α ≠ 0 by linarith)]
      _ = -(Real.log (t / xm) / (2 * (t / xm) ^ (-α) - 1)) := by
          have hexp : (2 - (t / xm) ^ α) * (t / xm) ^ (-α) = 2 * (t / xm) ^ (-α) - 1 := by
            calc
              (2 - (t / xm) ^ α) * (t / xm) ^ (-α)
                = 2 * (t / xm) ^ (-α) - (t / xm) ^ α * (t / xm) ^ (-α) := by ring
              _ = 2 * (t / xm) ^ (-α) - 1 := by rw [hinv]
          rw [hinv, hexp, one_mul, neg_div]

/-- Score derivative of the forced algebraic-core log-likelihood with respect to $\alpha$. -/
theorem hasDerivAt_forcedAlgParetoLogLikelihood_alpha {ι : Type*} [Fintype ι]
    {α xm : ℝ} (hα : 1 < α) (hxm : 0 < xm) (x : ι → ℝ)
    (hS_mem : ∀ i ∈ coreSet x xm, 0 ≤ x i ∧ x i ≤ xm) :
    HasDerivAt (fun a ↦ piecewiseParetoLogLikelihood algCore a xm a x)
      (-((tailSet x xm).card : ℝ) *
          sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x +
        2 * (Fintype.card ι : ℝ) * α / (α ^ 2 - 1) -
        2 * (Fintype.card ι : ℝ) / α -
        ((coreSet x xm).card : ℝ) *
          sampleMean (coreSet x xm) (fun t ↦ Real.log (t / xm) / (2 * (t / xm) ^ (-α) - 1)) x)
      α := by
  have hev : ∀ᶠ a in 𝓝 α,
      piecewiseParetoLogLikelihood algCore a xm a x =
        -(Fintype.card ι : ℝ) * Real.log xm +
          (Fintype.card ι : ℝ) * Real.log (a ^ 2 - 1) -
          (Fintype.card ι : ℝ) * (Real.log 2 + 2 * Real.log a) -
          a * ((tailSet x xm).card : ℝ) *
            sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x +
          ∑ i ∈ coreSet x xm, Real.log (2 - (x i / xm) ^ a) := by
    filter_upwards [eventually_gt_nhds hα] with a ha
    rw [forcedAlgParetoLogLikelihood_eq ha hxm x]
    congr 1
    rcases (coreSet x xm).eq_empty_or_nonempty with hemp | hne
    · simp [hemp, sampleMean_def]
    · rw [card_mul_sampleMean hne]
      simp only [algCore_def]
  have hd_sq : HasDerivAt (fun a ↦ Real.log (a ^ 2 - 1)) ((2 * α) * (α ^ 2 - 1)⁻¹) α := by
    have hpoly : HasDerivAt (fun a ↦ a ^ 2 - 1) (2 * α) α := by
      simpa using (hasDerivAt_pow 2 α).sub_const 1
    exact hpoly.log (by nlinarith)
  have hd_log : HasDerivAt (fun a ↦ Real.log 2 + 2 * Real.log a) (2 * α⁻¹) α := by
    simpa using ((hasDerivAt_log (by linarith : α ≠ 0)).const_mul 2).const_add (Real.log 2)
  have hd_tail : HasDerivAt (fun a ↦ a * ((tailSet x xm).card : ℝ) *
      sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x)
      (((tailSet x xm).card : ℝ) *
        sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x) α := by
    simpa using ((hasDerivAt_id' α).mul_const _).mul_const _
  have hd_core : HasDerivAt (fun a ↦ ∑ i ∈ coreSet x xm, Real.log (2 - (x i / xm) ^ a))
      (∑ i ∈ coreSet x xm, -(Real.log (x i / xm) / (2 * (x i / xm) ^ (-α) - 1))) α := by
    refine HasDerivAt.fun_sum fun i hi ↦ ?_
    obtain ⟨hxi0, hxixm⟩ := hS_mem i hi
    exact hasDerivAt_log_algCore_self_alpha hxi0 hxixm hxm hα
  have hall := (((((hd_sq.const_mul (Fintype.card ι : ℝ)).const_add
      (-(Fintype.card ι : ℝ) * Real.log xm)).sub
      (hd_log.const_mul (Fintype.card ι : ℝ))).sub hd_tail).add hd_core)
  refine (hall.congr_of_eventuallyEq hev).congr_deriv ?_
  have hcore_mean : ∑ i ∈ coreSet x xm,
      -(Real.log (x i / xm) / (2 * (x i / xm) ^ (-α) - 1)) =
      -(((coreSet x xm).card : ℝ) *
        sampleMean (coreSet x xm) (fun t ↦ Real.log (t / xm) / (2 * (t / xm) ^ (-α) - 1)) x) := by
    rw [Finset.sum_neg_distrib]
    congr 1
    rcases (coreSet x xm).eq_empty_or_nonempty with hemp | hne
    · simp [hemp, sampleMean_def]
    · rw [card_mul_sampleMean hne]
  rw [hcore_mean]; ring

/-! ### Uniform-core (`uni-Pareto`, $\beta = 0$) distribution -/

/-- Uniform-core kernel $\gamma(x, x_{\min}, 0) = 1$. -/
def uniCore (_ _ _ : ℝ) : ℝ := 1

lemma uniCore_def (x xm β : ℝ) : uniCore x xm β = 1 := by rw [uniCore]

/-- Real-valued probability density function of the uniform-core piece-wise Pareto
distribution. -/
noncomputable def uniParetoPDFReal (α xm x : ℝ) : ℝ := piecewiseParetoPDFReal uniCore α xm 0 x

lemma uniParetoPDFReal_def (α xm x : ℝ) :
    uniParetoPDFReal α xm x = piecewiseParetoPDFReal uniCore α xm 0 x := by rw [uniParetoPDFReal]

/-- Canonical probability measure of the uniform-core piece-wise Pareto distribution. -/
noncomputable def uniParetoMeasure (α xm : ℝ) : Measure ℝ := piecewiseParetoMeasure uniCore α xm 0

lemma uniParetoMeasure_def (α xm : ℝ) :
    uniParetoMeasure α xm = piecewiseParetoMeasure uniCore α xm 0 := by rw [uniParetoMeasure]

/-- Normalization constant for the uniform-core piece-wise Pareto distribution. -/
theorem normalizationConst_uniCore {α xm : ℝ} (hα : 1 < α) (hxm : 0 < xm) :
    normalizationConst uniCore α xm 0 = ((α - 1) / α) * (1 / xm) := by
  rw [normalizationConst_def]
  simp only [uniCore_def, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  have hα0 : α ≠ 0 := by linarith
  have hα1 : α - 1 ≠ 0 := by linarith
  have hsum : xm / (α - 1) + xm = xm * (α / (α - 1)) := by field_simp [hα1]; ring
  rw [hsum]; field_simp [ne_of_gt hxm, hα0, hα1]

/-- `uniParetoMeasure α xm` is a probability measure for `1 < α` and `0 < xm`. -/
theorem isProbabilityMeasure_uniParetoMeasure {α xm : ℝ} (hα : 1 < α) (hxm : 0 < xm) :
    IsProbabilityMeasure (uniParetoMeasure α xm) := by
  rw [uniParetoMeasure_def]
  refine isProbabilityMeasure_piecewiseParetoMeasure hα hxm intervalIntegrable_const
    (fun _ _ ↦ zero_le_one) ?_
  simp only [uniCore_def, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  exact add_pos (div_pos hxm (by linarith)) hxm

/-- Log-likelihood identity for the uniform-core piece-wise Pareto distribution. -/
theorem uniParetoLogLikelihood_eq {ι : Type*} [Fintype ι]
    {α xm : ℝ} (hα : 1 < α) (hxm : 0 < xm) (x : ι → ℝ) :
    piecewiseParetoLogLikelihood uniCore α xm 0 x =
      (Fintype.card ι : ℝ) * Real.log (((α - 1) / α) * (1 / xm)) -
        α * ((tailSet x xm).card : ℝ) *
          sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x := by
  rw [piecewiseParetoLogLikelihood_def, normalizationConst_uniCore hα hxm]
  simp [uniCore_def, sampleMean_def]

/-- Score derivative of the uniform-core log-likelihood with respect to $\alpha$. -/
theorem hasDerivAt_uniParetoLogLikelihood_alpha {ι : Type*} [Fintype ι]
    {α xm : ℝ} (hα : 1 < α) (hxm : 0 < xm) (x : ι → ℝ) :
    HasDerivAt (fun a ↦ piecewiseParetoLogLikelihood uniCore a xm 0 x)
      ((Fintype.card ι : ℝ) * (1 / (α - 1) - 1 / α) -
        ((tailSet x xm).card : ℝ) *
          sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x) α := by
  have hev : ∀ᶠ a in 𝓝 α,
      piecewiseParetoLogLikelihood uniCore a xm 0 x =
        (Fintype.card ι : ℝ) * (Real.log (a - 1) - Real.log a + Real.log (1 / xm)) -
        a * ((tailSet x xm).card : ℝ) *
          sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x := by
    filter_upwards [eventually_gt_nhds hα] with a ha
    rw [uniParetoLogLikelihood_eq ha hxm x,
      Real.log_mul (ne_of_gt (div_pos (by linarith) (by linarith)))
        (ne_of_gt (one_div_pos.mpr hxm)),
      Real.log_div (by linarith) (by linarith)]
  have hd1 : HasDerivAt (fun a ↦ Real.log (a - 1) - Real.log a + Real.log (1 / xm))
      (1 / (α - 1) - 1 / α) α :=
    ((((hasDerivAt_id' α).sub_const 1).log (by linarith)).sub
      ((hasDerivAt_id' α).log (by linarith))).add_const _
  have hd2 : HasDerivAt (fun a ↦ a * ((tailSet x xm).card : ℝ) *
      sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x)
      (((tailSet x xm).card : ℝ) *
        sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x) α := by
    simpa using ((hasDerivAt_id' α).mul_const _).mul_const _
  refine ((hd1.const_mul (Fintype.card ι : ℝ)).sub hd2).congr_of_eventuallyEq hev |>.congr_deriv ?_
  simp [one_div]

/-- Closed-form maximum-likelihood estimator $\hat{\alpha}$ for fixed $x_{\min}$ in the
uniform-core model. -/
noncomputable def uniParetoAlphaHat (n nΛ LΛ : ℝ) : ℝ :=
  1 / 2 + Real.sqrt (1 / 4 + n / (nΛ * LΛ))

lemma uniParetoAlphaHat_def (n nΛ LΛ : ℝ) :
    uniParetoAlphaHat n nΛ LΛ = 1 / 2 + Real.sqrt (1 / 4 + n / (nΛ * LΛ)) := by
  rw [uniParetoAlphaHat]

/-- For $n > 0$, $n_\Lambda > 0$, and $L_\Lambda > 0$, the uniform-core estimator satisfies
$\hat{\alpha} > 1$. -/
theorem one_lt_uniParetoAlphaHat {n nΛ LΛ : ℝ} (hn : 0 < n) (hnΛ : 0 < nΛ) (hL : 0 < LΛ) :
    1 < uniParetoAlphaHat n nΛ LΛ := by
  rw [uniParetoAlphaHat_def]
  have h4 : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlt : (1 / 2 : ℝ) < Real.sqrt (1 / 4 + n / (nΛ * LΛ)) := by
    rw [h4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [div_pos hn (mul_pos hnΛ hL)])
  linarith

/-- At $\alpha = \hat{\alpha}(n, n_\Lambda, \langle \ln(x / x_{\min}) \rangle_\Lambda)$, the
uniform-core $\alpha$-score derivative vanishes. -/
theorem hasDerivAt_uniParetoLogLikelihood_alpha_eq_zero {ι : Type*} [Fintype ι]
    {xm : ℝ} (hxm : 0 < xm) (x : ι → ℝ)
    (hn : 0 < (Fintype.card ι : ℝ))
    (hnΛ : 0 < ((tailSet x xm).card : ℝ))
    (hL : 0 < sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x) :
    HasDerivAt (fun a ↦ piecewiseParetoLogLikelihood uniCore a xm 0 x) 0
      (uniParetoAlphaHat (Fintype.card ι : ℝ) ((tailSet x xm).card : ℝ)
        (sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x)) := by
  set n := (Fintype.card ι : ℝ)
  set nΛ := ((tailSet x xm).card : ℝ)
  set LΛ := sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x
  set α := uniParetoAlphaHat n nΛ LΛ
  have hα : 1 < α := one_lt_uniParetoAlphaHat hn hnΛ hL
  refine (hasDerivAt_uniParetoLogLikelihood_alpha hα hxm x).congr_deriv ?_
  have hsq : Real.sqrt (1 / 4 + n / (nΛ * LΛ)) ^ 2 = 1 / 4 + n / (nΛ * LΛ) :=
    Real.sq_sqrt (by linarith [div_pos hn (mul_pos hnΛ hL)])
  have hprod : α * (α - 1) = n / (nΛ * LΛ) := by
    have hα_sub : α - 1 / 2 = Real.sqrt (1 / 4 + n / (nΛ * LΛ)) := by
      simp only [α, uniParetoAlphaHat_def]; ring
    calc
      α * (α - 1) = (α - 1 / 2) ^ 2 - 1 / 4 := by ring
      _ = n / (nΛ * LΛ) := by rw [hα_sub, hsq]; ring
  have hα0 : α ≠ 0 := by linarith
  have hα1 : α - 1 ≠ 0 := by linarith
  calc
    n * (1 / (α - 1) - 1 / α) - nΛ * LΛ
      = n / (α * (α - 1)) - nΛ * LΛ := by field_simp [hα0, hα1]; ring
    _ = 0 := by rw [hprod]; field_simp [ne_of_gt hnΛ, ne_of_gt hL]; ring

/-- Derivative of the uniform-core log-likelihood with respect to $x_{\min}$ on any open
subinterval $(a, b) \subseteq (0, \infty)$ containing no sample points. -/
theorem hasDerivAt_uniParetoLogLikelihood_xm {ι : Type*} [Fintype ι]
    {α xm a b : ℝ} (hα : 1 < α) (ha0 : 0 < a) (ha : a < xm) (hb : xm < b)
    (x : ι → ℝ) (hcover : ∀ i, x i ≤ a ∨ b ≤ x i)
    (hΛ_mem : ∀ i ∈ tailSet x xm, xm < x i) :
    HasDerivAt (fun u ↦ piecewiseParetoLogLikelihood uniCore α u 0 x)
      (-(Fintype.card ι : ℝ) * (1 / xm) + α * ((tailSet x xm).card : ℝ) * (1 / xm)) xm := by
  have hxm : 0 < xm := lt_trans ha0 ha
  have hev : ∀ᶠ u in 𝓝 xm,
      piecewiseParetoLogLikelihood uniCore α u 0 x =
        (Fintype.card ι : ℝ) * (Real.log ((α - 1) / α) - Real.log u) -
        α * ((∑ i ∈ tailSet x xm, Real.log (x i)) - ((tailSet x xm).card : ℝ) * Real.log u) := by
    filter_upwards [Ioo_mem_nhds ha hb] with u hu
    have hu0 : 0 < u := lt_trans ha0 hu.1
    have htail_eq : tailSet x u = tailSet x xm :=
      (tailSet_eq_of_mem_Ico hcover (le_of_lt hu.1) hu.2).trans
        (tailSet_eq_of_mem_Ico hcover (le_of_lt ha) hb).symm
    rw [uniParetoLogLikelihood_eq hα hu0 x,
      Real.log_mul (ne_of_gt (div_pos (by linarith) (by linarith)))
        (ne_of_gt (one_div_pos.mpr hu0)),
      one_div, Real.log_inv, htail_eq]
    have htail_sum : ((tailSet x xm).card : ℝ) *
        sampleMean (tailSet x xm) (fun t ↦ Real.log (t / u)) x =
        (∑ i ∈ tailSet x xm, Real.log (x i)) - ((tailSet x xm).card : ℝ) * Real.log u := by
      rcases (tailSet x xm).eq_empty_or_nonempty with hemp | hne
      · simp [hemp, sampleMean_def]
      · rw [card_mul_sampleMean hne]
        have hcongr : ∀ i ∈ tailSet x xm, Real.log (x i / u) = Real.log (x i) - Real.log u :=
          fun i hi ↦ Real.log_div (ne_of_gt (lt_trans hxm (hΛ_mem i hi))) (ne_of_gt hu0)
        rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_comm]
    rw [mul_assoc α, htail_sum]; ring
  have hd1 : HasDerivAt (fun u ↦ (Fintype.card ι : ℝ) * (Real.log ((α - 1) / α) - Real.log u))
      ((Fintype.card ι : ℝ) * (-xm⁻¹)) xm :=
    ((hasDerivAt_log (ne_of_gt hxm)).const_sub _).const_mul (Fintype.card ι : ℝ)
  have hd2 : HasDerivAt (fun u ↦ α * ((∑ i ∈ tailSet x xm, Real.log (x i)) -
      ((tailSet x xm).card : ℝ) * Real.log u))
      (α * (-(((tailSet x xm).card : ℝ) * xm⁻¹))) xm :=
    (((hasDerivAt_log (ne_of_gt hxm)).const_mul ((tailSet x xm).card : ℝ)).const_sub _).const_mul α
  refine (hd1.sub hd2).congr_of_eventuallyEq hev |>.congr_deriv ?_
  simp [one_div]; ring

/-- Interior critical point $(\hat{\alpha}, \hat{x}_{\min}) = (n / n_\Lambda,
\exp(\langle \ln x \rangle_\Lambda - n_\Lambda / (n - n_\Lambda)))$ of the uniform-core
log-likelihood equations on constant-$(\Lambda, S)$ intervals. -/
theorem uniPareto_interior_critical_point {n nΛ meanLnXΛ : ℝ}
    (hnΛ : 0 < nΛ) (hn : nΛ < n) :
    let α_hat := n / nΛ
    let xm_hat := Real.exp (meanLnXΛ - nΛ / (n - nΛ))
    1 < α_hat ∧ 0 < xm_hat ∧
      n * (1 / (α_hat - 1) - 1 / α_hat) - nΛ * (meanLnXΛ - Real.log xm_hat) = 0 ∧
      -n * (1 / xm_hat) + α_hat * nΛ * (1 / xm_hat) = 0 := by
  dsimp only
  have hα : 1 < n / nΛ := (one_lt_div hnΛ).mpr hn
  refine ⟨hα, Real.exp_pos _, ?_, ?_⟩
  · rw [Real.log_exp]
    have hn_ne : n ≠ 0 := ne_of_gt (lt_trans hnΛ hn)
    have hα0 : n / nΛ ≠ 0 := ne_of_gt (lt_trans zero_lt_one hα)
    have hα1 : n / nΛ - 1 ≠ 0 := by linarith
    have hsub : n - nΛ ≠ 0 := by linarith
    field_simp [hn_ne, ne_of_gt hnΛ, hsub, hα0, hα1]; ring
  · field_simp [ne_of_gt hnΛ, ne_of_gt (Real.exp_pos _)]; ring

/-- Exact second partial derivatives of the uniform-core log-likelihood on constant-$(\Lambda, S)$
intervals. -/
theorem uniPareto_hessian_derivs {n nΛ meanLnXΛ α xm : ℝ}
    (hα : 1 < α) (hxm : 0 < xm) :
    HasDerivAt (fun a ↦ n * (1 / (a - 1) - 1 / a) - nΛ * (meanLnXΛ - Real.log xm))
      (-(2 * α - 1) * n / (α ^ 2 * (α - 1) ^ 2)) α ∧
    HasDerivAt (fun u ↦ n * (1 / (α - 1) - 1 / α) - nΛ * (meanLnXΛ - Real.log u))
      (nΛ / xm) xm ∧
    HasDerivAt (fun a ↦ -n * (1 / xm) + a * nΛ * (1 / xm)) (nΛ / xm) α ∧
    HasDerivAt (fun u ↦ -n * (1 / u) + α * nΛ * (1 / u)) ((n - α * nΛ) / xm ^ 2) xm := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hd1 : HasDerivAt (fun a ↦ (a - 1)⁻¹) (-1 / (α - 1) ^ 2) α := by
      refine ((hasDerivAt_inv (by linarith : α - 1 ≠ 0)).comp α
        ((hasDerivAt_id' α).sub_const 1)).congr_deriv ?_
      ring
    have hd2 : HasDerivAt (fun a ↦ a⁻¹) (-1 / α ^ 2) α :=
      (hasDerivAt_inv (by linarith : α ≠ 0)).congr_deriv (by ring)
    have hcongr : (fun a ↦ n * (1 / (a - 1) - 1 / a) - nΛ * (meanLnXΛ - Real.log xm)) =
        (fun a ↦ n * ((a - 1)⁻¹ - a⁻¹) - nΛ * (meanLnXΛ - Real.log xm)) := by
      ext a; simp only [one_div]
    rw [hcongr]
    refine (((hd1.sub hd2).const_mul n).sub_const _).congr_deriv ?_
    have hα0 : α ≠ 0 := by linarith
    have hα1 : α - 1 ≠ 0 := by linarith
    field_simp [hα0, hα1]; ring
  · refine
      (((hasDerivAt_log (ne_of_gt hxm)).const_sub _).const_mul nΛ |>.const_sub _).congr_deriv ?_
    ring
  · refine (((hasDerivAt_id' α).mul_const nΛ).mul_const (1 / xm) |>.const_add _).congr_deriv ?_
    ring
  · have hinv : HasDerivAt (fun u ↦ u⁻¹) (-1 / xm ^ 2) xm :=
      (hasDerivAt_inv (ne_of_gt hxm)).congr_deriv (by ring)
    have hcongr : (fun u ↦ -n * (1 / u) + α * nΛ * (1 / u)) =
        (fun u ↦ -n * u⁻¹ + α * nΛ * u⁻¹) := by ext u; simp only [one_div]
    rw [hcongr]
    refine ((hinv.const_mul (-n)).add (hinv.const_mul (α * nΛ))).congr_deriv ?_
    ring

/-- At $(\hat{\alpha}, \hat{x}_{\min})$ where $\hat{\alpha} n_\Lambda = n$, the uniform-core
Hessian satisfies $H_{x_{\min} x_{\min}} = 0$ and
$\det(H) = -n_\Lambda^2 e^{-2 \ln \hat{x}_{\min}} < 0$. -/
theorem uniPareto_hessian_det_neg {n nΛ logXmHat : ℝ} (hnΛ : 0 < nΛ) :
    let α_hat := n / nΛ
    let xm_hat := Real.exp logXmHat
    let H_αα := -(2 * α_hat - 1) * n / (α_hat ^ 2 * (α_hat - 1) ^ 2)
    let H_αxm := nΛ / xm_hat
    let H_xmxm := (n - α_hat * nΛ) / xm_hat ^ 2
    H_xmxm = 0 ∧
      H_αα * H_xmxm - H_αxm ^ 2 = -nΛ ^ 2 * Real.exp (-2 * logXmHat) ∧
      H_αα * H_xmxm - H_αxm ^ 2 < 0 := by
  dsimp only
  have h0 : (n - n / nΛ * nΛ) / Real.exp logXmHat ^ 2 = 0 := by
    rw [div_mul_cancel₀ _ (ne_of_gt hnΛ), sub_self, zero_div]
  refine ⟨h0, ?_, ?_⟩
  · rw [h0, mul_zero, zero_sub]
    have hexp : Real.exp (-2 * logXmHat) = (Real.exp logXmHat ^ 2)⁻¹ := by
      rw [show -2 * logXmHat = -(2 * logXmHat) by ring, Real.exp_neg,
        show 2 * logXmHat = (2 : ℕ) * logXmHat by norm_num, Real.exp_nat_mul]
    rw [hexp]; ring
  · rw [h0, mul_zero, zero_sub]
    exact neg_lt_zero.mpr (sq_pos_of_pos (div_pos hnΛ (Real.exp_pos logXmHat)))

/-! ### Properties of the algebraic-core distribution -/

private lemma integral_pow_mul_algCore {xm β : ℝ} {k : ℕ} (hβ : 0 < β) (hxm : 0 < xm) :
    ∫ x in (0 : ℝ)..xm, x ^ k * algCore x xm β =
      xm ^ (k + 1) * (2 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + β + 1)) := by
  have hcongr : EqOn (fun x ↦ x ^ k * algCore x xm β)
      (fun x ↦ 2 * x ^ k - xm ^ (-β) * x ^ ((k : ℝ) + β)) (uIcc 0 xm) := by
    intro x hx
    rw [uIcc_of_le (le_of_lt hxm)] at hx
    dsimp only
    rw [algCore_def, div_rpow hx.1 (le_of_lt hxm), rpow_neg (le_of_lt hxm),
      rpow_add' hx.1 (by positivity), rpow_natCast]; ring
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub
      ((Continuous.intervalIntegrable (continuous_pow k) 0 xm).const_mul 2)
      ((intervalIntegral.intervalIntegrable_rpow'
        (by linarith [Nat.cast_nonneg (α := ℝ) k])).const_mul _),
    intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
    intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) k])),
    zero_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]), sub_zero]
  have hpow : xm ^ (-β) * xm ^ ((k : ℝ) + β + 1) = xm ^ (k + 1) := by
    rw [← rpow_add hxm, ← rpow_natCast xm (k + 1)]; push_cast; ring_nf
  calc
    2 * (xm ^ (k + 1) / (↑k + 1)) - xm ^ (-β) * (xm ^ ((k : ℝ) + β + 1) / ((k : ℝ) + β + 1))
      = 2 * (xm ^ (k + 1) / (↑k + 1)) -
          (xm ^ (-β) * xm ^ ((k : ℝ) + β + 1)) / ((k : ℝ) + β + 1) := by ring
    _ = xm ^ (k + 1) * (2 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + β + 1)) := by rw [hpow]; ring

/-- First moment (mean) and integrability of the algebraic-core distribution for $\alpha > 2$. -/
theorem integral_algParetoMeasure {α xm β : ℝ} (hα : 2 < α) (hβ : 0 < β) (hxm : 0 < xm) :
    Integrable id (algParetoMeasure α xm β) ∧
      ∫ x, x ∂(algParetoMeasure α xm β) =
        xm * (((α - 1) * (β + 1) * (β + (α - 2) * (β + 1) + 2)) /
          ((α - 2) * (β + 2) * (2 * α * β + α - β))) := by
  have hk_int : IntervalIntegrable (fun x ↦ x ^ 1 * algCore x xm β) volume 0 xm := by
    simpa using (intervalIntegrable_algCore hβ).continuousOn_mul continuous_id.continuousOn
  have hk1 : ((1 : ℕ) : ℝ) + 1 < α := by norm_num; linarith
  have hmom := integral_pow_piecewiseParetoMeasure hk1 hxm
    (le_of_lt (normalizationConst_algCore_pos (by linarith) hβ hxm))
    (continuous_algCore hβ).measurable
    (fun x hx ↦ algCore_nonneg_of_mem_Icc hβ hxm hx) hk_int
  rw [algParetoMeasure_def]
  have hint := hmom.1; simp only [pow_one] at hint
  refine ⟨hint, ?_⟩
  have hval := hmom.2; simp only [pow_one] at hval
  rw [hval, show (∫ x in (0 : ℝ)..xm, x * algCore x xm β) =
      ∫ x in (0 : ℝ)..xm, x ^ 1 * algCore x xm β by simp,
    integral_pow_mul_algCore hβ hxm, normalizationConst_algCore (by linarith) hβ hxm]
  rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num, show ((1 : ℕ) : ℝ) + β + 1 = β + 2 by ring,
    show α - (1 : ℕ) - 1 = α - 2 by ring]
  have h1 : xm ^ 2 * (2 / 2 - 1 / (β + 2)) + xm ^ 2 / (α - 2) =
      xm ^ 2 * ((β + (α - 2) * (β + 1) + 2) / ((α - 2) * (β + 2))) := by
    field_simp [(show α - 2 ≠ 0 by linarith), (show β + 2 ≠ 0 by linarith)]; ring
  have hden : 2 * α * β - β + α = 2 * α * β + α - β := by ring
  rw [h1, hden]; field_simp [ne_of_gt hxm]

/-- Second moment and integrability of the algebraic-core distribution for $\alpha > 3$. -/
theorem integral_sq_algParetoMeasure {α xm β : ℝ} (hα : 3 < α) (hβ : 0 < β) (hxm : 0 < xm) :
    Integrable (fun x : ℝ ↦ x ^ 2) (algParetoMeasure α xm β) ∧
      ∫ x, x ^ 2 ∂(algParetoMeasure α xm β) =
        xm ^ 2 * (((α - 1) * (β + 1) * (3 * β + (α - 3) * (2 * β + 3) + 9)) /
          (3 * (α - 3) * (β + 3) * (2 * α * β + α - β))) := by
  have hk_int : IntervalIntegrable (fun x ↦ x ^ 2 * algCore x xm β) volume 0 xm := by
    simpa using (intervalIntegrable_algCore hβ).continuousOn_mul (continuous_pow 2).continuousOn
  have hk2 : ((2 : ℕ) : ℝ) + 1 < α := by norm_num; linarith
  have hmom := integral_pow_piecewiseParetoMeasure hk2 hxm
    (le_of_lt (normalizationConst_algCore_pos (by linarith) hβ hxm))
    (continuous_algCore hβ).measurable
    (fun x hx ↦ algCore_nonneg_of_mem_Icc hβ hxm hx) hk_int
  rw [algParetoMeasure_def]
  refine ⟨hmom.1, ?_⟩
  rw [hmom.2, integral_pow_mul_algCore hβ hxm, normalizationConst_algCore (by linarith) hβ hxm]
  rw [show (2 : ℕ) + 1 = 3 by rfl, show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num,
    show ((2 : ℕ) : ℝ) + β + 1 = β + 3 by ring, show α - (2 : ℕ) - 1 = α - 3 by ring]
  have h1 : xm ^ 3 * (2 / 3 - 1 / (β + 3)) + xm ^ 3 / (α - 3) =
      xm ^ 3 * ((3 * β + (α - 3) * (2 * β + 3) + 9) / (3 * (α - 3) * (β + 3))) := by
    field_simp [(show α - 3 ≠ 0 by linarith), (show β + 3 ≠ 0 by linarith)]; ring
  have hden : 2 * α * β - β + α = 2 * α * β + α - β := by ring
  rw [h1, hden]; field_simp [ne_of_gt hxm]

/-- Cumulative distribution function of the algebraic-core piece-wise Pareto distribution. -/
noncomputable def algParetoCDF (α xm β x : ℝ) : ℝ :=
  if x < 0 then 0
  else if x ≤ xm then
    (x / xm) * (2 * β + 2 - (x / xm) ^ β) * ((α - 1) / (2 * α * β + α - β))
  else
    1 - ((β + 1) / (2 * α * β + α - β)) * (xm / x) ^ (α - 1)

lemma algParetoCDF_def (α xm β x : ℝ) :
    algParetoCDF α xm β x = if x < 0 then 0 else if x ≤ xm then
      (x / xm) * (2 * β + 2 - (x / xm) ^ β) * ((α - 1) / (2 * α * β + α - β))
    else 1 - ((β + 1) / (2 * α * β + α - β)) * (xm / x) ^ (α - 1) := by rw [algParetoCDF]

@[simp]
lemma algParetoCDF_of_neg {α xm β x : ℝ} (hx : x < 0) : algParetoCDF α xm β x = 0 := by
  simp [algParetoCDF_def, hx]

@[simp]
lemma algParetoCDF_of_mem_Icc {α xm β x : ℝ} (hx0 : 0 ≤ x) (hxm : x ≤ xm) :
    algParetoCDF α xm β x =
      (x / xm) * (2 * β + 2 - (x / xm) ^ β) * ((α - 1) / (2 * α * β + α - β)) := by
  simp [algParetoCDF_def, not_lt.mpr hx0, hxm]

@[simp]
lemma algParetoCDF_of_gt {α xm β x : ℝ} (hxm : 0 < xm) (hx : xm < x) :
    algParetoCDF α xm β x = 1 - ((β + 1) / (2 * α * β + α - β)) * (xm / x) ^ (α - 1) := by
  simp [algParetoCDF_def, not_lt.mpr (le_of_lt (lt_trans hxm hx)), not_le.mpr hx]

/-- Exact evaluation of `ProbabilityTheory.cdf (algParetoMeasure α xm β)` across all of
$\mathbb{R}$. -/
theorem cdf_algParetoMeasure {α xm β : ℝ} (hα : 1 < α) (hβ : 0 < β) (hxm : 0 < xm) (x : ℝ) :
    ProbabilityTheory.cdf (algParetoMeasure α xm β) x = algParetoCDF α xm β x := by
  have hprob := isProbabilityMeasure_algParetoMeasure hα hβ hxm
  have hC := normalizationConst_algCore_pos hα hβ hxm
  rw [algParetoMeasure_def] at hprob ⊢
  rw [algParetoCDF_def]
  split_ifs with hx0 hx1
  · exact cdf_piecewiseParetoMeasure_of_neg hprob hx0
  · rw [cdf_piecewiseParetoMeasure_of_mem_Icc hprob (not_lt.mp hx0) hx1 (le_of_lt hC)
      (intervalIntegrable_algCore hβ) (fun t ht ↦ algCore_nonneg_of_mem_Icc hβ hxm ht),
      integral_algCore_zero_to hβ hxm (not_lt.mp hx0), normalizationConst_algCore hα hβ hxm]
    have hβ1 : β + 1 ≠ 0 := by linarith
    have hden : 2 * α * β + α - β ≠ 0 := by nlinarith
    have hden' : 2 * α * β - β + α ≠ 0 := by nlinarith
    field_simp [ne_of_gt hxm, hβ1, hden, hden']; ring
  · rw [cdf_piecewiseParetoMeasure_of_gt hprob hα hxm (not_le.mp hx1) (le_of_lt hC),
      normalizationConst_algCore hα hβ hxm]
    have hα1 : α - 1 ≠ 0 := by linarith
    have hden : 2 * α * β + α - β ≠ 0 := by nlinarith
    have hden' : 2 * α * β - β + α ≠ 0 := by nlinarith
    field_simp [ne_of_gt hxm, hα1, hden, hden']; ring

/-- Closed-form tail quantile function $F^{-1}(q)$ of the algebraic-core distribution for
$q \ge (\alpha - 1)(2\beta + 1) / (2\alpha\beta + \alpha - \beta)$. -/
noncomputable def algParetoTailInvCDF (α xm β q : ℝ) : ℝ :=
  xm * ((β + 1) / ((1 - q) * (2 * α * β + α - β))) ^ (1 / (α - 1))

lemma algParetoTailInvCDF_def (α xm β q : ℝ) :
    algParetoTailInvCDF α xm β q =
      xm * ((β + 1) / ((1 - q) * (2 * α * β + α - β))) ^ (1 / (α - 1)) := by
  rw [algParetoTailInvCDF]

/-- Right-inverse identity $F(F^{-1}(q)) = q$ on the Pareto tail regime. -/
theorem algParetoCDF_algParetoTailInvCDF {α xm β q : ℝ}
    (hα : 1 < α) (hβ : 0 < β) (hxm : 0 < xm)
    (hq0 : ((α - 1) * (2 * β + 1)) / (2 * α * β + α - β) ≤ q) (hq1 : q < 1) :
    algParetoCDF α xm β (algParetoTailInvCDF α xm β q) = q := by
  have hden_pos : 0 < 2 * α * β + α - β := by nlinarith
  have h1q : 0 < 1 - q := by linarith
  have hratio_ge : 1 ≤ (β + 1) / ((1 - q) * (2 * α * β + α - β)) := by
    rw [one_le_div (mul_pos h1q hden_pos)]
    have hmul : ((α - 1) * (2 * β + 1)) ≤ q * (2 * α * β + α - β) := (div_le_iff₀ hden_pos).mp hq0
    nlinarith
  have hpow_ge : 1 ≤ ((β + 1) / ((1 - q) * (2 * α * β + α - β))) ^ (1 / (α - 1)) :=
    one_le_rpow hratio_ge (by positivity)
  have hx_ge : xm ≤ algParetoTailInvCDF α xm β q := by rw [algParetoTailInvCDF_def]; nlinarith
  have hx_pos : 0 < algParetoTailInvCDF α xm β q := lt_of_lt_of_le hxm hx_ge
  rw [algParetoCDF_def]
  split_ifs with hx0 hx1
  · linarith
  · have h_eq : algParetoTailInvCDF α xm β q = xm := le_antisymm hx1 hx_ge
    rw [h_eq, div_self (ne_of_gt hxm), one_rpow]
    have hpow_eq : ((β + 1) / ((1 - q) * (2 * α * β + α - β))) ^ (1 / (α - 1)) = 1 := by
      have hmul : xm * ((β + 1) / ((1 - q) * (2 * α * β + α - β))) ^ (1 / (α - 1)) = xm * 1 := by
        simpa [algParetoTailInvCDF_def] using h_eq
      exact mul_left_cancel₀ (ne_of_gt hxm) hmul
    have hbase_eq : (β + 1) / ((1 - q) * (2 * α * β + α - β)) = 1 := by
      have h1 := congr_arg (fun z : ℝ ↦ z ^ (α - 1)) hpow_eq
      rwa [← rpow_mul (by linarith), one_div_mul_cancel (by linarith), rpow_one, one_rpow] at h1
    have hden_ne : (1 - q) * (2 * α * β + α - β) ≠ 0 := ne_of_gt (mul_pos h1q hden_pos)
    have hrel : β + 1 = (1 - q) * (2 * α * β + α - β) := (div_eq_one_iff_eq hden_ne).mp hbase_eq
    have hden2 : 2 * α * β + α - β ≠ 0 := ne_of_gt hden_pos
    have h1_eq : (2 * β + 2 - 1) * ((α - 1) / (2 * α * β + α - β)) =
        ((α - 1) * (2 * β + 1)) / (2 * α * β + α - β) := by field_simp [hden2]; ring
    rw [one_mul, h1_eq]; exact (div_eq_iff hden2).mpr (by nlinarith)
  · rw [algParetoTailInvCDF_def]
    set R := (β + 1) / ((1 - q) * (2 * α * β + α - β))
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one hratio_ge
    have hdiv : xm / (xm * R ^ (1 / (α - 1))) = (R ^ (1 / (α - 1)))⁻¹ := by
      field_simp [ne_of_gt hxm, ne_of_gt (rpow_pos_of_pos hR (1 / (α - 1)))]
    rw [hdiv, inv_rpow (le_of_lt (rpow_pos_of_pos hR (1 / (α - 1)))),
      ← rpow_mul (le_of_lt hR), one_div_mul_cancel (by linarith), rpow_one]
    have hD : 2 * α * β + α - β ≠ 0 := ne_of_gt hden_pos
    have hβ1 : β + 1 ≠ 0 := by linarith
    simp only [R, inv_div]
    calc
      1 - (β + 1) / (2 * α * β + α - β) * ((1 - q) * (2 * α * β + α - β) / (β + 1))
        = 1 - ((β + 1) / (β + 1)) * (((1 - q) * (2 * α * β + α - β)) / (2 * α * β + α - β)) := by
            ring
      _ = q := by rw [div_self hβ1, mul_div_cancel_right₀ _ hD]; ring

/-- Core inverse-CDF root function $\varphi(x)$ for $0 \le q \le
(\alpha - 1)(2\beta + 1) / (2\alpha\beta + \alpha - \beta)$. -/
noncomputable def algParetoCorePhi (α xm β q x : ℝ) : ℝ :=
  -q + (x / xm) * (2 * β + 2 - (x / xm) ^ β) * ((α - 1) / (2 * α * β + α - β))

lemma algParetoCorePhi_def (α xm β q x : ℝ) :
    algParetoCorePhi α xm β q x =
      -q + (x / xm) * (2 * β + 2 - (x / xm) ^ β) * ((α - 1) / (2 * α * β + α - β)) := by
  rw [algParetoCorePhi]

/-- Derivative and strict positivity of $\varphi'(x)$ on $(0, x_{\min})$. -/
theorem hasDerivAt_algParetoCorePhi {α xm β q x : ℝ}
    (hα : 1 < α) (hβ : 0 < β) (hxm : 0 < xm) (hx0 : 0 < x) (hxm' : x < xm) :
    HasDerivAt (algParetoCorePhi α xm β q)
      ((2 - (x / xm) ^ β) * (((α - 1) * (β + 1)) / (xm * (2 * α * β + α - β)))) x ∧
    0 < (2 - (x / xm) ^ β) * (((α - 1) * (β + 1)) / (xm * (2 * α * β + α - β))) := by
  have hd_div : HasDerivAt (fun t ↦ t / xm) (1 / xm) x := by
    simpa using (hasDerivAt_id' x).div_const xm
  have hd_pow : HasDerivAt (fun t ↦ (t / xm) ^ β) ((1 / xm) * β * (x / xm) ^ (β - 1)) x :=
    hd_div.rpow_const (Or.inl (ne_of_gt (div_pos hx0 hxm)))
  have hd_prod : HasDerivAt (fun t ↦ (t / xm) * (2 * β + 2 - (t / xm) ^ β))
      ((1 / xm) * (2 * β + 2 - (x / xm) ^ β) +
        (x / xm) * (-((1 / xm) * β * (x / xm) ^ (β - 1)))) x := hd_div.mul (hd_pow.const_sub _)
  have hderiv : HasDerivAt (algParetoCorePhi α xm β q)
      ((2 - (x / xm) ^ β) * (((α - 1) * (β + 1)) / (xm * (2 * α * β + α - β)))) x := by
    refine ((hd_prod.mul_const ((α - 1) / (2 * α * β + α - β))).const_add (-q)).congr_deriv ?_
    have hpow_id : (x / xm) * (x / xm) ^ (β - 1) = (x / xm) ^ β := by
      conv_rhs => rw [← add_sub_cancel 1 β, rpow_add (div_pos hx0 hxm), rpow_one]
    have hden : 2 * α * β + α - β ≠ 0 := by nlinarith
    calc
      ((1 / xm) * (2 * β + 2 - (x / xm) ^ β) +
          (x / xm) * -((1 / xm) * β * (x / xm) ^ (β - 1))) * ((α - 1) / (2 * α * β + α - β))
        = (1 / xm) * (2 * β + 2 - (x / xm) ^ β - β * ((x / xm) * (x / xm) ^ (β - 1))) *
            ((α - 1) / (2 * α * β + α - β)) := by ring
      _ = (1 / xm) * (2 * β + 2 - (x / xm) ^ β - β * (x / xm) ^ β) *
            ((α - 1) / (2 * α * β + α - β)) := by rw [hpow_id]
      _ = (2 - (x / xm) ^ β) * (((α - 1) * (β + 1)) / (xm * (2 * α * β + α - β))) := by
          field_simp [ne_of_gt hxm, hden]; ring
  have hlt1 : (x / xm) ^ β < 1 :=
    rpow_lt_one (div_nonneg (le_of_lt hx0) (le_of_lt hxm)) ((div_lt_one hxm).mpr hxm') hβ
  have hpos : 0 < (2 - (x / xm) ^ β) * (((α - 1) * (β + 1)) / (xm * (2 * α * β + α - β))) :=
    mul_pos (by linarith)
      (div_pos (mul_pos (by linarith) (by linarith)) (mul_pos hxm (by nlinarith)))
  exact ⟨hderiv, hpos⟩

private lemma strictMonoOn_algParetoCorePhi {α xm β q : ℝ} (hα : 1 < α) (hβ : 0 < β)
    (hxm : 0 < xm) : StrictMonoOn (algParetoCorePhi α xm β q) (Icc 0 xm) := by
  have hcont : Continuous (algParetoCorePhi α xm β q) := by
    unfold algParetoCorePhi
    exact continuous_const.add (((continuous_id.div_const xm).mul
      (continuous_const.sub ((continuous_id.div_const xm).rpow_const
        fun _ ↦ Or.inr (le_of_lt hβ)))).mul continuous_const)
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 xm) hcont.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have ⟨hd, _⟩ := hasDerivAt_algParetoCorePhi (q := q) hα hβ hxm hx.1 hx.2
  rwa [hd.deriv]

/-- Quantile identity `(algParetoMeasure α xm β).quantile q = algParetoTailInvCDF α xm β q` on
the Pareto tail regime. -/
theorem quantile_algParetoMeasure_eq_tailInvCDF {α xm β q : ℝ}
    (hα : 1 < α) (hβ : 0 < β) (hxm : 0 < xm)
    (hq0 : ((α - 1) * (2 * β + 1)) / (2 * α * β + α - β) ≤ q) (hq1 : q < 1) :
    (algParetoMeasure α xm β).quantile q = algParetoTailInvCDF α xm β q := by
  have hq_pos : 0 < q := lt_of_lt_of_le
    (div_pos (mul_pos (by linarith) (by linarith)) (by nlinarith)) hq0
  have hcdf_eq :
      ProbabilityTheory.cdf (algParetoMeasure α xm β) (algParetoTailInvCDF α xm β q) = q := by
    rw [cdf_algParetoMeasure hα hβ hxm, algParetoCDF_algParetoTailInvCDF hα hβ hxm hq0 hq1]
  refine MeasureTheory.Measure.quantile_eq_of_cdf_eq _ ?_ hcdf_eq ⟨hq_pos, hq1⟩
  have hsub : ProbabilityTheory.cdf (algParetoMeasure α xm β) ⁻¹' Ioo 0 1 ⊆ Ioi 0 := by
    intro y hy
    simp only [mem_preimage, mem_Ioo, mem_Ioi] at hy ⊢
    by_contra hle
    rw [not_lt] at hle
    rw [cdf_algParetoMeasure hα hβ hxm, algParetoCDF_def] at hy
    split_ifs at hy with hy0 hy1
    · linarith
    · have hy_eq : y = 0 := le_antisymm hle (not_lt.mp hy0)
      subst hy_eq; norm_num at hy
    · linarith
  have h1 : StrictMonoOn (ProbabilityTheory.cdf (algParetoMeasure α xm β)) (Ioc 0 xm) := by
    have hcongr : EqOn (ProbabilityTheory.cdf (algParetoMeasure α xm β))
        (algParetoCorePhi α xm β 0) (Ioc 0 xm) := by
      intro y hy
      rw [cdf_algParetoMeasure hα hβ hxm, algParetoCDF_def, algParetoCorePhi_def]
      split_ifs <;> linarith [hy.1, hy.2]
    exact ((strictMonoOn_algParetoCorePhi hα hβ hxm).mono Ioc_subset_Icc_self).congr hcongr.symm
  have h2 : StrictMonoOn (ProbabilityTheory.cdf (algParetoMeasure α xm β)) (Ici xm) := by
    intro x hx y hy hxy
    have hx_pos : 0 < x := lt_of_lt_of_le hxm hx
    have hy_pos : 0 < y := lt_of_lt_of_le hxm hy
    have hy_gt : xm < y := lt_of_le_of_lt hx hxy
    rw [cdf_algParetoMeasure hα hβ hxm, cdf_algParetoMeasure hα hβ hxm,
      algParetoCDF_def, algParetoCDF_def,
      ite_eq_right (not_lt.mpr (le_of_lt hx_pos)),
      ite_eq_right (not_lt.mpr (le_of_lt hy_pos)), ite_eq_right (not_le.mpr hy_gt)]
    have hc : 0 < (β + 1) / (2 * α * β + α - β) := div_pos (by linarith) (by nlinarith)
    have htail_lt : (xm / y) ^ (α - 1) < (xm / x) ^ (α - 1) :=
      rpow_lt_rpow (div_nonneg (le_of_lt hxm) (le_of_lt hy_pos))
        (div_lt_div_of_pos_left hxm hx_pos hxy) (by linarith)
    rcases eq_or_lt_of_le hx with rfl | hx_gt
    · simp only [le_refl, ↓reduceIte, div_self (ne_of_gt hx_pos), one_rpow] at htail_lt ⊢
      have hden : 2 * α * β + α - β ≠ 0 := by nlinarith
      have h1_eq : (2 * β + 2 - 1) * ((α - 1) / (2 * α * β + α - β)) =
          1 - (β + 1) / (2 * α * β + α - β) * 1 := by
        rw [mul_one, ← mul_div_assoc, one_sub_div hden]; congr 1; ring
      rw [one_mul, h1_eq]; nlinarith
    · rw [ite_eq_right (not_le.mpr hx_gt)]; nlinarith
  have hunion : Ioi (0 : ℝ) = Ioc 0 xm ∪ Ici xm := by
    ext y; simp only [mem_Ioi, mem_union, mem_Ioc, mem_Ici]
    exact ⟨fun hy0 ↦ if hyxm : y ≤ xm then Or.inl ⟨hy0, hyxm⟩
      else Or.inr (le_of_lt (not_le.mp hyxm)), fun h ↦ h.elim And.left (lt_of_lt_of_le hxm)⟩
  have hmono_Ioi : StrictMonoOn (ProbabilityTheory.cdf (algParetoMeasure α xm β)) (Ioi 0) := by
    rw [hunion]; exact h1.union h2 ⟨⟨hxm, le_rfl⟩, fun _ hy ↦ hy.2⟩ ⟨le_rfl, fun _ hy ↦ hy⟩
  exact hmono_Ioi.mono hsub

/-- Existence and uniqueness of the core inverse-CDF root $x \in [0, x_{\min}]$ satisfying
$\varphi(x) = 0$ for $0 \le q \le (\alpha - 1)(2\beta + 1) / (2\alpha\beta + \alpha - \beta)$. -/
theorem existsUnique_algParetoCorePhi_eq_zero {α xm β q : ℝ}
    (hα : 1 < α) (hβ : 0 < β) (hxm : 0 < xm)
    (hq0 : 0 ≤ q) (hq1 : q ≤ ((α - 1) * (2 * β + 1)) / (2 * α * β + α - β)) :
    ∃! x ∈ Icc 0 xm, algParetoCorePhi α xm β q x = 0 := by
  have hcont : Continuous (algParetoCorePhi α xm β q) := by
    unfold algParetoCorePhi
    exact continuous_const.add (((continuous_id.div_const xm).mul
      (continuous_const.sub ((continuous_id.div_const xm).rpow_const
        fun _ ↦ Or.inr (le_of_lt hβ)))).mul continuous_const)
  have h0 : algParetoCorePhi α xm β q 0 ≤ 0 := by
    rw [algParetoCorePhi_def, zero_div, zero_rpow (ne_of_gt hβ)]; linarith
  have hxm_val : 0 ≤ algParetoCorePhi α xm β q xm := by
    rw [algParetoCorePhi_def, div_self (ne_of_gt hxm), one_rpow]
    have hden : 2 * α * β + α - β ≠ 0 := by nlinarith
    have heq : -q + 1 * (2 * β + 2 - 1) * ((α - 1) / (2 * α * β + α - β)) =
        ((α - 1) * (2 * β + 1)) / (2 * α * β + α - β) - q := by field_simp [hden]; ring
    rw [heq]; linarith
  obtain ⟨x, hx_mem, hx_eq⟩ :=
    intermediate_value_Icc (le_of_lt hxm) hcont.continuousOn ⟨h0, hxm_val⟩
  refine ⟨x, ⟨hx_mem, hx_eq⟩, fun y ⟨hy_mem, hy_eq⟩ ↦ ?_⟩
  have hmono := strictMonoOn_algParetoCorePhi (q := q) hα hβ hxm
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · exact absurd (hmono hy_mem hx_mem hlt) (by linarith)
  · rfl
  · exact absurd (hmono hx_mem hy_mem hgt) (by linarith)

/-! ### Santa Fe generative contact distribution model -/

/-- Mixed-effect contact propensity $X_{ij} = \sqrt{\rho}(Z_i + Z_j) + \sqrt{1 - 2\rho}\,Y_{ij}$
in the Santa Fe contact distribution model. -/
noncomputable def santaFePropensity (ρ Z_i Z_j Y_ij : ℝ) : ℝ :=
  Real.sqrt ρ * (Z_i + Z_j) + Real.sqrt (1 - 2 * ρ) * Y_ij

lemma santaFePropensity_def (ρ Z_i Z_j Y_ij : ℝ) :
    santaFePropensity ρ Z_i Z_j Y_ij =
      Real.sqrt ρ * (Z_i + Z_j) + Real.sqrt (1 - 2 * ρ) * Y_ij := by rw [santaFePropensity]

/-- Variance weight normalization $(\sqrt{\rho})^2 + (\sqrt{\rho})^2 + (\sqrt{1 - 2\rho})^2 = 1$
for $0 \le \rho < 1/2$ in `santaFePropensity`. -/
theorem santaFePropensity_var_coeff_sum {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1 / 2) :
    santaFePropensity ρ 1 0 0 ^ 2 + santaFePropensity ρ 0 1 0 ^ 2 +
        santaFePropensity ρ 0 0 1 ^ 2 = 1 := by
  simp only [santaFePropensity_def, add_zero, zero_add, mul_one, mul_zero]
  rw [Real.sq_sqrt hρ0, Real.sq_sqrt (by linarith)]; ring

/-- Asymptotic contact degree probability $p_k$ in the Santa Fe model. -/
noncomputable def santaFeProb (N ρ t y_k : ℝ) : ℝ :=
  (1 / (N - 1)) * Real.sqrt ((1 - ρ) / ρ) *
    Real.exp (-((1 - 2 * ρ) / (2 * ρ)) * y_k ^ 2 +
      t * y_k * (Real.sqrt (1 - ρ) / ρ) - t ^ 2 / (2 * ρ))

lemma santaFeProb_def (N ρ t y_k : ℝ) :
    santaFeProb N ρ t y_k =
      (1 / (N - 1)) * Real.sqrt ((1 - ρ) / ρ) *
        Real.exp (-((1 - 2 * ρ) / (2 * ρ)) * y_k ^ 2 +
          t * y_k * (Real.sqrt (1 - ρ) / ρ) - t ^ 2 / (2 * ρ)) := by rw [santaFeProb]

/-- Standard normal upper-tail quantile threshold $y_k = \Phi^{-1}(1 - k / (N - 1))$. -/
noncomputable def santaFeThreshold (N k : ℝ) : ℝ :=
  (ProbabilityTheory.gaussianReal 0 1).quantile (1 - k / (N - 1))

lemma santaFeThreshold_def (N k : ℝ) :
    santaFeThreshold N k = (ProbabilityTheory.gaussianReal 0 1).quantile (1 - k / (N - 1)) := by
  rw [santaFeThreshold]

/-- Log-likelihood $\ln \mathcal{L}$ of the asymptotic Santa Fe model in terms of the sample
moments $\langle y_k \rangle$ and $\langle y_k^2 \rangle$ (with the corrected $+$ sign on the
cross term $n t \langle y_k \rangle \sqrt{1 - \rho} / \rho$). -/
noncomputable def santaFeLogLikelihood (n N ρ t meanYk meanYkSq : ℝ) : ℝ :=
  -n * Real.log (N - 1) + n * t * meanYk * (Real.sqrt (1 - ρ) / ρ) -
    n * meanYkSq * ((1 - 2 * ρ) / (2 * ρ)) +
    (n / 2) * (Real.log (1 - ρ) - Real.log ρ) - n * t ^ 2 / (2 * ρ)

lemma santaFeLogLikelihood_def (n N ρ t meanYk meanYkSq : ℝ) :
    santaFeLogLikelihood n N ρ t meanYk meanYkSq =
      -n * Real.log (N - 1) + n * t * meanYk * (Real.sqrt (1 - ρ) / ρ) -
        n * meanYkSq * ((1 - 2 * ρ) / (2 * ρ)) +
        (n / 2) * (Real.log (1 - ρ) - Real.log ρ) - n * t ^ 2 / (2 * ρ) := by
  rw [santaFeLogLikelihood]

/-- Exact equality between $\sum_{i=1}^n \ln p_{k_i}$ and `santaFeLogLikelihood` for any
nonempty finite sample $y_1, \dots, y_n$. -/
theorem sum_log_santaFeProb_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {N ρ t : ℝ} (hN : 1 < N) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (y : ι → ℝ) :
    ∑ i, Real.log (santaFeProb N ρ t (y i)) =
      santaFeLogLikelihood (Fintype.card ι : ℝ) N ρ t
        (sampleMean Finset.univ id y) (sampleMean Finset.univ (fun z ↦ z ^ 2) y) := by
  have hc1 : 0 < 1 / (N - 1) := one_div_pos.mpr (by linarith)
  have hc2 : 0 < Real.sqrt ((1 - ρ) / ρ) := Real.sqrt_pos.mpr (div_pos (by linarith) hρ0)
  have hterm : ∀ i : ι, Real.log (santaFeProb N ρ t (y i)) =
      -Real.log (N - 1) + (1 / 2) * (Real.log (1 - ρ) - Real.log ρ) -
        ((1 - 2 * ρ) / (2 * ρ)) * (y i) ^ 2 +
        t * (y i) * (Real.sqrt (1 - ρ) / ρ) - t ^ 2 / (2 * ρ) := fun i ↦ by
    rw [santaFeProb_def, Real.log_mul (ne_of_gt (mul_pos hc1 hc2)) (ne_of_gt (Real.exp_pos _)),
      Real.log_mul (ne_of_gt hc1) (ne_of_gt hc2), one_div, Real.log_inv, Real.log_exp,
      Real.sqrt_eq_rpow, Real.log_rpow (div_pos (by linarith) hρ0),
      Real.log_div (by linarith) (ne_of_gt hρ0)]; ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
  have hmean1 := card_mul_sampleMean (Finset.univ_nonempty (α := ι)) id y
  have hmean2 := card_mul_sampleMean (Finset.univ_nonempty (α := ι)) (fun z ↦ z ^ 2) y
  simp only [Finset.card_univ, id_eq] at hmean1 hmean2
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← hmean1, ← hmean2,
    santaFeLogLikelihood_def]; ring

/-- Counterexample showing that a minus sign on the
$n t \langle y_k \rangle \sqrt{1 - \rho} / \rho$ term disagrees with $\sum_{i=1}^n \ln p_{k_i}$
whenever $t \ne 0$ and $\langle y_k \rangle \ne 0$. -/
theorem santaFe_logL_sign_typo_counterexample :
    let y : Fin 1 → ℝ := fun _ ↦ 1
    let meanYk := sampleMean Finset.univ id y
    let meanYkSq := sampleMean Finset.univ (fun z ↦ z ^ 2) y
    let logL_paper : ℝ := -(1 : ℝ) * Real.log (2 - 1) -
      1 * 1 * meanYk * (Real.sqrt (1 - (1 / 4 : ℝ)) / (1 / 4 : ℝ)) -
      1 * meanYkSq * ((1 - 2 * (1 / 4 : ℝ)) / (2 * (1 / 4 : ℝ))) +
      ((1 : ℝ) / 2) * (Real.log (1 - (1 / 4 : ℝ)) - Real.log (1 / 4 : ℝ)) -
      1 * (1 : ℝ) ^ 2 / (2 * (1 / 4 : ℝ))
    ∑ i, Real.log (santaFeProb 2 (1 / 4) 1 (y i)) ≠ logL_paper := by
  dsimp only
  rw [sum_log_santaFeProb_eq (by norm_num) (by norm_num) (by norm_num), santaFeLogLikelihood_def]
  simp only [Fintype.card_fin, Nat.cast_one, sampleMean_def, Finset.card_univ,
    Finset.sum_const, nsmul_eq_mul, one_mul, div_one, id_eq, one_pow]
  intro heq
  have hsqrt : 0 < Real.sqrt (1 - (1 / 4 : ℝ)) := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Score derivative of the Santa Fe log-likelihood with respect to the threshold parameter $t$. -/
theorem hasDerivAt_santaFeLogLikelihood_t (n N ρ t meanYk meanYkSq : ℝ) (hρ : ρ ≠ 0) :
    HasDerivAt (fun s ↦ santaFeLogLikelihood n N ρ s meanYk meanYkSq)
      (n * meanYk * (Real.sqrt (1 - ρ) / ρ) - n * t / ρ) t := by
  have hd1 : HasDerivAt (fun s ↦ n * s * meanYk * (Real.sqrt (1 - ρ) / ρ))
      (n * meanYk * (Real.sqrt (1 - ρ) / ρ)) t := by
    have hlin : HasDerivAt (fun s ↦ (n * meanYk * (Real.sqrt (1 - ρ) / ρ)) * s)
        (n * meanYk * (Real.sqrt (1 - ρ) / ρ)) t := by
      simpa using (hasDerivAt_id' t).const_mul (n * meanYk * (Real.sqrt (1 - ρ) / ρ))
    exact hlin.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by ring)
  have hd2 : HasDerivAt (fun s ↦ n * s ^ 2 / (2 * ρ)) (n * t / ρ) t := by
    refine (((hasDerivAt_pow 2 t).const_mul n).div_const (2 * ρ)).congr_deriv ?_
    field_simp [hρ]; ring
  have hall := ((((hd1.const_add (-n * Real.log (N - 1))).sub_const
    (n * meanYkSq * ((1 - 2 * ρ) / (2 * ρ)))).add_const
    ((n / 2) * (Real.log (1 - ρ) - Real.log ρ))).sub hd2)
  exact hall.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ santaFeLogLikelihood_def n N ρ s meanYk meanYkSq)

/-- Score derivative of the Santa Fe log-likelihood with respect to the correlation parameter
$\rho \in (0, 1/2)$. -/
theorem hasDerivAt_santaFeLogLikelihood_rho (n N ρ t meanYk meanYkSq : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) :
    HasDerivAt (fun r ↦ santaFeLogLikelihood n N r t meanYk meanYkSq)
      (n * (-(1 / (2 * ρ * (1 - ρ))) + meanYkSq / (2 * ρ ^ 2) -
        t * meanYk * ((2 - ρ) / (2 * ρ ^ 2 * Real.sqrt (1 - ρ))) +
        t ^ 2 / (2 * ρ ^ 2))) ρ := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hsq_pos : 0 < Real.sqrt (1 - ρ) := Real.sqrt_pos.mpr h1ρ
  have hd_sqrt : HasDerivAt (fun r ↦ Real.sqrt (1 - r)) (-1 / (2 * Real.sqrt (1 - ρ))) ρ := by
    refine ((Real.hasDerivAt_sqrt (ne_of_gt h1ρ)).comp ρ
      ((hasDerivAt_id' ρ).const_sub 1)).congr_deriv ?_; ring
  have hd_term1 : HasDerivAt (fun r ↦ n * t * meanYk * (Real.sqrt (1 - r) / r))
      (-(n * t * meanYk * ((2 - ρ) / (2 * ρ ^ 2 * Real.sqrt (1 - ρ))))) ρ := by
    refine ((hd_sqrt.div (hasDerivAt_id' ρ) (ne_of_gt hρ0)).const_mul
      (n * t * meanYk)).congr_deriv ?_
    have hsq2 : Real.sqrt (1 - ρ) * Real.sqrt (1 - ρ) = 1 - ρ := Real.mul_self_sqrt (le_of_lt h1ρ)
    calc
      n * t * meanYk * ((-1 / (2 * Real.sqrt (1 - ρ)) * ρ - Real.sqrt (1 - ρ) * 1) / ρ ^ 2)
        = -(n * t * meanYk * ((ρ + 2 * (Real.sqrt (1 - ρ) * Real.sqrt (1 - ρ))) /
            (2 * ρ ^ 2 * Real.sqrt (1 - ρ)))) := by
          field_simp [ne_of_gt hρ0, ne_of_gt hsq_pos]; ring
      _ = -(n * t * meanYk * ((2 - ρ) / (2 * ρ ^ 2 * Real.sqrt (1 - ρ)))) := by rw [hsq2]; ring
  have hd_term2 : HasDerivAt (fun r ↦ n * meanYkSq * ((1 - 2 * r) / (2 * r)))
      (-(n * meanYkSq / (2 * ρ ^ 2))) ρ := by
    have hlin : HasDerivAt (fun r ↦ (1 - 2 * r) / (2 * r)) (-1 / (2 * ρ ^ 2)) ρ := by
      refine ((((hasDerivAt_id' ρ).const_mul 2).const_sub 1).div
        ((hasDerivAt_id' ρ).const_mul 2) (by linarith)).congr_deriv ?_
      field_simp [ne_of_gt hρ0]; ring
    refine (hlin.const_mul (n * meanYkSq)).congr_deriv ?_; ring
  have hd_term3 : HasDerivAt (fun r ↦ (n / 2) * (Real.log (1 - r) - Real.log r))
      (-(n * (1 / (2 * ρ * (1 - ρ))))) ρ := by
    have hl1 : HasDerivAt (fun r ↦ Real.log (1 - r)) (-1 / (1 - ρ)) ρ := by
      refine (((hasDerivAt_id' ρ).const_sub 1).log (ne_of_gt h1ρ)).congr_deriv ?_; ring
    refine ((hl1.sub (hasDerivAt_log (ne_of_gt hρ0))).const_mul (n / 2)).congr_deriv ?_
    field_simp [ne_of_gt hρ0, ne_of_gt h1ρ]; ring
  have hd_term4 : HasDerivAt (fun r ↦ n * t ^ 2 / (2 * r)) (-(n * t ^ 2 / (2 * ρ ^ 2))) ρ := by
    have hcongr : (fun r ↦ n * t ^ 2 / (2 * r)) = (fun r ↦ (n * t ^ 2 / 2) * r⁻¹) := by ext r; ring
    rw [hcongr]
    refine ((hasDerivAt_inv (ne_of_gt hρ0)).const_mul (n * t ^ 2 / 2)).congr_deriv ?_; ring
  have hall :=
    ((((hd_term1.const_add (-n * Real.log (N - 1))).sub hd_term2).add hd_term3).sub hd_term4)
  refine (hall.congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ santaFeLogLikelihood_def n N r t meanYk meanYkSq)).congr_deriv ?_
  ring

/-- Closed-form maximum-likelihood estimator $\hat{\rho}$ for the Santa Fe model. -/
noncomputable def santaFeRhoHat (meanYk meanYkSq : ℝ) : ℝ :=
  (meanYkSq - meanYk ^ 2) / (meanYkSq - meanYk ^ 2 + 1)

lemma santaFeRhoHat_def (meanYk meanYkSq : ℝ) :
    santaFeRhoHat meanYk meanYkSq = (meanYkSq - meanYk ^ 2) / (meanYkSq - meanYk ^ 2 + 1) := by
  rw [santaFeRhoHat]

/-- Closed-form maximum-likelihood estimator $\hat{t}$ for the Santa Fe model. -/
noncomputable def santaFeTHat (meanYk meanYkSq : ℝ) : ℝ :=
  meanYk * Real.sqrt (1 - santaFeRhoHat meanYk meanYkSq)

lemma santaFeTHat_def (meanYk meanYkSq : ℝ) :
    santaFeTHat meanYk meanYkSq = meanYk * Real.sqrt (1 - santaFeRhoHat meanYk meanYkSq) := by
  rw [santaFeTHat]

/-- Parameter-range guarantee $0 \le \hat{\rho} < 1/2$ whenever the sample variance $v =
\langle y_k^2 \rangle - \langle y_k \rangle^2$ satisfies $0 \le v < 1$. -/
theorem santaFeRhoHat_mem_Ico {meanYk meanYkSq : ℝ}
    (hv0 : 0 ≤ meanYkSq - meanYk ^ 2) (hv1 : meanYkSq - meanYk ^ 2 < 1) :
    0 ≤ santaFeRhoHat meanYk meanYkSq ∧ santaFeRhoHat meanYk meanYkSq < 1 / 2 := by
  rw [santaFeRhoHat_def]
  set v := meanYkSq - meanYk ^ 2
  refine ⟨div_nonneg hv0 (by linarith), ?_⟩
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith

/-- Joint score-equation optimality: for $0 < \langle y_k^2 \rangle - \langle y_k \rangle^2 < 1$,
the estimators $(\hat{\rho}, \hat{t})$ simultaneously annihilate both $\partial \ln \mathcal{L} /
\partial t$ and $\partial \ln \mathcal{L} / \partial \rho$. -/
theorem hasDerivAt_santaFeLogLikelihood_joint_mle (n N meanYk meanYkSq : ℝ)
    (hv0 : 0 < meanYkSq - meanYk ^ 2) (hv1 : meanYkSq - meanYk ^ 2 < 1) :
    let ρ_hat := santaFeRhoHat meanYk meanYkSq
    let t_hat := santaFeTHat meanYk meanYkSq
    HasDerivAt (fun s ↦ santaFeLogLikelihood n N ρ_hat s meanYk meanYkSq) 0 t_hat ∧
    HasDerivAt (fun r ↦ santaFeLogLikelihood n N r t_hat meanYk meanYkSq) 0 ρ_hat := by
  dsimp only
  set v := meanYkSq - meanYk ^ 2
  set ρ_hat := santaFeRhoHat meanYk meanYkSq
  set t_hat := santaFeTHat meanYk meanYkSq
  have hρ_pos : 0 < ρ_hat := div_pos hv0 (by linarith)
  have hρ_lt : ρ_hat < 1 / 2 := (santaFeRhoHat_mem_Ico (le_of_lt hv0) hv1).2
  have h1ρ : 0 < 1 - ρ_hat := by linarith
  have hsq_pos : 0 < Real.sqrt (1 - ρ_hat) := Real.sqrt_pos.mpr h1ρ
  refine ⟨?_, ?_⟩
  · refine (hasDerivAt_santaFeLogLikelihood_t n N ρ_hat t_hat meanYk meanYkSq
      (ne_of_gt hρ_pos)).congr_deriv ?_
    simp only [t_hat, santaFeTHat_def]; ring
  · refine (hasDerivAt_santaFeLogLikelihood_rho n N ρ_hat t_hat meanYk meanYkSq
      hρ_pos hρ_lt).congr_deriv ?_
    have h1_sub : 1 - ρ_hat = 1 / (v + 1) := by
      simp only [ρ_hat, santaFeRhoHat_def, v]
      field_simp [(show meanYkSq - meanYk ^ 2 + 1 ≠ 0 by linarith)]; ring
    have hsq2 : Real.sqrt (1 - ρ_hat) ^ 2 = 1 - ρ_hat := Real.sq_sqrt (le_of_lt h1ρ)
    have ht_terms : -t_hat * meanYk * ((2 - ρ_hat) / (2 * ρ_hat ^ 2 * Real.sqrt (1 - ρ_hat))) +
        t_hat ^ 2 / (2 * ρ_hat ^ 2) = -(meanYk ^ 2 / (2 * ρ_hat ^ 2)) := by
      simp only [t_hat, santaFeTHat_def]
      rw [show -(meanYk * Real.sqrt (1 - ρ_hat)) * meanYk *
            ((2 - ρ_hat) / (2 * ρ_hat ^ 2 * Real.sqrt (1 - ρ_hat))) =
            -(meanYk ^ 2 * (2 - ρ_hat) / (2 * ρ_hat ^ 2)) by
          field_simp [ne_of_gt hρ_pos, ne_of_gt hsq_pos],
        show (meanYk * Real.sqrt (1 - ρ_hat)) ^ 2 / (2 * ρ_hat ^ 2) =
            meanYk ^ 2 * (1 - ρ_hat) / (2 * ρ_hat ^ 2) by rw [mul_pow, hsq2]]
      field_simp [ne_of_gt hρ_pos]; ring
    have hcomb : -(1 / (2 * ρ_hat * (1 - ρ_hat))) + meanYkSq / (2 * ρ_hat ^ 2) -
        t_hat * meanYk * ((2 - ρ_hat) / (2 * ρ_hat ^ 2 * Real.sqrt (1 - ρ_hat))) +
        t_hat ^ 2 / (2 * ρ_hat ^ 2) =
        -(1 / (2 * ρ_hat * (1 - ρ_hat))) + v / (2 * ρ_hat ^ 2) := by
      have hsplit : -(1 / (2 * ρ_hat * (1 - ρ_hat))) + meanYkSq / (2 * ρ_hat ^ 2) -
          t_hat * meanYk * ((2 - ρ_hat) / (2 * ρ_hat ^ 2 * Real.sqrt (1 - ρ_hat))) +
          t_hat ^ 2 / (2 * ρ_hat ^ 2) =
          -(1 / (2 * ρ_hat * (1 - ρ_hat))) + meanYkSq / (2 * ρ_hat ^ 2) +
            (-t_hat * meanYk * ((2 - ρ_hat) / (2 * ρ_hat ^ 2 * Real.sqrt (1 - ρ_hat))) +
              t_hat ^ 2 / (2 * ρ_hat ^ 2)) := by ring
      rw [hsplit, ht_terms]; simp only [v]; ring
    have hρ_eq : ρ_hat = v / (v + 1) := by simp only [ρ_hat, santaFeRhoHat_def, v]
    rw [hcomb, h1_sub, hρ_eq]; field_simp [ne_of_gt hv0, (show v + 1 ≠ 0 by linarith)]; ring

end Papers.arxiv_2309_09589
