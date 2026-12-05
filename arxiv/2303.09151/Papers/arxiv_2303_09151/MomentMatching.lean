module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyung-Joo Moon, Chan-Byoung Chae,
   Mohamed-Slim Alouini, "Performance Analysis of Passive Retro-Reflector Based Tracking in
   Free-Space Optical Communications with Pointing Errors", arXiv:2303.09151 (v1),
   https://arxiv.org/abs/2303.09151, DOI: https://doi.org/10.1109/TVT.2023.3255894. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
public import PaperLib.Probability.Distributions.KibbleBivariateGamma
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2303_09151.SystemModel
public import TauCeti.Probability.Distributions.GeneralizedGamma.Basic
public import TauCeti.Probability.Distributions.GeneralizedGamma.PDF

import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.GeneralizedGamma.Cdf
import TauCeti.Probability.Distributions.GeneralizedGamma.Moments

/-!
# Moment-Matching Outage Analysis and Normalized Power Moments

This module formalizes Section III and Section III-A (Eqs. (17)–(25)) of
`arXiv:2303.09151v1`, including:
* The normalized outage threshold relation $\mathbf{Prob}[P_{\mathrm{CCR}} < P_{\mathrm{th}}]
  = \mathbf{Prob}[S < P_{\mathrm{th}} / c]$.
* The canonical $\alpha$-$\mu$ probability measure `alphaMuMeasure` bridged to
  `TauCeti.Probability.generalizedGammaMeasure`, together with its PDF $f_R(r)$ (Eq. (17)), CDF
  $F_R(r) = \Gamma(\mu, \mu r^\alpha / \hat{r}^\alpha) / \Gamma(\mu)$
  (Eq. (18)), and $k$-th moment $E[R^k] = \hat{r}^k \Gamma(\mu + k/\alpha) /
  (\mu^{k/\alpha}\Gamma(\mu))$ (Eq. (19)).
* The moment-based parameter estimator equations (Eqs. (20)–(22)) with strict denominator
  positivity.
* The iterated binomial expansion of the $n_0$-th moment of $S = \sum_{i=1}^M U_i Z_i$
  (Eq. (23)), the correlated Gamma-Gamma fading moments via Kibble's bivariate
  Gamma distribution and Gauss's hypergeometric function ${}_2F_1(-n, -n; \alpha_1; \rho_\alpha)$
  (Eq. (24)), and the monomial-to-sequence reindexing identity
  (Eq. (25)).

## Main declarations

* `Papers.arxiv_2303_09151.outageThresholdNormalized`,
  `Papers.arxiv_2303_09151.outage_iff_normalized`,
  `Papers.arxiv_2303_09151.measure_outage_eq_normalized`,
  `Papers.arxiv_2303_09151.measureReal_outage_eq_normalized`: normalized outage threshold
  $P_{\mathrm{th}} / c$ and outage probability reduction.
* `Papers.arxiv_2303_09151.alphaMuMeasure`, `Papers.arxiv_2303_09151.alphaMuPdf`,
  `Papers.arxiv_2303_09151.alphaMuCdf`, `Papers.arxiv_2303_09151.alphaMuMoment`,
  `Papers.arxiv_2303_09151.isProbabilityMeasure_alphaMuMeasure`,
  `Papers.arxiv_2303_09151.alphaMuPdf_eq_generalizedGammaPDFReal`,
  `Papers.arxiv_2303_09151.alphaMuPdf_ae_eq_generalizedGammaPDFReal`,
  `Papers.arxiv_2303_09151.alphaMuCdf_eq_cdf_alphaMuMeasure`,
  `Papers.arxiv_2303_09151.integral_alphaMuPdf_eq_alphaMuCdf`,
  `Papers.arxiv_2303_09151.integral_rpow_alphaMuPdf`,
  `Papers.arxiv_2303_09151.integral_alphaMuPdf`,
  `Papers.arxiv_2303_09151.integral_rpow_alphaMuMeasure_eq_alphaMuMoment`,
  `Papers.arxiv_2303_09151.integral_pow_alphaMuMeasure_eq_alphaMuMoment`: the $\alpha$-$\mu$
  measure, PDF, CDF, and $k$-th moment (Eqs. (17)–(19)).
* `Papers.arxiv_2303_09151.gamma_mul_gamma_sub_gamma_sq_pos`,
  `Papers.arxiv_2303_09151.alphaMuMoment_sub_sq_pos`,
  `Papers.arxiv_2303_09151.alphaMuMoment_estimator_one`,
  `Papers.arxiv_2303_09151.alphaMuMoment_estimator_two`,
  `Papers.arxiv_2303_09151.alphaMuMoment_estimator_rHat`,
  `Papers.arxiv_2303_09151.moment_matching_estimators_of_eq_moments`: moment-matching estimator
  identities and denominator positivity (Eqs. (20)–(22)).
* `Papers.arxiv_2303_09151.iteratedBinomialSum`,
  `Papers.arxiv_2303_09151.normalizedReceivedPower_pow_eq_iteratedBinomialSum`,
  `Papers.arxiv_2303_09151.integral_normalizedReceivedPower_pow_eq_iteratedBinomialSum`:
  algebraic and probabilistic iterated binomial expansion of $S^{n_0}$ (Eq. (23)).
* `Papers.arxiv_2303_09151.correlatedGammaGammaMoment`,
  `Papers.arxiv_2303_09151.correlatedGammaGammaMoment_zero`,
  `Papers.arxiv_2303_09151.correlatedGammaGammaMoment_one`,
  `Papers.arxiv_2303_09151.correlatedGammaGammaMoment_uncorrelated`,
  `Papers.arxiv_2303_09151.integral_fadingProduct_pow_kibble`,
  `Papers.arxiv_2303_09151.integral_fadingProduct_pow_eq_correlatedGammaGammaMoment`: ordered
  moments $E[U^n]$ of correlated Gamma-Gamma fading via Kibble's bivariate Gamma law (Eq. (24)).
* `Papers.arxiv_2303_09151.expandIndexSequence`,
  `Papers.arxiv_2303_09151.prod_pow_eq_prod_expandIndexSequence`,
  `Papers.arxiv_2303_09151.integral_prod_pow_eq_integral_prod_expandIndexSequence`: monomial
  reindexing $\prod_{i=1}^M Z_i^{k_i} = \prod_{j=1}^{n_0} Z_{m_j}$ (Eq. (25)).

## Source correspondence

* `VT-2022-01863.tex` (`arXiv:2303.09151v1`, Section III and
  Section III-A):
  - `\label{sec4}`: `outageThresholdNormalized`, `outage_iff_normalized`,
    `measure_outage_eq_normalized`, `measureReal_outage_eq_normalized`.
  - Eqs. (17)–(19):
    `alphaMuMeasure`, `alphaMuPdf`, `alphaMuCdf`, `alphaMuMoment`,
    `isProbabilityMeasure_alphaMuMeasure`, `alphaMuPdf_eq_generalizedGammaPDFReal`,
    `alphaMuPdf_ae_eq_generalizedGammaPDFReal`, `alphaMuCdf_eq_cdf_alphaMuMeasure`,
    `integral_alphaMuPdf_eq_alphaMuCdf`, `integral_rpow_alphaMuPdf`, `integral_alphaMuPdf`,
    `integral_rpow_alphaMuMeasure_eq_alphaMuMoment`, `integral_pow_alphaMuMeasure_eq_alphaMuMoment`.
  - Eqs. (20)–(22):
    `gamma_mul_gamma_sub_gamma_sq_pos`, `alphaMuMoment_sub_sq_pos`,
    `alphaMuMoment_estimator_one`, `alphaMuMoment_estimator_two`, `alphaMuMoment_estimator_rHat`,
    `moment_matching_estimators_of_eq_moments`.
  - Eq. (23): `iteratedBinomialSum`,
    `normalizedReceivedPower_pow_eq_iteratedBinomialSum`,
    `integral_normalizedReceivedPower_pow_eq_iteratedBinomialSum`.
  - Eq. (24): `correlatedGammaGammaMoment`, `correlatedGammaGammaMoment_zero`,
    `correlatedGammaGammaMoment_one`, `correlatedGammaGammaMoment_uncorrelated`,
    `integral_fadingProduct_pow_kibble`, `integral_fadingProduct_pow_eq_correlatedGammaGammaMoment`.
  - Eq. (25): `expandIndexSequence`,
    `prod_pow_eq_prod_expandIndexSequence`,
    `integral_prod_pow_eq_integral_prod_expandIndexSequence`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real ENNReal

namespace Papers.arxiv_2303_09151

/-! ### Section III: Outage Threshold and the $\alpha$-$\mu$ Distribution -/

/-- Normalized outage threshold $P_{\mathrm{th}} / c$ for optical threshold power $P_{\mathrm{th}}$
and channel constant $c$. -/
def outageThresholdNormalized (P_th c : ℝ) : ℝ :=
  P_th / c

theorem outageThresholdNormalized_def (P_th c : ℝ) :
    outageThresholdNormalized P_th c = P_th / c := by rfl

/-- For positive channel constant $c > 0$ and $P_{\mathrm{CCR}} = c S$, the received-power outage
condition $P_{\mathrm{CCR}} < P_{\mathrm{th}}$ is equivalent to $S < P_{\mathrm{th}} / c$. -/
theorem outage_iff_normalized {c S P_th : ℝ} (hc : 0 < c) :
    c * S < P_th ↔ S < outageThresholdNormalized P_th c := by
  rw [outageThresholdNormalized, lt_div_iff₀ hc, mul_comm]

/-- Outage probability reduction: for any measurable space $\Omega$, measure $P$,
normalized received power $S : \Omega \to \mathbb{R}$, positive channel constant $c > 0$, and
threshold $P_{\mathrm{th}}$, $\mathbf{Prob}[c S < P_{\mathrm{th}}] = \mathbf{Prob}[S <
P_{\mathrm{th}} / c]$. -/
theorem measure_outage_eq_normalized {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Ω → ℝ) {c : ℝ} (hc : 0 < c) (P_th : ℝ) :
    P {ω | c * S ω < P_th} = P {ω | S ω < outageThresholdNormalized P_th c} := by
  congr 1
  ext ω
  exact outage_iff_normalized hc

/-- Real-valued outage probability reduction:
$P_{\mathrm{real}}\{c S < P_{\mathrm{th}}\} = P_{\mathrm{real}}\{S < P_{\mathrm{th}} / c\}$. -/
theorem measureReal_outage_eq_normalized {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Ω → ℝ) {c : ℝ} (hc : 0 < c) (P_th : ℝ) :
    P.real {ω | c * S ω < P_th} = P.real {ω | S ω < outageThresholdNormalized P_th c} := by
  rw [measureReal_def, measure_outage_eq_normalized P S hc P_th, ← measureReal_def]

/-- Canonical $\alpha$-$\mu$ probability measure on $\mathbb{R}$, bridged to
`TauCeti.Probability.generalizedGammaMeasure μ α (rHat / μ ^ α⁻¹)`. -/
def alphaMuMeasure (α μ rHat : ℝ) : Measure ℝ :=
  TauCeti.Probability.generalizedGammaMeasure μ α (rHat / μ ^ α⁻¹)

theorem alphaMuMeasure_def (α μ rHat : ℝ) :
    alphaMuMeasure α μ rHat =
      TauCeti.Probability.generalizedGammaMeasure μ α (rHat / μ ^ α⁻¹) := by rfl

/-- For $\alpha > 0$, $\mu > 0$, and $\hat{r} > 0$, `alphaMuMeasure α μ rHat` is a probability
measure. -/
theorem isProbabilityMeasure_alphaMuMeasure {α μ rHat : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (hrHat : 0 < rHat) : IsProbabilityMeasure (alphaMuMeasure α μ rHat) := by
  rw [alphaMuMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_generalizedGammaMeasure hμ hα.ne'
    (div_pos hrHat (Real.rpow_pos_of_pos hμ _))

/-- Probability density function of the $\alpha$-$\mu$ random variable $R$ (Eq. (17)):
$f_R(r) = \frac{\alpha \mu^\mu r^{\alpha\mu - 1}}{\hat{r}^{\alpha\mu}\Gamma(\mu)}
  \exp\left(-\mu \frac{r^\alpha}{\hat{r}^\alpha}\right)$ for $r > 0$ (and $0$ for $r \le 0$). -/
def alphaMuPdf (α μ rHat r : ℝ) : ℝ :=
  if 0 < r then
    (α * μ ^ μ * r ^ (α * μ - 1) / (rHat ^ (α * μ) * Real.Gamma μ)) *
      Real.exp (-μ * (r ^ α / rHat ^ α))
  else 0

theorem alphaMuPdf_def (α μ rHat r : ℝ) :
    alphaMuPdf α μ rHat r =
      if 0 < r then
        (α * μ ^ μ * r ^ (α * μ - 1) / (rHat ^ (α * μ) * Real.Gamma μ)) *
          Real.exp (-μ * (r ^ α / rHat ^ α))
      else 0 := by rfl

@[simp]
theorem alphaMuPdf_of_pos (α μ rHat : ℝ) {r : ℝ} (hr : 0 < r) :
    alphaMuPdf α μ rHat r =
      (α * μ ^ μ * r ^ (α * μ - 1) / (rHat ^ (α * μ) * Real.Gamma μ)) *
        Real.exp (-μ * (r ^ α / rHat ^ α)) := by
  rw [alphaMuPdf, ite_eq_left hr]

@[simp]
theorem alphaMuPdf_of_nonpos (α μ rHat : ℝ) {r : ℝ} (hr : r ≤ 0) :
    alphaMuPdf α μ rHat r = 0 := by
  rw [alphaMuPdf, ite_eq_right (not_lt.mpr hr)]

theorem alphaMuPdf_pos {α μ rHat r : ℝ} (hα : 0 < α) (hμ : 0 < μ) (hrHat : 0 < rHat)
    (hr : 0 < r) : 0 < alphaMuPdf α μ rHat r := by
  rw [alphaMuPdf_of_pos α μ rHat hr]
  have hG : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
  positivity

/-- On $(0, \infty)$, `alphaMuPdf α μ rHat r` coincides with
`TauCeti.Probability.generalizedGammaPDFReal μ α (rHat / μ ^ α⁻¹) r`. -/
theorem alphaMuPdf_eq_generalizedGammaPDFReal {α μ rHat r : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (hrHat : 0 < rHat) (hr : 0 < r) :
    alphaMuPdf α μ rHat r =
      TauCeti.Probability.generalizedGammaPDFReal μ α (rHat / μ ^ α⁻¹) r := by
  set s : ℝ := rHat / μ ^ α⁻¹
  have hs : 0 < s := div_pos hrHat (Real.rpow_pos_of_pos hμ _)
  rw [alphaMuPdf_of_pos α μ rHat hr,
    TauCeti.Probability.generalizedGammaPDFReal_of_pos hμ hα.ne' hs hr,
    abs_of_pos hα]
  have hμa : (μ ^ α⁻¹) ^ α = μ := by
    rw [← Real.rpow_mul hμ.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
  have hpow_exp : (r / s) ^ α = μ * (r ^ α / rHat ^ α) := by
    dsimp [s]
    rw [div_div_eq_mul_div, Real.div_rpow (by positivity) hrHat.le,
      Real.mul_rpow hr.le (Real.rpow_nonneg hμ.le _), hμa]
    ring
  have hs_pow : s ^ (α * μ) = rHat ^ (α * μ) / μ ^ μ := by
    dsimp [s]
    rw [Real.div_rpow hrHat.le (Real.rpow_nonneg hμ.le _),
      ← Real.rpow_mul hμ.le, show α⁻¹ * (α * μ) = μ by field_simp [hα.ne']]
  have hpow_rad : (r / s) ^ (μ * α - 1) / s =
      μ ^ μ * r ^ (α * μ - 1) / rHat ^ (α * μ) := by
    rw [Real.div_rpow hr.le hs.le, Real.rpow_sub hs, Real.rpow_one,
      div_div, div_mul_cancel₀ _ hs.ne', mul_comm μ α, hs_pow, div_div_eq_mul_div]
    ring
  rw [hpow_exp, neg_mul]
  calc
    (α * μ ^ μ * r ^ (α * μ - 1) / (rHat ^ (α * μ) * Real.Gamma μ)) *
        Real.exp (-(μ * (r ^ α / rHat ^ α)))
      = (α / Real.Gamma μ) * (μ ^ μ * r ^ (α * μ - 1) / rHat ^ (α * μ)) *
          Real.exp (-(μ * (r ^ α / rHat ^ α))) := by ring
    _ = (α / Real.Gamma μ) * ((r / s) ^ (μ * α - 1) / s) *
          Real.exp (-(μ * (r ^ α / rHat ^ α))) := by rw [← hpow_rad]
    _ = α / (s * Real.Gamma μ) * (r / s) ^ (μ * α - 1) *
          Real.exp (-(μ * (r ^ α / rHat ^ α))) := by ring

/-- Almost everywhere with respect to Lebesgue measure, `alphaMuPdf α μ rHat` equals
`TauCeti.Probability.generalizedGammaPDFReal μ α (rHat / μ ^ α⁻¹)`. -/
theorem alphaMuPdf_ae_eq_generalizedGammaPDFReal {α μ rHat : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (hrHat : 0 < rHat) :
    alphaMuPdf α μ rHat =ᵐ[volume]
      TauCeti.Probability.generalizedGammaPDFReal μ α (rHat / μ ^ α⁻¹) := by
  have hne : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with r hr
  rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
  · rw [alphaMuPdf_of_nonpos α μ rHat hr_neg.le,
      TauCeti.Probability.generalizedGammaPDFReal_of_nonpos hr_neg.le]
  · exact alphaMuPdf_eq_generalizedGammaPDFReal hα hμ hrHat hr_pos

/-- Cumulative distribution function of the $\alpha$-$\mu$ random variable $R$ (Eq. (18)):
$F_R(r) = \frac{\Gamma(\mu, \mu r^\alpha / \hat{r}^\alpha)}{\Gamma(\mu)}$ for $r > 0$ (and $0$ for
$r \le 0$), where $\Gamma(z, y) = \int_0^y t^{z-1}\exp(-t)\,dt$ denotes the lower incomplete Gamma
function `TauCeti.lowerIncompleteGamma`. -/
def alphaMuCdf (α μ rHat r : ℝ) : ℝ :=
  if 0 < r then
    TauCeti.lowerIncompleteGamma μ (μ * r ^ α / rHat ^ α) / Real.Gamma μ
  else 0

theorem alphaMuCdf_def (α μ rHat r : ℝ) :
    alphaMuCdf α μ rHat r =
      if 0 < r then
        TauCeti.lowerIncompleteGamma μ (μ * r ^ α / rHat ^ α) / Real.Gamma μ
      else 0 := by rfl

/-- For $\alpha > 0$ and $r \ge 0$, `alphaMuCdf` coincides unconditionally with
$\frac{\Gamma(\mu, \mu r^\alpha / \hat{r}^\alpha)}{\Gamma(\mu)}
  = \mathrm{TauCeti.regularizedGamma}\;\mu\;(\mu r^\alpha / \hat{r}^\alpha)$. -/
theorem alphaMuCdf_eq_lowerIncompleteGamma_div {α : ℝ} (hα : 0 < α) (μ rHat : ℝ) {r : ℝ}
    (hr : 0 ≤ r) :
    alphaMuCdf α μ rHat r =
      TauCeti.lowerIncompleteGamma μ (μ * r ^ α / rHat ^ α) / Real.Gamma μ := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [alphaMuCdf, ite_eq_right (not_lt.mpr le_rfl), Real.zero_rpow hα.ne', mul_zero, zero_div,
      TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right μ le_rfl, zero_div]
  · rw [alphaMuCdf, ite_eq_left hr_pos]

theorem alphaMuCdf_eq_regularizedGamma {α : ℝ} (hα : 0 < α) (μ rHat : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    alphaMuCdf α μ rHat r = TauCeti.regularizedGamma μ (μ * r ^ α / rHat ^ α) := by
  rw [alphaMuCdf_eq_lowerIncompleteGamma_div hα μ rHat hr, TauCeti.regularizedGamma_eq_div]

/-- For $\alpha > 0$, $\mu > 0$, and $\hat{r} > 0$, `alphaMuCdf α μ rHat r` coincides with the
canonical measure-theoretic CDF `ProbabilityTheory.cdf (alphaMuMeasure α μ rHat) r`. -/
theorem alphaMuCdf_eq_cdf_alphaMuMeasure {α μ rHat r : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (hrHat : 0 < rHat) :
    alphaMuCdf α μ rHat r = ProbabilityTheory.cdf (alphaMuMeasure α μ rHat) r := by
  set s : ℝ := rHat / μ ^ α⁻¹
  have hs : 0 < s := div_pos hrHat (Real.rpow_pos_of_pos hμ _)
  rw [alphaMuMeasure_def, TauCeti.Probability.cdf_generalizedGammaMeasure_eq hμ hα.ne' hs r]
  rcases le_or_gt r 0 with hr | hr
  · rw [alphaMuCdf_def, ite_eq_right (not_lt.mpr hr), ite_eq_left_iff.mpr fun h ↦ absurd hr h]
  · rw [alphaMuCdf_eq_regularizedGamma hα μ rHat hr.le,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr),
      ite_eq_left_iff.mpr fun h ↦ absurd hα h]
    have harg : (r / s) ^ α = μ * r ^ α / rHat ^ α := by
      dsimp [s]
      rw [div_div_eq_mul_div, Real.div_rpow (by positivity) hrHat.le,
        Real.mul_rpow hr.le (Real.rpow_nonneg hμ.le _), ← Real.rpow_mul hμ.le,
        inv_mul_cancel₀ hα.ne', Real.rpow_one]
      ring
    rw [harg]

/-- Fundamental Theorem of Calculus linking the $\alpha$-$\mu$ density $f_R$ and cumulative
distribution function $F_R$: for $\alpha > 0$, $\mu > 0$, $\hat{r} > 0$, and $r \ge 0$,
$\int_0^r f_R(t)\,dt = F_R(r)$. -/
theorem integral_alphaMuPdf_eq_alphaMuCdf {α μ rHat r : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (hrHat : 0 < rHat) (hr : 0 ≤ r) :
    ∫ t in (0 : ℝ)..r, alphaMuPdf α μ rHat t = alphaMuCdf α μ rHat r := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [intervalIntegral.integral_same,
      alphaMuCdf_eq_lowerIncompleteGamma_div hα μ rHat le_rfl, Real.zero_rpow hα.ne', mul_zero,
      zero_div, TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right μ le_rfl, zero_div]
  let g : ℝ → ℝ := fun t ↦ μ * t ^ α / rHat ^ α
  let F : ℝ → ℝ := fun t ↦ TauCeti.lowerIncompleteGamma μ (g t) / Real.Gamma μ
  have hg_cont : ContinuousOn g (Icc 0 r) := by
    dsimp [g]
    exact ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα.le).const_mul μ).div_const (rHat ^ α)
  have hF_cont : ContinuousOn F (Icc 0 r) :=
    ((TauCeti.continuous_lowerIncompleteGamma μ).comp_continuousOn hg_cont).div_const (Real.Gamma μ)
  have hF_deriv : ∀ t ∈ Ioo 0 r, HasDerivAt F (alphaMuPdf α μ rHat t) t := fun t ht ↦ by
    have ht_pos : 0 < t := ht.1
    have hgt_pos : 0 < g t := by
      dsimp [g]
      positivity
    have hg_deriv : HasDerivAt g (μ * (α * t ^ (α - 1)) / rHat ^ α) t := by
      dsimp [g]
      exact (((Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).const_mul μ).div_const (rHat ^ α))
    have hlow_deriv := TauCeti.hasDerivAt_lowerIncompleteGamma hμ hgt_pos
    have hcomp := (hlow_deriv.comp t hg_deriv).div_const (Real.Gamma μ)
    refine hcomp.congr_deriv ?_
    rw [alphaMuPdf_of_pos α μ rHat ht_pos]
    dsimp [g]
    have hpow_g :
        (μ * t ^ α / rHat ^ α) ^ (μ - 1) =
          μ ^ (μ - 1) * t ^ (α * μ - α) / rHat ^ (α * μ - α) := by
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow hμ.le (Real.rpow_nonneg ht_pos.le α),
        ← Real.rpow_mul ht_pos.le, ← Real.rpow_mul hrHat.le]
      have h1 : α * (μ - 1) = α * μ - α := by ring
      rw [h1]
    have hμ_pow : μ ^ (μ - 1) * μ = μ ^ μ := by
      rw [← Real.rpow_add_one hμ.ne', sub_add_cancel]
    have ht_pow : t ^ (α * μ - α) * t ^ (α - 1) = t ^ (α * μ - 1) := by
      rw [← Real.rpow_add ht_pos]
      congr 1
      ring
    have hrHat_pow : rHat ^ (α * μ - α) * rHat ^ α = rHat ^ (α * μ) := by
      rw [← Real.rpow_add hrHat]
      congr 1
      ring
    rw [hpow_g]
    have hG_ne : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
    have hrHat1_ne : rHat ^ (α * μ - α) ≠ 0 := (Real.rpow_pos_of_pos hrHat _).ne'
    have hrHat2_ne : rHat ^ α ≠ 0 := (Real.rpow_pos_of_pos hrHat _).ne'
    rw [← hrHat_pow]
    have hexp_eq :
        Real.exp (-(μ * t ^ α / rHat ^ α)) = Real.exp (-μ * (t ^ α / rHat ^ α)) := by
      congr 1
      ring
    rw [hexp_eq]
    calc
      (μ ^ (μ - 1) * t ^ (α * μ - α) / rHat ^ (α * μ - α) *
          Real.exp (-μ * (t ^ α / rHat ^ α)) *
          (μ * (α * t ^ (α - 1)) / rHat ^ α)) / Real.Gamma μ
        = (α * (μ ^ (μ - 1) * μ) * (t ^ (α * μ - α) * t ^ (α - 1)) /
            ((rHat ^ (α * μ - α) * rHat ^ α) * Real.Gamma μ)) *
            Real.exp (-μ * (t ^ α / rHat ^ α)) := by
          field_simp [hG_ne, hrHat1_ne, hrHat2_ne]
      _ = (α * μ ^ μ * t ^ (α * μ - 1) /
            ((rHat ^ (α * μ - α) * rHat ^ α) * Real.Gamma μ)) *
            Real.exp (-μ * (t ^ α / rHat ^ α)) := by
          rw [hμ_pow, ht_pow]
  have hf_int : IntervalIntegrable (alphaMuPdf α μ rHat) volume 0 r := by
    have hcont_pdf : ContinuousOn (alphaMuPdf α μ rHat) (Ioc 0 r) := by
      intro t ht
      have hne : t ≠ 0 := ht.1.ne'
      have h_ev : alphaMuPdf α μ rHat =ᶠ[𝓝 t] fun x ↦
          (α * μ ^ μ * x ^ (α * μ - 1) / (rHat ^ (α * μ) * Real.Gamma μ)) *
            Real.exp (-μ * (x ^ α / rHat ^ α)) := by
        filter_upwards [eventually_gt_nhds ht.1] with x hx
        exact alphaMuPdf_of_pos α μ rHat hx
      refine (ContinuousAt.congr ?_ h_ev.symm).continuousWithinAt
      refine (((continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hne))).div_const _).mul
        (Real.continuous_exp.continuousAt.comp
          (continuousAt_const.mul ((continuousAt_id.rpow_const (Or.inl hne)).div_const _))))
    have hdom :
        IntervalIntegrable
          (fun t : ℝ ↦ (α * μ ^ μ / (rHat ^ (α * μ) * Real.Gamma μ)) * t ^ (α * μ - 1))
          volume 0 r :=
      (intervalIntegral.intervalIntegrable_rpow' (by nlinarith : -1 < α * μ - 1)).const_mul _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr] at hdom ⊢
    refine Integrable.mono' hdom (hcont_pdf.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_pos : 0 < t := ht.1
    have hG_pos : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
    rw [Real.norm_of_nonneg (alphaMuPdf_pos hα hμ hrHat ht_pos).le,
      alphaMuPdf_of_pos α μ rHat ht_pos]
    have hexp_le : Real.exp (-μ * (t ^ α / rHat ^ α)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hpos : 0 ≤ μ * (t ^ α / rHat ^ α) := by positivity
      linarith
    have hcoef_nonneg : 0 ≤ α * μ ^ μ * t ^ (α * μ - 1) / (rHat ^ (α * μ) * Real.Gamma μ) := by
      positivity
    calc
      α * μ ^ μ * t ^ (α * μ - 1) / (rHat ^ (α * μ) * Real.Gamma μ) *
          Real.exp (-μ * (t ^ α / rHat ^ α))
        ≤ α * μ ^ μ * t ^ (α * μ - 1) / (rHat ^ (α * μ) * Real.Gamma μ) * 1 :=
          mul_le_mul_of_nonneg_left hexp_le hcoef_nonneg
      _ = α * μ ^ μ / (rHat ^ (α * μ) * Real.Gamma μ) * t ^ (α * μ - 1) := by ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hF_cont hF_deriv hf_int
  have hF0 : F 0 = 0 := by
    dsimp [F, g]
    rw [Real.zero_rpow hα.ne', mul_zero, zero_div,
      TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right μ le_rfl, zero_div]
  rw [hftc, hF0, sub_zero, alphaMuCdf_eq_lowerIncompleteGamma_div hα μ rHat hr]

/-- Analytic formula for the $k$-th order moment of an $\alpha$-$\mu$ random variable $R$:
$E[R^k] = \hat{r}^k \frac{\Gamma(\mu + k/\alpha)}{\mu^{k/\alpha}\Gamma(\mu)}$. -/
def alphaMuMoment (α μ rHat k : ℝ) : ℝ :=
  rHat ^ k * (Real.Gamma (μ + k / α) / (μ ^ (k / α) * Real.Gamma μ))

theorem alphaMuMoment_def (α μ rHat k : ℝ) :
    alphaMuMoment α μ rHat k =
      rHat ^ k * (Real.Gamma (μ + k / α) / (μ ^ (k / α) * Real.Gamma μ)) := by rfl

/-- Exact integral derivation of the $k$-th order moment of the $\alpha$-$\mu$ distribution:
for $\alpha > 0$, $\mu > 0$, $\hat{r} > 0$, and $k$ with $\mu + k / \alpha > 0$,
$\int_0^\infty r^k f_R(r)\,dr = \hat{r}^k \frac{\Gamma(\mu + k/\alpha)}{\mu^{k/\alpha}\Gamma(\mu)}$.
-/
theorem integral_rpow_alphaMuPdf {α μ rHat k : ℝ} (hα : 0 < α) (hμ : 0 < μ) (hrHat : 0 < rHat)
    (hk : 0 < μ + k / α) :
    ∫ r in Ioi (0 : ℝ), r ^ k * alphaMuPdf α μ rHat r = alphaMuMoment α μ rHat k := by
  let b : ℝ := μ / rHat ^ α
  have hb : 0 < b := by positivity
  let q : ℝ := α * μ + k - 1
  have hq : -1 < q := by
    dsimp [q]
    have h1 : 0 < α * (μ + k / α) := mul_pos hα hk
    have h2 : α * (μ + k / α) = α * μ + k := by
      rw [mul_add, mul_div_cancel₀ k hα.ne']
    linarith
  have hcongr :
      ∫ r in Ioi (0 : ℝ), r ^ k * alphaMuPdf α μ rHat r =
        ∫ r in Ioi (0 : ℝ),
          (α * μ ^ μ / (rHat ^ (α * μ) * Real.Gamma μ)) * (r ^ q * Real.exp (-b * r ^ α)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [alphaMuPdf_of_pos α μ rHat hr]
    have hr_pow : r ^ k * r ^ (α * μ - 1) = r ^ q := by
      rw [← Real.rpow_add hr]
      dsimp [q]
      congr 1
      ring
    have hexp : -μ * (r ^ α / rHat ^ α) = -b * r ^ α := by
      dsimp [b]
      ring
    rw [hexp, ← hr_pow]
    ring
  rw [hcongr, integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow hα hq hb]
  have hqp : (q + 1) / α = μ + k / α := by
    dsimp [q]
    rw [sub_add_cancel, add_div, mul_div_cancel_left₀ μ hα.ne']
  have hnqp : -(q + 1) / α = -(μ + k / α) := by
    rw [neg_div, hqp]
  rw [hqp, hnqp]
  have hb_pow : b ^ (-(μ + k / α)) = μ ^ (-μ) * μ ^ (-(k / α)) * (rHat ^ (α * μ) * rHat ^ k) := by
    dsimp [b]
    rw [Real.rpow_neg hb.le,
      Real.div_rpow hμ.le (Real.rpow_pos_of_pos hrHat α).le, inv_div,
      ← Real.rpow_mul hrHat.le]
    have hmul : α * (μ + k / α) = α * μ + k := by
      rw [mul_add, mul_div_cancel₀ k hα.ne']
    rw [hmul, Real.rpow_add hrHat, Real.rpow_add hμ, Real.rpow_neg hμ.le, Real.rpow_neg hμ.le]
    ring
  dsimp [alphaMuMoment]
  rw [hb_pow]
  have hμ1 : μ ^ μ * μ ^ (-μ) = 1 := by
    rw [← Real.rpow_add hμ, add_neg_cancel, Real.rpow_zero]
  have hμ2 : μ ^ (-(k / α)) = (μ ^ (k / α))⁻¹ := Real.rpow_neg hμ.le (k / α)
  rw [hμ2]
  have hG_ne : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
  have hrHat_ne : rHat ^ (α * μ) ≠ 0 := (Real.rpow_pos_of_pos hrHat _).ne'
  have hμk_ne : μ ^ (k / α) ≠ 0 := (Real.rpow_pos_of_pos hμ _).ne'
  calc
    α * μ ^ μ / (rHat ^ (α * μ) * Real.Gamma μ) *
        (μ ^ (-μ) * (μ ^ (k / α))⁻¹ * (rHat ^ (α * μ) * rHat ^ k) * (1 / α) *
          Real.Gamma (μ + k / α))
      = ((α / α) * (μ ^ μ * μ ^ (-μ)) * (rHat ^ (α * μ) / rHat ^ (α * μ))) *
          (rHat ^ k * (Real.Gamma (μ + k / α) / (μ ^ (k / α) * Real.Gamma μ))) := by
        field_simp [hα.ne', hG_ne, hrHat_ne, hμk_ne]
    _ = rHat ^ k * (Real.Gamma (μ + k / α) / (μ ^ (k / α) * Real.Gamma μ)) := by
        rw [div_self hα.ne', hμ1, div_self hrHat_ne, mul_one, mul_one, one_mul]

/-- The $\alpha$-$\mu$ density `alphaMuPdf α μ rHat` integrates to $1$ over $(0, \infty)$. -/
theorem integral_alphaMuPdf {α μ rHat : ℝ} (hα : 0 < α) (hμ : 0 < μ) (hrHat : 0 < rHat) :
    ∫ r in Ioi (0 : ℝ), alphaMuPdf α μ rHat r = 1 := by
  have h := integral_rpow_alphaMuPdf hα hμ hrHat (k := 0) (by simpa using hμ)
  simp only [Real.rpow_zero, one_mul, alphaMuMoment, zero_div, add_zero] at h
  rw [h, div_self (Real.Gamma_pos_of_pos hμ).ne']

/-- Exact $k$-th real-power moment under the canonical measure `alphaMuMeasure α μ rHat`
(Eq. (19)). -/
theorem integral_rpow_alphaMuMeasure_eq_alphaMuMoment {α μ rHat k : ℝ} (hα : 0 < α)
    (hμ : 0 < μ) (hrHat : 0 < rHat) (hk : 0 < μ + k / α) :
    ∫ r, r ^ k ∂alphaMuMeasure α μ rHat = alphaMuMoment α μ rHat k := by
  set s : ℝ := rHat / μ ^ α⁻¹
  have hs : 0 < s := div_pos hrHat (Real.rpow_pos_of_pos hμ _)
  rw [alphaMuMeasure_def,
    TauCeti.Probability.integral_rpow_generalizedGammaMeasure hμ hα.ne' hs hk,
    alphaMuMoment_def]
  have hs_pow : s ^ k = rHat ^ k / μ ^ (k / α) := by
    dsimp [s]
    rw [Real.div_rpow hrHat.le (Real.rpow_nonneg hμ.le _), ← Real.rpow_mul hμ.le,
      inv_mul_eq_div]
  rw [hs_pow]
  ring

/-- Exact $n$-th natural-power moment under the canonical measure `alphaMuMeasure α μ rHat`
(Eq. (19)). -/
theorem integral_pow_alphaMuMeasure_eq_alphaMuMoment {α μ rHat : ℝ} (hα : 0 < α)
    (hμ : 0 < μ) (hrHat : 0 < rHat) (n : ℕ) :
    ∫ r, r ^ n ∂alphaMuMeasure α μ rHat = alphaMuMoment α μ rHat n := by
  have hn : 0 < μ + (n : ℝ) / α := by positivity
  simpa only [Real.rpow_natCast] using
    integral_rpow_alphaMuMeasure_eq_alphaMuMoment hα hμ hrHat hn

/-- Strict Cauchy–Schwarz / positive-variance inequality for the Gamma function: for $\mu > 0$,
$a \neq 0$, and $\mu + 2 a > 0$,
$\Gamma(\mu)\Gamma(\mu + 2a) - \Gamma(\mu + a)^2 > 0$. -/
theorem gamma_mul_gamma_sub_gamma_sq_pos {μ a : ℝ} (hμ : 0 < μ) (ha : a ≠ 0)
    (h2a : 0 < μ + 2 * a) :
    0 < Real.Gamma μ * Real.Gamma (μ + 2 * a) - Real.Gamma (μ + a) ^ 2 := by
  let γ : Measure ℝ := ProbabilityTheory.gammaMeasure μ 1
  have hγ_prob : IsProbabilityMeasure γ :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hμ zero_lt_one
  have ha1 : 0 < μ + a := by
    rcases le_or_gt 0 a with h | h <;> linarith
  have h_ae_pos : ∀ᵐ x ∂γ, 0 < x := TauCeti.Probability.ae_pos_gammaMeasure μ 1
  have hint_a : Integrable (fun x : ℝ ↦ x ^ a) γ :=
    (TauCeti.Probability.integrable_rpow_gammaMeasure_iff hμ zero_lt_one a).mpr (by linarith)
  have hint_2a : Integrable (fun x : ℝ ↦ x ^ (2 * a)) γ :=
    (TauCeti.Probability.integrable_rpow_gammaMeasure_iff hμ zero_lt_one (2 * a)).mpr (by linarith)
  let c : ℝ := Real.Gamma (μ + a) / Real.Gamma μ
  let f : ℝ → ℝ := fun x ↦ (x ^ a - c) ^ 2
  have hf_ae : f =ᵐ[γ] fun x ↦ x ^ (2 * a) - 2 * c * x ^ a + c ^ 2 := by
    filter_upwards [h_ae_pos] with x hx
    dsimp [f]
    have hsq : (x ^ a) ^ 2 = x ^ (2 * a) := by
      rw [← Real.rpow_natCast (x ^ a) 2, ← Real.rpow_mul hx.le]
      congr 1
      ring
    linarith [show (x ^ a - c) ^ 2 = (x ^ a) ^ 2 - 2 * c * x ^ a + c ^ 2 by ring]
  have h2a_sub : Integrable (fun x : ℝ ↦ x ^ (2 * a) - 2 * c * x ^ a) γ :=
    hint_2a.sub (hint_a.const_mul (2 * c))
  have hf_int : Integrable f γ :=
    (h2a_sub.add (integrable_const (c ^ 2))).congr hf_ae.symm
  have hint_f_eq :
      ∫ x, f x ∂γ =
        (Real.Gamma μ * Real.Gamma (μ + 2 * a) - Real.Gamma (μ + a) ^ 2) / Real.Gamma μ ^ 2 := by
    rw [integral_congr_ae hf_ae,
      integral_add h2a_sub (integrable_const (c ^ 2)),
      integral_sub hint_2a (hint_a.const_mul (2 * c)), integral_const_mul, integral_const,
      measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
      TauCeti.Probability.integral_rpow_gammaMeasure hμ zero_lt_one (by linarith : -μ < 2 * a),
      TauCeti.Probability.integral_rpow_gammaMeasure hμ zero_lt_one (by linarith : -μ < a),
      Real.one_rpow, Real.one_rpow, one_mul, one_mul]
    have hG_ne : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
    dsimp [c]
    field_simp [hG_ne]
    ring
  have hf_nn : 0 ≤ f := fun x ↦ sq_nonneg (x ^ a - c)
  have hγ_Ioi : γ (Ioi (0 : ℝ)) = 1 := by
    have hzero : γ (Ioi (0 : ℝ))ᶜ = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [h_ae_pos] with x hx
      exact fun h ↦ h hx
    rw [← compl_compl (Ioi (0 : ℝ)), measure_compl measurableSet_Ioi.compl (measure_ne_top γ _),
      hzero, measure_univ, tsub_zero]
  have hγ_supp : 0 < γ (Function.support f) := by
    by_cases hex : ∃ x₀ ∈ Ioi (0 : ℝ), x₀ ^ a = c
    · obtain ⟨x₀, hx₀_pos, hx₀⟩ := hex
      have hsub : Ioi (0 : ℝ) \ {x₀} ⊆ Function.support f := fun x hx ↦ by
        have hne : x ^ a ≠ c := fun h ↦
          hx.2 (Real.rpow_left_injOn ha hx.1.le (le_of_lt hx₀_pos) (h.trans hx₀.symm))
        exact pow_ne_zero 2 (sub_ne_zero.mpr hne)
      have hγ_diff : γ (Ioi (0 : ℝ) \ {x₀}) = 1 := by
        refine le_antisymm ((measure_mono sdiff_subset).trans_eq hγ_Ioi) ?_
        have hinc : Ioi (0 : ℝ) ⊆ (Ioi (0 : ℝ) \ {x₀}) ∪ {x₀} := fun x hx ↦
          (eq_or_ne x x₀).elim (fun heq ↦ Or.inr heq) (fun hne ↦ Or.inl ⟨hx, hne⟩)
        have hle := (measure_mono (μ := γ) hinc).trans (measure_union_le _ _)
        rw [measure_singleton x₀, add_zero, hγ_Ioi] at hle
        exact hle
      calc
        (0 : ℝ≥0∞) < 1 := zero_lt_one
        _ = γ (Ioi (0 : ℝ) \ {x₀}) := hγ_diff.symm
        _ ≤ γ (Function.support f) := measure_mono hsub
    · have hsub : Ioi (0 : ℝ) ⊆ Function.support f := fun x hx ↦ by
        have hne : x ^ a ≠ c := fun h ↦ hex ⟨x, hx, h⟩
        exact pow_ne_zero 2 (sub_ne_zero.mpr hne)
      calc
        (0 : ℝ≥0∞) < 1 := zero_lt_one
        _ = γ (Ioi (0 : ℝ)) := hγ_Ioi.symm
        _ ≤ γ (Function.support f) := measure_mono hsub
  have hf_pos : 0 < ∫ x, f x ∂γ := (integral_pos_iff_support_of_nonneg hf_nn hf_int).mpr hγ_supp
  rw [hint_f_eq] at hf_pos
  have hG2_pos : 0 < Real.Gamma μ ^ 2 := sq_pos_of_pos (Real.Gamma_pos_of_pos hμ)
  exact (div_pos_iff_of_pos_right hG2_pos).mp hf_pos

/-- Strict positivity of the moment-matching variance denominator
$E[R^{2k}] - E[R^k]^2 > 0$ for $\alpha > 0$, $\mu > 0$, $\hat{r} > 0$, $k \neq 0$, and
$\mu + 2k/\alpha > 0$. -/
theorem alphaMuMoment_sub_sq_pos {α μ rHat k : ℝ} (hα : 0 < α) (hμ : 0 < μ) (hrHat : 0 < rHat)
    (hk : k ≠ 0) (h2k : 0 < μ + 2 * k / α) :
    0 < alphaMuMoment α μ rHat (2 * k) - alphaMuMoment α μ rHat k ^ 2 := by
  have hden : 0 < Real.Gamma μ * Real.Gamma (μ + 2 * k / α) - Real.Gamma (μ + k / α) ^ 2 := by
    simpa only [mul_div_assoc'] using
      gamma_mul_gamma_sub_gamma_sq_pos hμ (div_ne_zero hk hα.ne')
        (by simpa only [mul_div_assoc'] using h2k)
  have hG_pos : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
  have hr2k : (rHat ^ k) ^ 2 = rHat ^ (2 * k) := by
    rw [← Real.rpow_natCast (rHat ^ k) 2, ← Real.rpow_mul hrHat.le]
    congr 1
    ring
  have hμ2k : (μ ^ (k / α)) ^ 2 = μ ^ (2 * k / α) := by
    rw [← Real.rpow_natCast (μ ^ (k / α)) 2, ← Real.rpow_mul hμ.le]
    congr 1
    ring
  rw [alphaMuMoment_def, alphaMuMoment_def, mul_pow, div_pow, hr2k, mul_pow, hμ2k]
  have hid :
      rHat ^ (2 * k) * (Real.Gamma (μ + 2 * k / α) / (μ ^ (2 * k / α) * Real.Gamma μ)) -
          rHat ^ (2 * k) * (Real.Gamma (μ + k / α) ^ 2 / (μ ^ (2 * k / α) * Real.Gamma μ ^ 2)) =
        (rHat ^ (2 * k) / (μ ^ (2 * k / α) * Real.Gamma μ ^ 2)) *
          (Real.Gamma μ * Real.Gamma (μ + 2 * k / α) - Real.Gamma (μ + k / α) ^ 2) := by
    have hG_ne := hG_pos.ne'
    have hμ_ne := (Real.rpow_pos_of_pos hμ (2 * k / α)).ne'
    field_simp [hG_ne, hμ_ne]
  rw [hid]
  exact mul_pos (div_pos (Real.rpow_pos_of_pos hrHat _)
    (mul_pos (Real.rpow_pos_of_pos hμ _) (sq_pos_of_pos hG_pos))) hden

/-- First moment-based estimator equation: when $E[S] = E[R]$ and
$E[S^2] = E[R^2]$ match the $\alpha$-$\mu$ moments,
$\frac{\Gamma^2(\mu + 1/\alpha)}{\Gamma(\mu)\Gamma(\mu + 2/\alpha) - \Gamma^2(\mu + 1/\alpha)}
  = \frac{E^2[S]}{E[S^2] - E^2[S]}$. -/
theorem alphaMuMoment_estimator_one {α μ rHat : ℝ} (hμ : 0 < μ) (hrHat : 0 < rHat) :
    Real.Gamma (μ + 1 / α) ^ 2 /
        (Real.Gamma μ * Real.Gamma (μ + 2 / α) - Real.Gamma (μ + 1 / α) ^ 2) =
      alphaMuMoment α μ rHat 1 ^ 2 /
        (alphaMuMoment α μ rHat 2 - alphaMuMoment α μ rHat 1 ^ 2) := by
  dsimp [alphaMuMoment]
  have hG_ne : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
  have hr1 : (rHat ^ (1 : ℝ)) ^ 2 = rHat ^ (2 : ℝ) := by
    rw [← Real.rpow_natCast (rHat ^ (1 : ℝ)) 2, ← Real.rpow_mul hrHat.le]
    norm_num
  have hμ1 : (μ ^ (1 / α)) ^ 2 = μ ^ (2 / α) := by
    rw [← Real.rpow_natCast (μ ^ (1 / α)) 2, ← Real.rpow_mul hμ.le]
    congr 1
    ring
  have hr2_ne : rHat ^ (2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hrHat 2).ne'
  have hμ2_ne : μ ^ (2 / α) ≠ 0 := (Real.rpow_pos_of_pos hμ (2 / α)).ne'
  rw [mul_pow, div_pow, mul_pow, hr1, hμ1]
  have hnum :
      rHat ^ (2 : ℝ) * (Real.Gamma (μ + 1 / α) ^ 2 / (μ ^ (2 / α) * Real.Gamma μ ^ 2)) =
        (rHat ^ (2 : ℝ) / (μ ^ (2 / α) * Real.Gamma μ ^ 2)) * Real.Gamma (μ + 1 / α) ^ 2 := by
    ring
  have hden :
      rHat ^ (2 : ℝ) * (Real.Gamma (μ + 2 / α) / (μ ^ (2 / α) * Real.Gamma μ)) -
          rHat ^ (2 : ℝ) * (Real.Gamma (μ + 1 / α) ^ 2 / (μ ^ (2 / α) * Real.Gamma μ ^ 2)) =
        (rHat ^ (2 : ℝ) / (μ ^ (2 / α) * Real.Gamma μ ^ 2)) *
          (Real.Gamma μ * Real.Gamma (μ + 2 / α) - Real.Gamma (μ + 1 / α) ^ 2) := by
    field_simp [hG_ne, hμ2_ne]
  rw [hden, hnum,
    mul_div_mul_left _ _ (div_ne_zero hr2_ne (mul_ne_zero hμ2_ne (pow_ne_zero 2 hG_ne)))]

/-- Second moment-based estimator equation: when $E[S^2] = E[R^2]$ and
$E[S^4] = E[R^4]$ match the $\alpha$-$\mu$ moments,
$\frac{\Gamma^2(\mu + 2/\alpha)}{\Gamma(\mu)\Gamma(\mu + 4/\alpha) - \Gamma^2(\mu + 2/\alpha)}
  = \frac{E^2[S^2]}{E[S^4] - E^2[S^2]}$. -/
theorem alphaMuMoment_estimator_two {α μ rHat : ℝ} (hμ : 0 < μ) (hrHat : 0 < rHat) :
    Real.Gamma (μ + 2 / α) ^ 2 /
        (Real.Gamma μ * Real.Gamma (μ + 4 / α) - Real.Gamma (μ + 2 / α) ^ 2) =
      alphaMuMoment α μ rHat 2 ^ 2 /
        (alphaMuMoment α μ rHat 4 - alphaMuMoment α μ rHat 2 ^ 2) := by
  dsimp [alphaMuMoment]
  have hG_ne : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
  have hr2 : (rHat ^ (2 : ℝ)) ^ 2 = rHat ^ (4 : ℝ) := by
    rw [← Real.rpow_natCast (rHat ^ (2 : ℝ)) 2, ← Real.rpow_mul hrHat.le]
    norm_num
  have hμ2 : (μ ^ (2 / α)) ^ 2 = μ ^ (4 / α) := by
    rw [← Real.rpow_natCast (μ ^ (2 / α)) 2, ← Real.rpow_mul hμ.le]
    congr 1
    ring
  have hr4_ne : rHat ^ (4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hrHat 4).ne'
  have hμ4_ne : μ ^ (4 / α) ≠ 0 := (Real.rpow_pos_of_pos hμ (4 / α)).ne'
  rw [mul_pow, div_pow, mul_pow, hr2, hμ2]
  have hnum :
      rHat ^ (4 : ℝ) * (Real.Gamma (μ + 2 / α) ^ 2 / (μ ^ (4 / α) * Real.Gamma μ ^ 2)) =
        (rHat ^ (4 : ℝ) / (μ ^ (4 / α) * Real.Gamma μ ^ 2)) * Real.Gamma (μ + 2 / α) ^ 2 := by
    ring
  have hden :
      rHat ^ (4 : ℝ) * (Real.Gamma (μ + 4 / α) / (μ ^ (4 / α) * Real.Gamma μ)) -
          rHat ^ (4 : ℝ) * (Real.Gamma (μ + 2 / α) ^ 2 / (μ ^ (4 / α) * Real.Gamma μ ^ 2)) =
        (rHat ^ (4 : ℝ) / (μ ^ (4 / α) * Real.Gamma μ ^ 2)) *
          (Real.Gamma μ * Real.Gamma (μ + 4 / α) - Real.Gamma (μ + 2 / α) ^ 2) := by
    field_simp [hG_ne, hμ4_ne]
  rw [hden, hnum,
    mul_div_mul_left _ _ (div_ne_zero hr4_ne (mul_ne_zero hμ4_ne (pow_ne_zero 2 hG_ne)))]

/-- Third moment-based estimator equation: when $E[S] = E[R]$ matches the
first $\alpha$-$\mu$ moment,
$\hat{r} = \frac{\mu^{1/\alpha}\Gamma(\mu) E[S]}{\Gamma(\mu + 1/\alpha)}$. -/
theorem alphaMuMoment_estimator_rHat {α μ rHat : ℝ} (hμ : 0 < μ)
    (hG1 : Real.Gamma (μ + 1 / α) ≠ 0) :
    rHat =
      μ ^ (1 / α) * Real.Gamma μ * alphaMuMoment α μ rHat 1 / Real.Gamma (μ + 1 / α) := by
  dsimp [alphaMuMoment]
  rw [Real.rpow_one]
  have hG_ne : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
  have hμ1_ne : μ ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos hμ (1 / α)).ne'
  field_simp [hG_ne, hμ1_ne, hG1]

/-- Moment-matching estimator system (Eqs. (20)–(22)): whenever the 1st, 2nd, and 4th moments of
a random variable $S$ match those
of `alphaMuMeasure α μ rHat` ($\alpha, \mu, \hat{r} > 0$), all denominators are strictly positive
and the three estimator identities hold. -/
theorem moment_matching_estimators_of_eq_moments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → ℝ} {α μ rHat : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hrHat : 0 < rHat)
    (hE1 : ∫ ω, S ω ∂P = ∫ r, r ∂alphaMuMeasure α μ rHat)
    (hE2 : ∫ ω, S ω ^ 2 ∂P = ∫ r, r ^ 2 ∂alphaMuMeasure α μ rHat)
    (hE4 : ∫ ω, S ω ^ 4 ∂P = ∫ r, r ^ 4 ∂alphaMuMeasure α μ rHat) :
    0 < Real.Gamma μ * Real.Gamma (μ + 2 / α) - Real.Gamma (μ + 1 / α) ^ 2 ∧
      0 < (∫ ω, S ω ^ 2 ∂P) - (∫ ω, S ω ∂P) ^ 2 ∧
      0 < Real.Gamma μ * Real.Gamma (μ + 4 / α) - Real.Gamma (μ + 2 / α) ^ 2 ∧
      0 < (∫ ω, S ω ^ 4 ∂P) - (∫ ω, S ω ^ 2 ∂P) ^ 2 ∧
      Real.Gamma (μ + 1 / α) ≠ 0 ∧
      Real.Gamma (μ + 1 / α) ^ 2 /
          (Real.Gamma μ * Real.Gamma (μ + 2 / α) - Real.Gamma (μ + 1 / α) ^ 2) =
        (∫ ω, S ω ∂P) ^ 2 / ((∫ ω, S ω ^ 2 ∂P) - (∫ ω, S ω ∂P) ^ 2) ∧
      Real.Gamma (μ + 2 / α) ^ 2 /
          (Real.Gamma μ * Real.Gamma (μ + 4 / α) - Real.Gamma (μ + 2 / α) ^ 2) =
        (∫ ω, S ω ^ 2 ∂P) ^ 2 / ((∫ ω, S ω ^ 4 ∂P) - (∫ ω, S ω ^ 2 ∂P) ^ 2) ∧
      rHat = μ ^ (1 / α) * Real.Gamma μ * (∫ ω, S ω ∂P) / Real.Gamma (μ + 1 / α) := by
  have h1m : ∫ r, r ∂alphaMuMeasure α μ rHat = alphaMuMoment α μ rHat 1 := by
    simpa only [pow_one, Nat.cast_one] using
      integral_pow_alphaMuMeasure_eq_alphaMuMoment hα hμ hrHat 1
  have h2m : ∫ r, r ^ 2 ∂alphaMuMeasure α μ rHat = alphaMuMoment α μ rHat 2 := by
    simpa only [Nat.cast_ofNat] using
      integral_pow_alphaMuMeasure_eq_alphaMuMoment hα hμ hrHat 2
  have h4m : ∫ r, r ^ 4 ∂alphaMuMeasure α μ rHat = alphaMuMoment α μ rHat 4 := by
    simpa only [Nat.cast_ofNat] using
      integral_pow_alphaMuMeasure_eq_alphaMuMoment hα hμ hrHat 4
  have h1 : ∫ ω, S ω ∂P = alphaMuMoment α μ rHat 1 := hE1.trans h1m
  have h2 : ∫ ω, S ω ^ 2 ∂P = alphaMuMoment α μ rHat 2 := hE2.trans h2m
  have h4 : ∫ ω, S ω ^ 4 ∂P = alphaMuMoment α μ rHat 4 := hE4.trans h4m
  have hdenG1 :
      0 < Real.Gamma μ * Real.Gamma (μ + 2 / α) - Real.Gamma (μ + 1 / α) ^ 2 := by
    simpa only [mul_one_div] using
      gamma_mul_gamma_sub_gamma_sq_pos hμ (one_div_ne_zero hα.ne') (by positivity)
  have hdenG2 :
      0 < Real.Gamma μ * Real.Gamma (μ + 4 / α) - Real.Gamma (μ + 2 / α) ^ 2 := by
    simpa only [show (2 : ℝ) * (2 / α) = 4 / α by ring] using
      gamma_mul_gamma_sub_gamma_sq_pos hμ (div_ne_zero two_ne_zero hα.ne') (by positivity)
  have hdenS1 : 0 < (∫ ω, S ω ^ 2 ∂P) - (∫ ω, S ω ∂P) ^ 2 := by
    rw [h1, h2]
    simpa only [mul_one] using
      alphaMuMoment_sub_sq_pos hα hμ hrHat one_ne_zero (by positivity)
  have hdenS2 : 0 < (∫ ω, S ω ^ 4 ∂P) - (∫ ω, S ω ^ 2 ∂P) ^ 2 := by
    rw [h2, h4]
    simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using
      alphaMuMoment_sub_sq_pos hα hμ hrHat two_ne_zero (by positivity)
  have hG1_ne : Real.Gamma (μ + 1 / α) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity : 0 < μ + 1 / α)).ne'
  refine ⟨hdenG1, hdenS1, hdenG2, hdenS2, hG1_ne, ?_, ?_, ?_⟩
  · rw [h1, h2]
    exact alphaMuMoment_estimator_one hμ hrHat
  · rw [h2, h4]
    exact alphaMuMoment_estimator_two hμ hrHat
  · rw [h1]
    exact alphaMuMoment_estimator_rHat hμ hG1_ne

/-! ### Multinomial Expansion, Fading Moments, and
Reindexing -/

/-- Recursive iterated binomial sum expanding the $n_0$-th moment of a sum of $M$ products:
$\sum_{n_1=0}^{n_0} \sum_{n_2=0}^{n_1} \cdots \sum_{n_{M-1}=0}^{n_{M-2}}
  \binom{n_0}{n_1}\cdots\binom{n_{M-2}}{n_{M-1}} \Phi(n_0 - n_1, n_1 - n_2, \dots, n_{M-1})$. -/
def iteratedBinomialSum : ∀ (M : ℕ), ((Fin M → ℕ) → ℝ) → ℕ → ℝ
  | 0, _, n_0 => if n_0 = 0 then 1 else 0
  | 1, Φ, n_0 => Φ (fun _ ↦ n_0)
  | M + 2, Φ, n_0 =>
      ∑ n_1 ∈ Finset.range (n_0 + 1),
        (n_0.choose n_1 : ℝ) *
          iteratedBinomialSum (M + 1) (fun k ↦ Φ (Fin.cons (n_0 - n_1) k)) n_1

theorem iteratedBinomialSum_def (M : ℕ) (Φ : (Fin M → ℕ) → ℝ) (n_0 : ℕ) :
    iteratedBinomialSum M Φ n_0 =
      match M, Φ, n_0 with
      | 0, _, n_0 => if n_0 = 0 then 1 else 0
      | 1, Φ, n_0 => Φ (fun _ ↦ n_0)
      | M + 2, Φ, n_0 =>
          ∑ n_1 ∈ Finset.range (n_0 + 1),
            (n_0.choose n_1 : ℝ) *
              iteratedBinomialSum (M + 1) (fun k ↦ Φ (Fin.cons (n_0 - n_1) k)) n_1 := by
  rcases M with _ | _ | M <;> rfl

@[simp]
theorem iteratedBinomialSum_zero (Φ : (Fin 0 → ℕ) → ℝ) (n_0 : ℕ) :
    iteratedBinomialSum 0 Φ n_0 = if n_0 = 0 then 1 else 0 := by rfl

@[simp]
theorem iteratedBinomialSum_one (Φ : (Fin 1 → ℕ) → ℝ) (n_0 : ℕ) :
    iteratedBinomialSum 1 Φ n_0 = Φ (fun _ ↦ n_0) := by rfl

@[simp]
theorem iteratedBinomialSum_succ_succ (M : ℕ) (Φ : (Fin (M + 2) → ℕ) → ℝ) (n_0 : ℕ) :
    iteratedBinomialSum (M + 2) Φ n_0 =
      ∑ n_1 ∈ Finset.range (n_0 + 1),
        (n_0.choose n_1 : ℝ) *
          iteratedBinomialSum (M + 1) (fun k ↦ Φ (Fin.cons (n_0 - n_1) k)) n_1 := by rfl

/-- Iterated binomial multinomial identity: for any $M \ge 1$ and any
$U, Z : \mathrm{Fin}\,M \to \mathbb{R}$,
$\left(\sum_{i=1}^M U_i Z_i\right)^{n_0} = \sum_{n_1=0}^{n_0}\cdots\sum_{n_{M-1}=0}^{n_{M-2}}
  \binom{n_0}{n_1}\cdots\binom{n_{M-2}}{n_{M-1}}
  \left(\prod_{i=1}^M U_i^{k_i}\right)\left(\prod_{i=1}^M Z_i^{k_i}\right)$. -/
theorem normalizedReceivedPower_pow_eq_iteratedBinomialSum :
    ∀ (M : ℕ) (U Z : Fin (M + 1) → ℝ) (n_0 : ℕ),
      normalizedReceivedPower U Z ^ n_0 =
        iteratedBinomialSum (M + 1)
          (fun k ↦ (∏ i : Fin (M + 1), U i ^ k i) * (∏ i : Fin (M + 1), Z i ^ k i)) n_0
  | 0, U, Z, n_0 => by
      simp [normalizedReceivedPower_def, iteratedBinomialSum, mul_pow]
  | M + 1, U, Z, n_0 => by
      rw [normalizedReceivedPower_def, Fin.sum_univ_succ, add_comm (U 0 * Z 0), add_pow]
      rw [iteratedBinomialSum_succ_succ]
      refine Finset.sum_congr rfl fun n_1 _ ↦ ?_
      have hind := normalizedReceivedPower_pow_eq_iteratedBinomialSum M
        (fun i ↦ U i.succ) (fun i ↦ Z i.succ) n_1
      rw [normalizedReceivedPower_def] at hind
      rw [hind]
      have hlin :
          ∀ (N : ℕ) (c : ℝ) (Ψ : (Fin (N + 1) → ℕ) → ℝ) (m : ℕ),
            c * iteratedBinomialSum (N + 1) Ψ m =
              iteratedBinomialSum (N + 1) (fun k ↦ c * Ψ k) m := by
        intro N
        induction N with
        | zero => intros; rfl
        | succ N ih =>
          intro c Ψ m
          simp only [iteratedBinomialSum_succ_succ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_assoc, mul_comm c, mul_assoc, ih]
      rw [show (iteratedBinomialSum (M + 1)
            (fun k ↦ (∏ i : Fin (M + 1), U i.succ ^ k i) *
              (∏ i : Fin (M + 1), Z i.succ ^ k i)) n_1) *
            (U 0 * Z 0) ^ (n_0 - n_1) * (n_0.choose n_1 : ℝ) =
          (n_0.choose n_1 : ℝ) *
            ((U 0 * Z 0) ^ (n_0 - n_1) *
              iteratedBinomialSum (M + 1)
                (fun k ↦ (∏ i : Fin (M + 1), U i.succ ^ k i) *
                  (∏ i : Fin (M + 1), Z i.succ ^ k i)) n_1) by ring]
      congr 1
      rw [hlin]
      congr 1
      ext k
      have hU :
          (∏ i : Fin (M + 2), U i ^ Fin.cons (n_0 - n_1) k i) =
            U 0 ^ (n_0 - n_1) * ∏ i : Fin (M + 1), U i.succ ^ k i := by
        rw [Fin.prod_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
      have hZ :
          (∏ i : Fin (M + 2), Z i ^ Fin.cons (n_0 - n_1) k i) =
            Z 0 ^ (n_0 - n_1) * ∏ i : Fin (M + 1), Z i.succ ^ k i := by
        rw [Fin.prod_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
      rw [hU, hZ, mul_pow]
      ring

private theorem integrable_iteratedBinomialSum :
    ∀ (M : ℕ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (Φ : (Fin (M + 1) → ℕ) → Ω → ℝ) (n_0 : ℕ),
      (∀ k : Fin (M + 1) → ℕ, (∑ i, k i) = n_0 → Integrable (Φ k) P) →
      Integrable (fun ω ↦ iteratedBinomialSum (M + 1) (fun k ↦ Φ k ω) n_0) P
  | 0, _, _, _, Φ, n_0, hΦ => by
      exact hΦ (fun _ ↦ n_0) (by simp)
  | M + 1, Ω, _, P, Φ, n_0, hΦ => by
      simp only [iteratedBinomialSum_succ_succ]
      refine integrable_finsetSum (Finset.range (n_0 + 1)) fun n_1 hn_1 ↦ ?_
      have hn_le : n_1 ≤ n_0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn_1)
      refine (integrable_iteratedBinomialSum M (fun k ω ↦ Φ (Fin.cons (n_0 - n_1) k) ω) n_1
        (fun k hk ↦ ?_)).const_mul _
      refine hΦ (Fin.cons (n_0 - n_1) k) ?_
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, hk]
      omega

private theorem integral_iteratedBinomialSum :
    ∀ (M : ℕ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (Φ : (Fin (M + 1) → ℕ) → Ω → ℝ) (n_0 : ℕ),
      (∀ k : Fin (M + 1) → ℕ, (∑ i, k i) = n_0 → Integrable (Φ k) P) →
      (∫ ω, iteratedBinomialSum (M + 1) (fun k ↦ Φ k ω) n_0 ∂P) =
        iteratedBinomialSum (M + 1) (fun k ↦ ∫ ω, Φ k ω ∂P) n_0
  | 0, _, _, _, _, _, _ => by
      rfl
  | M + 1, Ω, _, P, Φ, n_0, hΦ => by
      simp only [iteratedBinomialSum_succ_succ]
      rw [integral_finsetSum _ fun n_1 hn_1 ↦ ?_]
      · refine Finset.sum_congr rfl fun n_1 hn_1 ↦ ?_
        have hn_le : n_1 ≤ n_0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn_1)
        rw [integral_const_mul,
          integral_iteratedBinomialSum M (fun k ω ↦ Φ (Fin.cons (n_0 - n_1) k) ω) n_1]
        intro k hk
        refine hΦ (Fin.cons (n_0 - n_1) k) ?_
        rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ, hk]
        omega
      · have hn_le : n_1 ≤ n_0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn_1)
        refine (integrable_iteratedBinomialSum M (fun k ω ↦ Φ (Fin.cons (n_0 - n_1) k) ω) n_1
          (fun k hk ↦ ?_)).const_mul _
        refine hΦ (Fin.cons (n_0 - n_1) k) ?_
        rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ, hk]
        omega

private theorem iteratedBinomialSum_congr_sum_eq :
    ∀ (M : ℕ) (Φ Ψ : (Fin (M + 1) → ℕ) → ℝ) (n_0 : ℕ),
      (∀ k : Fin (M + 1) → ℕ, (∑ i, k i) = n_0 → Φ k = Ψ k) →
      iteratedBinomialSum (M + 1) Φ n_0 = iteratedBinomialSum (M + 1) Ψ n_0
  | 0, Φ, Ψ, n_0, h => by
      exact h (fun _ ↦ n_0) (by simp)
  | M + 1, Φ, Ψ, n_0, h => by
      simp only [iteratedBinomialSum_succ_succ]
      refine Finset.sum_congr rfl fun n_1 hn_1 ↦ ?_
      have hn_le : n_1 ≤ n_0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn_1)
      congr 1
      refine iteratedBinomialSum_congr_sum_eq M (fun k ↦ Φ (Fin.cons (n_0 - n_1) k))
        (fun k ↦ Ψ (Fin.cons (n_0 - n_1) k)) n_1 fun k hk ↦ ?_
      refine h (Fin.cons (n_0 - n_1) k) ?_
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, hk]
      omega

private theorem integrable_finset_prod_of_iIndepFun
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX : ProbabilityTheory.iIndepFun X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hX_int : ∀ i, Integrable (X i) P) :
    ∀ s : Finset ι, Integrable (fun ω ↦ ∏ i ∈ s, X i ω) P := by
  classical
  intro s
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.prod_empty]
      exact integrable_const 1
  | insert i s hi ih =>
      have h_eq : (fun ω ↦ ∏ j ∈ insert i s, X j ω) = X i * ∏ j ∈ s, X j := by
        ext ω
        simp only [Pi.mul_apply, Finset.prod_apply, Finset.prod_insert hi]
      rw [h_eq]
      have hind := (hX.indepFun_finsetProd_of_notMem₀ hX_meas hi).symm
      have ih' : Integrable (∏ j ∈ s, X j) P :=
        ih.congr (Filter.Eventually.of_forall fun ω ↦ (Finset.prod_apply ω s X).symm)
      exact hind.integrable_mul (hX_int i) ih'

/-- Probabilistic iterated binomial expansion of the $n_0$-th moment of the normalized total CCR
received power $S = \sum_{i=1}^{M+1} U_i Z_i$ (Eq. (23)): when the fading
channels $U_i$ are mutually independent and the fading family $U$ is independent of the
pointing-loss family $Z$,
$E[S^{n_0}] = \sum_{n_1=0}^{n_0}\cdots\sum_{n_M=0}^{n_{M-1}}
  \binom{n_0}{n_1}\cdots\binom{n_{M-1}}{n_M}
  \left(\prod_{i=1}^{M+1} E[U_i^{k_i}]\right) E\left[\prod_{i=1}^{M+1} Z_i^{k_i}\right]$. -/
theorem integral_normalizedReceivedPower_pow_eq_iteratedBinomialSum
    {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (U Z : Fin (M + 1) → Ω → ℝ) (n_0 : ℕ)
    (hU_indep : ProbabilityTheory.iIndepFun U P)
    (hUZ_indep : ProbabilityTheory.IndepFun (fun ω i ↦ U i ω) (fun ω i ↦ Z i ω) P)
    (hU_meas : ∀ i, AEMeasurable (U i) P)
    (hZ_meas : ∀ i, AEMeasurable (Z i) P)
    (hU_int : ∀ i k, k ≤ n_0 → Integrable (fun ω ↦ U i ω ^ k) P)
    (hZ_int : ∀ k : Fin (M + 1) → ℕ, (∑ i, k i) = n_0 →
      Integrable (fun ω ↦ ∏ i, Z i ω ^ k i) P) :
    ∫ ω, normalizedReceivedPower (fun i ↦ U i ω) (fun i ↦ Z i ω) ^ n_0 ∂P =
      iteratedBinomialSum (M + 1)
        (fun k ↦ (∏ i : Fin (M + 1), ∫ ω, U i ω ^ k i ∂P) *
          ∫ ω, (∏ i : Fin (M + 1), Z i ω ^ k i) ∂P) n_0 := by
  have hpoint :
      (fun ω ↦ normalizedReceivedPower (fun i ↦ U i ω) (fun i ↦ Z i ω) ^ n_0) =
        fun ω ↦ iteratedBinomialSum (M + 1)
          (fun k ↦ (∏ i : Fin (M + 1), U i ω ^ k i) * (∏ i : Fin (M + 1), Z i ω ^ k i)) n_0 := by
    ext ω
    exact normalizedReceivedPower_pow_eq_iteratedBinomialSum M
      (fun i ↦ U i ω) (fun i ↦ Z i ω) n_0
  have hU_vec_meas : AEMeasurable (fun ω i ↦ U i ω) P := aemeasurable_pi_iff.mpr hU_meas
  have hZ_vec_meas : AEMeasurable (fun ω i ↦ Z i ω) P := aemeasurable_pi_iff.mpr hZ_meas
  have h_prod_indep : ∀ k : Fin (M + 1) → ℕ,
      ProbabilityTheory.IndepFun
        (fun ω ↦ ∏ i : Fin (M + 1), U i ω ^ k i)
        (fun ω ↦ ∏ i : Fin (M + 1), Z i ω ^ k i) P := fun k ↦ by
    have hcont : Continuous fun v : Fin (M + 1) → ℝ ↦ ∏ i : Fin (M + 1), v i ^ k i := by
      fun_prop
    exact hUZ_indep.comp₀ hU_vec_meas hZ_vec_meas
      hcont.measurable.aemeasurable hcont.measurable.aemeasurable
  have hU_prod_int : ∀ k : Fin (M + 1) → ℕ, (∑ i, k i) = n_0 →
      Integrable (fun ω ↦ ∏ i : Fin (M + 1), U i ω ^ k i) P := fun k hk ↦ by
    have hpow_indep : ProbabilityTheory.iIndepFun (fun i ω ↦ U i ω ^ k i) P :=
      hU_indep.comp₀ (fun i x ↦ x ^ k i) hU_meas
        (fun i ↦ (continuous_pow (k i)).measurable.aemeasurable)
    have hpow_meas : ∀ i, AEMeasurable (fun ω ↦ U i ω ^ k i) P := fun i ↦
      (continuous_pow (k i)).measurable.comp_aemeasurable (hU_meas i)
    have hpow_int : ∀ i, Integrable (fun ω ↦ U i ω ^ k i) P := fun i ↦ by
      have hle : k i ≤ n_0 :=
        hk ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      exact hU_int i (k i) hle
    exact integrable_finset_prod_of_iIndepFun hpow_indep hpow_meas hpow_int Finset.univ
  have h_term_int : ∀ k : Fin (M + 1) → ℕ, (∑ i, k i) = n_0 →
      Integrable (fun ω ↦
        (∏ i : Fin (M + 1), U i ω ^ k i) * (∏ i : Fin (M + 1), Z i ω ^ k i)) P := fun k hk ↦
    (h_prod_indep k).integrable_mul (hU_prod_int k hk) (hZ_int k hk)
  rw [hpoint, integral_iteratedBinomialSum M
    (fun k ω ↦ (∏ i : Fin (M + 1), U i ω ^ k i) * (∏ i : Fin (M + 1), Z i ω ^ k i))
    n_0 h_term_int]
  refine iteratedBinomialSum_congr_sum_eq M _ _ n_0 fun k hk ↦ ?_
  have hU_prod_meas :
      AEStronglyMeasurable (fun ω ↦ ∏ i : Fin (M + 1), U i ω ^ k i) P :=
    (hU_prod_int k hk).aestronglyMeasurable
  have hZ_prod_meas :
      AEStronglyMeasurable (fun ω ↦ ∏ i : Fin (M + 1), Z i ω ^ k i) P :=
    (hZ_int k hk).aestronglyMeasurable
  rw [(h_prod_indep k).integral_fun_mul_eq_mul_integral hU_prod_meas hZ_prod_meas]
  congr 1
  exact hU_indep.integral_fun_prod_comp hU_meas
    (fun i ↦ (continuous_pow (k i)).aestronglyMeasurable)

/-- Ordered $n$-th moment of the correlated Gamma-Gamma round-trip fading channel $U = X Y$
(Eq. (24)):
$E[U^n] = \frac{\Gamma(\alpha_1 + n)^2 \Gamma(\beta_1 + n)^2}{\Gamma(\alpha_1)^2 \Gamma(\beta_1)^2}
  (\alpha_1 \beta_1)^{-2n} {}_2F_1(-n, -n; \alpha_1; \rho_\alpha)
  {}_2F_1(-n, -n; \beta_1; \rho_\beta)$. -/
def correlatedGammaGammaMoment (α_1 β_1 ρ_α ρ_β : ℝ) (n : ℕ) : ℝ :=
  (Real.Gamma (α_1 + n) ^ 2 * Real.Gamma (β_1 + n) ^ 2 /
      (Real.Gamma α_1 ^ 2 * Real.Gamma β_1 ^ 2)) *
    (α_1 * β_1) ^ (-2 * (n : ℝ)) *
    (₂F₁ (-(n : ℝ)) (-(n : ℝ)) α_1 ρ_α : ℝ) *
    (₂F₁ (-(n : ℝ)) (-(n : ℝ)) β_1 ρ_β : ℝ)

theorem correlatedGammaGammaMoment_def (α_1 β_1 ρ_α ρ_β : ℝ) (n : ℕ) :
    correlatedGammaGammaMoment α_1 β_1 ρ_α ρ_β n =
      (Real.Gamma (α_1 + n) ^ 2 * Real.Gamma (β_1 + n) ^ 2 /
          (Real.Gamma α_1 ^ 2 * Real.Gamma β_1 ^ 2)) *
        (α_1 * β_1) ^ (-2 * (n : ℝ)) *
        (₂F₁ (-(n : ℝ)) (-(n : ℝ)) α_1 ρ_α : ℝ) *
        (₂F₁ (-(n : ℝ)) (-(n : ℝ)) β_1 ρ_β : ℝ) := by rfl

/-- At order $n = 0$, $E[U^0] = 1$ for $\alpha_1 > 0$ and $\beta_1 > 0$. -/
@[simp]
theorem correlatedGammaGammaMoment_zero {α_1 β_1 : ℝ} (hα : 0 < α_1) (hβ : 0 < β_1)
    (ρ_α ρ_β : ℝ) :
    correlatedGammaGammaMoment α_1 β_1 ρ_α ρ_β 0 = 1 := by
  rw [correlatedGammaGammaMoment,
    Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_choose 0,
    Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_choose 0]
  simp only [zero_add, Finset.sum_range_one, pow_zero, Nat.choose_self, Nat.cast_one,
    ascPochhammer_zero, Polynomial.eval_one, div_one, mul_one, Nat.cast_zero, add_zero, mul_zero,
    Real.rpow_zero]
  have hGα : Real.Gamma α_1 ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hGβ : Real.Gamma β_1 ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  field_simp [hGα, hGβ]

/-- At order $n = 1$, $E[U^1] = (1 + \rho_\alpha / \alpha_1)(1 + \rho_\beta / \beta_1)$ for
$\alpha_1 > 0$ and $\beta_1 > 0$. -/
theorem correlatedGammaGammaMoment_one {α_1 β_1 : ℝ} (hα : 0 < α_1) (hβ : 0 < β_1)
    (ρ_α ρ_β : ℝ) :
    correlatedGammaGammaMoment α_1 β_1 ρ_α ρ_β 1 =
      (1 + ρ_α / α_1) * (1 + ρ_β / β_1) := by
  rw [correlatedGammaGammaMoment]
  have h2F1_α : (₂F₁ (-((1 : ℕ) : ℝ)) (-((1 : ℕ) : ℝ)) α_1 ρ_α : ℝ) = 1 + ρ_α / α_1 := by
    rw [Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_choose 1,
      Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, ascPochhammer_zero,
      Polynomial.eval_one, div_one, pow_one, Nat.choose_self, ascPochhammer_succ_eval, one_mul]
    ring
  have h2F1_β : (₂F₁ (-((1 : ℕ) : ℝ)) (-((1 : ℕ) : ℝ)) β_1 ρ_β : ℝ) = 1 + ρ_β / β_1 := by
    rw [Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_choose 1,
      Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, ascPochhammer_zero,
      Polynomial.eval_one, div_one, pow_one, Nat.choose_self, ascPochhammer_succ_eval, one_mul]
    ring
  rw [h2F1_α, h2F1_β]
  simp only [Nat.cast_one]
  rw [Real.Gamma_add_one hα.ne', Real.Gamma_add_one hβ.ne']
  have hpow : (α_1 * β_1) ^ (-2 * (1 : ℝ)) = (α_1 ^ 2 * β_1 ^ 2)⁻¹ := by
    rw [mul_one, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_natCast, mul_pow]
  rw [hpow]
  have hGα : Real.Gamma α_1 ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hGβ : Real.Gamma β_1 ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  field_simp [hGα, hGβ, hα.ne', hβ.ne']

/-- When the uplink and downlink fading components are uncorrelated
($\rho_\alpha = \rho_\beta = 0$), $E[U^n]$ reduces to the product of four independent unit-mean
Gamma $n$-th moments
$\left(\int_0^\infty x^n f_{\alpha_1}(x)\,dx\right)^2
  \left(\int_0^\infty x^n f_{\beta_1}(x)\,dx\right)^2$. -/
theorem correlatedGammaGammaMoment_uncorrelated {α_1 β_1 : ℝ} (hα : 0 < α_1) (hβ : 0 < β_1)
    (n : ℕ) :
    correlatedGammaGammaMoment α_1 β_1 0 0 n =
      (∫ x in Ioi (0 : ℝ), x ^ n * normalizedGammaPdf α_1 x) ^ 2 *
        (∫ x in Ioi (0 : ℝ), x ^ n * normalizedGammaPdf β_1 x) ^ 2 := by
  rw [correlatedGammaGammaMoment, integral_pow_normalizedGammaPdf hα n,
    integral_pow_normalizedGammaPdf hβ n, ordinaryHypergeometric_zero,
    ordinaryHypergeometric_zero, mul_one, mul_one]
  rw [Real.mul_rpow hα.le hβ.le, mul_pow, mul_pow,
    ← Real.rpow_natCast (α_1 ^ (-(n : ℝ))) 2, ← Real.rpow_mul hα.le,
    ← Real.rpow_natCast (β_1 ^ (-(n : ℝ))) 2, ← Real.rpow_mul hβ.le]
  have hexp : -(n : ℝ) * ((2 : ℕ) : ℝ) = -2 * (n : ℝ) := by push_cast; ring
  rw [hexp]
  ring

/-- Canonical product-measure derivation of Eq. (24) via Kibble's bivariate
Gamma distribution: for $\alpha_1, \beta_1 > 0$ and $\rho_\alpha, \rho_\beta \in [0, 1)$,
integrating `fadingProduct ^ n` against the product of `kibbleBivariateGammaMeasure α_1 α_1 ρ_α`
and `kibbleBivariateGammaMeasure β_1 β_1 ρ_β` yields `correlatedGammaGammaMoment`. -/
theorem integral_fadingProduct_pow_kibble {α_1 β_1 ρ_α ρ_β : ℝ}
    (hα : 0 < α_1) (hβ : 0 < β_1) (hρα0 : 0 ≤ ρ_α) (hρα1 : ρ_α < 1)
    (hρβ0 : 0 ≤ ρ_β) (hρβ1 : ρ_β < 1) (n : ℕ) :
    ∫ pq : (ℝ × ℝ) × (ℝ × ℝ),
        fadingProduct pq.1.1 pq.2.1 pq.1.2 pq.2.2 ^ n
      ∂((ProbabilityTheory.kibbleBivariateGammaMeasure α_1 α_1 ρ_α).prod
        (ProbabilityTheory.kibbleBivariateGammaMeasure β_1 β_1 ρ_β)) =
      correlatedGammaGammaMoment α_1 β_1 ρ_α ρ_β n := by
  have : IsProbabilityMeasure (ProbabilityTheory.kibbleBivariateGammaMeasure α_1 α_1 ρ_α) :=
    ProbabilityTheory.isProbabilityMeasure_kibbleBivariateGammaMeasure hα hα hρα0 hρα1
  have : IsProbabilityMeasure (ProbabilityTheory.kibbleBivariateGammaMeasure β_1 β_1 ρ_β) :=
    ProbabilityTheory.isProbabilityMeasure_kibbleBivariateGammaMeasure hβ hβ hρβ0 hρβ1
  have hcongr :
      (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ fadingProduct pq.1.1 pq.2.1 pq.1.2 pq.2.2 ^ n) =
        fun pq ↦ (pq.1.1 * pq.1.2) ^ n * (pq.2.1 * pq.2.2) ^ n := by
    ext pq
    rw [fadingProduct_def]
    ring
  rw [hcongr,
    MeasureTheory.integral_prod_mul
      (fun p : ℝ × ℝ ↦ (p.1 * p.2) ^ n) (fun q : ℝ × ℝ ↦ (q.1 * q.2) ^ n),
    ProbabilityTheory.integral_pow_mul_kibbleBivariateGammaMeasure hα hα hρα0 hρα1 n,
    ProbabilityTheory.integral_pow_mul_kibbleBivariateGammaMeasure hβ hβ hρβ0 hρβ1 n,
    correlatedGammaGammaMoment_def, Real.mul_rpow hα.le hβ.le]
  ring

/-- Probabilistic Eq. (24) on an arbitrary probability space $(\Omega, P)$:
for independent bivariate Gamma pairs $(X_\alpha, Y_\alpha) \sim
\mathrm{KibbleBivariateGamma}(\alpha_1, \alpha_1, \rho_\alpha)$ and $(X_\beta, Y_\beta) \sim
\mathrm{KibbleBivariateGamma}(\beta_1, \beta_1, \rho_\beta)$,
$E[U^n] = E[(X_\alpha X_\beta Y_\alpha Y_\beta)^n] =
  \mathrm{correlatedGammaGammaMoment}\;\alpha_1\;\beta_1\;\rho_\alpha\;\rho_\beta\;n$. -/
theorem integral_fadingProduct_pow_eq_correlatedGammaGammaMoment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X_α Y_α X_β Y_β : Ω → ℝ} {α_1 β_1 ρ_α ρ_β : ℝ}
    (hα : 0 < α_1) (hβ : 0 < β_1) (hρα0 : 0 ≤ ρ_α) (hρα1 : ρ_α < 1)
    (hρβ0 : 0 ≤ ρ_β) (hρβ1 : ρ_β < 1)
    (hα_law : ProbabilityTheory.HasLaw (fun ω ↦ (X_α ω, Y_α ω))
      (ProbabilityTheory.kibbleBivariateGammaMeasure α_1 α_1 ρ_α) P)
    (hβ_law : ProbabilityTheory.HasLaw (fun ω ↦ (X_β ω, Y_β ω))
      (ProbabilityTheory.kibbleBivariateGammaMeasure β_1 β_1 ρ_β) P)
    (hindep : ProbabilityTheory.IndepFun (fun ω ↦ (X_α ω, Y_α ω))
      (fun ω ↦ (X_β ω, Y_β ω)) P)
    (n : ℕ) :
    ∫ ω, fadingProduct (X_α ω) (X_β ω) (Y_α ω) (Y_β ω) ^ n ∂P =
      correlatedGammaGammaMoment α_1 β_1 ρ_α ρ_β n := by
  have hprod_law := (ProbabilityTheory.indepFun_iff_hasLaw_prodMk_prod hα_law hβ_law).mp hindep
  let g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun pq ↦ fadingProduct pq.1.1 pq.2.1 pq.1.2 pq.2.2 ^ n
  have hg_cont : Continuous g := by
    dsimp [g]
    simp_rw [fadingProduct_def]
    fun_prop
  have hint := hprod_law.integral_comp hg_cont.aestronglyMeasurable
  change ∫ ω, g ((X_α ω, Y_α ω), (X_β ω, Y_β ω)) ∂P = _ at hint
  rw [hint]
  exact integral_fadingProduct_pow_kibble hα hβ hρα0 hρα1 hρβ0 hρβ1 n

/-- Expands a list of index-multiplicity pairs `(i, k_i)` into a flat list of indices with $k_i$
copies of each index $i$ (Eq. (25)). -/
def expandIndexSequence {α : Type*} (pairs : List (α × ℕ)) : List α :=
  pairs.flatMap fun p ↦ List.replicate p.2 p.1

theorem expandIndexSequence_def {α : Type*} (pairs : List (α × ℕ)) :
    expandIndexSequence pairs = pairs.flatMap fun p ↦ List.replicate p.2 p.1 := by rfl

/-- Monomial reindexing identity (Eq. (25)): for any list of
index-multiplicity pairs `(i, k_i)` and any factor map $Z : \alpha \to \mathbb{R}$, the product
of powers $\prod_{(i, k_i)} Z_i^{k_i}$ equals the flat product
$\prod_{m \in \mathrm{expandIndexSequence}} Z_m$. -/
theorem prod_pow_eq_prod_expandIndexSequence {α : Type*} (Z : α → ℝ) (pairs : List (α × ℕ)) :
    (pairs.map fun p ↦ Z p.1 ^ p.2).prod =
      ((expandIndexSequence pairs).map Z).prod := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    simp [expandIndexSequence, List.map_replicate, List.prod_replicate, ih]

/-- Expectation reindexing identity (Eq. (25)): for any measurable space
$(\Omega, P)$, family of random variables $Z : \alpha \to \Omega \to \mathbb{R}$, and list of
index-multiplicity pairs,
$E\left[\prod_{(i, k_i)} Z_i^{k_i}\right] =
  E\left[\prod_{m \in \mathrm{expandIndexSequence}} Z_m\right]$. -/
theorem integral_prod_pow_eq_integral_prod_expandIndexSequence
    {α Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : α → Ω → ℝ) (pairs : List (α × ℕ)) :
    ∫ ω, (pairs.map fun p ↦ Z p.1 ω ^ p.2).prod ∂P =
      ∫ ω, ((expandIndexSequence pairs).map fun i ↦ Z i ω).prod ∂P := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact prod_pow_eq_prod_expandIndexSequence (fun i ↦ Z i ω) pairs

end Papers.arxiv_2303_09151

end
