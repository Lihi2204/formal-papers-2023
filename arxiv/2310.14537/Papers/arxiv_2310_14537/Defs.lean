module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Scaling behavior for the
   median of the Poisson distribution of order $k$", arXiv:2310.14537v1,
   https://arxiv.org/abs/2310.14537v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.PoissonOrder.MedianMode
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Definitions and Scaling Quantities for the Poisson Distribution of Order $k$

This module defines the paper-specific parameterizations, moment abbreviations, threshold means,
numerical approximation polynomials, base-median offsets, and large-rate conjectures studied by
S. R. Mane in *Scaling behavior for the median of the Poisson distribution of order $k$*
(`arXiv:2310.14537`), stated directly on the canonical carriers
`ProbabilityTheory.poissonOrderMeasure`, `ProbabilityTheory.poissonOrderMedian`,
`ProbabilityTheory.poissonOrderMedianRate`, and `ProbabilityTheory.IsDiscreteMode`.

## Main declarations

- `Papers.«arxiv-2310.14537».kappa`: the triangular scaling factor $\kappa = k(k + 1)/2$.
- `Papers.«arxiv-2310.14537».meanPoissonOrder`, `Papers.«arxiv-2310.14537».varPoissonOrder`: the
  mean $\mu_k(r)$ and variance $\sigma_k^2(r)$ of `ProbabilityTheory.poissonOrderMeasure k r`.
- `Papers.«arxiv-2310.14537».medianThresholdMean`: the mean $\mu_{\nu,*} = \kappa\lambda_{\nu,*}$
  at the $\nu$-th median threshold rate `ProbabilityTheory.poissonOrderMedianRate k ν`.
- `Papers.«arxiv-2310.14537».medianBreakDiff`, `Papers.«arxiv-2310.14537».medianBreakDiffFit`,
  `Papers.«arxiv-2310.14537».medianBreakDiffResidual`: the breakpoint excess
  $\Delta_k = \mu_{k,*} - k$, its three-term Laurent fit, and the residual at $\nu = k$.
- `Papers.«arxiv-2310.14537».scaledThresholdMean`, `Papers.«arxiv-2310.14537».scaledMeanCoeff1`,
  `Papers.«arxiv-2310.14537».scaledMeanCoeff2`, `Papers.«arxiv-2310.14537».scaledMeanCoeff3`,
  `Papers.«arxiv-2310.14537».scaledMeanCubicFit`, `Papers.«arxiv-2310.14537».scaledMeanResidual`:
  the normalized threshold mean $\mu_{\nu,*}/(k + 1)$, its cubic parameterization in $\nu/k$, and
  its residual on $\nu \in \{0, \dots, k\}$.
- `Papers.«arxiv-2310.14537».baseMedian`, `Papers.«arxiv-2310.14537».integerMeanRate`,
  `Papers.«arxiv-2310.14537».scaledBaseMedianDiff`: the base median
  $\nu_{\mathrm{base}} = n - \lfloor(k + 4)/8\rfloor$, the integer-mean rate $\lambda = n/\kappa$,
  and the scaled difference $(\nu_{\mathrm{base}} - \nu_k(n/\kappa))/k$.
- `Papers.«arxiv-2310.14537».ManeLargeRateMedianConjecture`,
  `Papers.«arxiv-2310.14537».ManeLargeRateModeConjecture`: the conjectured large-rate integer-mean
  median and mode formulas cited in Section 1 of `arXiv:2310.14537`.

## Source correspondence

- `CC23_10.tex` (`arXiv:2310.14537`):
  - Section 1 (`\label{sec:intro}`): `meanPoissonOrder` (`\label{eq:mean_Poisson_orderk}`),
    `varPoissonOrder` (`\label{eq:variance_Poisson_orderk}`), `kappa` (line 183),
    `ManeLargeRateMedianConjecture` (`\label{eq:Poisson_k_median_int_n}`),
    `ManeLargeRateModeConjecture` (`\label{eq:Poisson_k_mode_int_n}`).
  - Section 2 (`\label{sec:notation}`): `kappa` (line 214).
  - Section 4 (`\label{sec:median_eq_k}`): `medianThresholdMean` (line 334),
    `medianBreakDiff` (line 354), `medianBreakDiffFit` (`\label{eq:Deltak_nu_eq_k}`),
    `medianBreakDiffResidual` (line 365).
  - Section 5 (`\label{sec:median_scaling1}`): `scaledThresholdMean` (line 381),
    `scaledMeanCubicFit` (`\label{eq:nu1l_mu_series}`), `scaledMeanCoeff1`, `scaledMeanCoeff2`,
    `scaledMeanCoeff3` (`\label{eq:nu1l_mu_series_coeffs}`), `scaledMeanResidual` (line 404).
  - Section 6 (`\label{sec:median_scaling2}`): `integerMeanRate` (line 434),
    `baseMedian` (`\label{eq:base_median_def}`), `scaledBaseMedianDiff` (line 444).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal

namespace Papers.arxiv_2310_14537

/-! ### Triangular scaling factor and moments of `poissonOrderMeasure` -/

/-- The triangular scaling parameter $\kappa = k(k + 1)/2$ relating the rate parameter $\lambda$
and the mean $\mu_k(\lambda) = \kappa \lambda$ of the Poisson distribution of order $k$. -/
def kappa (k : ℕ) : ℝ :=
  (k : ℝ) * ((k : ℝ) + 1) / 2

/-- Definitional unfolding of `kappa`. -/
theorem kappa_def (k : ℕ) : kappa k = (k : ℝ) * ((k : ℝ) + 1) / 2 :=
  rfl

/-- At `k = 0`, `kappa 0 = 0`. -/
@[simp]
theorem kappa_zero : kappa 0 = 0 := by
  simp [kappa_def]

/-- For every `k : ℕ`, `0 ≤ kappa k`. -/
theorem kappa_nonneg (k : ℕ) : 0 ≤ kappa k := by
  rw [kappa_def]
  positivity

/-- For every positive order `1 ≤ k`, `0 < kappa k`. -/
theorem kappa_pos {k : ℕ} (hk : 1 ≤ k) : 0 < kappa k := by
  rw [kappa_def]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  positivity

/-- Doubling identity `2 * kappa k = k * (k + 1)`. -/
theorem two_mul_kappa (k : ℕ) : 2 * kappa k = (k : ℝ) * ((k : ℝ) + 1) := by
  rw [kappa_def]
  ring

/-- The mean $\mu_k(r) = \mathbb{E}[Y_{k, r}]$ of `ProbabilityTheory.poissonOrderMeasure k r`. -/
def meanPoissonOrder (k : ℕ) (r : ℝ≥0) : ℝ :=
  ∫ n : ℕ, (n : ℝ) ∂poissonOrderMeasure k r

/-- Definitional unfolding of `meanPoissonOrder`. -/
theorem meanPoissonOrder_def (k : ℕ) (r : ℝ≥0) :
    meanPoissonOrder k r = ∫ n : ℕ, (n : ℝ) ∂poissonOrderMeasure k r :=
  rfl

/-- Closed-form expression $\mu_k(r) = \kappa(k) r$ for `meanPoissonOrder`. -/
@[simp]
theorem meanPoissonOrder_eq_kappa_mul (k : ℕ) (r : ℝ≥0) :
    meanPoissonOrder k r = kappa k * (r : ℝ) := by
  rw [meanPoissonOrder_def, integral_natCast_poissonOrderMeasure_eq_div, kappa_def]

/-- The variance $\sigma_k^2(r) = \mathrm{Var}(Y_{k, r})$ of
`ProbabilityTheory.poissonOrderMeasure k r`. -/
def varPoissonOrder (k : ℕ) (r : ℝ≥0) : ℝ :=
  variance (fun n : ℕ ↦ (n : ℝ)) (poissonOrderMeasure k r)

/-- Definitional unfolding of `varPoissonOrder`. -/
theorem varPoissonOrder_def (k : ℕ) (r : ℝ≥0) :
    varPoissonOrder k r = variance (fun n : ℕ ↦ (n : ℝ)) (poissonOrderMeasure k r) :=
  rfl

/-! ### Threshold mean, $\nu = k$ breakpoint fit, and unit-interval scaling quantities -/

/-- The mean $\mu_{\nu,*} = \mu_k(\lambda_{\nu,*})$ at the $\nu$-th median threshold rate
`ProbabilityTheory.poissonOrderMedianRate k ν`. -/
def medianThresholdMean (k ν : ℕ) : ℝ :=
  meanPoissonOrder k (poissonOrderMedianRate k ν)

/-- Definitional unfolding of `medianThresholdMean`. -/
theorem medianThresholdMean_def (k ν : ℕ) :
    medianThresholdMean k ν = meanPoissonOrder k (poissonOrderMedianRate k ν) :=
  rfl

/-- Identity $\mu_{\nu,*} = \kappa(k)\,\lambda_{\nu,*}$. -/
theorem medianThresholdMean_eq_kappa_mul (k ν : ℕ) :
    medianThresholdMean k ν = kappa k * (poissonOrderMedianRate k ν : ℝ) := by
  rw [medianThresholdMean_def, meanPoissonOrder_eq_kappa_mul]

/-- The breakpoint difference $\Delta_k = \mu_{k,*} - k$ between the mean at threshold rate
$\lambda_{k,*}$ and the median $\nu = k$. -/
def medianBreakDiff (k : ℕ) : ℝ :=
  medianThresholdMean k k - (k : ℝ)

/-- Definitional unfolding of `medianBreakDiff`. -/
theorem medianBreakDiff_def (k : ℕ) :
    medianBreakDiff k = medianThresholdMean k k - (k : ℝ) :=
  rfl

/-- Mane's three-term empirical Laurent approximation
$0.155752\,k + 0.57765625 - \frac{1}{16k}$ for $\Delta_k$ at $\nu = k$. -/
def medianBreakDiffFit (k : ℕ) : ℝ :=
  0.155752 * (k : ℝ) + 0.57765625 - 1 / (16 * (k : ℝ))

/-- Definitional unfolding of `medianBreakDiffFit`. -/
theorem medianBreakDiffFit_def (k : ℕ) :
    medianBreakDiffFit k = 0.155752 * (k : ℝ) + 0.57765625 - 1 / (16 * (k : ℝ)) :=
  rfl

/-- The residual $\mu_{k,*} - k - \Delta_k^{\mathrm{fit}}$ for the $\nu = k$ fit. -/
def medianBreakDiffResidual (k : ℕ) : ℝ :=
  medianBreakDiff k - medianBreakDiffFit k

/-- Definitional unfolding of `medianBreakDiffResidual`. -/
theorem medianBreakDiffResidual_def (k : ℕ) :
    medianBreakDiffResidual k = medianBreakDiff k - medianBreakDiffFit k :=
  rfl

/-- The normalized threshold mean $\mu_{\nu,*} / (k + 1)$ studied on $\nu / k \in [0, 1]$. -/
def scaledThresholdMean (k ν : ℕ) : ℝ :=
  medianThresholdMean k ν / ((k : ℝ) + 1)

/-- Definitional unfolding of `scaledThresholdMean`. -/
theorem scaledThresholdMean_def (k ν : ℕ) :
    scaledThresholdMean k ν = medianThresholdMean k ν / ((k : ℝ) + 1) :=
  rfl

/-- First numerical series coefficient $a_1(k) = 0.335 - \frac{0.014}{k + 1}$ in the expansion of
$\mu_{\nu,*} / (k + 1)$ in powers of $\nu / k$. -/
def scaledMeanCoeff1 (k : ℕ) : ℝ :=
  0.335 - 0.014 / ((k : ℝ) + 1)

/-- Second numerical series coefficient $a_2(k) = 0.356 + \frac{0.055}{k + 1}$ in the expansion of
$\mu_{\nu,*} / (k + 1)$ in powers of $\nu / k$. -/
def scaledMeanCoeff2 (k : ℕ) : ℝ :=
  0.356 + 0.055 / ((k : ℝ) + 1)

/-- Third numerical series coefficient $a_3(k) = 0.123 - \frac{0.7}{k + 1}$ in the expansion of
$\mu_{\nu,*} / (k + 1)$ in powers of $\nu / k$. -/
def scaledMeanCoeff3 (k : ℕ) : ℝ :=
  0.123 - 0.7 / ((k : ℝ) + 1)

/-- Cubic polynomial parameterization
$\frac{\ln 2}{2} + a_1(k)\frac{\nu}{k} + a_2(k)\left(\frac{\nu}{k}\right)^2
+ a_3(k)\left(\frac{\nu}{k}\right)^3$
for $\mu_{\nu,*} / (k + 1)$. -/
def scaledMeanCubicFit (k ν : ℕ) : ℝ :=
  Real.log 2 / 2 +
    scaledMeanCoeff1 k * ((ν : ℝ) / (k : ℝ)) +
    scaledMeanCoeff2 k * ((ν : ℝ) / (k : ℝ)) ^ 2 +
    scaledMeanCoeff3 k * ((ν : ℝ) / (k : ℝ)) ^ 3

/-- Definitional unfolding of `scaledMeanCubicFit`. -/
theorem scaledMeanCubicFit_def (k ν : ℕ) :
    scaledMeanCubicFit k ν =
      Real.log 2 / 2 +
        scaledMeanCoeff1 k * ((ν : ℝ) / (k : ℝ)) +
        scaledMeanCoeff2 k * ((ν : ℝ) / (k : ℝ)) ^ 2 +
        scaledMeanCoeff3 k * ((ν : ℝ) / (k : ℝ)) ^ 3 :=
  rfl

/-- Residual $\frac{\mu_{\nu,*}}{k + 1} - \mathrm{fit}_3(k, \nu)$ of the cubic parameterization on
$\nu \in \{0, \dots, k\}$. -/
def scaledMeanResidual (k ν : ℕ) : ℝ :=
  scaledThresholdMean k ν - scaledMeanCubicFit k ν

/-- Definitional unfolding of `scaledMeanResidual`. -/
theorem scaledMeanResidual_def (k ν : ℕ) :
    scaledMeanResidual k ν = scaledThresholdMean k ν - scaledMeanCubicFit k ν :=
  rfl

/-! ### Integer-mean regime, base median, and large-rate conjectures -/

/-- The base median $\nu_{\mathrm{base}}(k, n) = n - \lfloor(k + 4) / 8\rfloor$ for integer mean
$n$. -/
def baseMedian (k n : ℕ) : ℤ :=
  (n : ℤ) - ((k + 4) / 8 : ℕ)

/-- Definitional unfolding of `baseMedian`. -/
theorem baseMedian_def (k n : ℕ) :
    baseMedian k n = (n : ℤ) - ((k + 4) / 8 : ℕ) :=
  rfl

/-- The nonnegative rate $\lambda = n / \kappa(k)$ giving integer mean $\mu_k(\lambda) = n$ for
$k \ge 1$ (defaulting to `0` at $k = 0$). -/
def integerMeanRate (k n : ℕ) : ℝ≥0 :=
  ⟨(n : ℝ) / kappa k, div_nonneg (Nat.cast_nonneg n) (kappa_nonneg k)⟩

/-- Real coercion of `integerMeanRate k n`. -/
@[simp]
theorem coe_integerMeanRate (k n : ℕ) :
    (integerMeanRate k n : ℝ) = (n : ℝ) / kappa k :=
  rfl

/-- The scaled median discrepancy $(\nu_{\mathrm{base}}(k, n) - \nu_k(n/\kappa)) / k$ at integer
mean $n$. -/
def scaledBaseMedianDiff (k n : ℕ) : ℝ :=
  ((baseMedian k n - (poissonOrderMedian k (integerMeanRate k n) : ℤ) : ℤ) : ℝ) / (k : ℝ)

/-- Definitional unfolding of `scaledBaseMedianDiff`. -/
theorem scaledBaseMedianDiff_def (k n : ℕ) :
    scaledBaseMedianDiff k n =
      ((baseMedian k n - (poissonOrderMedian k (integerMeanRate k n) : ℤ) : ℤ) : ℝ) / (k : ℝ) :=
  rfl

/-- Mane's conjectured large-rate integer-mean median formula (`arXiv:2309.05190`, cited as Eq. (4a)
in `arXiv:2310.14537`): for every $k \ge 2$ and every integer $n \ge \kappa(k)$ (i.e.
$\lambda = n / \kappa \ge 1$), $\nu_k(n / \kappa) = n - \lfloor(k + 4) / 8\rfloor$. -/
def ManeLargeRateMedianConjecture : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ, kappa k ≤ (n : ℝ) →
    (poissonOrderMedian k (integerMeanRate k n) : ℤ) = baseMedian k n

/-- Mane's conjectured large-rate integer-mean mode formula (`arXiv:2309.05190`, cited as Eq. (4b)
in `arXiv:2310.14537`): for every $k \ge 2$ and every integer $n \ge 2\kappa(k)$ (i.e.
$\lambda = n / \kappa \ge 2$), the unique global mode of `poissonOrderMeasure k (n / κ)` is
$n - \lfloor(3k + 5) / 8\rfloor$. -/
def ManeLargeRateModeConjecture : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ, 2 * kappa k ≤ (n : ℝ) → ∀ m : ℕ,
    IsDiscreteMode (poissonOrderMeasure k (integerMeanRate k n)) m ↔
      (m : ℤ) = (n : ℤ) - ((3 * k + 5) / 8 : ℕ)

end Papers.arxiv_2310_14537
