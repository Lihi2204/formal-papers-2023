module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhili Xiao, Shantanu Chakrabartty, "A
   Framework for Analyzing Cross-correlators using Price's Theorem and Piecewise-Linear
   Decomposition", arXiv:2304.09242 (v1), https://arxiv.org/abs/2304.09242. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.IdentDistrib

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.StrongLaw

/-!
# Cross-Correlators and Piecewise-Linear Decomposition

This module formalizes Section 1 and the deterministic/analytic foundations of Section 2 of
Zhili Xiao and Shantanu Chakrabartty, *"A Framework for Analyzing Cross-correlators using Price's
Theorem and Piecewise-Linear Decomposition"* (`arXiv:2304.09242v1`):

1. **Empirical and Non-Linear Cross-Correlators**: finite-sample empirical cross-correlation
   `empiricalCorrelator`, the polarization identity `empiricalCorrelator_eq_quarter_sub`,
   zero-mean covariance reduction `integral_mul_eq_integral_centered_add_mul`, identification with
   `ProbabilityTheory.pearsonCorr` under zero-mean unit-variance normalization, and almost-sure
   consistency of empirical, non-linear, and calibrated estimators via the strong law of large
   numbers.
2. **Piecewise-Linear (PWL) Mixture Family**: symmetric basis functions `pwlBasis` and difference
   correlators `pwlCorrelator`, symmetry/antisymmetry and Lipschitz bounds, the $L_1$ linear
   rectifier correlator `l1Correlator` with exact closed-form Gaussian response `l1ExpectedOutput`,
   quartic inverse relation, and explicit inverse `l1Inverse`, plus the $L_2$ Riemann-sum grid
   limit `tendsto_pwlCorrelator_l2Grid`.
3. **Margin-Propagation (MP), Huber, and Log-Sum-Exp (LSE) Correlators**: exact solution of the
   margin-propagation equation `mp_equation_iff` and its equivalence with a single-offset PWL
   correlator, the symmetric Huber function `huberBasis` and its integral PWL mixture
   representation `huberBasis_eq_integral` with small-$\delta$ ($L_1$) and large-$\delta$ ($L_2$)
   limits, and the LSE function `lseBasis` with large-$a$ ($L_1$) and small-$a$ ($L_2$) Taylor
   limits.

## Main declarations

* `Papers.arxiv_2304_09242.empiricalCorrelator`,
  `Papers.arxiv_2304_09242.empiricalCorrelator_eq_quarter_sub`: empirical cross-correlator and
  quadratic difference decomposition.
* `Papers.arxiv_2304_09242.empiricalNonlinearCorrelator`,
  `Papers.arxiv_2304_09242.empiricalCorrelator_tendsto_ae`,
  `Papers.arxiv_2304_09242.empiricalNonlinearCorrelator_tendsto_ae`,
  `Papers.arxiv_2304_09242.calibratedEstimator_tendsto_ae`: non-linear empirical correlators and
  strong-law consistency.
* `Papers.arxiv_2304_09242.pwlBasis`, `Papers.arxiv_2304_09242.pwlCorrelator`,
  `Papers.arxiv_2304_09242.abs_pwlCorrelator_le`: piecewise-linear mixture correlator family.
* `Papers.arxiv_2304_09242.l1Correlator`, `Papers.arxiv_2304_09242.l1ExpectedOutput`,
  `Papers.arxiv_2304_09242.l1ExpectedOutput_sq_relation`,
  `Papers.arxiv_2304_09242.l1Inverse`: $L_1$ linear rectifier correlator and exact inverse.
* `Papers.arxiv_2304_09242.l2GridWeights`, `Papers.arxiv_2304_09242.l2GridOffsets`,
  `Papers.arxiv_2304_09242.l2Correlator`,
  `Papers.arxiv_2304_09242.tendsto_pwlCorrelator_l2Grid`: $L_2$ empirical correlator limit.
* `Papers.arxiv_2304_09242.mpBasis`, `Papers.arxiv_2304_09242.mpCorrelator`,
  `Papers.arxiv_2304_09242.mp_equation_iff`,
  `Papers.arxiv_2304_09242.mpCorrelator_eq_pwlCorrelator`: margin-propagation correlator.
* `Papers.arxiv_2304_09242.huberBasis`, `Papers.arxiv_2304_09242.huberCorrelator`,
  `Papers.arxiv_2304_09242.huberBasis_eq_integral`,
  `Papers.arxiv_2304_09242.tendsto_huberCorrelator_nhdsGT_zero`,
  `Papers.arxiv_2304_09242.tendsto_mul_huberCorrelator_atTop`: Huber correlator and asymptotic
  regimes.
* `Papers.arxiv_2304_09242.lseBasis`, `Papers.arxiv_2304_09242.lseCorrelator`,
  `Papers.arxiv_2304_09242.tendsto_lseCorrelator_atTop`,
  `Papers.arxiv_2304_09242.tendsto_lseCorrelator_div_nhdsGT_zero`: log-sum-exp correlator and
  asymptotic regimes.

## Source correspondence

* `\label{eqn:empcorr}`, `\label{eqn_empconverge}` (`template.tex`, lines 171–179):
  `empiricalCorrelator`, `empiricalCorrelator_tendsto_ae`.
* `\label{eqn_empnonlinear}`, `\label{eqn_empnonlinear2}` (`template.tex`, lines 190–201):
  `empiricalNonlinearCorrelator`, `empiricalNonlinearCorrelator_tendsto_ae`,
  `calibratedEstimator_tendsto_ae`.
* Zero-mean covariance reduction (`template.tex`, lines 206–210):
  `integral_mul_eq_integral_centered_add_mul`,
  `pearsonCorr_eq_integral_mul_of_zero_mean_unit_var`.
* `\label{eqn:quadratic functions}` (`template.tex`, lines 232–235):
  `empiricalCorrelator_eq_quarter_sub`.
* `\label{eqn:f}`, `\label{eq:absolute}` (`template.tex`, lines 240–256):
  `pwlBasis`, `pwlCorrelator`, `abs_sub_add_abs_add_eq_two_max`.
* `\label{eqn:linear rectified correlator}`, and quartic
  inverse relation (`template.tex`, lines 339–348, 372–375):
  `l1Correlator`, `pwlCorrelator_l1_eq`, `l1ExpectedOutput`, `l1ExpectedOutput_sq_relation`,
  `l1Inverse`, `l1Inverse_l1ExpectedOutput`, `l1ExpectedOutput_l1Inverse`.
* `\label{eqn:empirical correlator}` (`template.tex`, lines 350–355):
  `l2GridWeights`, `l2GridOffsets`, `l2Correlator`, `tendsto_pwlCorrelator_l2Grid`.
* `\label{eqn:MP}` (`template.tex`, lines 380–386):
  `mpBasis`, `mpCorrelator`, `mp_equation_iff`, `mpCorrelator_eq_pwlCorrelator`.
* Huber function (`template.tex`, lines 388–395, 528):
  `huberBasis`, `huberCorrelator`, `huberBasis_eq_integral`, `huberCorrelator_eq_integral`,
  `tendsto_huberCorrelator_nhdsGT_zero`, `tendsto_mul_huberCorrelator_atTop`.
* `\label{eqn:LSE_h}` and Taylor expansion (`template.tex`, lines 398–403, 528–540):
  `lseBasis`, `lseCorrelator`, `lseBasis_eq_abs_add_log`, `tendsto_lseCorrelator_atTop`,
  `tendsto_lseBasis_sub_div_nhdsGT_zero`, `tendsto_lseCorrelator_div_nhdsGT_zero`.

## Formalization Notes

* Huber domain (`template.tex`, lines 388–395): the paper writes $x < \delta$ and $x \ge \delta$
  instead of $|x| < \delta$ and $|x| \ge \delta$; `huberBasis` uses the symmetric condition
  $|x| < \delta$ required for evenness and the integral PWL representation.
* Margin-propagation offset (`template.tex`, lines 380–386): solving
  $(x - z)_+ + (-x - z)_+ = \gamma$ gives $z = \max(|x|, \gamma/2) - \gamma$, differing from the
  PWL basis by $-\gamma$; the offset cancels in `mpCorrelator`.
* $L_2$ grid spacing (`template.tex`, line 350): the paper writes $\alpha_l = c/L$ instead of
  $\alpha_l = cl/L$; `l2GridOffsets` uses $(l+1)c/L$ for $l \in \mathrm{Fin}\ L$.
* LSE small-$a$ constant (`template.tex`, line 538): the Taylor expansion of
  $a^{-1}\log(e^{ax}+e^{-ax})$ has leading constant $a^{-1}\log 2$ rather than $a^{-1}$.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2304_09242

/-! ### 1. Empirical and Non-Linear Cross-Correlators -/

section EmpiricalAndNonlinear

/-- Finite-sample empirical cross-correlator
$\hat{R}_N(\mathbf{x}, \mathbf{y}) = \frac{1}{N} \sum_{n=1}^{N} x_n y_n$. -/
def empiricalCorrelator {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, x i * y i

/-- Definitional unfolding of `empiricalCorrelator`. -/
theorem empiricalCorrelator_def {N : ℕ} (x y : Fin N → ℝ) :
    empiricalCorrelator x y = (N : ℝ)⁻¹ * ∑ i : Fin N, x i * y i := rfl

/-- Symmetry of the empirical cross-correlator in its two vector arguments. -/
theorem empiricalCorrelator_comm {N : ℕ} (x y : Fin N → ℝ) :
    empiricalCorrelator x y = empiricalCorrelator y x := by
  simp only [empiricalCorrelator, mul_comm]

/-- Quadratic difference polarization identity for the empirical cross-correlator:
$\frac{1}{N}\sum_{n=1}^N x_n y_n = \frac{1}{4N}\sum_{n=1}^N ((x_n + y_n)^2 - (x_n - y_n)^2)$. -/
theorem empiricalCorrelator_eq_quarter_sub {N : ℕ} (x y : Fin N → ℝ) :
    empiricalCorrelator x y =
      (4 * (N : ℝ))⁻¹ * ∑ i : Fin N, ((x i + y i) ^ 2 - (x i - y i) ^ 2) := by
  simp only [empiricalCorrelator]
  have hsum :
      ∑ i : Fin N, ((x i + y i) ^ 2 - (x i - y i) ^ 2) = 4 * ∑ i : Fin N, x i * y i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum, mul_inv]
  ring

/-- Finite-sample non-linear cross-correlator
$\hat{g}_N(f; \mathbf{x}, \mathbf{y}) = \frac{1}{N}\sum_{n=1}^N f(x_n, y_n)$. -/
def empiricalNonlinearCorrelator {N : ℕ} (f : ℝ → ℝ → ℝ) (x y : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, f (x i) (y i)

/-- Definitional unfolding of `empiricalNonlinearCorrelator`. -/
theorem empiricalNonlinearCorrelator_def {N : ℕ} (f : ℝ → ℝ → ℝ) (x y : Fin N → ℝ) :
    empiricalNonlinearCorrelator f x y = (N : ℝ)⁻¹ * ∑ i : Fin N, f (x i) (y i) := rfl

/-- When $f(x, y) = x y$, `empiricalNonlinearCorrelator` reduces to `empiricalCorrelator`. -/
@[simp]
theorem empiricalNonlinearCorrelator_mul_eq {N : ℕ} (x y : Fin N → ℝ) :
    empiricalNonlinearCorrelator (fun u v ↦ u * v) x y = empiricalCorrelator x y := rfl

/-- Zero-mean covariance reduction: for square-integrable real random variables $X, Y$ under a
probability measure $\mu$, $\mathbb{E}[XY] = \mathbb{E}[(X - \mathbb{E}[X])(Y - \mathbb{E}[Y])] +
\mathbb{E}[X]\mathbb{E}[Y]$. -/
theorem integral_mul_eq_integral_centered_add_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    ∫ ω, X ω * Y ω ∂μ =
      ∫ ω, (X ω - ∫ ω', X ω' ∂μ) * (Y ω - ∫ ω', Y ω' ∂μ) ∂μ +
        (∫ ω', X ω' ∂μ) * (∫ ω', Y ω' ∂μ) := by
  have hcov : cov[X, Y; μ] = ∫ ω, X ω * Y ω ∂μ - (∫ ω', X ω' ∂μ) * (∫ ω', Y ω' ∂μ) := by
    simpa only [Pi.mul_apply] using covariance_eq_sub hX hY
  rw [covariance] at hcov
  linarith

/-- For zero-mean, unit-variance square-integrable random variables under a probability measure,
Pearson's correlation coefficient equals the cross-correlation $\mathbb{E}[XY]$. -/
theorem pearsonCorr_eq_integral_mul_of_zero_mean_unit_var {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) (hmX : ∫ ω, X ω ∂μ = 0) (hmY : ∫ ω, Y ω ∂μ = 0)
    (hvX : variance X μ = 1) (hvY : variance Y μ = 1) :
    ProbabilityTheory.pearsonCorr X Y μ = ∫ ω, X ω * Y ω ∂μ := by
  rw [ProbabilityTheory.pearsonCorr_def, hvX, hvY, Real.sqrt_one, mul_one, div_one,
    covariance_eq_sub hX hY, hmX, hmY]
  simp only [Pi.mul_apply, zero_mul, sub_zero]

/-- Strong-law consistency of the empirical cross-correlator for i.i.d. pairs $(X_n, Y_n)$ with
integrable product $X_0 Y_0$. -/
theorem empiricalCorrelator_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Z : ℕ → Ω → ℝ × ℝ) (hint : Integrable (fun ω ↦ (Z 0 ω).1 * (Z 0 ω).2) μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on Z)) (hident : ∀ n, IdentDistrib (Z n) (Z 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun N : ℕ ↦
        empiricalCorrelator (fun i : Fin N ↦ (Z i ω).1) (fun i : Fin N ↦ (Z i ω).2))
      atTop (𝓝 (∫ ω', (Z 0 ω').1 * (Z 0 ω').2 ∂μ)) := by
  let P : ℕ → Ω → ℝ := fun n ω ↦ (Z n ω).1 * (Z n ω).2
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ p.1 * p.2) :=
    measurable_fst.mul measurable_snd
  have hp_indep : Pairwise ((· ⟂ᵢ[μ] ·) on P) := by
    intro i j hij
    exact (hindep hij).comp hmeas hmeas
  have hp_ident : ∀ n, IdentDistrib (P n) (P 0) μ μ :=
    fun n ↦ (hident n).comp hmeas
  filter_upwards [ProbabilityTheory.strong_law_ae P hint hp_indep hp_ident] with ω hω
  refine hω.congr fun N ↦ ?_
  simp only [empiricalCorrelator, smul_eq_mul, P]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (Z i ω).1 * (Z i ω).2) N]

/-- Strong-law consistency of a non-linear empirical cross-correlator
$\frac{1}{N}\sum_{n=1}^N f(X_n, Y_n) \to \mathbb{E}[f(X_0, Y_0)]$. -/
theorem empiricalNonlinearCorrelator_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : ℝ → ℝ → ℝ) (hf : Measurable (Function.uncurry f)) (Z : ℕ → Ω → ℝ × ℝ)
    (hint : Integrable (fun ω ↦ f (Z 0 ω).1 (Z 0 ω).2) μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on Z)) (hident : ∀ n, IdentDistrib (Z n) (Z 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun N : ℕ ↦ empiricalNonlinearCorrelator f
        (fun i : Fin N ↦ (Z i ω).1) (fun i : Fin N ↦ (Z i ω).2))
      atTop (𝓝 (∫ ω', f (Z 0 ω').1 (Z 0 ω').2 ∂μ)) := by
  let P : ℕ → Ω → ℝ := fun n ω ↦ f (Z n ω).1 (Z n ω).2
  have hp_indep : Pairwise ((· ⟂ᵢ[μ] ·) on P) :=
    fun i j hij ↦ (hindep hij).comp hf hf
  have hp_ident : ∀ n, IdentDistrib (P n) (P 0) μ μ :=
    fun n ↦ (hident n).comp hf
  filter_upwards [ProbabilityTheory.strong_law_ae P hint hp_indep hp_ident] with ω hω
  refine hω.congr fun N ↦ ?_
  simp only [empiricalNonlinearCorrelator, smul_eq_mul, P]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ f (Z i ω).1 (Z i ω).2) N]

/-- Almost-sure consistency of the calibrated estimator $g_{\mathrm{inv}}(\hat{g}_N)$ when
$\mathbb{E}[f(X_0, Y_0)] = g(R)$ and $g_{\mathrm{inv}}$ is continuous at $g(R)$ with
$g_{\mathrm{inv}}(g(R)) = R$. -/
theorem calibratedEstimator_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : ℝ → ℝ → ℝ) (hf : Measurable (Function.uncurry f)) (Z : ℕ → Ω → ℝ × ℝ)
    (hint : Integrable (fun ω ↦ f (Z 0 ω).1 (Z 0 ω).2) μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on Z)) (hident : ∀ n, IdentDistrib (Z n) (Z 0) μ μ)
    {g gInv : ℝ → ℝ} {R : ℝ} (hexp : ∫ ω', f (Z 0 ω').1 (Z 0 ω').2 ∂μ = g R)
    (hcont : ContinuousAt gInv (g R)) (hinv : gInv (g R) = R) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun N : ℕ ↦ gInv (empiricalNonlinearCorrelator f
        (fun i : Fin N ↦ (Z i ω).1) (fun i : Fin N ↦ (Z i ω).2)))
      atTop (𝓝 R) := by
  filter_upwards [empiricalNonlinearCorrelator_tendsto_ae f hf Z hint hindep hident] with ω hω
  rw [hexp] at hω
  simpa only [Function.comp_def, hinv] using hcont.tendsto.comp hω

end EmpiricalAndNonlinear

/-! ### 2. Piecewise-Linear Mixture Correlators -/

section PiecewiseLinear

/-- Symmetric piecewise-linear basis function
$h(x) = \frac{1}{2}\sum_{l=1}^L w_l (|x - \alpha_l| + |x + \alpha_l|)$. -/
def pwlBasis (L : ℕ) (w α : Fin L → ℝ) (x : ℝ) : ℝ :=
  (1 / 2) * ∑ l : Fin L, w l * (|x - α l| + |x + α l|)

/-- Definitional unfolding of `pwlBasis`. -/
theorem pwlBasis_def (L : ℕ) (w α : Fin L → ℝ) (x : ℝ) :
    pwlBasis L w α x = (1 / 2) * ∑ l : Fin L, w l * (|x - α l| + |x + α l|) := rfl

/-- Piecewise-linear mixture cross-correlator $f(x, y) = h(x + y) - h(x - y)$. -/
def pwlCorrelator (L : ℕ) (w α : Fin L → ℝ) (x y : ℝ) : ℝ :=
  pwlBasis L w α (x + y) - pwlBasis L w α (x - y)

/-- Definitional unfolding of `pwlCorrelator`. -/
theorem pwlCorrelator_def (L : ℕ) (w α : Fin L → ℝ) (x y : ℝ) :
    pwlCorrelator L w α x y = pwlBasis L w α (x + y) - pwlBasis L w α (x - y) := rfl

/-- Elementary identity $|x - \alpha| + |x + \alpha| = 2 \max(|x|, \alpha)$ for $\alpha \ge 0$. -/
theorem abs_sub_add_abs_add_eq_two_max {α : ℝ} (hα : 0 ≤ α) (x : ℝ) :
    |x - α| + |x + α| = 2 * max |x| α := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    rcases le_total x α with hxa | hxa
    · rw [abs_of_nonpos (sub_nonpos.mpr hxa), abs_of_nonneg (by linarith), max_eq_right hxa]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hxa), abs_of_nonneg (by linarith), max_eq_left hxa]
      ring
  · rw [abs_of_nonpos hx]
    rcases le_total (-x) α with hxa | hxa
    · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), max_eq_right hxa]
      ring
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), max_eq_left hxa]
      ring

/-- Representation of `pwlBasis` as a weighted sum of maxima when $\alpha_l \ge 0$. -/
theorem pwlBasis_eq_sum_max {L : ℕ} {w α : Fin L → ℝ} (hα : ∀ l, 0 ≤ α l) (x : ℝ) :
    pwlBasis L w α x = ∑ l : Fin L, w l * max |x| (α l) := by
  simp only [pwlBasis, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [abs_sub_add_abs_add_eq_two_max (hα l) x]
  ring

/-- Evenness of `pwlBasis`: $h(-x) = h(x)$. -/
@[simp]
theorem pwlBasis_neg (L : ℕ) (w α : Fin L → ℝ) (x : ℝ) :
    pwlBasis L w α (-x) = pwlBasis L w α x := by
  simp only [pwlBasis]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h1 : |-x - α l| = |x + α l| := by
    rw [show -x - α l = -(x + α l) by ring, abs_neg]
  have h2 : |-x + α l| = |x - α l| := by
    rw [show -x + α l = -(x - α l) by ring, abs_neg]
  rw [h1, h2, add_comm]

/-- Joint sign symmetry of `pwlCorrelator`: $f(-x, -y) = f(x, y)$. -/
theorem pwlCorrelator_neg_neg (L : ℕ) (w α : Fin L → ℝ) (x y : ℝ) :
    pwlCorrelator L w α (-x) (-y) = pwlCorrelator L w α x y := by
  simp only [pwlCorrelator]
  rw [show -x + -y = -(x + y) by ring, show -x - -y = -(x - y) by ring,
    pwlBasis_neg, pwlBasis_neg]

/-- Symmetry of `pwlCorrelator` in its two arguments: $f(y, x) = f(x, y)$. -/
theorem pwlCorrelator_swap (L : ℕ) (w α : Fin L → ℝ) (x y : ℝ) :
    pwlCorrelator L w α y x = pwlCorrelator L w α x y := by
  simp only [pwlCorrelator]
  rw [add_comm y x, show y - x = -(x - y) by ring, pwlBasis_neg]

/-- Oddness of `pwlCorrelator` in its second argument: $f(x, -y) = -f(x, y)$. -/
@[simp]
theorem pwlCorrelator_neg_right (L : ℕ) (w α : Fin L → ℝ) (x y : ℝ) :
    pwlCorrelator L w α x (-y) = -pwlCorrelator L w α x y := by
  simp only [pwlCorrelator, sub_neg_eq_add, ← sub_eq_add_neg, neg_sub]

/-- `pwlCorrelator` vanishes when $x = 0$. -/
@[simp]
theorem pwlCorrelator_zero_left (L : ℕ) (w α : Fin L → ℝ) (y : ℝ) :
    pwlCorrelator L w α 0 y = 0 := by
  simp [pwlCorrelator]

/-- `pwlCorrelator` vanishes when $y = 0$. -/
@[simp]
theorem pwlCorrelator_zero_right (L : ℕ) (w α : Fin L → ℝ) (x : ℝ) :
    pwlCorrelator L w α x 0 = 0 := by
  simp [pwlCorrelator]

/-- Continuity of `pwlBasis`. -/
theorem continuous_pwlBasis (L : ℕ) (w α : Fin L → ℝ) : Continuous (pwlBasis L w α) := by
  unfold pwlBasis
  fun_prop

/-- Joint continuity of `pwlCorrelator`. -/
theorem continuous_pwlCorrelator (L : ℕ) (w α : Fin L → ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ pwlCorrelator L w α p.1 p.2) := by
  unfold pwlCorrelator
  exact ((continuous_pwlBasis L w α).comp (continuous_fst.add continuous_snd)).sub
    ((continuous_pwlBasis L w α).comp (continuous_fst.sub continuous_snd))

private lemma abs_max_sub_max_le (a b c : ℝ) : |max a c - max b c| ≤ |a - b| := by
  have h1 : max a c ≤ max b c + |a - b| :=
    max_le (by linarith [le_max_left b c, le_abs_self (a - b)])
      (by linarith [le_max_right b c, abs_nonneg (a - b)])
  have h2 : max b c ≤ max a c + |a - b| :=
    max_le (by linarith [le_max_left a c, neg_le_abs (a - b)])
      (by linarith [le_max_right a c, abs_nonneg (a - b)])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform linear envelope $|f(x, y)| \le |x| + |y|$ for convex-combination PWL correlators
with $\alpha_l \ge 0$, $w_l \ge 0$, $\sum_l w_l = 1$. -/
theorem abs_pwlCorrelator_le {L : ℕ} {w α : Fin L → ℝ} (hw : ∀ l, 0 ≤ w l)
    (hw_sum : ∑ l : Fin L, w l = 1) (hα : ∀ l, 0 ≤ α l) (x y : ℝ) :
    |pwlCorrelator L w α x y| ≤ |x| + |y| := by
  rw [pwlCorrelator_def, pwlBasis_eq_sum_max hα, pwlBasis_eq_sum_max hα, ← Finset.sum_sub_distrib]
  have hdiff : |(|x + y| - |x - y|)| ≤ |x| + |y| := by
    have h1 : |(|x + y| - |x - y|)| ≤ 2 * |y| := by
      calc |(|x + y| - |x - y|)|
          ≤ |(x + y) - (x - y)| := abs_abs_sub_abs_le_abs_sub (x + y) (x - y)
        _ = |2 * y| := by congr 1; ring
        _ = 2 * |y| := by rw [abs_mul, abs_of_pos two_pos]
    have h2 : |(|x + y| - |x - y|)| ≤ 2 * |x| := by
      have heq : |x - y| = |y - x| := abs_sub_comm x y
      rw [heq]
      calc |(|x + y| - |y - x|)|
          ≤ |(x + y) - (y - x)| := abs_abs_sub_abs_le_abs_sub (x + y) (y - x)
        _ = |2 * x| := by congr 1; ring
        _ = 2 * |x| := by rw [abs_mul, abs_of_pos two_pos]
    linarith
  calc |∑ l : Fin L, (w l * max |x + y| (α l) - w l * max |x - y| (α l))|
      ≤ ∑ l : Fin L, |w l * max |x + y| (α l) - w l * max |x - y| (α l)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ l : Fin L, w l * |max |x + y| (α l) - max |x - y| (α l)| := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw l)]
    _ ≤ ∑ l : Fin L, w l * |(|x + y| - |x - y|)| := by
        refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
          (abs_max_sub_max_le |x + y| |x - y| (α l)) (hw l)
    _ = (∑ l : Fin L, w l) * |(|x + y| - |x - y|)| := (Finset.sum_mul _ _ _).symm
    _ = |(|x + y| - |x - y|)| := by rw [hw_sum, one_mul]
    _ ≤ |x| + |y| := hdiff

end PiecewiseLinear

/-! ### 3. Example 1 ($L_1$ Linear Rectifier Correlator) and Example 2 ($L_2$ Limit) -/

section ExamplesOneAndTwo

/-- The $L_1$ linear rectifier cross-correlator $f_{L1}(x, y) = |x + y| - |x - y|$. -/
def l1Correlator (x y : ℝ) : ℝ := |x + y| - |x - y|

/-- Definitional unfolding of `l1Correlator`. -/
theorem l1Correlator_def (x y : ℝ) : l1Correlator x y = |x + y| - |x - y| := rfl

/-- Specializing `pwlCorrelator` to $L = 1$, $w_1 = 1$, $\alpha_1 = 0$ yields `l1Correlator`. -/
@[simp]
theorem pwlCorrelator_l1_eq (x y : ℝ) :
    pwlCorrelator 1 (fun _ ↦ 1) (fun _ ↦ 0) x y = l1Correlator x y := by
  simp only [pwlCorrelator, pwlBasis, l1Correlator, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, one_mul, sub_zero, add_zero]
  ring

/-- Closed-form expected Gaussian output of the linear rectifier correlator:
$g_{L1}(R) = \frac{2}{\sqrt{\pi}}(\sqrt{1 + R} - \sqrt{1 - R})$. -/
def l1ExpectedOutput (R : ℝ) : ℝ :=
  (2 / √Real.pi) * (√(1 + R) - √(1 - R))

/-- Definitional unfolding of `l1ExpectedOutput`. -/
theorem l1ExpectedOutput_def (R : ℝ) :
    l1ExpectedOutput R = (2 / √Real.pi) * (√(1 + R) - √(1 - R)) := rfl

/-- Evaluation of `l1ExpectedOutput` at $R = 0$. -/
@[simp]
theorem l1ExpectedOutput_zero : l1ExpectedOutput 0 = 0 := by
  simp [l1ExpectedOutput]

/-- Odd symmetry of `l1ExpectedOutput`: $g_{L1}(-R) = -g_{L1}(R)$. -/
@[simp]
theorem l1ExpectedOutput_neg (R : ℝ) : l1ExpectedOutput (-R) = -l1ExpectedOutput R := by
  simp only [l1ExpectedOutput, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

/-- Evaluation of `l1ExpectedOutput` at $R = 1$. -/
@[simp]
theorem l1ExpectedOutput_one : l1ExpectedOutput 1 = 2 * √2 / √Real.pi := by
  simp only [l1ExpectedOutput, sub_self, Real.sqrt_zero, sub_zero]
  norm_num
  ring

/-- Evaluation of `l1ExpectedOutput` at $R = -1$. -/
theorem l1ExpectedOutput_neg_one : l1ExpectedOutput (-1) = -(2 * √2 / √Real.pi) := by
  rw [l1ExpectedOutput_neg 1, l1ExpectedOutput_one]

/-- `l1ExpectedOutput` is continuous on $[-1, 1]$. -/
theorem continuousOn_l1ExpectedOutput : ContinuousOn l1ExpectedOutput (Set.Icc (-1) 1) := by
  unfold l1ExpectedOutput
  fun_prop

/-- `l1ExpectedOutput` is strictly increasing on $[-1, 1]$. -/
theorem l1ExpectedOutput_strictMonoOn : StrictMonoOn l1ExpectedOutput (Set.Icc (-1) 1) := by
  intro R₁ hR₁ R₂ hR₂ hlt
  have hc : 0 < 2 / √Real.pi := by positivity
  refine mul_lt_mul_of_pos_left ?_ hc
  have h1 : √(1 + R₁) < √(1 + R₂) := Real.sqrt_lt_sqrt (by linarith [hR₁.1]) (by linarith)
  have h2 : √(1 - R₂) < √(1 - R₁) := Real.sqrt_lt_sqrt (by linarith [hR₂.2]) (by linarith)
  linarith

/-- Quartic algebraic relation between $R$ and $y = g_{L1}(R)$ on $[-1, 1]$:
$R^2 = \frac{\pi}{4} y^2 - \frac{\pi^2}{64} y^4$. -/
theorem l1ExpectedOutput_sq_relation {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    R ^ 2 = (Real.pi / 4) * (l1ExpectedOutput R) ^ 2 -
      (Real.pi ^ 2 / 64) * (l1ExpectedOutput R) ^ 4 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : 0 ≤ 1 + R := by linarith [hR.1]
  have h2 : 0 ≤ 1 - R := by linarith [hR.2]
  have hsq1 : √(1 + R) ^ 2 = 1 + R := Real.sq_sqrt h1
  have hsq2 : √(1 - R) ^ 2 = 1 - R := Real.sq_sqrt h2
  have hsqpi : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
  have hy : (Real.pi / 4) * (l1ExpectedOutput R) ^ 2 = 2 - 2 * √(1 + R) * √(1 - R) := by
    rw [l1ExpectedOutput_def]
    have hmul : (Real.pi / 4) * ((2 / √Real.pi) * (√(1 + R) - √(1 - R))) ^ 2 =
        (Real.pi / √Real.pi ^ 2) * (√(1 + R) ^ 2 + √(1 - R) ^ 2 - 2 * √(1 + R) * √(1 - R)) := by
      ring
    rw [hmul, hsqpi, div_self hpi.ne', one_mul, hsq1, hsq2]
    ring
  have hprod : (√(1 + R) * √(1 - R)) ^ 2 = 1 - R ^ 2 := by
    rw [mul_pow, hsq1, hsq2]
    ring
  symm
  calc (Real.pi / 4) * (l1ExpectedOutput R) ^ 2 -
        (Real.pi ^ 2 / 64) * (l1ExpectedOutput R) ^ 4
      = ((Real.pi / 4) * (l1ExpectedOutput R) ^ 2) -
          (1 / 4) * ((Real.pi / 4) * (l1ExpectedOutput R) ^ 2) ^ 2 := by ring
    _ = (2 - 2 * √(1 + R) * √(1 - R)) -
          (1 / 4) * (2 - 2 * √(1 + R) * √(1 - R)) ^ 2 := by rw [hy]
    _ = 1 - (√(1 + R) * √(1 - R)) ^ 2 := by ring
    _ = R ^ 2 := by rw [hprod]; ring

/-- Closed-form inverse of `l1ExpectedOutput`:
$g_{L1}^{-1}(y) = \frac{\sqrt{\pi}}{2} y \sqrt{1 - \frac{\pi}{16} y^2}$. -/
def l1Inverse (y : ℝ) : ℝ :=
  (√Real.pi / 2) * y * √(1 - (Real.pi / 16) * y ^ 2)

/-- Definitional unfolding of `l1Inverse`. -/
theorem l1Inverse_def (y : ℝ) :
    l1Inverse y = (√Real.pi / 2) * y * √(1 - (Real.pi / 16) * y ^ 2) := rfl

/-- Exact left-inverse identity `l1Inverse (l1ExpectedOutput R) = R` for all $R \in [-1, 1]$. -/
theorem l1Inverse_l1ExpectedOutput {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    l1Inverse (l1ExpectedOutput R) = R := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hspi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  have hsqpi : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
  have h1 : 0 ≤ 1 + R := by linarith [hR.1]
  have h2 : 0 ≤ 1 - R := by linarith [hR.2]
  have hsq1 : √(1 + R) ^ 2 = 1 + R := Real.sq_sqrt h1
  have hsq2 : √(1 - R) ^ 2 = 1 - R := Real.sq_sqrt h2
  have hinner : 1 - (Real.pi / 16) * (l1ExpectedOutput R) ^ 2 =
      ((√(1 + R) + √(1 - R)) / 2) ^ 2 := by
    rw [l1ExpectedOutput_def]
    have hmul : (Real.pi / 16) * ((2 / √Real.pi) * (√(1 + R) - √(1 - R))) ^ 2 =
        (Real.pi / √Real.pi ^ 2) * ((√(1 + R) - √(1 - R)) ^ 2 / 4) := by ring
    rw [hmul, hsqpi, div_self hpi.ne', one_mul]
    have h4 : √(1 + R) ^ 2 + √(1 - R) ^ 2 = 2 := by rw [hsq1, hsq2]; ring
    linarith [show 1 - (√(1 + R) - √(1 - R)) ^ 2 / 4 =
      ((√(1 + R) + √(1 - R)) / 2) ^ 2 - (√(1 + R) ^ 2 + √(1 - R) ^ 2 - 2) / 2 by ring]
  have hnonneg : 0 ≤ (√(1 + R) + √(1 - R)) / 2 := by positivity
  rw [l1Inverse_def, hinner, Real.sqrt_sq hnonneg, l1ExpectedOutput_def]
  have halg : (√Real.pi / 2) * ((2 / √Real.pi) * (√(1 + R) - √(1 - R))) *
      ((√(1 + R) + √(1 - R)) / 2) =
      (√Real.pi / √Real.pi) * ((√(1 + R) ^ 2 - √(1 - R) ^ 2) / 2) := by ring
  rw [halg, div_self hspi, one_mul, hsq1, hsq2]
  ring

/-- Exact right-inverse identity `l1ExpectedOutput (l1Inverse y) = y` on the image interval
$[-2\sqrt{2/\pi}, 2\sqrt{2/\pi}]$. -/
theorem l1ExpectedOutput_l1Inverse {y : ℝ}
    (hy : y ∈ Set.Icc (-(2 * √2 / √Real.pi)) (2 * √2 / √Real.pi)) :
    l1ExpectedOutput (l1Inverse y) = y := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqpi : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
  have hy_abs : |y| ≤ 2 * √2 / √Real.pi := abs_le.mpr hy
  have hy_sq : y ^ 2 ≤ 8 / Real.pi := by
    have hpow := pow_le_pow_left₀ (abs_nonneg y) hy_abs 2
    rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsqpi] at hpow
    linarith
  have hrad_nn : 0 ≤ 1 - (Real.pi / 16) * y ^ 2 := by
    have hmul : (Real.pi / 16) * y ^ 2 ≤ (Real.pi / 16) * (8 / Real.pi) :=
      mul_le_mul_of_nonneg_left hy_sq (by positivity)
    have hsimp : (Real.pi / 16) * (8 / Real.pi) = 1 / 2 := by field_simp [hpi.ne']; ring
    linarith
  have hR_bound : |l1Inverse y| ≤ 1 := by
    rw [l1Inverse_def, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < √Real.pi / 2),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hprod_sq : ((√Real.pi / 2) * |y| * √(1 - (Real.pi / 16) * y ^ 2)) ^ 2 ≤ 1 := by
      rw [mul_pow, mul_pow, div_pow, hsqpi, sq_abs, Real.sq_sqrt hrad_nn]
      nlinarith [sq_nonneg ((Real.pi / 8) * y ^ 2 - 1)]
    nlinarith [sq_nonneg ((√Real.pi / 2) * |y| * √(1 - (Real.pi / 16) * y ^ 2) - 1),
      show 0 ≤ (√Real.pi / 2) * |y| * √(1 - (Real.pi / 16) * y ^ 2) by positivity]
  have hR_mem : l1Inverse y ∈ Set.Icc (-1) 1 := abs_le.mp hR_bound
  have hsq_rel := l1ExpectedOutput_sq_relation hR_mem
  have hR_sq : (l1Inverse y) ^ 2 = (Real.pi / 4) * y ^ 2 - (Real.pi ^ 2 / 64) * y ^ 4 := by
    rw [l1Inverse_def, mul_pow, mul_pow, div_pow, hsqpi, Real.sq_sqrt hrad_nn]
    ring
  have hdiff_sq : (l1ExpectedOutput (l1Inverse y) - y) *
      (l1ExpectedOutput (l1Inverse y) + y) *
      (16 - Real.pi * ((l1ExpectedOutput (l1Inverse y)) ^ 2 + y ^ 2)) = 0 := by
    have heq_quartic : (Real.pi / 4) * (l1ExpectedOutput (l1Inverse y)) ^ 2 -
        (Real.pi ^ 2 / 64) * (l1ExpectedOutput (l1Inverse y)) ^ 4 =
        (Real.pi / 4) * y ^ 2 - (Real.pi ^ 2 / 64) * y ^ 4 :=
      hsq_rel.symm.trans hR_sq
    have hfact : (l1ExpectedOutput (l1Inverse y) - y) * (l1ExpectedOutput (l1Inverse y) + y) *
        (16 - Real.pi * ((l1ExpectedOutput (l1Inverse y)) ^ 2 + y ^ 2)) =
        (64 / Real.pi) * (((Real.pi / 4) * (l1ExpectedOutput (l1Inverse y)) ^ 2 -
          (Real.pi ^ 2 / 64) * (l1ExpectedOutput (l1Inverse y)) ^ 4) -
          ((Real.pi / 4) * y ^ 2 - (Real.pi ^ 2 / 64) * y ^ 4)) := by
      field_simp [hpi.ne']
      ring
    rw [hfact, heq_quartic, sub_self, mul_zero]
  have hg_mem : l1ExpectedOutput (l1Inverse y) ∈
      Set.Icc (-(2 * √2 / √Real.pi)) (2 * √2 / √Real.pi) := by
    rw [← l1ExpectedOutput_neg_one, ← l1ExpectedOutput_one]
    exact ⟨l1ExpectedOutput_strictMonoOn.monotoneOn
        ⟨by norm_num, by norm_num⟩ hR_mem hR_mem.1,
      l1ExpectedOutput_strictMonoOn.monotoneOn hR_mem ⟨by norm_num, by norm_num⟩ hR_mem.2⟩
  have hg_sq : (l1ExpectedOutput (l1Inverse y)) ^ 2 ≤ 8 / Real.pi := by
    have hpow := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hg_mem) 2
    rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsqpi] at hpow
    linarith
  have hsign : (0 ≤ y → 0 ≤ l1ExpectedOutput (l1Inverse y)) ∧
      (y ≤ 0 → l1ExpectedOutput (l1Inverse y) ≤ 0) := by
    have hlinv_sign : (0 ≤ y → 0 ≤ l1Inverse y) ∧ (y ≤ 0 → l1Inverse y ≤ 0) := by
      refine ⟨fun hy0 ↦ ?_, fun hy0 ↦ ?_⟩
      · rw [l1Inverse_def]; positivity
      · rw [l1Inverse_def]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) hy0) (Real.sqrt_nonneg _)
    refine ⟨fun hy0 ↦ ?_, fun hy0 ↦ ?_⟩
    · rw [← l1ExpectedOutput_zero]
      exact l1ExpectedOutput_strictMonoOn.monotoneOn
        ⟨by norm_num, by norm_num⟩ hR_mem (hlinv_sign.1 hy0)
    · rw [← l1ExpectedOutput_zero]
      exact l1ExpectedOutput_strictMonoOn.monotoneOn
        hR_mem ⟨by norm_num, by norm_num⟩ (hlinv_sign.2 hy0)
  have hprod0 : (l1ExpectedOutput (l1Inverse y) - y) *
      (l1ExpectedOutput (l1Inverse y) + y) = 0 := by
    rcases mul_eq_zero.mp hdiff_sq with h0 | h16
    · exact h0
    · have h1' : Real.pi * (l1ExpectedOutput (l1Inverse y)) ^ 2 ≤ 8 := by
        have hmul8 : Real.pi * (8 / Real.pi) = 8 := mul_div_cancel₀ _ hpi.ne'
        linarith [mul_le_mul_of_nonneg_left hg_sq hpi.le]
      have h2' : Real.pi * y ^ 2 ≤ 8 := by
        have hmul8 : Real.pi * (8 / Real.pi) = 8 := mul_div_cancel₀ _ hpi.ne'
        linarith [mul_le_mul_of_nonneg_left hy_sq hpi.le]
      have heq1 : Real.pi * (l1ExpectedOutput (l1Inverse y)) ^ 2 = 8 := by linarith
      have heq2 : Real.pi * y ^ 2 = 8 := by linarith
      have hsq_eq : (l1ExpectedOutput (l1Inverse y)) ^ 2 = y ^ 2 :=
        mul_left_cancel₀ hpi.ne' (heq1.trans heq2.symm)
      calc (l1ExpectedOutput (l1Inverse y) - y) * (l1ExpectedOutput (l1Inverse y) + y)
          = (l1ExpectedOutput (l1Inverse y)) ^ 2 - y ^ 2 := by ring
        _ = 0 := sub_eq_zero.mpr hsq_eq
  rcases mul_eq_zero.mp hprod0 with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · rcases le_total 0 y with hy0 | hy0
    · have hg0 := hsign.1 hy0
      have hy_eq0 : y = 0 := by linarith
      linarith
    · have hg0 := hsign.2 hy0
      have hy_eq0 : y = 0 := by linarith
      linarith

/-- Uniform weights $w_l = 1/L$ for the $L_2$ grid PWL approximation. -/
def l2GridWeights (L : ℕ) : Fin L → ℝ := fun _ ↦ (L : ℝ)⁻¹

/-- Definitional unfolding of `l2GridWeights`. -/
@[simp]
theorem l2GridWeights_apply (L : ℕ) (l : Fin L) : l2GridWeights L l = (L : ℝ)⁻¹ := rfl

/-- Uniformly spaced grid offsets $\alpha_l = c (l + 1) / L$ ($l = 0, \dots, L - 1$) on $(0, c]$
for the $L_2$ grid PWL approximation. -/
def l2GridOffsets (c : ℝ) (L : ℕ) : Fin L → ℝ := fun l ↦ c * ((l : ℝ) + 1) / (L : ℝ)

/-- Definitional unfolding of `l2GridOffsets`. -/
@[simp]
theorem l2GridOffsets_apply (c : ℝ) (L : ℕ) (l : Fin L) :
    l2GridOffsets c L l = c * ((l : ℝ) + 1) / (L : ℝ) := rfl

/-- Scaled quadratic empirical cross-correlator
$f_{L2, c}(x, y) = \frac{1}{2c}((x + y)^2 - (x - y)^2)$. -/
def l2Correlator (c x y : ℝ) : ℝ :=
  (2 * c)⁻¹ * ((x + y) ^ 2 - (x - y) ^ 2)

/-- Definitional unfolding of `l2Correlator`. -/
theorem l2Correlator_def (c x y : ℝ) :
    l2Correlator c x y = (2 * c)⁻¹ * ((x + y) ^ 2 - (x - y) ^ 2) := rfl

/-- Simplification of `l2Correlator` to $\frac{2}{c} x y$ when $c \neq 0$. -/
theorem l2Correlator_eq_two_div_mul {c : ℝ} (hc : c ≠ 0) (x y : ℝ) :
    l2Correlator c x y = (2 / c) * (x * y) := by
  rw [l2Correlator_def]
  have hdiff : (x + y) ^ 2 - (x - y) ^ 2 = 4 * (x * y) := by ring
  rw [hdiff]
  field_simp [hc]
  ring

private lemma sum_max_unit_grid (L : ℕ) (hL : 0 < L) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    let k := ⌊(L : ℝ) * a⌋₊
    (L : ℝ)⁻¹ * ∑ l : Fin L, max a (((l : ℝ) + 1) / (L : ℝ)) =
      ((k : ℝ) * a) / (L : ℝ) +
        ((L : ℝ) * ((L : ℝ) + 1) - (k : ℝ) * ((k : ℝ) + 1)) / (2 * (L : ℝ) ^ 2) := by
  intro k
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hk_le_La : (k : ℝ) ≤ (L : ℝ) * a := Nat.floor_le (by positivity)
  have hk_le_L : k ≤ L := by
    exact_mod_cast (hk_le_La.trans (mul_le_of_le_one_right hL_pos.le ha1))
  have hsum_range :
      ∑ l : Fin L, max a (((l : ℝ) + 1) / (L : ℝ)) =
        ∑ l ∈ Finset.range L, max a (((l : ℝ) + 1) / (L : ℝ)) :=
    Fin.sum_univ_eq_sum_range (fun l ↦ max a (((l : ℝ) + 1) / (L : ℝ))) L
  rw [hsum_range, ← Finset.sum_range_add_sum_Ico _ hk_le_L]
  have hleft : ∑ l ∈ Finset.range k, max a (((l : ℝ) + 1) / (L : ℝ)) = (k : ℝ) * a := by
    have hterm : ∀ l ∈ Finset.range k, max a (((l : ℝ) + 1) / (L : ℝ)) = a := by
      intro l hl
      have hl1 : (l : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.mp hl
      have hdiv : ((l : ℝ) + 1) / (L : ℝ) ≤ a := (div_le_iff₀ hL_pos).mpr (by linarith)
      exact max_eq_left hdiv
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hright : ∑ l ∈ Finset.Ico k L, max a (((l : ℝ) + 1) / (L : ℝ)) =
      ((L : ℝ) * ((L : ℝ) + 1) - (k : ℝ) * ((k : ℝ) + 1)) / (2 * (L : ℝ)) := by
    have hterm : ∀ l ∈ Finset.Ico k L,
        max a (((l : ℝ) + 1) / (L : ℝ)) = ((l : ℝ) + 1) / (L : ℝ) := by
      intro l hl
      have hkl : (k : ℝ) ≤ l := by exact_mod_cast (Finset.mem_Ico.mp hl).1
      have hLa_lt : (L : ℝ) * a < (k : ℝ) + 1 := Nat.lt_floor_add_one ((L : ℝ) * a)
      have hdiv : a ≤ ((l : ℝ) + 1) / (L : ℝ) :=
        (le_div_iff₀ hL_pos).mpr (by linarith [show a * (L : ℝ) = (L : ℝ) * a from mul_comm _ _])
      exact max_eq_right hdiv
    rw [Finset.sum_congr rfl hterm]
    have hnat_id : ∀ n : ℕ, 2 * ∑ l ∈ Finset.range n, (l + 1) = n * (n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          ring
    have hcast_id : ∀ n : ℕ,
        ∑ l ∈ Finset.range n, ((l : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
      intro n
      have h := congrArg (fun m : ℕ ↦ (m : ℝ)) (hnat_id n)
      push_cast at h
      linarith
    have hsplit : ∑ l ∈ Finset.range L, ((l : ℝ) + 1) =
        (∑ l ∈ Finset.range k, ((l : ℝ) + 1)) + ∑ l ∈ Finset.Ico k L, ((l : ℝ) + 1) :=
      (Finset.sum_range_add_sum_Ico _ hk_le_L).symm
    have hico_sum : ∑ l ∈ Finset.Ico k L, ((l : ℝ) + 1) =
        ((L : ℝ) * ((L : ℝ) + 1) - (k : ℝ) * ((k : ℝ) + 1)) / 2 := by
      linarith [hcast_id L, hcast_id k]
    calc ∑ l ∈ Finset.Ico k L, ((l : ℝ) + 1) / (L : ℝ)
        = (∑ l ∈ Finset.Ico k L, ((l : ℝ) + 1)) / (L : ℝ) := (Finset.sum_div _ _ _).symm
      _ = (((L : ℝ) * ((L : ℝ) + 1) - (k : ℝ) * ((k : ℝ) + 1)) / 2) / (L : ℝ) := by rw [hico_sum]
      _ = ((L : ℝ) * ((L : ℝ) + 1) - (k : ℝ) * ((k : ℝ) + 1)) / (2 * (L : ℝ)) := by ring
  rw [hleft, hright]
  field_simp [hL_pos.ne']

/-- Convergence of the $L_2$ grid PWL basis function on $[-c, c]$:
$\lim_{L \to \infty} h_{L, c}(u) = \frac{u^2}{2c} + \frac{c}{2}$ for $|u| \le c$. -/
theorem tendsto_pwlBasis_l2Grid {c u : ℝ} (hc : 0 < c) (hu : |u| ≤ c) :
    Tendsto (fun L : ℕ ↦ pwlBasis L (l2GridWeights L) (l2GridOffsets c L) u)
      atTop (𝓝 (u ^ 2 / (2 * c) + c / 2)) := by
  set a : ℝ := |u| / c
  have ha0 : 0 ≤ a := div_nonneg (abs_nonneg u) hc.le
  have ha1 : a ≤ 1 := (div_le_one hc).mpr hu
  have hfloor_lim : Tendsto (fun L : ℕ ↦ (⌊(L : ℝ) * a⌋₊ : ℝ) / (L : ℝ)) atTop (𝓝 a) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun L : ℕ ↦ a - (L : ℝ)⁻¹) (h := fun _ : ℕ ↦ a) ?_ tendsto_const_nhds ?_ ?_
    · have hconst : Tendsto (fun _ : ℕ ↦ a) atTop (𝓝 a) := tendsto_const_nhds
      have hinv : Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [sub_zero] using hconst.sub hinv
    · filter_upwards [Filter.eventually_ge_atTop 1] with L hL
      have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
      have hlt : (L : ℝ) * a < (⌊(L : ℝ) * a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one ((L : ℝ) * a)
      have hdiv : ((L : ℝ) * a - 1) / (L : ℝ) ≤ (⌊(L : ℝ) * a⌋₊ : ℝ) / (L : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hL_pos.le
      have heq : ((L : ℝ) * a - 1) / (L : ℝ) = a - (L : ℝ)⁻¹ := by
        field_simp [hL_pos.ne']
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with L hL
      have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
      have hfl : (⌊(L : ℝ) * a⌋₊ : ℝ) ≤ (L : ℝ) * a := Nat.floor_le (by positivity)
      exact (div_le_iff₀ hL_pos).mpr
        (by linarith [show (L : ℝ) * a = a * (L : ℝ) from mul_comm _ _])
  have hinv_lim : Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hunit_lim : Tendsto
      (fun L : ℕ ↦ ((⌊(L : ℝ) * a⌋₊ : ℝ) * a) / (L : ℝ) +
        ((L : ℝ) * ((L : ℝ) + 1) - (⌊(L : ℝ) * a⌋₊ : ℝ) * ((⌊(L : ℝ) * a⌋₊ : ℝ) + 1)) /
          (2 * (L : ℝ) ^ 2))
      atTop (𝓝 ((a ^ 2 + 1) / 2)) := by
    have halg : ∀ L : ℕ, 1 ≤ L →
        ((⌊(L : ℝ) * a⌋₊ : ℝ) * a) / (L : ℝ) +
          ((L : ℝ) * ((L : ℝ) + 1) - (⌊(L : ℝ) * a⌋₊ : ℝ) * ((⌊(L : ℝ) * a⌋₊ : ℝ) + 1)) /
            (2 * (L : ℝ) ^ 2) =
        ((⌊(L : ℝ) * a⌋₊ : ℝ) / (L : ℝ)) * a +
          (1 + (L : ℝ)⁻¹ - ((⌊(L : ℝ) * a⌋₊ : ℝ) / (L : ℝ)) ^ 2 -
            ((⌊(L : ℝ) * a⌋₊ : ℝ) / (L : ℝ)) * (L : ℝ)⁻¹) / 2 := by
      intro L hL
      have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
      field_simp [hL_pos.ne']
      ring
    have hlim_rhs : Tendsto
        (fun L : ℕ ↦ ((⌊(L : ℝ) * a⌋₊ : ℝ) / (L : ℝ)) * a +
          (1 + (L : ℝ)⁻¹ - ((⌊(L : ℝ) * a⌋₊ : ℝ) / (L : ℝ)) ^ 2 -
            ((⌊(L : ℝ) * a⌋₊ : ℝ) / (L : ℝ)) * (L : ℝ)⁻¹) / 2)
        atTop (𝓝 (a * a + (1 + 0 - a ^ 2 - a * 0) / 2)) :=
      (hfloor_lim.mul_const a).add
        ((((tendsto_const_nhds.add hinv_lim).sub (hfloor_lim.pow 2)).sub
          (hfloor_lim.mul hinv_lim)).div_const 2)
    have hval : a * a + (1 + 0 - a ^ 2 - a * 0) / 2 = (a ^ 2 + 1) / 2 := by ring
    rw [hval] at hlim_rhs
    refine hlim_rhs.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    exact (halg L hL).symm
  have hscaled : Tendsto
      (fun L : ℕ ↦ c * (((⌊(L : ℝ) * a⌋₊ : ℝ) * a) / (L : ℝ) +
        ((L : ℝ) * ((L : ℝ) + 1) - (⌊(L : ℝ) * a⌋₊ : ℝ) * ((⌊(L : ℝ) * a⌋₊ : ℝ) + 1)) /
          (2 * (L : ℝ) ^ 2)))
      atTop (𝓝 (u ^ 2 / (2 * c) + c / 2)) := by
    have htarget : c * ((a ^ 2 + 1) / 2) = u ^ 2 / (2 * c) + c / 2 := by
      dsimp [a]
      rw [div_pow, sq_abs]
      field_simp [hc.ne']
    rw [← htarget]
    exact hunit_lim.const_mul c
  refine hscaled.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with L hL
  have hα_nn : ∀ l : Fin L, 0 ≤ l2GridOffsets c L l := fun l ↦ by
    unfold l2GridOffsets; positivity
  rw [pwlBasis_eq_sum_max hα_nn]
  have hfactor : ∀ l : Fin L,
      l2GridWeights L l * max |u| (l2GridOffsets c L l) =
        c * ((L : ℝ)⁻¹ * max a (((l : ℝ) + 1) / (L : ℝ))) := fun l ↦ by
    unfold l2GridWeights l2GridOffsets
    have hmax_c : max |u| (c * ((l : ℝ) + 1) / (L : ℝ)) =
        c * max a (((l : ℝ) + 1) / (L : ℝ)) := by
      have ha_eq : |u| = c * a := by dsimp [a]; field_simp [hc.ne']
      have hdiv_eq : c * ((l : ℝ) + 1) / (L : ℝ) = c * (((l : ℝ) + 1) / (L : ℝ)) := by ring
      rw [ha_eq, hdiv_eq, ← mul_max_of_nonneg _ _ hc.le]
    rw [hmax_c]
    ring
  simp_rw [hfactor]
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_max_unit_grid L hL ha0 ha1]

/-- Pointwise convergence of the $L_2$ grid PWL correlator (with uniform weights $w_l = 1/L$ and
linearly spaced offsets $\alpha_l = c(l + 1)/L$) to `l2Correlator` on $|x| + |y| \le c$. -/
theorem tendsto_pwlCorrelator_l2Grid {c x y : ℝ} (hc : 0 < c) (hxy : |x| + |y| ≤ c) :
    Tendsto (fun L : ℕ ↦ pwlCorrelator L (l2GridWeights L) (l2GridOffsets c L) x y)
      atTop (𝓝 (l2Correlator c x y)) := by
  have h1 : |x + y| ≤ c := (abs_add_le x y).trans hxy
  have h2 : |x - y| ≤ c := (abs_sub x y).trans hxy
  have hlim := (tendsto_pwlBasis_l2Grid hc h1).sub (tendsto_pwlBasis_l2Grid hc h2)
  have htarget :
      ((x + y) ^ 2 / (2 * c) + c / 2) - ((x - y) ^ 2 / (2 * c) + c / 2) =
        l2Correlator c x y := by
    rw [l2Correlator_def]
    ring
  rwa [htarget] at hlim

end ExamplesOneAndTwo

/-! ### 4. Margin-Propagation, Huber, and Log-Sum-Exp Correlators -/

section SpecificCorrelators

/-- Margin-propagation (MP) basis function
$h_{\mathrm{MP}, \gamma}(x) = \max(|x|, \gamma/2) - \gamma$,
the unique solution $z$ of $(x - z)_+ + (-x - z)_+ = \gamma$ for $\gamma > 0$. -/
def mpBasis (γ x : ℝ) : ℝ := max |x| (γ / 2) - γ

/-- Definitional unfolding of `mpBasis`. -/
theorem mpBasis_def (γ x : ℝ) : mpBasis γ x = max |x| (γ / 2) - γ := rfl

/-- Margin-propagation (MP) cross-correlator
$f_{\mathrm{MP}, \gamma}(x, y) = h_{\mathrm{MP}, \gamma}(x + y) -
h_{\mathrm{MP}, \gamma}(x - y)$. -/
def mpCorrelator (γ x y : ℝ) : ℝ := mpBasis γ (x + y) - mpBasis γ (x - y)

/-- Definitional unfolding of `mpCorrelator`. -/
theorem mpCorrelator_def (γ x y : ℝ) :
    mpCorrelator γ x y = mpBasis γ (x + y) - mpBasis γ (x - y) := rfl

/-- Exact solution of the margin-propagation equation $(x - z)_+ + (-x - z)_+ = \gamma$ for
$\gamma > 0$: $z = \max(|x|, \gamma / 2) - \gamma$. -/
theorem mp_equation_iff {γ : ℝ} (hγ : 0 < γ) (x z : ℝ) :
    max (x - z) 0 + max (-x - z) 0 = γ ↔ z = mpBasis γ x := by
  have hsymm : max (x - z) 0 + max (-x - z) 0 = max (|x| - z) 0 + max (-|x| - z) 0 := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, add_comm]
      ring_nf
  rw [hsymm, mpBasis_def]
  rcases lt_trichotomy z (-|x|) with hz1 | rfl | hz2
  · have hpos1 : 0 < |x| - z := by linarith [abs_nonneg x]
    have hpos2 : 0 < -|x| - z := by linarith
    rw [max_eq_left hpos1.le, max_eq_left hpos2.le]
    constructor
    · intro h
      have hz_eq : z = -(γ / 2) := by linarith
      have hx_lt : |x| < γ / 2 := by linarith
      rw [max_eq_right hx_lt.le]
      linarith
    · intro h
      rcases le_total |x| (γ / 2) with hxa | hxa
      · rw [max_eq_right hxa] at h
        linarith
      · rw [max_eq_left hxa] at h
        linarith [abs_nonneg x]
  · have hpos1 : 0 ≤ |x| - -|x| := by linarith [abs_nonneg x]
    rw [max_eq_left hpos1, sub_self, max_self]
    constructor
    · intro h
      have hx_eq : |x| = γ / 2 := by linarith
      rw [max_eq_left hx_eq.ge]
      linarith
    · intro h
      rcases le_total |x| (γ / 2) with hxa | hxa
      · rw [max_eq_right hxa] at h
        linarith
      · rw [max_eq_left hxa] at h
        linarith
  · have hneg2 : -|x| - z ≤ 0 := by linarith
    rw [max_eq_right hneg2, add_zero]
    rcases le_total |x| z with hxz | hxz
    · rw [max_eq_right (sub_nonpos.mpr hxz)]
      constructor
      · intro h0; linarith
      · intro h
        rcases le_total |x| (γ / 2) with hxa | hxa
        · rw [max_eq_right hxa] at h
          linarith
        · rw [max_eq_left hxa] at h
          linarith
    · rw [max_eq_left (sub_nonneg.mpr hxz)]
      constructor
      · intro h
        have hz_eq : z = |x| - γ := by linarith
        have hxa : γ / 2 ≤ |x| := by linarith
        rw [max_eq_left hxa]
        exact hz_eq
      · intro h
        rcases le_total |x| (γ / 2) with hxa | hxa
        · rw [max_eq_right hxa] at h
          linarith
        · rw [max_eq_left hxa] at h
          linarith

/-- For $\gamma \ge 0$, the margin-propagation correlator coincides identically with the
single-offset PWL correlator with $L = 1$, $w_1 = 1$, and $\alpha_1 = \gamma / 2$ (the additive
$-\gamma$ offset cancels). -/
theorem mpCorrelator_eq_pwlCorrelator {γ : ℝ} (hγ : 0 ≤ γ) (x y : ℝ) :
    mpCorrelator γ x y = pwlCorrelator 1 (fun _ ↦ 1) (fun _ ↦ γ / 2) x y := by
  rw [mpCorrelator_def, mpBasis_def, mpBasis_def, pwlCorrelator_def,
    pwlBasis_eq_sum_max (fun _ ↦ by positivity), pwlBasis_eq_sum_max (fun _ ↦ by positivity)]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul]
  ring

/-- Symmetric Huber basis function with threshold $\delta > 0$:
$h_{\mathrm{Huber}, \delta}(x) = x^2 / (2\delta)$ for $|x| < \delta$ and
$|x| - \delta / 2$ for $|x| \ge \delta$. -/
def huberBasis (δ x : ℝ) : ℝ :=
  if |x| < δ then x ^ 2 / (2 * δ) else |x| - δ / 2

/-- Definitional unfolding of `huberBasis`. -/
theorem huberBasis_def (δ x : ℝ) :
    huberBasis δ x = if |x| < δ then x ^ 2 / (2 * δ) else |x| - δ / 2 := rfl

/-- Symmetric Huber cross-correlator
$f_{\mathrm{Huber}, \delta}(x, y) = h_{\mathrm{Huber}, \delta}(x + y) -
h_{\mathrm{Huber}, \delta}(x - y)$. -/
def huberCorrelator (δ x y : ℝ) : ℝ :=
  huberBasis δ (x + y) - huberBasis δ (x - y)

/-- Definitional unfolding of `huberCorrelator`. -/
theorem huberCorrelator_def (δ x y : ℝ) :
    huberCorrelator δ x y = huberBasis δ (x + y) - huberBasis δ (x - y) := rfl

/-- Evenness of `huberBasis`: $h_{\mathrm{Huber}, \delta}(-x) = h_{\mathrm{Huber}, \delta}(x)$. -/
@[simp]
theorem huberBasis_neg (δ x : ℝ) : huberBasis δ (-x) = huberBasis δ x := by
  simp [huberBasis]

/-- Joint sign symmetry of `huberCorrelator`:
$f_{\mathrm{Huber}, \delta}(-x, -y) = f_{\mathrm{Huber}, \delta}(x, y)$. -/
@[simp]
theorem huberCorrelator_neg_neg (δ x y : ℝ) :
    huberCorrelator δ (-x) (-y) = huberCorrelator δ x y := by
  simp only [huberCorrelator]
  rw [show -x + -y = -(x + y) by ring, show -x - -y = -(x - y) by ring,
    huberBasis_neg, huberBasis_neg]

/-- Continuity of `huberBasis δ` for $\delta > 0$. -/
theorem continuous_huberBasis {δ : ℝ} (hδ : 0 < δ) : Continuous (huberBasis δ) := by
  have h_eq : huberBasis δ = fun x ↦ if |x| ≤ δ then x ^ 2 / (2 * δ) else |x| - δ / 2 := by
    ext x
    simp only [huberBasis_def]
    split_ifs with hlt hle hle2
    · rfl
    · exact absurd hlt.le hle
    · have heq : |x| = δ := le_antisymm hle2 (not_lt.mp hlt)
      have hsq : x ^ 2 = δ ^ 2 := by rw [← sq_abs, heq]
      rw [hsq, heq]
      field_simp [hδ.ne']
      ring
    · rfl
  rw [h_eq]
  refine Continuous.if ?_ (by fun_prop) (by fun_prop)
  intro x hx
  have hle : |x| ≤ δ := by
    have hcl : closure {y : ℝ | |y| ≤ δ} = {y : ℝ | |y| ≤ δ} :=
      (isClosed_le continuous_abs continuous_const).closure_eq
    have hx' : x ∈ closure {y : ℝ | |y| ≤ δ} := hx.1
    rwa [hcl] at hx'
  have hge : δ ≤ |x| := by
    have hsub : {y : ℝ | |y| < δ} ⊆ interior {y : ℝ | |y| ≤ δ} :=
      interior_maximal (fun y (hy : |y| < δ) ↦ le_of_lt hy)
        (isOpen_lt continuous_abs continuous_const)
    exact not_lt.mp fun (hlt : |x| < δ) ↦ hx.2 (hsub hlt)
  have hfront : |x| = δ := le_antisymm hle hge
  have hsq : x ^ 2 = δ ^ 2 := by rw [← sq_abs, hfront]
  rw [hsq, hfront]
  field_simp [hδ.ne']
  ring

private lemma integral_id_interval (a b : ℝ) : ∫ x in a..b, x = (b ^ 2 - a ^ 2) / 2 := by
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := fun x _ ↦ by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x ^ 1) x := hasDerivAt_pow 2 x
    convert hpow.div_const 2 using 1
    ring
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable a b)
  linarith [hftc, show b ^ 2 / 2 - a ^ 2 / 2 = (b ^ 2 - a ^ 2) / 2 by ring]

/-- Infinite-spline integral representation of `huberBasis`:
$h_{\mathrm{Huber}, \delta}(x) =
\frac{1}{2\delta}\int_0^\delta (|x - \alpha| + |x + \alpha|)\,d\alpha - \frac{\delta}{2}$
for $\delta > 0$. -/
theorem huberBasis_eq_integral {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    huberBasis δ x = (2 * δ)⁻¹ * (∫ α in (0 : ℝ)..δ, (|x - α| + |x + α|)) - δ / 2 := by
  have hint_id : (∫ α in (0 : ℝ)..δ, (|x - α| + |x + α|)) =
      2 * ∫ α in (0 : ℝ)..δ, max |x| α := by
    have hcongr : ∫ α in (0 : ℝ)..δ, (|x - α| + |x + α|) =
        ∫ α in (0 : ℝ)..δ, (2 * max |x| α) := by
      refine intervalIntegral.integral_congr fun α hα ↦ ?_
      rw [Set.uIcc_of_le hδ.le] at hα
      exact abs_sub_add_abs_add_eq_two_max hα.1 x
    rw [hcongr, intervalIntegral.integral_const_mul]
  rw [hint_id, huberBasis_def]
  by_cases hx : |x| < δ
  · simp only [hx, ↓reduceIte]
    have hsplit : (∫ α in (0 : ℝ)..δ, max |x| α) =
        (∫ α in (0 : ℝ)..|x|, max |x| α) + (∫ α in |x|..δ, max |x| α) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_const.max continuous_id).intervalIntegrable 0 |x|)
        ((continuous_const.max continuous_id).intervalIntegrable |x| δ)).symm
    have h1 : (∫ α in (0 : ℝ)..|x|, max |x| α) = |x| ^ 2 := by
      have hc : (∫ α in (0 : ℝ)..|x|, max |x| α) = ∫ _ in (0 : ℝ)..|x|, |x| := by
        refine intervalIntegral.integral_congr fun α hα ↦ ?_
        rw [Set.uIcc_of_le (abs_nonneg x)] at hα
        exact max_eq_left hα.2
      rw [hc, intervalIntegral.integral_const, sub_zero, smul_eq_mul, sq]
    have h2 : (∫ α in |x|..δ, max |x| α) = (δ ^ 2 - |x| ^ 2) / 2 := by
      have hc : (∫ α in |x|..δ, max |x| α) = ∫ α in |x|..δ, α := by
        refine intervalIntegral.integral_congr fun α hα ↦ ?_
        rw [Set.uIcc_of_le hx.le] at hα
        exact max_eq_right hα.1
      rw [hc, integral_id_interval]
    rw [hsplit, h1, h2, sq_abs]
    field_simp [hδ.ne']
    ring
  · simp only [hx, ↓reduceIte]
    have hge : δ ≤ |x| := not_lt.mp hx
    have hc : (∫ α in (0 : ℝ)..δ, max |x| α) = ∫ _ in (0 : ℝ)..δ, |x| := by
      refine intervalIntegral.integral_congr fun α hα ↦ ?_
      rw [Set.uIcc_of_le hδ.le] at hα
      exact max_eq_left (hα.2.trans hge)
    rw [hc, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [hδ.ne']

/-- Integral mixture representation of `huberCorrelator` as an average over single-offset PWL
correlators on $[0, \delta]$ for $\delta > 0$. -/
theorem huberCorrelator_eq_integral {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    huberCorrelator δ x y =
      δ⁻¹ * ∫ α in (0 : ℝ)..δ, pwlCorrelator 1 (fun _ ↦ 1) (fun _ ↦ α) x y := by
  rw [huberCorrelator_def, huberBasis_eq_integral hδ (x + y), huberBasis_eq_integral hδ (x - y)]
  have hint1 : IntervalIntegrable (fun α : ℝ ↦ |x + y - α| + |x + y + α|) volume 0 δ :=
    ((continuous_const.sub continuous_id).abs.add
      (continuous_const.add continuous_id).abs).intervalIntegrable 0 δ
  have hint2 : IntervalIntegrable (fun α : ℝ ↦ |x - y - α| + |x - y + α|) volume 0 δ :=
    ((continuous_const.sub continuous_id).abs.add
      (continuous_const.add continuous_id).abs).intervalIntegrable 0 δ
  have hsub := intervalIntegral.integral_sub hint1 hint2
  have hpwl : ∀ α : ℝ,
      pwlCorrelator 1 (fun _ ↦ 1) (fun _ ↦ α) x y =
        (1 / 2) * ((|x + y - α| + |x + y + α|) - (|x - y - α| + |x - y + α|)) := fun α ↦ by
    simp only [pwlCorrelator, pwlBasis, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, one_mul]
    ring
  simp_rw [hpwl]
  rw [intervalIntegral.integral_const_mul, hsub]
  ring

/-- Small-$\delta$ limit of `huberCorrelator`: as $\delta \to 0^+$,
$f_{\mathrm{Huber}, \delta}(x, y)$ converges to the linear rectifier correlator
$|x + y| - |x - y|$. -/
theorem tendsto_huberCorrelator_nhdsGT_zero (x y : ℝ) :
    Tendsto (fun δ ↦ huberCorrelator δ x y) (𝓝[>] 0) (𝓝 (l1Correlator x y)) := by
  have hbasis : ∀ u : ℝ, Tendsto (fun δ ↦ huberBasis δ u) (𝓝[>] 0) (𝓝 |u|) := by
    intro u
    by_cases hu : u = 0
    · subst hu
      have hev : (fun δ : ℝ ↦ huberBasis δ 0) =ᶠ[𝓝[>] 0] fun _ ↦ (0 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with δ hδ
        have hδ0 : (0 : ℝ) < δ := hδ
        simp [huberBasis_def, hδ0]
      rw [abs_zero]
      exact tendsto_const_nhds.congr' hev.symm
    · have hu_pos : 0 < |u| := abs_pos.mpr hu
      have hev : (fun δ : ℝ ↦ huberBasis δ u) =ᶠ[𝓝[>] 0] fun δ ↦ |u| - δ / 2 := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hu_pos)] with δ hδ
        have hlt : ¬(|u| < δ) := not_lt.mpr (le_of_lt hδ)
        simp [huberBasis_def, hlt]
      have hlim : Tendsto (fun δ : ℝ ↦ |u| - δ / 2) (𝓝[>] 0) (𝓝 |u|) := by
        have hconst : Tendsto (fun _ : ℝ ↦ |u|) (𝓝[>] 0) (𝓝 |u|) := tendsto_const_nhds
        have hid : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa only [zero_div, sub_zero] using hconst.sub (hid.div_const 2)
      exact hlim.congr' hev.symm
  exact (hbasis (x + y)).sub (hbasis (x - y))

/-- Large-$\delta$ limit of `huberCorrelator`: as $\delta \to \infty$,
$\delta \cdot f_{\mathrm{Huber}, \delta}(x, y) \to 2 x y$. -/
theorem tendsto_mul_huberCorrelator_atTop (x y : ℝ) :
    Tendsto (fun δ ↦ δ * huberCorrelator δ x y) atTop (𝓝 (2 * (x * y))) := by
  have hev : (fun δ : ℝ ↦ δ * huberCorrelator δ x y) =ᶠ[atTop] fun _ ↦ 2 * (x * y) := by
    filter_upwards [Filter.eventually_gt_atTop (max |x + y| |x - y|)] with δ hδ
    have h1 : |x + y| < δ := (le_max_left _ _).trans_lt hδ
    have h2 : |x - y| < δ := (le_max_right _ _).trans_lt hδ
    have hδ_pos : 0 < δ := (abs_nonneg (x + y)).trans_lt h1
    simp only [huberCorrelator_def, huberBasis_def, h1, h2, ↓reduceIte]
    field_simp [hδ_pos.ne']
    ring
  exact tendsto_const_nhds.congr' hev.symm

/-- Log-sum-exp (LSE) basis function with scaling factor $a > 0$:
$h_{\mathrm{LSE}, a}(x) = \frac{1}{a} \log(\exp(ax) + \exp(-ax))$. -/
def lseBasis (a x : ℝ) : ℝ :=
  a⁻¹ * Real.log (Real.exp (a * x) + Real.exp (-a * x))

/-- Definitional unfolding of `lseBasis`. -/
theorem lseBasis_def (a x : ℝ) :
    lseBasis a x = a⁻¹ * Real.log (Real.exp (a * x) + Real.exp (-a * x)) := rfl

/-- Log-sum-exp (LSE) cross-correlator
$f_{\mathrm{LSE}, a}(x, y) = h_{\mathrm{LSE}, a}(x + y) - h_{\mathrm{LSE}, a}(x - y)$. -/
def lseCorrelator (a x y : ℝ) : ℝ :=
  lseBasis a (x + y) - lseBasis a (x - y)

/-- Definitional unfolding of `lseCorrelator`. -/
theorem lseCorrelator_def (a x y : ℝ) :
    lseCorrelator a x y = lseBasis a (x + y) - lseBasis a (x - y) := rfl

/-- Evenness of `lseBasis`: $h_{\mathrm{LSE}, a}(-x) = h_{\mathrm{LSE}, a}(x)$. -/
@[simp]
theorem lseBasis_neg (a x : ℝ) : lseBasis a (-x) = lseBasis a x := by
  simp only [lseBasis_def, mul_neg, neg_mul, neg_neg, add_comm]

/-- Joint sign symmetry of `lseCorrelator`:
$f_{\mathrm{LSE}, a}(-x, -y) = f_{\mathrm{LSE}, a}(x, y)$. -/
@[simp]
theorem lseCorrelator_neg_neg (a x y : ℝ) :
    lseCorrelator a (-x) (-y) = lseCorrelator a x y := by
  simp only [lseCorrelator_def]
  rw [show -x + -y = -(x + y) by ring, show -x - -y = -(x - y) by ring,
    lseBasis_neg, lseBasis_neg]

/-- Exact decomposition $h_{\mathrm{LSE}, a}(x) = |x| + \frac{1}{a}\log(1 + \exp(-2a|x|))$ for
$a > 0$. -/
theorem lseBasis_eq_abs_add_log {a : ℝ} (ha : 0 < a) (x : ℝ) :
    lseBasis a x = |x| + a⁻¹ * Real.log (1 + Real.exp (-2 * a * |x|)) := by
  have heq : Real.exp (a * x) + Real.exp (-a * x) =
      Real.exp (a * |x|) * (1 + Real.exp (-2 * a * |x|)) := by
    simp only [mul_add, mul_one, ← Real.exp_add]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      congr 2
      ring
    · rw [abs_of_nonpos hx, add_comm]
      congr 2
      · ring
      · ring
  rw [lseBasis_def, heq, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  field_simp [ha.ne']

/-- Large-$a$ limit of `lseBasis`: as $a \to \infty$, $h_{\mathrm{LSE}, a}(x) \to |x|$. -/
theorem tendsto_lseBasis_atTop (x : ℝ) :
    Tendsto (fun a : ℝ ↦ lseBasis a x) atTop (𝓝 |x|) := by
  have hlog_bnd : ∀ a : ℝ, 0 < a →
      0 ≤ a⁻¹ * Real.log (1 + Real.exp (-2 * a * |x|)) ∧
        a⁻¹ * Real.log (1 + Real.exp (-2 * a * |x|)) ≤ a⁻¹ * Real.log 2 := by
    intro a ha
    refine ⟨mul_nonneg (inv_nonneg.mpr ha.le)
        (Real.log_nonneg (by linarith [Real.exp_pos (-2 * a * |x|)])),
      mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (inv_nonneg.mpr ha.le)⟩
    have hexp_le : Real.exp (-2 * a * |x|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x])
    linarith
  have hrem_lim : Tendsto (fun a : ℝ ↦ a⁻¹ * Real.log (1 + Real.exp (-2 * a * |x|)))
      atTop (𝓝 0) := by
    have hupper : Tendsto (fun a : ℝ ↦ a⁻¹ * Real.log 2) atTop (𝓝 0) := by
      simpa only [zero_mul] using tendsto_inv_atTop_zero.mul_const (Real.log 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ : ℝ ↦ (0 : ℝ)) (h := fun a : ℝ ↦ a⁻¹ * Real.log 2)
      tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with a ha
      exact (hlog_bnd a ha).1
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with a ha
      exact (hlog_bnd a ha).2
  have hsum : Tendsto (fun a : ℝ ↦ |x| + a⁻¹ * Real.log (1 + Real.exp (-2 * a * |x|)))
      atTop (𝓝 (|x| + 0)) := tendsto_const_nhds.add hrem_lim
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with a ha
  exact (lseBasis_eq_abs_add_log ha x).symm

/-- Large-$a$ limit of `lseCorrelator`: as $a \to \infty$, $f_{\mathrm{LSE}, a}(x, y) \to
|x + y| - |x - y|$. -/
theorem tendsto_lseCorrelator_atTop (x y : ℝ) :
    Tendsto (fun a : ℝ ↦ lseCorrelator a x y) atTop (𝓝 (l1Correlator x y)) :=
  (tendsto_lseBasis_atTop (x + y)).sub (tendsto_lseBasis_atTop (x - y))

private lemma cosh_le_exp_half_sq (t : ℝ) : Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
  suffices h : ∀ s : ℝ, 0 ≤ s → Real.cosh s ≤ Real.exp (s ^ 2 / 2) by
    rcases le_total 0 t with ht | ht
    · exact h t ht
    · simpa [Real.cosh_neg] using h (-t) (neg_nonneg.mpr ht)
  intro s hs
  have hm : ∀ r : ℝ, 0 ≤ r → Real.sinh r ≤ r * Real.cosh r := by
    intro r hr
    let m : ℝ → ℝ := fun z ↦ z * Real.cosh z - Real.sinh z
    have hm_deriv : ∀ z : ℝ, HasDerivAt m (z * Real.sinh z) z := fun z ↦ by
      have hd : HasDerivAt (fun w : ℝ ↦ w * Real.cosh w - Real.sinh w)
          (1 * Real.cosh z + z * Real.sinh z - Real.cosh z) z :=
        ((hasDerivAt_id z).mul (Real.hasDerivAt_cosh z)).sub (Real.hasDerivAt_sinh z)
      convert hd using 1
      ring
    have hm_mono : MonotoneOn m (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun z _ ↦ (hm_deriv z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hm_deriv z).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ by
        rw [(hm_deriv z).deriv]
        have hz' : 0 < z := by rwa [interior_Ici] at hz
        exact mul_nonneg hz'.le (Real.sinh_nonneg_iff.mpr hz'.le))
    have h0 : m 0 ≤ m r := hm_mono le_rfl hr hr
    dsimp [m] at h0
    simp only [zero_mul, Real.sinh_zero, sub_zero] at h0
    linarith
  let k : ℝ → ℝ := fun z ↦ Real.exp (-(z ^ 2 / 2)) * Real.cosh z
  have hk_deriv : ∀ z : ℝ,
      HasDerivAt k (Real.exp (-(z ^ 2 / 2)) * (Real.sinh z - z * Real.cosh z)) z := fun z ↦ by
    have hd1 : HasDerivAt (fun w : ℝ ↦ Real.exp (-(w ^ 2 / 2)))
        (Real.exp (-(z ^ 2 / 2)) * (-z)) z := by
      have hpoly : HasDerivAt (fun w : ℝ ↦ -(w ^ 2 / 2)) (-z) z := by
        have hpow : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * z ^ 1) z := hasDerivAt_pow 2 z
        convert (hpow.div_const 2).neg using 1
        ring
      exact hpoly.exp
    convert (hd1.mul (Real.hasDerivAt_cosh z)) using 1
    ring
  have hk_anti : AntitoneOn k (Set.Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun z _ ↦ (hk_deriv z).continuousAt.continuousWithinAt)
    (fun z _ ↦ (hk_deriv z).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ by
      rw [(hk_deriv z).deriv]
      have hz' : 0 < z := by rwa [interior_Ici] at hz
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hm z hz'.le)))
  have hk_le : k s ≤ k 0 := hk_anti le_rfl hs hs
  dsimp [k] at hk_le
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, Real.cosh_zero, mul_one] at hk_le
  have hmul := mul_le_mul_of_nonneg_left hk_le (Real.exp_pos (s ^ 2 / 2)).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul

private lemma one_add_half_sq_le_cosh (t : ℝ) : 1 + t ^ 2 / 2 ≤ Real.cosh t := by
  suffices h : ∀ s : ℝ, 0 ≤ s → 1 + s ^ 2 / 2 ≤ Real.cosh s by
    rcases le_total 0 t with ht | ht
    · exact h t ht
    · simpa [Real.cosh_neg] using h (-t) (neg_nonneg.mpr ht)
  intro s hs
  have hsinh : ∀ r : ℝ, 0 ≤ r → r ≤ Real.sinh r := by
    intro r hr
    let g : ℝ → ℝ := fun z ↦ Real.sinh z - z
    have hg_deriv : ∀ z : ℝ, HasDerivAt g (Real.cosh z - 1) z :=
      fun z ↦ (Real.hasDerivAt_sinh z).sub (hasDerivAt_id z)
    have hg_mono : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun z _ ↦ (hg_deriv z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hg_deriv z).differentiableAt.differentiableWithinAt)
      (fun z _ ↦ by rw [(hg_deriv z).deriv]; linarith [Real.one_le_cosh z])
    have h0 : g 0 ≤ g r := hg_mono le_rfl hr hr
    dsimp [g] at h0
    simp only [Real.sinh_zero, sub_zero] at h0
    linarith
  let f : ℝ → ℝ := fun z ↦ Real.cosh z - (1 + z ^ 2 / 2)
  have hf_deriv : ∀ z : ℝ, HasDerivAt f (Real.sinh z - z) z := fun z ↦ by
    have hd : HasDerivAt (fun w : ℝ ↦ 1 + w ^ 2 / 2) z z := by
      have hpow : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * z ^ 1) z := hasDerivAt_pow 2 z
      convert (hpow.div_const 2).const_add (1 : ℝ) using 1
      ring
    exact (Real.hasDerivAt_cosh z).sub hd
  have hf_mono : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun z _ ↦ (hf_deriv z).continuousAt.continuousWithinAt)
    (fun z _ ↦ (hf_deriv z).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ by
      rw [(hf_deriv z).deriv]
      have hz' : 0 < z := by rwa [interior_Ici] at hz
      exact sub_nonneg.mpr (hsinh z hz'.le))
  have h0 : f 0 ≤ f s := hf_mono le_rfl hs hs
  dsimp [f] at h0
  simp only [Real.cosh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, add_zero, sub_self] at h0
  linarith

private lemma sub_half_sq_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
  let f : ℝ → ℝ := fun z ↦ Real.log (1 + z) - (z - z ^ 2 / 2)
  have hf_deriv : ∀ z ∈ Set.Ioi (-1 : ℝ), HasDerivAt f ((1 + z)⁻¹ - (1 - z)) z := fun z hz ↦ by
    have hpos : 0 < 1 + z := by linarith [Set.mem_Ioi.mp hz]
    have hd1 : HasDerivAt (fun w : ℝ ↦ Real.log (1 + w)) ((1 + z)⁻¹ * 1) z :=
      (Real.hasDerivAt_log hpos.ne').comp z ((hasDerivAt_id z).const_add (1 : ℝ))
    have hd2 : HasDerivAt (fun w : ℝ ↦ w - w ^ 2 / 2) (1 - z) z := by
      have hpow : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * z ^ 1) z := hasDerivAt_pow 2 z
      have hsub : HasDerivAt (fun w : ℝ ↦ w - w ^ 2 / 2) (1 - 2 * z ^ 1 / 2) z :=
        (hasDerivAt_id z).sub (hpow.div_const 2)
      convert hsub using 1
      ring
    convert hd1.sub hd2 using 1
    ring
  have hf_mono : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun z hz ↦ (hf_deriv z (Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hz]))).continuousAt
      |>.continuousWithinAt)
    (fun z hz ↦ by
      have hz' : 0 < z := by rwa [interior_Ici] at hz
      exact (hf_deriv z (Set.mem_Ioi.mpr (by linarith))).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ by
      have hz' : 0 < z := by rwa [interior_Ici] at hz
      have hz0 : 0 ≤ z := hz'.le
      rw [(hf_deriv z (Set.mem_Ioi.mpr (by linarith))).deriv]
      have hpos : 0 < 1 + z := by linarith
      have hid : (1 + z)⁻¹ - (1 - z) = z ^ 2 / (1 + z) := by
        field_simp [hpos.ne']
        ring
      rw [hid]
      positivity)
  have h0 : f 0 ≤ f u := hf_mono le_rfl hu hu
  dsimp [f] at h0
  simp only [add_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_self] at h0
  linarith

/-- Small-$a$ quadratic Taylor limit of `lseBasis`:
$\lim_{a \to 0^+} \frac{1}{a}\left(h_{\mathrm{LSE}, a}(x) - \frac{\log 2}{a}\right) =
\frac{x^2}{2}$. -/
theorem tendsto_lseBasis_sub_div_nhdsGT_zero (x : ℝ) :
    Tendsto (fun a : ℝ ↦ a⁻¹ * (lseBasis a x - a⁻¹ * Real.log 2)) (𝓝[>] 0) (𝓝 (x ^ 2 / 2)) := by
  have hbnd : ∀ a : ℝ, 0 < a →
      x ^ 2 / 2 - a ^ 2 * x ^ 4 / 8 ≤ a⁻¹ * (lseBasis a x - a⁻¹ * Real.log 2) ∧
        a⁻¹ * (lseBasis a x - a⁻¹ * Real.log 2) ≤ x ^ 2 / 2 := by
    intro a ha
    have heq :
        a⁻¹ * (lseBasis a x - a⁻¹ * Real.log 2) = a⁻¹ ^ 2 * Real.log (Real.cosh (a * x)) := by
      have hcosh : Real.exp (a * x) + Real.exp (-a * x) = 2 * Real.cosh (a * x) := by
        rw [Real.cosh_eq, neg_mul]
        ring
      rw [lseBasis_def, hcosh, Real.log_mul (by norm_num) (Real.cosh_pos _).ne']
      ring
    rw [heq]
    refine ⟨?_, ?_⟩
    · have h1 := sub_half_sq_le_log_one_add (u := (a * x) ^ 2 / 2) (by positivity)
      have h2 : Real.log (1 + (a * x) ^ 2 / 2) ≤ Real.log (Real.cosh (a * x)) :=
        Real.log_le_log (by positivity) (one_add_half_sq_le_cosh (a * x))
      have hmul := mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg a⁻¹)
      have hsimp : a⁻¹ ^ 2 * ((a * x) ^ 2 / 2 - ((a * x) ^ 2 / 2) ^ 2 / 2) =
          x ^ 2 / 2 - a ^ 2 * x ^ 4 / 8 := by
        field_simp [ha.ne']
        ring
      linarith
    · have hup : Real.log (Real.cosh (a * x)) ≤ (a * x) ^ 2 / 2 := by
        have hle := Real.log_le_log (Real.cosh_pos _) (cosh_le_exp_half_sq (a * x))
        rwa [Real.log_exp] at hle
      have hmul := mul_le_mul_of_nonneg_left hup (sq_nonneg a⁻¹)
      have hsimp : a⁻¹ ^ 2 * ((a * x) ^ 2 / 2) = x ^ 2 / 2 := by field_simp [ha.ne']
      linarith
  have hlow : Tendsto (fun a : ℝ ↦ x ^ 2 / 2 - a ^ 2 * x ^ 4 / 8) (𝓝[>] 0) (𝓝 (x ^ 2 / 2)) := by
    have hid : Tendsto (fun a : ℝ ↦ a) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h0 : Tendsto (fun a : ℝ ↦ a ^ 2 * x ^ 4 / 8) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_pow two_ne_zero, zero_mul, zero_div] using
        ((hid.pow 2).mul_const (x ^ 4)).div_const 8
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact (hbnd a ha).1
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact (hbnd a ha).2

/-- Small-$a$ quadratic limit of `lseCorrelator`: as $a \to 0^+$,
$a^{-1} f_{\mathrm{LSE}, a}(x, y) \to 2 x y$. -/
theorem tendsto_lseCorrelator_div_nhdsGT_zero (x y : ℝ) :
    Tendsto (fun a : ℝ ↦ a⁻¹ * lseCorrelator a x y) (𝓝[>] 0) (𝓝 (2 * (x * y))) := by
  have hlim := (tendsto_lseBasis_sub_div_nhdsGT_zero (x + y)).sub
    (tendsto_lseBasis_sub_div_nhdsGT_zero (x - y))
  have htarget : (x + y) ^ 2 / 2 - (x - y) ^ 2 / 2 = 2 * (x * y) := by ring
  rw [htarget] at hlim
  refine hlim.congr fun a ↦ ?_
  rw [lseCorrelator_def]
  ring

end SpecificCorrelators

end Papers.arxiv_2304_09242
