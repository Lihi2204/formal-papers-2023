module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikkel Bennedsen, Eric Hillebrand, Siem Jan
   Koopman, "A Regression-Based Approach to the CO2 Airborne Fraction: Enhancing Statistical
   Precision and Tackling Zero Emissions", arXiv:2311.01053 (v1),
   https://arxiv.org/abs/2311.01053v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.KalmanRecursion
public import Papers.arxiv_2311_01053.Model

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Diagnostic Tests, Measurement-Error Regression, Cumulative AF, and Kalman State-Space Models

This module formalizes under standard Lean axioms the unit-root and cointegration test equations,
emissions drift estimation, Deming measurement-error regression, cumulative airborne fraction
estimators, and time-varying Kalman state-space dynamics accompanying the regression framework.

## Main declarations

- **ADF and Engle-Granger equations**: `firstDiff`, `adfNullResidual`, `adfAltResidual`,
  `adfNullResidual_zero_lags`, `adfAltResidual_zero_lags`, `adfAltResidual_unit_root`,
  `adfNullResidual_ar`, `adfAltResidual_ar`, `adfAltResidual_ard_centered`,
  `adfAltResidual_ts_centered`, `engleGrangerResidual`, `abs_engleGrangerResidual_sub_eq`, and
  `abs_engleGrangerResidual_sub_le`.
- **Emissions drift estimator**: `driftEstimator`, `estimatedDriftShock`,
  `driftEstimator_eq_sub_div`, `sum_estimatedDriftShock_eq_zero`,
  `driftEstimator_driftEmissionLevel_sub`, `integral_driftEstimator_driftEmissionLevel`,
  `variance_driftEstimator_driftEmissionLevel`, and `tendsto_variance_driftEstimator_atTop`.
- **Deming regression**: `sampleSecondMoment`, `demingObjective`, `demingEstimate`,
  `demingEstimate_quadratic_eq`, `demingEstimate_pos_of_pos`, `isMinOn_demingObjective`,
  `tendsto_demingEstimate_atTop`, and `tendsto_demingEstimate_nhdsGT_zero`.
- **Cumulative airborne fraction**: `cumulativeAF`, `cumulativeAF_const_af`, `movingWindowCAF`,
  `movingWindowCAF_one`, `movingWindowCAF_of_le`, `card_movingWindowCAF_support`, and
  `movingWindowCAF_literal_typo_counterexample`.
- **Time-varying AF and Kalman state-space dynamics**: `timeVaryingRatioEstimator`,
  `firstNegativeEmissionTime`, `kalmanStateTransition`, `kalmanStateTransition_gt_one_at_tau`,
  `kalmanTransitionMatrix`, `scalar_kalmanInnovCov_apply`, `scalar_kalmanInnovCov_pos`,
  `scalar_kalmanFilterGain_apply`, `scalar_kalmanFilterGain_zero_emission`,
  `scalar_kalmanMeasUpdateCov_apply`, `scalar_kalmanMeasUpdateCov_nonneg`,
  `scalar_kalmanMeasUpdateCov_zero_emission`, `scalar_kalmanMeasUpdateCov_lt`, and
  `scalar_kalmanCovarianceStep_apply`.

## Source correspondence

All references point to `AF_analysis_NCC_v50_joint_R2_arxiv.tex`
(`arXiv:2311.01053v1`, strictly before `\end{document}`):
- Section 4 (`\eqref{eq:TVa}`, lines 449–493) and Section S5 (, Footnote 4,
  lines 1036–1054): `timeVaryingRatioEstimator`, `firstNegativeEmissionTime`,
  `kalmanStateTransition`, `kalmanStateTransition_gt_one_at_tau`, and the `Fin 1` bridge to
  `PaperLib.Probability.Filtering.KalmanRecursion`.
- Section S2.1 (, `\eqref{eq:adf null}`, `\eqref{eq:adf alternative}`,
  `\eqref{eq:eg null}`, lines 832–864): `firstDiff`, `adfNullResidual`, `adfAltResidual`,
  `engleGrangerResidual`.
- Section S2.2 (, lines 865–871): `driftEstimator`, `estimatedDriftShock`.
- Section S2.5 (, `\eqref{eq:demingModel}`, `\eqref{eq:deming}`,
  lines 908–934): `sampleSecondMoment`, `demingObjective`, `demingEstimate`.
- Section S3 (, `\eqref{eq:CAFapp}`, `\eqref{eq:CAFapp2}`, lines 937–1000):
  `cumulativeAF`, `movingWindowCAF`.

## Formalization Notes

- Section S3, Eq. `\eqref{eq:CAFapp2}` (line 973) prints the lower summation index as
  $\max\{t_0 - w + 1, t_0\}$ (which collapses to $t_0$ for all $w \ge 1$) instead of
  $\max\{t - w + 1, t_0\}$ (lines 976–980); see `movingWindowCAF_literal_typo_counterexample`.
-/

public section

namespace Papers.arxiv_2311_01053

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix Topology

/-! ### Augmented Dickey-Fuller and Engle-Granger Residual Equations -/

section UnitRootAndEngleGranger

/-- First-difference operator $\Delta y_t = y_t - y_{t-1}$ on a discrete-time series. -/
def firstDiff (y : ℕ → ℝ) (t : ℕ) : ℝ := y t - y (t - 1)
theorem firstDiff_def (y : ℕ → ℝ) (t : ℕ) : firstDiff y t = y t - y (t - 1) := by rfl

@[simp, grind =] theorem firstDiff_succ (y : ℕ → ℝ) (t : ℕ) :
    firstDiff y (t + 1) = y (t + 1) - y t := by simp [firstDiff_def]

/-- Residual $\epsilon_t = y_t - \left(a + y_{t-1} + \sum_{l=1}^L \beta_l \Delta y_{t-l}\right)$
of the Augmented Dickey-Fuller unit-root null model. -/
def adfNullResidual (y : ℕ → ℝ) (a : ℝ) (L : ℕ) (β : ℕ → ℝ) (t : ℕ) : ℝ :=
  y t - (a + y (t - 1) + ∑ l ∈ Finset.Icc 1 L, β l * firstDiff y (t - l))
theorem adfNullResidual_def (y : ℕ → ℝ) (a : ℝ) (L : ℕ) (β : ℕ → ℝ) (t : ℕ) :
    adfNullResidual y a L β t =
      y t - (a + y (t - 1) + ∑ l ∈ Finset.Icc 1 L, β l * firstDiff y (t - l)) := by rfl

/-- Zero-lag convention $L = 0$ for `adfNullResidual`. -/
@[simp] theorem adfNullResidual_zero_lags (y : ℕ → ℝ) (a : ℝ) (β : ℕ → ℝ) (t : ℕ) :
    adfNullResidual y a 0 β t = y t - (a + y (t - 1)) := by simp [adfNullResidual_def]

/-- Residual $\epsilon_t = y_t - \left(b + c t + \phi y_{t-1} +
\sum_{l=1}^L \beta_l \Delta y_{t-l}\right)$ of the Augmented Dickey-Fuller alternative model. -/
def adfAltResidual (y : ℕ → ℝ) (b c φ : ℝ) (L : ℕ) (β : ℕ → ℝ) (t : ℕ) : ℝ :=
  y t - (b + c * (t : ℝ) + φ * y (t - 1) + ∑ l ∈ Finset.Icc 1 L, β l * firstDiff y (t - l))
theorem adfAltResidual_def (y : ℕ → ℝ) (b c φ : ℝ) (L : ℕ) (β : ℕ → ℝ) (t : ℕ) :
    adfAltResidual y b c φ L β t = y t - (b + c * (t : ℝ) + φ * y (t - 1) +
      ∑ l ∈ Finset.Icc 1 L, β l * firstDiff y (t - l)) := by rfl

/-- Zero-lag convention $L = 0$ for `adfAltResidual`. -/
@[simp] theorem adfAltResidual_zero_lags (y : ℕ → ℝ) (b c φ : ℝ) (β : ℕ → ℝ) (t : ℕ) :
    adfAltResidual y b c φ 0 β t = y t - (b + c * (t : ℝ) + φ * y (t - 1)) := by
  simp [adfAltResidual_def]

/-- Unit-root boundary specialization ($\phi = 1, c = 0, b = a$) of `adfAltResidual`. -/
@[simp] theorem adfAltResidual_unit_root (y : ℕ → ℝ) (a : ℝ) (L : ℕ) (β : ℕ → ℝ) (t : ℕ) :
    adfAltResidual y a 0 1 L β t = adfNullResidual y a L β t := by
  simp [adfAltResidual_def, adfNullResidual_def]

/-- Pure autoregressive (AR) ADF null specialization ($a = 0$) in first differences. -/
theorem adfNullResidual_ar (y : ℕ → ℝ) (L : ℕ) (β : ℕ → ℝ) (t : ℕ) :
    adfNullResidual y 0 L β t =
      firstDiff y t - ∑ l ∈ Finset.Icc 1 L, β l * firstDiff y (t - l) := by
  rw [adfNullResidual_def, firstDiff_def]; ring

/-- Pure autoregressive (AR) ADF alternative specialization ($b = c = 0$). -/
theorem adfAltResidual_ar (y : ℕ → ℝ) (φ : ℝ) (L : ℕ) (β : ℕ → ℝ) (t : ℕ) :
    adfAltResidual y 0 0 φ L β t =
      y t - (φ * y (t - 1) + ∑ l ∈ Finset.Icc 1 L, β l * firstDiff y (t - l)) := by
  rw [adfAltResidual_def]; ring

/-- Autoregressive-with-drift (ARD) ADF alternative specialization ($c = 0$, $|\phi| < 1$):
centering around $\mu = b / (1 - \phi)$ eliminates the intercept $b$. -/
theorem adfAltResidual_ard_centered (y : ℕ → ℝ) (b : ℝ) {φ : ℝ} (hφ : |φ| < 1)
    (L : ℕ) (β : ℕ → ℝ) (t : ℕ) :
    let μ := b / (1 - φ)
    adfAltResidual y b 0 φ L β t =
      (y t - μ) - φ * (y (t - 1) - μ) - ∑ l ∈ Finset.Icc 1 L, β l * firstDiff y (t - l) := by
  intro μ; have h1φ : 1 - φ ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_of_abs_lt hφ))
  rw [adfAltResidual_def]; dsimp only [μ]; field_simp [h1φ]; ring

/-- Trend-stationary (TS) ADF alternative specialization ($|\phi| < 1$, $1 \le t$): centering
around $\gamma_0 + \gamma_1 t$ with $\gamma_1 = c / (1 - \phi)$ and
$\gamma_0 = (b - \phi \gamma_1) / (1 - \phi)$ eliminates $b + c t$. -/
theorem adfAltResidual_ts_centered (y : ℕ → ℝ) (b c : ℝ) {φ : ℝ} (hφ : |φ| < 1)
    (L : ℕ) (β : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    let γ₁ := c / (1 - φ); let γ₀ := (b - φ * γ₁) / (1 - φ)
    adfAltResidual y b c φ L β t =
      (y t - (γ₀ + γ₁ * (t : ℝ))) - φ * (y (t - 1) - (γ₀ + γ₁ * ((t - 1 : ℕ) : ℝ))) -
        ∑ l ∈ Finset.Icc 1 L, β l * firstDiff y (t - l) := by
  intro γ₁ γ₀; have h1φ : 1 - φ ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_of_abs_lt hφ))
  rw [adfAltResidual_def, Nat.cast_sub ht, Nat.cast_one]
  dsimp only [γ₀, γ₁]; field_simp [h1φ]; ring

/-- Engle-Granger first-step least-squares residual $\hat{u}_t = G_t - \hat{\alpha}_2 E_t$. -/
noncomputable def engleGrangerResidual (G E : ℕ → ℝ) (T t : ℕ) : ℝ :=
  regressionResidual G E (regressionEstimator G E T) t
theorem engleGrangerResidual_def (G E : ℕ → ℝ) (T t : ℕ) :
    engleGrangerResidual G E T t = regressionResidual G E (regressionEstimator G E T) t := by rfl

/-- Pointwise residual approximation identity $|\hat{u}_t - u_t| = |\hat{\alpha}_2 - \alpha| |E_t|$
under $G_t = \alpha E_t + u_t$. -/
theorem abs_engleGrangerResidual_sub_eq {G E u : ℕ → ℝ} {α : ℝ} {T t : ℕ}
    (hG : G t = α * E t + u t) :
    |engleGrangerResidual G E T t - u t| = |regressionEstimator G E T - α| * |E t| := by
  rw [engleGrangerResidual_def, regressionResidual_def, hG,
    show α * E t + u t - regressionEstimator G E T * E t - u t =
      -(regressionEstimator G E T - α) * E t by ring, abs_mul, abs_neg]

/-- Uniform sample-maximum residual bound
$\max_{1 \le t \le T} |\hat{u}_t - u_t| \le |\hat{\alpha}_2 - \alpha| \max_{1 \le t \le T} |E_t|$
whenever $G_t = \alpha E_t + u_t$ on $\{1, \dots, T\}$. -/
theorem abs_engleGrangerResidual_sub_le {G E u : ℕ → ℝ} {α : ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hG : ∀ t ∈ Finset.Icc 1 T, G t = α * E t + u t) :
    (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT)
        (fun t ↦ |engleGrangerResidual G E T t - u t|) ≤
      |regressionEstimator G E T - α| *
        (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) (fun t ↦ |E t|) := by
  refine Finset.sup'_le _ _ fun t ht ↦ ?_
  rw [abs_engleGrangerResidual_sub_eq (hG t ht)]
  exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun s ↦ |E s|) ht) (abs_nonneg _)

end UnitRootAndEngleGranger

/-! ### Emissions Drift Estimator and Innovation Residuals -/

section EmissionsDriftEstimator

/-- Sample-mean estimator $\hat{b} = \frac{1}{T - 1} \sum_{t=2}^T (E_t - E_{t-1})$ of emissions
drift over $t = 2, \dots, T$. -/
noncomputable def driftEstimator (E : ℕ → ℝ) (T : ℕ) : ℝ :=
  ((T - 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 2 T, (E t - E (t - 1))
theorem driftEstimator_def (E : ℕ → ℝ) (T : ℕ) :
    driftEstimator E T = ((T - 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 2 T, (E t - E (t - 1)) := by rfl

/-- Estimated emissions innovation $\hat{\xi}_t = (E_t - E_{t-1}) - \hat{b}$. -/
noncomputable def estimatedDriftShock (E : ℕ → ℝ) (T t : ℕ) : ℝ :=
  (E t - E (t - 1)) - driftEstimator E T
theorem estimatedDriftShock_def (E : ℕ → ℝ) (T t : ℕ) :
    estimatedDriftShock E T t = (E t - E (t - 1)) - driftEstimator E T := by rfl

private lemma sum_Icc_two_sub_pred (E : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 2 T, (E t - E (t - 1)) = E T - E 1 := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    have hset : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring

/-- Telescoping reduction $\hat{b} = (E_T - E_1) / (T - 1)$ for $2 \le T$. -/
theorem driftEstimator_eq_sub_div (E : ℕ → ℝ) {T : ℕ} (hT : 2 ≤ T) :
    driftEstimator E T = (E T - E 1) / ((T : ℝ) - 1) := by
  rw [driftEstimator_def, sum_Icc_two_sub_pred E (by omega), Nat.cast_sub (by omega), Nat.cast_one,
    div_eq_inv_mul]

/-- Zero sample sum $\sum_{t=2}^T \hat{\xi}_t = 0$ of `estimatedDriftShock`. -/
@[simp] theorem sum_estimatedDriftShock_eq_zero (E : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 2 T, estimatedDriftShock E T t = 0 := by
  by_cases hT : 2 ≤ T
  · have hcard : (Finset.Icc 2 T).card = T - 1 := by rw [Nat.card_Icc]; omega
    have hne : ((T - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [estimatedDriftShock_def, Finset.sum_sub_distrib, Finset.sum_const, hcard,
      nsmul_eq_mul, driftEstimator_def, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, sub_self]
  · have hempty : Finset.Icc 2 T = ∅ := by
      ext t; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    simp [hempty]

/-- Exact centering identity $\hat{b}(\omega) - b = \frac{1}{T - 1} \sum_{t=2}^T \xi_t(\omega)$ for
`driftEmissionLevel z₀ b ξ` when $2 \le T$. -/
theorem driftEstimator_driftEmissionLevel_sub {Ω : Type*} (z₀ b : ℝ) (ξ : ℕ → Ω → ℝ)
    {T : ℕ} (hT : 2 ≤ T) (ω : Ω) :
    driftEstimator (fun t ↦ driftEmissionLevel z₀ b ξ t ω) T - b =
      ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T, ξ t ω := by
  rw [driftEstimator_def, Nat.cast_sub (by omega), Nat.cast_one]
  have hinc : ∀ t ∈ Finset.Icc 2 T,
      driftEmissionLevel z₀ b ξ t ω - driftEmissionLevel z₀ b ξ (t - 1) ω = b + ξ t ω := by
    intro t ht; have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
    conv_lhs => rw [show t = (t - 1) + 1 by omega]
    simp only [Nat.add_sub_cancel, driftEmissionLevel_succ_sub]
    rw [show (t - 1) + 1 = t by omega]
  have hcard : ((Finset.Icc 2 T).card : ℝ) = (T : ℝ) - 1 := by
    rw [Nat.card_Icc, show T + 1 - 2 = T - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
  have hne : (T : ℝ) - 1 ≠ 0 := by
    linarith [show (1 : ℝ) < (T : ℝ) by exact_mod_cast (show 1 < T by omega)]
  rw [Finset.sum_congr rfl hinc, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
    mul_add, inv_mul_cancel_left₀ hne, add_sub_cancel_left]

private lemma integrable_and_integral_sum_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P)
    (h0 : ∀ i ∈ s, ∫ ω, f i ω ∂P = 0) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧ ∫ ω, (∑ i ∈ s, f i ω) ∂P = 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    obtain ⟨hint, hsum⟩ := ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
      (fun i hi ↦ h0 i (Finset.mem_cons_of_mem hi))
    have hfn : (fun ω ↦ ∑ i ∈ Finset.cons a s ha, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω :=
      funext fun _ ↦ Finset.sum_cons ha
    have ha_int := hf a (Finset.mem_cons_self a s)
    refine ⟨hfn ▸ ha_int.add hint, ?_⟩
    rw [hfn, integral_add ha_int hint, h0 a (Finset.mem_cons_self a s), hsum, add_zero]

/-- Exact finite-sample unbiasedness $\mathbb{E}[\hat{b}] = b$ under mean-zero shocks
($2 \le T$). -/
theorem integral_driftEstimator_driftEmissionLevel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {z₀ b : ℝ} {ξ : ℕ → Ω → ℝ} {T : ℕ} (hT : 2 ≤ T)
    (hξ_int : ∀ t ∈ Finset.Icc 2 T, Integrable (ξ t) P)
    (hξ_mean : ∀ t ∈ Finset.Icc 2 T, ∫ ω, ξ t ω ∂P = 0) :
    ∫ ω, driftEstimator (fun t ↦ driftEmissionLevel z₀ b ξ t ω) T ∂P = b := by
  obtain ⟨hsum_int, hsum_zero⟩ :=
    integrable_and_integral_sum_eq_zero (Finset.Icc 2 T) hξ_int hξ_mean
  have hdecomp : (fun ω ↦ driftEstimator (fun t ↦ driftEmissionLevel z₀ b ξ t ω) T) =
      fun ω ↦ b + ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T, ξ t ω :=
    funext fun ω ↦ by linarith [driftEstimator_driftEmissionLevel_sub z₀ b ξ hT ω]
  rw [hdecomp, integral_add (integrable_const b) (hsum_int.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul, hsum_zero, mul_zero, add_zero]

/-- Exact finite-sample variance $\mathrm{Var}(\hat{b}) = \sigma_\xi^2 / (T - 1)$ under independent
homoskedastic shocks ($2 \le T$). -/
theorem variance_driftEstimator_driftEmissionLevel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {z₀ b σSq : ℝ} {ξ : ℕ → Ω → ℝ} {T : ℕ} (hT : 2 ≤ T)
    (hξ_indep : iIndepFun ξ P) (hξ_L2 : ∀ t ∈ Finset.Icc 2 T, MemLp (ξ t) 2 P)
    (hξ_var : ∀ t ∈ Finset.Icc 2 T, Var[ξ t; P] = σSq) :
    Var[fun ω ↦ driftEstimator (fun t ↦ driftEmissionLevel z₀ b ξ t ω) T; P] =
      σSq / ((T : ℝ) - 1) := by
  have hdecomp : (fun ω ↦ driftEstimator (fun t ↦ driftEmissionLevel z₀ b ξ t ω) T) =
      fun ω ↦ b + ∑ t ∈ Finset.Icc 2 T, ((T : ℝ) - 1)⁻¹ * ξ t ω := by
    ext ω; have hsub := driftEstimator_driftEmissionLevel_sub z₀ b ξ hT ω
    rw [Finset.mul_sum] at hsub; linarith
  rw [hdecomp, variance_const_add (Finset.aestronglyMeasurable_fun_sum _ fun t ht ↦
      (hξ_L2 t ht).aestronglyMeasurable.const_mul _) b, ← Finset.sum_fn,
    IndepFun.variance_sum (fun t ht ↦ (hξ_L2 t ht).const_mul _)
      (fun i _ j _ hij ↦ (hξ_indep.indepFun hij).comp
        (continuous_const_mul _).measurable (continuous_const_mul _).measurable)]
  have hterm : ∀ t ∈ Finset.Icc 2 T,
      Var[fun ω ↦ ((T : ℝ) - 1)⁻¹ * ξ t ω; P] = (((T : ℝ) - 1)⁻¹) ^ 2 * σSq :=
    fun t ht ↦ by rw [variance_const_mul, hξ_var t ht]
  have hcard : ((Finset.Icc 2 T).card : ℝ) = (T : ℝ) - 1 := by
    rw [Nat.card_Icc, show T + 1 - 2 = T - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
  have hne : (T : ℝ) - 1 ≠ 0 := by
    linarith [show (1 : ℝ) < (T : ℝ) by exact_mod_cast (show 1 < T by omega)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard]; field_simp [hne]

/-- Mean-square variance decay $\mathrm{Var}(\hat{b}) \to 0$ as $T \to \infty$ under independent
homoskedastic shocks. -/
theorem tendsto_variance_driftEstimator_atTop {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {z₀ b σSq : ℝ} {ξ : ℕ → Ω → ℝ}
    (hξ_indep : iIndepFun ξ P) (hξ_L2 : ∀ t, 2 ≤ t → MemLp (ξ t) 2 P)
    (hξ_var : ∀ t, 2 ≤ t → Var[ξ t; P] = σSq) :
    Tendsto (fun T : ℕ ↦ Var[fun ω ↦ driftEstimator (fun t ↦ driftEmissionLevel z₀ b ξ t ω) T; P])
      atTop (𝓝 0) := by
  have hev : (fun T : ℕ ↦
      Var[fun ω ↦ driftEstimator (fun t ↦ driftEmissionLevel z₀ b ξ t ω) T; P]) =ᶠ[atTop]
      fun T : ℕ ↦ σSq / ((T : ℝ) - 1) := by
    filter_upwards [eventually_ge_atTop 2] with T hT
    exact variance_driftEstimator_driftEmissionLevel hT hξ_indep
      (fun t ht ↦ hξ_L2 t (Finset.mem_Icc.mp ht).1) (fun t ht ↦ hξ_var t (Finset.mem_Icc.mp ht).1)
  rw [tendsto_congr' hev]
  have hsub : Tendsto (fun T : ℕ ↦ (T : ℝ) - 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsub)

end EmissionsDriftEstimator

/-! ### Deming Measurement-Error Regression -/

section DemingRegression

/-- Uncentered sample second moment $M_{XY} = \frac{1}{T} \sum_{t=1}^T X_t Y_t$. -/
noncomputable def sampleSecondMoment (X Y : ℕ → ℝ) (T : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, X t * Y t
theorem sampleSecondMoment_def (X Y : ℕ → ℝ) (T : ℕ) :
    sampleSecondMoment X Y T = (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, X t * Y t := by rfl

/-- Symmetry $M_{XY} = M_{YX}$ of `sampleSecondMoment`. -/
theorem sampleSecondMoment_comm (X Y : ℕ → ℝ) (T : ℕ) :
    sampleSecondMoment X Y T = sampleSecondMoment Y X T := by
  simp only [sampleSecondMoment_def]
  exact congr_arg _ (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- Nonnegativity of the diagonal sample second moment $M_{XX} \ge 0$. -/
@[simp] theorem sampleSecondMoment_self_nonneg (X : ℕ → ℝ) (T : ℕ) :
    0 ≤ sampleSecondMoment X X T :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun t _ ↦ mul_self_nonneg (X t))

/-- Deming total-least-squares objective $\sum_{t=1}^T \frac{(G_t - a E_t)^2}{a^2 + \delta}$ with
measurement-error variance ratio $\delta = \sigma_{G,1}^2 / \sigma_{E,1}^2$. -/
noncomputable def demingObjective (G E : ℕ → ℝ) (δ : ℝ) (T : ℕ) (a : ℝ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, (G t - a * E t) ^ 2 / (a ^ 2 + δ)
theorem demingObjective_def (G E : ℕ → ℝ) (δ : ℝ) (T : ℕ) (a : ℝ) :
    demingObjective G E δ T a = ∑ t ∈ Finset.Icc 1 T, (G t - a * E t) ^ 2 / (a ^ 2 + δ) := by rfl

/-- Deming measurement-error regression estimator
$\hat{\alpha}_{\mathrm{deming}} =
\frac{M_{GG} - \delta M_{EE} + \sqrt{(M_{GG} - \delta M_{EE})^2 + 4 \delta M_{EG}^2}}{2 M_{EG}}$. -/
noncomputable def demingEstimate (G E : ℕ → ℝ) (δ : ℝ) (T : ℕ) : ℝ :=
  let mGG := sampleSecondMoment G G T; let mEE := sampleSecondMoment E E T
  let mEG := sampleSecondMoment E G T
  (mGG - δ * mEE + √((mGG - δ * mEE) ^ 2 + 4 * δ * mEG ^ 2)) / (2 * mEG)
theorem demingEstimate_def (G E : ℕ → ℝ) (δ : ℝ) (T : ℕ) :
    demingEstimate G E δ T = (sampleSecondMoment G G T - δ * sampleSecondMoment E E T +
      √((sampleSecondMoment G G T - δ * sampleSecondMoment E E T) ^ 2 +
        4 * δ * (sampleSecondMoment E G T) ^ 2)) / (2 * sampleSecondMoment E G T) := by rfl

/-- Normal quadratic equation
$\hat{\alpha}_{\mathrm{deming}}^2 M_{EG} - \hat{\alpha}_{\mathrm{deming}} (M_{GG} - \delta M_{EE})
- \delta M_{EG} = 0$ satisfied by `demingEstimate` whenever $0 \le \delta$ and $M_{EG} \neq 0$. -/
theorem demingEstimate_quadratic_eq {G E : ℕ → ℝ} {δ : ℝ} {T : ℕ}
    (hδ : 0 ≤ δ) (hmEG : sampleSecondMoment E G T ≠ 0) :
    let α := demingEstimate G E δ T
    α ^ 2 * sampleSecondMoment E G T -
      α * (sampleSecondMoment G G T - δ * sampleSecondMoment E E T) -
      δ * sampleSecondMoment E G T = 0 := by
  set mGG := sampleSecondMoment G G T; set mEE := sampleSecondMoment E E T
  set mEG := sampleSecondMoment E G T; set d := mGG - δ * mEE
  set r := √(d ^ 2 + 4 * δ * mEG ^ 2)
  have hr_sq : r ^ 2 = d ^ 2 + 4 * δ * mEG ^ 2 := Real.sq_sqrt (by positivity)
  have h2mEG : 2 * mEG ≠ 0 := mul_ne_zero two_ne_zero hmEG
  change ((d + r) / (2 * mEG)) ^ 2 * mEG - ((d + r) / (2 * mEG)) * d - δ * mEG = 0
  have hnum : (d + r) ^ 2 - 2 * d * (d + r) - 4 * δ * mEG ^ 2 = 0 := by linear_combination hr_sq
  field_simp [h2mEG]; linarith [hnum]

/-- Strict positivity of `demingEstimate` whenever $0 < \delta$ and $0 < M_{EG}$. -/
theorem demingEstimate_pos_of_pos {G E : ℕ → ℝ} {δ : ℝ} {T : ℕ}
    (hδ : 0 < δ) (hmEG : 0 < sampleSecondMoment E G T) : 0 < demingEstimate G E δ T := by
  rw [demingEstimate_def]; set d := sampleSecondMoment G G T - δ * sampleSecondMoment E E T
  have hlt : d ^ 2 < d ^ 2 + 4 * δ * (sampleSecondMoment E G T) ^ 2 := by
    linarith [show 0 < 4 * δ * (sampleSecondMoment E G T) ^ 2 by positivity]
  have habs_lt : |d| < √(d ^ 2 + 4 * δ * (sampleSecondMoment E G T) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg d) hlt
  exact div_pos (by linarith [neg_abs_le d]) (by positivity)

/-- Global minimization of `demingObjective` over `ℝ` by `demingEstimate` when $0 < \delta$,
$0 < M_{EG}$, and $0 < T$. -/
theorem isMinOn_demingObjective {G E : ℕ → ℝ} {δ : ℝ} {T : ℕ}
    (hδ : 0 < δ) (hmEG : 0 < sampleSecondMoment E G T) (hT : 0 < T) :
    IsMinOn (demingObjective G E δ T) Set.univ (demingEstimate G E δ T) := by
  dsimp only [IsMinOn, IsMinFilter, Filter.eventually_principal]; intro a _
  set mGG := sampleSecondMoment G G T; set mEE := sampleSecondMoment E E T
  set mEG := sampleSecondMoment E G T; set α := demingEstimate G E δ T
  have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  have hobj_eq : ∀ x : ℝ, demingObjective G E δ T x =
      (T : ℝ) * (mGG - 2 * x * mEG + x ^ 2 * mEE) / (x ^ 2 + δ) := by
    intro x; rw [demingObjective_def, ← Finset.sum_div]; congr 1
    have hsum_sq : ∑ t ∈ Finset.Icc 1 T, (G t - x * E t) ^ 2 =
        (∑ t ∈ Finset.Icc 1 T, G t * G t) - 2 * x * (∑ t ∈ Finset.Icc 1 T, E t * G t) +
          x ^ 2 * ∑ t ∈ Finset.Icc 1 T, E t * E t := by
      simp_rw [show ∀ t : ℕ, (G t - x * E t) ^ 2 =
        G t * G t - 2 * x * (E t * G t) + x ^ 2 * (E t * E t) from fun _ ↦ by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hmGG_eq : ∑ t ∈ Finset.Icc 1 T, G t * G t = (T : ℝ) * mGG := by
      rw [show mGG = _ from sampleSecondMoment_def G G T]; field_simp [hT_ne]
    have hmEG_eq : ∑ t ∈ Finset.Icc 1 T, E t * G t = (T : ℝ) * mEG := by
      rw [show mEG = _ from sampleSecondMoment_def E G T]; field_simp [hT_ne]
    have hmEE_eq : ∑ t ∈ Finset.Icc 1 T, E t * E t = (T : ℝ) * mEE := by
      rw [show mEE = _ from sampleSecondMoment_def E E T]; field_simp [hT_ne]
    rw [hsum_sq, hmGG_eq, hmEG_eq, hmEE_eq]; ring
  change demingObjective G E δ T α ≤ demingObjective G E δ T a
  rw [hobj_eq α, hobj_eq a, div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg]
  have hquad : α ^ 2 * mEG - α * (mGG - δ * mEE) - δ * mEG = 0 :=
    demingEstimate_quadratic_eq hδ.le hmEG.ne'
  have hscaled : α * ((T : ℝ) * (mGG - 2 * a * mEG + a ^ 2 * mEE) * (α ^ 2 + δ) -
      (T : ℝ) * (mGG - 2 * α * mEG + α ^ 2 * mEE) * (a ^ 2 + δ)) =
      (T : ℝ) * mEG * (α ^ 2 + δ) * (a - α) ^ 2 := by
    linear_combination (T : ℝ) * (a ^ 2 - α ^ 2) * hquad
  exact nonneg_of_mul_nonneg_right (by rw [hscaled]; positivity) (demingEstimate_pos_of_pos hδ hmEG)

private lemma regressionEstimator_eq_div_sampleSecondMoment (G E : ℕ → ℝ) (T : ℕ) :
    regressionEstimator G E T = sampleSecondMoment E G T / sampleSecondMoment E E T := by
  rw [regressionEstimator_def, sampleSecondMoment_def, sampleSecondMoment_def]
  by_cases hT : T = 0
  · subst hT; simp
  · have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT; simp only [sq]; field_simp [hT_ne]

/-- As $\delta \to \infty$ (vanishing measurement error in $E_t$), `demingEstimate G E δ T`
converges to `regressionEstimator G E T`. -/
theorem tendsto_demingEstimate_atTop {G E : ℕ → ℝ} {T : ℕ}
    (hmEE : 0 < sampleSecondMoment E E T) (hmEG : sampleSecondMoment E G T ≠ 0) :
    Tendsto (fun δ : ℝ ↦ demingEstimate G E δ T) atTop (𝓝 (regressionEstimator G E T)) := by
  set mGG := sampleSecondMoment G G T; set mEE := sampleSecondMoment E E T
  set mEG := sampleSecondMoment E G T; rw [regressionEstimator_eq_div_sampleSecondMoment]
  let g : ℝ → ℝ := fun δ ↦
    2 * mEG / (√((mGG * δ⁻¹ - mEE) ^ 2 + 4 * mEG ^ 2 * δ⁻¹) + (mEE - mGG * δ⁻¹))
  have hev : (fun δ : ℝ ↦ demingEstimate G E δ T) =ᶠ[atTop] g := by
    filter_upwards [eventually_gt_atTop (max 0 (mGG / mEE))] with δ hδ
    have hδ_pos : 0 < δ := (le_max_left 0 _).trans_lt hδ
    have hpos_diff : 0 < δ * mEE - mGG :=
      sub_pos.mpr ((div_lt_iff₀ hmEE).mp ((le_max_right 0 _).trans_lt hδ))
    have hrad_nonneg : 0 ≤ (mGG - δ * mEE) ^ 2 + 4 * δ * mEG ^ 2 := by positivity
    have hrad_gt : δ * mEE - mGG < √((mGG - δ * mEE) ^ 2 + 4 * δ * mEG ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by linarith [show 0 < 4 * δ * mEG ^ 2 by positivity])
    have hden_pos : 0 < √((mGG - δ * mEE) ^ 2 + 4 * δ * mEG ^ 2) + (δ * mEE - mGG) := by linarith
    have hsqrt_scale : √((mGG - δ * mEE) ^ 2 + 4 * δ * mEG ^ 2) =
        δ * √((mGG * δ⁻¹ - mEE) ^ 2 + 4 * mEG ^ 2 * δ⁻¹) := by
      rw [show (mGG - δ * mEE) ^ 2 + 4 * δ * mEG ^ 2 =
        δ ^ 2 * ((mGG * δ⁻¹ - mEE) ^ 2 + 4 * mEG ^ 2 * δ⁻¹) by field_simp [hδ_pos.ne'],
        Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ_pos.le]
    have hrat : demingEstimate G E δ T =
        2 * δ * mEG / (√((mGG - δ * mEE) ^ 2 + 4 * δ * mEG ^ 2) + (δ * mEE - mGG)) := by
      rw [demingEstimate_def]
      change (mGG - δ * mEE + √((mGG - δ * mEE) ^ 2 + 4 * δ * mEG ^ 2)) / (2 * mEG) = _
      rw [div_eq_div_iff (mul_ne_zero two_ne_zero hmEG) hden_pos.ne']
      linear_combination Real.sq_sqrt hrad_nonneg
    rw [hrat, hsqrt_scale]; dsimp only [g]; field_simp [hδ_pos.ne']
  rw [tendsto_congr' hev]
  have hinv : Tendsto (fun δ : ℝ ↦ δ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hinside : Tendsto (fun δ : ℝ ↦ (mGG * δ⁻¹ - mEE) ^ 2 + 4 * mEG ^ 2 * δ⁻¹)
      atTop (𝓝 (mEE ^ 2)) := by
    have h1 : Tendsto (fun δ : ℝ ↦ (mGG * δ⁻¹ - mEE) ^ 2) atTop (𝓝 ((mGG * 0 - mEE) ^ 2)) :=
      ((tendsto_const_nhds.mul hinv).sub tendsto_const_nhds).pow 2
    have h2 : Tendsto (fun δ : ℝ ↦ 4 * mEG ^ 2 * δ⁻¹) atTop (𝓝 (4 * mEG ^ 2 * 0)) :=
      tendsto_const_nhds.mul hinv
    simpa using h1.add h2
  have hsqrt_lim : Tendsto (fun δ : ℝ ↦ √((mGG * δ⁻¹ - mEE) ^ 2 + 4 * mEG ^ 2 * δ⁻¹))
      atTop (𝓝 mEE) := by simpa [Real.sqrt_sq hmEE.le] using hinside.sqrt
  have hdiff_lim : Tendsto (fun δ : ℝ ↦ mEE - mGG * δ⁻¹) atTop (𝓝 mEE) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
  have hden_lim : Tendsto
      (fun δ : ℝ ↦ √((mGG * δ⁻¹ - mEE) ^ 2 + 4 * mEG ^ 2 * δ⁻¹) + (mEE - mGG * δ⁻¹))
      atTop (𝓝 (2 * mEE)) := by simpa [two_mul] using hsqrt_lim.add hdiff_lim
  have hquot : Tendsto g atTop (𝓝 (2 * mEG / (2 * mEE))) :=
    tendsto_const_nhds.div hden_lim (mul_ne_zero two_ne_zero hmEE.ne')
  rwa [mul_div_mul_left mEG mEE two_ne_zero] at hquot

/-- As $\delta \to 0^+$ (vanishing measurement error in $G_t$), `demingEstimate G E δ T` converges
to the reciprocal reverse-regression slope $M_{GG} / M_{EG} = (\hat{\alpha}_2(E, G))^{-1}$. -/
theorem tendsto_demingEstimate_nhdsGT_zero {G E : ℕ → ℝ} {T : ℕ}
    (hmGG : 0 < sampleSecondMoment G G T) (hmEG : sampleSecondMoment E G T ≠ 0) :
    Tendsto (fun δ : ℝ ↦ demingEstimate G E δ T) (𝓝[>] 0)
      (𝓝 ((regressionEstimator E G T)⁻¹)) := by
  set mGG := sampleSecondMoment G G T; set mEE := sampleSecondMoment E E T
  set mEG := sampleSecondMoment E G T
  rw [regressionEstimator_eq_div_sampleSecondMoment, sampleSecondMoment_comm G E T, inv_div]
  have hnum : Tendsto (fun δ : ℝ ↦ mGG - δ * mEE + √((mGG - δ * mEE) ^ 2 + 4 * δ * mEG ^ 2))
      (𝓝 0) (𝓝 (2 * mGG)) := by
    have hc : Continuous
        (fun δ : ℝ ↦ mGG - δ * mEE + √((mGG - δ * mEE) ^ 2 + 4 * δ * mEG ^ 2)) := by fun_prop
    convert hc.tendsto 0 using 2
    simp only [mul_zero, zero_mul, sub_zero, add_zero, Real.sqrt_sq hmGG.le, two_mul]
  have hquot : Tendsto (fun δ : ℝ ↦ demingEstimate G E δ T) (𝓝 0) (𝓝 (2 * mGG / (2 * mEG))) := by
    simp only [demingEstimate_def]
    exact hnum.div tendsto_const_nhds (mul_ne_zero two_ne_zero hmEG)
  rw [mul_div_mul_left mGG mEG two_ne_zero] at hquot
  exact tendsto_nhdsWithin_of_tendsto_nhds hquot

end DemingRegression

/-! ### Cumulative Airborne Fraction and Moving-Window CAF -/

section CumulativeAirborneFraction

/-- Full-sample cumulative airborne fraction
$\mathrm{CAF}_{t_0, t} = \left(\sum_{j=t_0}^t G_j\right) / \left(\sum_{j=t_0}^t E_j\right)$. -/
noncomputable def cumulativeAF (G E : ℕ → ℝ) (t₀ t : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc t₀ t, G j) / (∑ j ∈ Finset.Icc t₀ t, E j)
theorem cumulativeAF_def (G E : ℕ → ℝ) (t₀ t : ℕ) :
    cumulativeAF G E t₀ t = (∑ j ∈ Finset.Icc t₀ t, G j) / (∑ j ∈ Finset.Icc t₀ t, E j) := by rfl

/-- Exact recovery of a constant airborne fraction $\alpha$ by `cumulativeAF` whenever
$G_j = \alpha E_j$ on $\{t_0, \dots, t\}$ and $\sum_{j=t_0}^t E_j \neq 0$. -/
theorem cumulativeAF_const_af {G E : ℕ → ℝ} {α : ℝ} {t₀ t : ℕ}
    (hG : ∀ j ∈ Finset.Icc t₀ t, G j = α * E j) (hE : ∑ j ∈ Finset.Icc t₀ t, E j ≠ 0) :
    cumulativeAF G E t₀ t = α := by
  rw [cumulativeAF_def, Finset.sum_congr rfl fun j hj ↦ hG j hj, ← Finset.mul_sum,
    mul_div_cancel_right₀ α hE]

/-- Moving-window cumulative airborne fraction
$\mathrm{CAF}_{t_0, t}(w) = \mathrm{CAF}_{\max\{t - w + 1, t_0\}, t}$. -/
noncomputable def movingWindowCAF (G E : ℕ → ℝ) (t₀ t w : ℕ) : ℝ :=
  cumulativeAF G E (max (t + 1 - w) t₀) t
theorem movingWindowCAF_def (G E : ℕ → ℝ) (t₀ t w : ℕ) :
    movingWindowCAF G E t₀ t w = cumulativeAF G E (max (t + 1 - w) t₀) t := by rfl

/-- For window length $w = 1$ and $t_0 \le t$, `movingWindowCAF` reduces to $G_t / E_t$. -/
@[simp] theorem movingWindowCAF_one (G E : ℕ → ℝ) {t₀ t : ℕ} (ht : t₀ ≤ t) :
    movingWindowCAF G E t₀ t 1 = G t / E t := by
  rw [movingWindowCAF_def, cumulativeAF_def, show max (t + 1 - 1) t₀ = t by omega]; simp

/-- When $t_0 \le t$ and $t - t_0 + 1 \le w$, `movingWindowCAF` coincides with `cumulativeAF`. -/
theorem movingWindowCAF_of_le (G E : ℕ → ℝ) {t₀ t w : ℕ} (ht : t₀ ≤ t) (hw : t + 1 - t₀ ≤ w) :
    movingWindowCAF G E t₀ t w = cumulativeAF G E t₀ t := by
  rw [movingWindowCAF_def, show max (t + 1 - w) t₀ = t₀ by omega]

/-- Window cardinality $\min(w, t - t_0 + 1)$ of `movingWindowCAF` for $t_0 \le t$ and $1 \le w$. -/
theorem card_movingWindowCAF_support {t₀ t w : ℕ} (ht : t₀ ≤ t) (hw : 1 ≤ w) :
    (Finset.Icc (max (t + 1 - w) t₀) t).card = min w (t + 1 - t₀) := by rw [Nat.card_Icc]; omega

/-- Explicit counterexample showing that the literal lower index $\max\{t_0 - w + 1, t_0\}$ fails
to recover the $w = 1$ yearly ratio $G_t / E_t$ at $t_0 = 2023, t = 2024$, whereas
`movingWindowCAF` equals $G_{2024} / E_{2024}$. -/
theorem movingWindowCAF_literal_typo_counterexample :
    let G : ℕ → ℝ := fun j ↦ if j = 2023 then 5 else if j = 2024 then 2 else 0
    let E : ℕ → ℝ := fun j ↦ if j = 2023 then 10 else if j = 2024 then 8 else 0
    cumulativeAF G E (max (2023 + 1 - 1) 2023) 2024 ≠ G 2024 / E 2024 ∧
      movingWindowCAF G E 2023 2024 1 = G 2024 / E 2024 := by
  intro G E; refine ⟨?_, movingWindowCAF_one G E (by omega)⟩
  rw [cumulativeAF_def, show max (2023 + 1 - 1) 2023 = 2023 by omega,
    show Finset.Icc 2023 2024 = {2023, 2024} by decide,
    Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; norm_num [G, E]

end CumulativeAirborneFraction

/-! ### Time-Varying AF and Kalman State-Space Reflection Dynamics -/

section KalmanStateSpace

/-- Instantaneous ratio-based time-varying airborne fraction estimator
$\hat{\alpha}_{1,t} = G_t / E_t$. -/
noncomputable def timeVaryingRatioEstimator (G E : ℕ → ℝ) (t : ℕ) : ℝ := G t / E t
theorem timeVaryingRatioEstimator_def (G E : ℕ → ℝ) (t : ℕ) :
    timeVaryingRatioEstimator G E t = G t / E t := by rfl

/-- Under $G_t = \alpha_t E_t + u_t$ with $E_t \neq 0$, `timeVaryingRatioEstimator` has additive
noise $u_t / E_t$. -/
theorem timeVaryingRatioEstimator_eq_add_div {G E α u : ℕ → ℝ} {t : ℕ}
    (hG : G t = α t * E t + u t) (hE : E t ≠ 0) :
    timeVaryingRatioEstimator G E t = α t + u t / E t := by
  rw [timeVaryingRatioEstimator_def, hG, add_div, mul_div_cancel_right₀ (α t) hE]

/-- First year $\tau = \inf \{ t : E_t < 0 \} \in \mathbb{N} \cup \{\infty\}$ at which emissions
turn strictly negative (`⊤` when $E_t \ge 0$ for all $t$). -/
noncomputable def firstNegativeEmissionTime (E : ℕ → ℝ) : ℕ∞ :=
  sInf {t : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = t ∧ E n < 0}
theorem firstNegativeEmissionTime_def (E : ℕ → ℝ) :
    firstNegativeEmissionTime E = sInf {t : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = t ∧ E n < 0} := by rfl

/-- Characterization of `firstNegativeEmissionTime E = ⊤` as never-negative emissions. -/
@[simp] theorem firstNegativeEmissionTime_eq_top_iff (E : ℕ → ℝ) :
    firstNegativeEmissionTime E = ⊤ ↔ ∀ n : ℕ, 0 ≤ E n := by
  rw [firstNegativeEmissionTime_def, sInf_eq_top]
  constructor
  · intro h n; by_contra! hn; exact ENat.natCast_ne_top n (h (n : ℕ∞) ⟨n, rfl, hn⟩)
  · rintro h t ⟨n, rfl, hn⟩; exact absurd hn (not_lt.mpr (h n))

/-- Characterization of `(k : ℕ∞) = firstNegativeEmissionTime E` as the exact first index $k$ with
$E_k < 0$ and $0 \le E_j$ for all $j < k$. -/
theorem natCast_eq_firstNegativeEmissionTime_iff (E : ℕ → ℝ) (k : ℕ) :
    ((k : ℕ) : ℕ∞) = firstNegativeEmissionTime E ↔ E k < 0 ∧ ∀ j < k, 0 ≤ E j := by
  constructor
  · intro hk; let S : Set ℕ := {n : ℕ | E n < 0}
    have hS_ne : S.Nonempty := by
      by_contra h_empty
      have h_all : ∀ n : ℕ, 0 ≤ E n := fun n ↦ by by_contra! hn; exact h_empty ⟨n, hn⟩
      exact ENat.natCast_ne_top k (hk.trans ((firstNegativeEmissionTime_eq_top_iff E).mpr h_all))
    have hm_mem : sInf S ∈ S := Nat.sInf_mem hS_ne
    have hm_eq : firstNegativeEmissionTime E = ((sInf S : ℕ) : ℕ∞) := by
      rw [firstNegativeEmissionTime_def]
      refine le_antisymm (sInf_le ⟨sInf S, rfl, hm_mem⟩) (le_sInf ?_)
      rintro t ⟨n, rfl, hn⟩; exact Nat.cast_le.mpr (Nat.sInf_le hn)
    have hks : k = sInf S := Nat.cast_injective (hk.trans hm_eq); subst hks
    refine ⟨hm_mem, fun j hj ↦ ?_⟩; by_contra! hj_lt; exact not_lt_of_ge (Nat.sInf_le hj_lt) hj
  · rintro ⟨hk_lt, hj_nonneg⟩; rw [firstNegativeEmissionTime_def]
    refine le_antisymm (le_sInf ?_) (sInf_le ⟨k, rfl, hk_lt⟩)
    rintro t ⟨n, rfl, hn_lt⟩
    rw [Nat.cast_le]; by_contra! hnk; exact absurd hn_lt (not_lt.mpr (hj_nonneg n hnk))

/-- State-space transition law for $\alpha_t$: $\alpha_{t+1} = \alpha_t + \eta_t$ for
$t + 1 \neq \tau$, and $\alpha_{t+1} = 1 - \alpha_t + \eta_t$ at $t + 1 = \tau$. -/
def kalmanStateTransition (E : ℕ → ℝ) (α η : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, α (t + 1) =
    (if ((t + 1 : ℕ) : ℕ∞) = firstNegativeEmissionTime E then 1 - α t else α t) + η t
theorem kalmanStateTransition_def (E : ℕ → ℝ) (α η : ℕ → ℝ) :
    kalmanStateTransition E α η = ∀ t : ℕ, α (t + 1) =
      (if ((t + 1 : ℕ) : ℕ∞) = firstNegativeEmissionTime E then 1 - α t else α t) + η t := by rfl

/-- Reflection across unity at the first negative-emission year $t + 1 = \tau$: whenever
$\alpha_t < 0$ and $0 \le \eta_t$ (including $\eta_t = 0$), $1 < \alpha_{t+1}$. -/
theorem kalmanStateTransition_gt_one_at_tau {E α η : ℕ → ℝ} {t : ℕ}
    (h : kalmanStateTransition E α η)
    (hτ : ((t + 1 : ℕ) : ℕ∞) = firstNegativeEmissionTime E) (hα : α t < 0) (hη : 0 ≤ η t) :
    1 < α (t + 1) := by
  have hstep := h t; simp only [hτ, ↓reduceIte] at hstep; linarith

/-- Scalar $1 \times 1$ state-transition Jacobian matrix $F_t$ equal to $-1$ at $t + 1 = \tau$ and
$+1$ otherwise. -/
noncomputable def kalmanTransitionMatrix (E : ℕ → ℝ) (t : ℕ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of ![![if ((t + 1 : ℕ) : ℕ∞) = firstNegativeEmissionTime E then (-1 : ℝ) else 1]]
theorem kalmanTransitionMatrix_def (E : ℕ → ℝ) (t : ℕ) :
    kalmanTransitionMatrix E t =
      Matrix.of ![![if ((t + 1 : ℕ) : ℕ∞) = firstNegativeEmissionTime E then (-1 : ℝ) else 1]] := by
  rfl

private lemma posSemidef_fin_one {p : ℝ} (hp : 0 ≤ p) :
    (Matrix.of ![![p]] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun x ↦ ?_⟩
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
    star_trivial]; nlinarith [sq_nonneg (x 0)]

private lemma posDef_fin_one {r : ℝ} (hr : 0 < r) :
    (Matrix.of ![![r]] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun x hx ↦ ?_⟩
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
    star_trivial]; nlinarith [mul_self_pos.mpr hx0]

/-- Exact scalar innovation variance $R_e(E_t, \sigma_u^2, p) = E_t^2 p + \sigma_u^2$. -/
theorem scalar_kalmanInnovCov_apply (E : ℕ → ℝ) (t : ℕ) (σuSq p : ℝ) :
    ProbabilityTheory.kalmanInnovCov (Matrix.of ![![E t]] : Matrix (Fin 1) (Fin 1) ℝ)
      (Matrix.of ![![σuSq]]) (Matrix.of ![![p]]) 0 0 = (E t) ^ 2 * p + σuSq := by
  rw [ProbabilityTheory.kalmanInnovCov_apply]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
    Matrix.of_apply, Matrix.cons_val_zero]; ring

/-- Strictly positive scalar innovation variance $E_t^2 p + \sigma_u^2 > 0$ for every
$E_t \in \mathbb{R}$ (including $E_t = 0$) whenever $0 \le p$ and $0 < \sigma_u^2$. -/
theorem scalar_kalmanInnovCov_pos (E : ℕ → ℝ) (t : ℕ) {σuSq p : ℝ}
    (hp : 0 ≤ p) (hσ : 0 < σuSq) :
    0 < ProbabilityTheory.kalmanInnovCov (Matrix.of ![![E t]] : Matrix (Fin 1) (Fin 1) ℝ)
      (Matrix.of ![![σuSq]]) (Matrix.of ![![p]]) 0 0 := by
  have hdet := ProbabilityTheory.det_kalmanInnovCov_pos
    (Matrix.of ![![E t]] : Matrix (Fin 1) (Fin 1) ℝ) (posSemidef_fin_one hp) (posDef_fin_one hσ)
  rwa [Matrix.det_fin_one] at hdet

/-- Exact scalar Kalman filter gain $K_t = p E_t / (E_t^2 p + \sigma_u^2)$ whenever $0 \le p$ and
$0 < \sigma_u^2$. -/
theorem scalar_kalmanFilterGain_apply (E : ℕ → ℝ) (t : ℕ) {σuSq p : ℝ}
    (hp : 0 ≤ p) (hσ : 0 < σuSq) :
    ProbabilityTheory.kalmanFilterGain (Matrix.of ![![E t]] : Matrix (Fin 1) (Fin 1) ℝ)
      (Matrix.of ![![σuSq]]) (Matrix.of ![![p]]) 0 0 =
      p * E t / ((E t) ^ 2 * p + σuSq) := by
  let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![E t]]
  let R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![σuSq]]
  let Pm : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![p]]
  have hS_pos : 0 < ProbabilityTheory.kalmanInnovCov H R Pm 0 0 :=
    scalar_kalmanInnovCov_pos E t hp hσ
  have hmul := congr_fun (congr_fun (ProbabilityTheory.kalmanFilterGain_mul_kalmanInnovCov H
    (ProbabilityTheory.isUnit_kalmanInnovCov H (posSemidef_fin_one hp) (posDef_fin_one hσ))) 0) 0
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_one] at hmul
  change ProbabilityTheory.kalmanFilterGain H R Pm 0 0 *
      ProbabilityTheory.kalmanInnovCov H R Pm 0 0 = p * E t at hmul
  rw [eq_div_of_mul_eq hS_pos.ne' hmul, scalar_kalmanInnovCov_apply]

/-- At net-zero emissions $E_t = 0$ with $0 \le p$ and $0 < \sigma_u^2$, the Kalman filter gain
smoothly vanishes ($K_t = 0$). -/
theorem scalar_kalmanFilterGain_zero_emission {E : ℕ → ℝ} {t : ℕ} (hE : E t = 0)
    {σuSq p : ℝ} (hp : 0 ≤ p) (hσ : 0 < σuSq) :
    ProbabilityTheory.kalmanFilterGain (Matrix.of ![![E t]] : Matrix (Fin 1) (Fin 1) ℝ)
      (Matrix.of ![![σuSq]]) (Matrix.of ![![p]]) 0 0 = 0 := by
  rw [scalar_kalmanFilterGain_apply E t hp hσ, hE, mul_zero, zero_div]

/-- Exact scalar posterior measurement-update variance $p \sigma_u^2 / (E_t^2 p + \sigma_u^2)$
whenever $0 \le p$ and $0 < \sigma_u^2$. -/
theorem scalar_kalmanMeasUpdateCov_apply (E : ℕ → ℝ) (t : ℕ) {σuSq p : ℝ}
    (hp : 0 ≤ p) (hσ : 0 < σuSq) :
    ProbabilityTheory.kalmanMeasUpdateCov (Matrix.of ![![E t]] : Matrix (Fin 1) (Fin 1) ℝ)
      (Matrix.of ![![σuSq]]) (Matrix.of ![![p]]) 0 0 = p * σuSq / ((E t) ^ 2 * p + σuSq) := by
  have hden : (E t) ^ 2 * p + σuSq ≠ 0 := by positivity
  rw [ProbabilityTheory.kalmanMeasUpdateCov_apply]
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply_eq, Fin.sum_univ_one,
    Matrix.of_apply, Matrix.cons_val_zero, scalar_kalmanFilterGain_apply E t hp hσ]
  field_simp [hden]; ring

/-- Nonnegativity of the posterior measurement-update variance ($0 \le p$, $0 < \sigma_u^2$). -/
theorem scalar_kalmanMeasUpdateCov_nonneg (E : ℕ → ℝ) (t : ℕ) {σuSq p : ℝ}
    (hp : 0 ≤ p) (hσ : 0 < σuSq) :
    0 ≤ ProbabilityTheory.kalmanMeasUpdateCov (Matrix.of ![![E t]] : Matrix (Fin 1) (Fin 1) ℝ)
      (Matrix.of ![![σuSq]]) (Matrix.of ![![p]]) 0 0 :=
  (ProbabilityTheory.posSemidef_kalmanMeasUpdateCov
    (Matrix.of ![![E t]] : Matrix (Fin 1) (Fin 1) ℝ)
    (posSemidef_fin_one hp) (posDef_fin_one hσ)).diag_nonneg

/-- At net-zero emissions $E_t = 0$, the measurement update preserves prior variance $p$. -/
theorem scalar_kalmanMeasUpdateCov_zero_emission {E : ℕ → ℝ} {t : ℕ} (hE : E t = 0)
    {σuSq p : ℝ} (hp : 0 ≤ p) (hσ : 0 < σuSq) :
    ProbabilityTheory.kalmanMeasUpdateCov (Matrix.of ![![E t]] : Matrix (Fin 1) (Fin 1) ℝ)
      (Matrix.of ![![σuSq]]) (Matrix.of ![![p]]) 0 0 = p := by
  rw [scalar_kalmanMeasUpdateCov_apply E t hp hσ, hE]; field_simp [hσ.ne']; ring

/-- Whenever $E_t \neq 0$, $0 < p$, and $0 < \sigma_u^2$, the measurement update strictly reduces
state uncertainty below $p$. -/
theorem scalar_kalmanMeasUpdateCov_lt {E : ℕ → ℝ} {t : ℕ} (hE : E t ≠ 0)
    {σuSq p : ℝ} (hp : 0 < p) (hσ : 0 < σuSq) :
    ProbabilityTheory.kalmanMeasUpdateCov (Matrix.of ![![E t]] : Matrix (Fin 1) (Fin 1) ℝ)
      (Matrix.of ![![σuSq]]) (Matrix.of ![![p]]) 0 0 < p := by
  rw [scalar_kalmanMeasUpdateCov_apply E t hp.le hσ, div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos (sq_pos_of_ne_zero hE) (sq_pos_of_pos hp)]

/-- One-step predicted state variance $p \sigma_u^2 / (E_t^2 p + \sigma_u^2) + \sigma_\eta^2$
across both ordinary ($F_t = 1$) and reflected ($F_t = -1$) transition steps. -/
theorem scalar_kalmanCovarianceStep_apply (E : ℕ → ℝ) (t : ℕ) {σηSq σuSq p : ℝ}
    (hp : 0 ≤ p) (hσ : 0 < σuSq) :
    ProbabilityTheory.kalmanCovarianceStep (kalmanTransitionMatrix E t)
      (Matrix.of ![![E t]] : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.of ![![σηSq]])
      (Matrix.of ![![σuSq]]) (Matrix.of ![![p]]) 0 0 =
        p * σuSq / ((E t) ^ 2 * p + σuSq) + σηSq := by
  rw [ProbabilityTheory.kalmanCovarianceStep_eq_mul_measUpdateCov]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
    kalmanTransitionMatrix_def, Matrix.of_apply, Matrix.cons_val_zero,
    scalar_kalmanMeasUpdateCov_apply E t hp hσ]
  split_ifs <;> ring

end KalmanStateSpace

end Papers.arxiv_2311_01053
