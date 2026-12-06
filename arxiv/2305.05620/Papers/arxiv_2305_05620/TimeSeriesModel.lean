module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Rządkowski, "Normalized logistic
   wavelets: Applications to COVID-19 data in Italy", arXiv:2305.05620 (v1),
   https://arxiv.org/abs/2305.05620v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05620.LogisticWavelet

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Differences, CWT Saturation Formula, and Multi-Logistic COVID-19 Model

This module formalizes Section 3 ("An application to COVID-19 data in Italy",
`logist_norm_gr.tex:213-353`) and Section 4 (`logist_norm_gr.tex:354-356`) of
Grzegorz Rządkowski, "Normalized logistic wavelets: Applications to COVID-19 data in Italy"
(`arXiv:2305.05620v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_05620.firstDiff` and `Papers.arxiv_2305_05620.secondDiff`:
  first and central second discrete differences of a time series `y : ℤ → ℝ`.
* `Papers.arxiv_2305_05620.iteratedDeriv_two_logisticFun_eq_waveletChild` and
  `Papers.arxiv_2305_05620.iteratedDeriv_two_logisticFun_eq_waveletChild_of_ne_zero`:
  exact second-derivative identity relating `logisticFun yMax a⁻¹ b` to the second-order
  normalized logistic child wavelet `logisticWaveletChild 2 a b`.
* `Papers.arxiv_2305_05620.cwt_logisticFun_self`,
  `Papers.arxiv_2305_05620.saturationLevelFromIndex`, and
  `Papers.arxiv_2305_05620.saturationLevelFromIndex_cwt_eq`:
  exact CWT coefficient evaluation and saturation-level reconstruction formula.
* `Papers.arxiv_2305_05620.logisticFun_eq_prop_iff`,
  `Papers.arxiv_2305_05620.logistic_confidence_interval_width`,
  `Papers.arxiv_2305_05620.log_39_bounds`, and
  `Papers.arxiv_2305_05620.two_mul_log_39_bounds`:
  exact central 95% confidence interval endpoints and wavelength `2 * log 39 * a ≈ 7.32 * a`.
* `Papers.arxiv_2305_05620.logisticSum`, `Papers.arxiv_2305_05620.peelWave`, and
  `Papers.arxiv_2305_05620.rmse`:
  multi-logistic regression model, residual peel-off operator, and root-mean-square error.
* `Papers.arxiv_2305_05620.italyWaveXMax`, `Papers.arxiv_2305_05620.italyWaveA`,
  `Papers.arxiv_2305_05620.italyWaveB`, `Papers.arxiv_2305_05620.italyCovidModel`,
  `Papers.arxiv_2305_05620.waveOne_saturationLevel_bounds`, and
  `Papers.arxiv_2305_05620.italyWave_wavelengths_approx`:
  five-wave Italy COVID-19 model parameters and verified analytical parameter checks.

## Source correspondence

* Section 3 (`logist_norm_gr.tex:213-353`, `arXiv:2305.05620v1`):
  * Finite differences (`logist_norm_gr.tex:224-229`): `firstDiff`, `secondDiff`,
    `secondDiff_eq`, linearity lemmas.
  * Eqs. (15)–(17) (`logist_norm_gr.tex:231-246`):
    `iteratedDeriv_two_logisticFun_eq_waveletChild`, `cwt_logisticFun_self`,
    `saturationLevelFromIndex`, `saturationLevelFromIndex_cwt_eq`.
  * Confidence interval and Eq. (18) (`logist_norm_gr.tex:248-259`):
    `logisticFun_eq_prop_iff`, `logistic_confidence_interval_width`, `log_39_bounds`,
    `two_mul_log_39_bounds`.
  * Eq. (19), peel-off, Eq. (20), and RMSE (`logist_norm_gr.tex:261-352`):
    `logisticSum`, `peelWave`, `rmse`, `italyWaveXMax`, `italyWaveA`, `italyWaveB`,
    `italyCovidModel`, `waveOne_saturationLevel_bounds`.
* Section 4 (`logist_norm_gr.tex:354-356`):
  * `italyWave_wavelengths_approx`.

## Formalization Notes

* `waveOne_saturationLevel_bounds` and `italyWave_wavelengths_approx` verify tight rational
  enclosures around the rounded numerical estimates reported in `logist_norm_gr.tex:255-259`,
  `logist_norm_gr.tex:308-310`, and `logist_norm_gr.tex:355-356`, complementing the exact
  symbolic formulas `logistic_confidence_interval_width` and `saturationLevelFromIndex_cwt_eq`.
-/

public section

open Finset MeasureTheory
open scoped BigOperators ContDiff

namespace Papers.arxiv_2305_05620

/-! ### Discrete finite differences -/

/-- The first backward difference $\Delta^1 y_n = y_n - y_{n-1}$ of a discrete time series
`y : ℤ → ℝ`. -/
def firstDiff (y : ℤ → ℝ) (n : ℤ) : ℝ :=
  y n - y (n - 1)

/-- Unapplied defining equation for `firstDiff`. -/
theorem firstDiff_def (y : ℤ → ℝ) :
    firstDiff y = fun n : ℤ ↦ y n - y (n - 1) := by
  rfl

/-- Pointwise defining equation for `firstDiff`. -/
@[simp, grind =]
theorem firstDiff_apply (y : ℤ → ℝ) (n : ℤ) :
    firstDiff y n = y n - y (n - 1) := by
  rfl

/-- The central second difference $\Delta^2 y_n = \Delta^1 y_{n+1} - \Delta^1 y_n$ of a discrete
time series `y : ℤ → ℝ`. -/
def secondDiff (y : ℤ → ℝ) (n : ℤ) : ℝ :=
  firstDiff y (n + 1) - firstDiff y n

/-- Unapplied defining equation for `secondDiff`. -/
theorem secondDiff_def (y : ℤ → ℝ) :
    secondDiff y = fun n : ℤ ↦ firstDiff y (n + 1) - firstDiff y n := by
  rfl

/-- Pointwise defining equation for `secondDiff`. -/
theorem secondDiff_apply (y : ℤ → ℝ) (n : ℤ) :
    secondDiff y n = firstDiff y (n + 1) - firstDiff y n := by
  rfl

/-- Expanded central second difference formula $\Delta^2 y_n = y_{n+1} - 2 y_n + y_{n-1}$. -/
@[simp]
theorem secondDiff_eq (y : ℤ → ℝ) (n : ℤ) :
    secondDiff y n = y (n + 1) - 2 * y n + y (n - 1) := by
  rw [secondDiff_apply, firstDiff_apply, firstDiff_apply]
  have hsub : n + 1 - 1 = n := by omega
  rw [hsub]
  ring

/-- Additivity of the first discrete difference `firstDiff`. -/
theorem firstDiff_add (y z : ℤ → ℝ) (n : ℤ) :
    firstDiff (y + z) n = firstDiff y n + firstDiff z n := by
  simp only [firstDiff_apply, Pi.add_apply]
  ring

/-- Subtractivity of the first discrete difference `firstDiff`. -/
theorem firstDiff_sub (y z : ℤ → ℝ) (n : ℤ) :
    firstDiff (y - z) n = firstDiff y n - firstDiff z n := by
  simp only [firstDiff_apply, Pi.sub_apply]
  ring

/-- Scalar homogeneity of the first discrete difference `firstDiff`. -/
theorem firstDiff_smul (c : ℝ) (y : ℤ → ℝ) (n : ℤ) :
    firstDiff (c • y) n = c * firstDiff y n := by
  simp only [firstDiff_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Additivity of the central second discrete difference `secondDiff`. -/
theorem secondDiff_add (y z : ℤ → ℝ) (n : ℤ) :
    secondDiff (y + z) n = secondDiff y n + secondDiff z n := by
  simp only [secondDiff_eq, Pi.add_apply]
  ring

/-- Subtractivity of the central second discrete difference `secondDiff`. -/
theorem secondDiff_sub (y z : ℤ → ℝ) (n : ℤ) :
    secondDiff (y - z) n = secondDiff y n - secondDiff z n := by
  simp only [secondDiff_eq, Pi.sub_apply]
  ring

/-- Scalar homogeneity of the central second discrete difference `secondDiff`. -/
theorem secondDiff_smul (c : ℝ) (y : ℤ → ℝ) (n : ℤ) :
    secondDiff (c • y) n = c * secondDiff y n := by
  simp only [secondDiff_eq, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### Exact second-derivative identity and CWT saturation formula -/

private lemma logisticFun_eq_stdLogistic_comp (yMax a b t : ℝ) :
    logisticFun yMax a⁻¹ b t = yMax * stdLogistic ((t - b) / a) := by
  rw [logisticFun_apply, stdLogistic_apply, div_eq_mul_inv]
  congr 2
  congr 1
  congr 1
  ring

/-- General $a \neq 0$ second-derivative identity relating $y(t) = y_{\max} / (1 + e^{-(t-b)/a})$
to the normalized logistic child wavelet $\psi_2^{a,b}$:
$$y''(t) = \frac{y_{\max}}{\sqrt{30}\, |a|^{3/2}} \psi_2^{a,b}(t).$$ -/
theorem iteratedDeriv_two_logisticFun_eq_waveletChild_of_ne_zero
    (yMax : ℝ) {a : ℝ} (ha : a ≠ 0) (b t : ℝ) :
    iteratedDeriv 2 (logisticFun yMax a⁻¹ b) t =
      (yMax / (Real.sqrt 30 * |a| ^ (3 / 2 : ℝ))) * logisticWaveletChild 2 a b t := by
  have hfun : logisticFun yMax a⁻¹ b =
      fun u : ℝ ↦ yMax * stdLogistic (a⁻¹ * (u - b)) := by
    ext u
    rw [logisticFun_eq_stdLogistic_comp, div_eq_inv_mul]
  rw [hfun, iteratedDeriv_const_mul_field]
  have hcd : ContDiff ℝ 2 stdLogistic := contDiff_stdLogistic
  have hshift := congrFun (iteratedDeriv_comp_sub_const 2 (fun z : ℝ ↦ stdLogistic (a⁻¹ * z)) b) t
  rw [hshift, iteratedDeriv_comp_const_mul hcd a⁻¹]
  dsimp only
  rw [iteratedDeriv_two_stdLogistic, logisticWaveletChild_eq, logisticWavelet_two_eq_stdLogistic]
  have hsqrt30_pos : (0 : ℝ) < Real.sqrt 30 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt30_ne : Real.sqrt 30 ≠ 0 := hsqrt30_pos.ne'
  have habs_pos : 0 < |a| := abs_pos.mpr ha
  have hsqrt_a_pos : 0 < Real.sqrt |a| := Real.sqrt_pos.mpr habs_pos
  have hsqrt_a_ne : Real.sqrt |a| ≠ 0 := hsqrt_a_pos.ne'
  have hrpow : |a| ^ (3 / 2 : ℝ) = Real.sqrt |a| * |a| := by
    have hsplit : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
    rw [hsplit, Real.rpow_add habs_pos, Real.sqrt_eq_rpow, Real.rpow_one]
  have ha_sq : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
  rw [hrpow, div_eq_inv_mul (t - b) a]
  field_simp [hsqrt30_ne, hsqrt_a_ne, ha]
  rw [Real.sq_sqrt habs_pos.le, ha_sq]
  ring

/-- Exact second-derivative identity (Equation `(4a)`): for $a > 0$,
$$y''(t) = \frac{y_{\max}}{\sqrt{30}\, a^{3/2}} \psi_2^{a,b}(t)$$
where $y(t) = y_{\max} / (1 + e^{-(t-b)/a})$. -/
theorem iteratedDeriv_two_logisticFun_eq_waveletChild
    (yMax : ℝ) {a : ℝ} (ha : 0 < a) (b t : ℝ) :
    iteratedDeriv 2 (logisticFun yMax a⁻¹ b) t =
      (yMax / (Real.sqrt 30 * a ^ (3 / 2 : ℝ))) * logisticWaveletChild 2 a b t := by
  simpa [abs_of_pos ha] using
    iteratedDeriv_two_logisticFun_eq_waveletChild_of_ne_zero yMax ha.ne' b t

/-- Exact Continuous Wavelet Transform evaluation (Equation `(4b)`): for $a > 0$,
$$\left(T^{\mathrm{wav}} y''\right)(a, b) = \frac{y_{\max}}{\sqrt{30}\, a^{3/2}}.$$ -/
theorem cwt_logisticFun_self (yMax : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    continuousWaveletTransform (logisticWavelet 2)
        (iteratedDeriv 2 (logisticFun yMax a⁻¹ b)) a b =
      yMax / (Real.sqrt 30 * a ^ (3 / 2 : ℝ)) := by
  rw [continuousWaveletTransform_def]
  have hfun :
      (fun t : ℝ ↦
        iteratedDeriv 2 (logisticFun yMax a⁻¹ b) t * waveletChild (logisticWavelet 2) a b t) =
      fun t : ℝ ↦
        (yMax / (Real.sqrt 30 * a ^ (3 / 2 : ℝ))) * logisticWaveletChild 2 a b t ^ 2 := by
    ext t
    rw [iteratedDeriv_two_logisticFun_eq_waveletChild yMax ha b t, logisticWaveletChild_apply, sq]
    ring
  rw [hfun, integral_const_mul, integral_sq_logisticWaveletChild_eq_one (by omega) ha.ne' b,
    mul_one]

/-- Saturation-level estimator $\sqrt{30}\, a^{3/2} \cdot \mathrm{Index}$ recovering the
logistic saturation parameter from scale $a$ and the second-order wavelet CWT index. -/
noncomputable def saturationLevelFromIndex (a index : ℝ) : ℝ :=
  Real.sqrt 30 * a ^ (3 / 2 : ℝ) * index

/-- Unapplied defining equation for `saturationLevelFromIndex`. -/
theorem saturationLevelFromIndex_def (a : ℝ) :
    saturationLevelFromIndex a = fun index : ℝ ↦ Real.sqrt 30 * a ^ (3 / 2 : ℝ) * index := by
  rfl

/-- Pointwise defining equation for `saturationLevelFromIndex`. -/
@[simp, grind =]
theorem saturationLevelFromIndex_apply (a index : ℝ) :
    saturationLevelFromIndex a index = Real.sqrt 30 * a ^ (3 / 2 : ℝ) * index := by
  rfl

/-- Exact saturation-level reconstruction formula (Equation `(4c)`): for $a > 0$,
$$\sqrt{30}\, a^{3/2} \left(T^{\mathrm{wav}} y''\right)(a, b) = y_{\max}.$$ -/
theorem saturationLevelFromIndex_cwt_eq (yMax : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    saturationLevelFromIndex a
        (continuousWaveletTransform (logisticWavelet 2)
          (iteratedDeriv 2 (logisticFun yMax a⁻¹ b)) a b) =
      yMax := by
  rw [saturationLevelFromIndex_apply, cwt_logisticFun_self yMax ha b]
  have hsqrt30_ne : Real.sqrt 30 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hrpow_ne : a ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  field_simp [hsqrt30_ne, hrpow_ne]

/-! ### Central 95% confidence interval, wavelength, and tight bounds on `log 39` -/

/-- Exact level-set characterization for the logistic function: for $x_{\max} \neq 0$,
$0 < p < 1$, and $a \neq 0$,
$$\frac{x_{\max}}{1 + e^{-(t - b)/a}} = p x_{\max} \iff
t = b - a \log\!\left(\frac{1 - p}{p}\right).$$ -/
theorem logisticFun_eq_prop_iff {xMax p a : ℝ} (hxMax : xMax ≠ 0)
    (hp0 : 0 < p) (hp1 : p < 1) (ha : a ≠ 0) (b t : ℝ) :
    logisticFun xMax a⁻¹ b t = p * xMax ↔ t = b - a * Real.log ((1 - p) / p) := by
  rw [logisticFun_apply]
  set e : ℝ := Real.exp (-a⁻¹ * (t - b))
  have hden_pos : 0 < 1 + e := by positivity
  have hden_ne : 1 + e ≠ 0 := hden_pos.ne'
  have hsub : 0 < 1 - p := sub_pos.mpr hp1
  have hratio_pos : 0 < (1 - p) / p := div_pos hsub hp0
  have hleft : xMax / (1 + e) = p * xMax ↔ e = (1 - p) / p := by
    rw [div_eq_iff hden_ne]
    constructor
    · intro h
      have h1 : xMax * 1 = xMax * (p * (1 + e)) := by linarith
      have h2 : 1 = p * (1 + e) := mul_left_cancel₀ hxMax h1
      have hp_ne : p ≠ 0 := hp0.ne'
      field_simp [hp_ne]
      linarith
    · intro h
      have hp_ne : p ≠ 0 := hp0.ne'
      have h1 : 1 = p * (1 + e) := by
        rw [h]
        field_simp [hp_ne]
        ring
      calc
        xMax = xMax * 1 := (mul_one xMax).symm
        _ = xMax * (p * (1 + e)) := congrArg (xMax * ·) h1
        _ = p * xMax * (1 + e) := by ring
  rw [hleft]
  constructor
  · intro hexp
    have hlog : -a⁻¹ * (t - b) = Real.log ((1 - p) / p) := by
      dsimp [e] at hexp
      rw [← hexp, Real.log_exp]
    have htb : t - b = -a * Real.log ((1 - p) / p) := by
      calc
        t - b = -a * (-a⁻¹ * (t - b)) := by field_simp [ha]
        _ = -a * Real.log ((1 - p) / p) := by rw [hlog]
    linarith
  · intro ht
    have harg : -a⁻¹ * (t - b) = Real.log ((1 - p) / p) := by
      rw [ht]
      field_simp [ha]
      ring
    dsimp [e]
    rw [harg, Real.exp_log hratio_pos]

/-- Exact central 95% confidence interval endpoints and wavelength: if $x_{\max} \neq 0$,
$a \neq 0$, $x(t_1) = \frac{1}{40} x_{\max}$, and $x(t_2) = \frac{39}{40} x_{\max}$, then
$b - t_1 = a \log 39$, $t_2 - b = a \log 39$, and $t_2 - t_1 = 2 \log 39 \cdot a$. -/
theorem logistic_confidence_interval_width {xMax a : ℝ} (hxMax : xMax ≠ 0) (ha : a ≠ 0)
    {b t₁ t₂ : ℝ}
    (ht₁ : logisticFun xMax a⁻¹ b t₁ = (1 / 40 : ℝ) * xMax)
    (ht₂ : logisticFun xMax a⁻¹ b t₂ = (39 / 40 : ℝ) * xMax) :
    b - t₁ = a * Real.log 39 ∧
      t₂ - b = a * Real.log 39 ∧
      t₂ - t₁ = 2 * Real.log 39 * a := by
  have h1 : t₁ = b - a * Real.log ((1 - (1 / 40 : ℝ)) / (1 / 40 : ℝ)) :=
    (logisticFun_eq_prop_iff hxMax (by norm_num) (by norm_num) ha b t₁).mp ht₁
  have h2 : t₂ = b - a * Real.log ((1 - (39 / 40 : ℝ)) / (39 / 40 : ℝ)) :=
    (logisticFun_eq_prop_iff hxMax (by norm_num) (by norm_num) ha b t₂).mp ht₂
  have hratio1 : (1 - (1 / 40 : ℝ)) / (1 / 40 : ℝ) = 39 := by norm_num
  have hratio2 : (1 - (39 / 40 : ℝ)) / (39 / 40 : ℝ) = (39 : ℝ)⁻¹ := by norm_num
  rw [hratio1] at h1
  rw [hratio2, Real.log_inv] at h2
  have hb1 : b - t₁ = a * Real.log 39 := by linarith
  have hb2 : t₂ - b = a * Real.log 39 := by linarith
  refine ⟨hb1, hb2, ?_⟩
  linarith

/-- Tight verified rational bounds $3.66355 < \log 39 < 3.66357$ (hence $3.66 < \log 39 < 3.67$),
proved via $39^3 = 3^{10} \cdot (2197 / 2187)$ and `Real.log_three_near_10`. -/
theorem log_39_bounds : (3.66355 : ℝ) < Real.log 39 ∧ Real.log 39 < 3.66357 := by
  have h39_eq : (39 : ℝ) ^ 3 = (3 : ℝ) ^ 10 * ((1 + (5 / 2192 : ℝ)) / (1 - (5 / 2192 : ℝ))) := by
    norm_num
  have hlog_pow : 3 * Real.log 39 =
      10 * Real.log 3 + Real.log ((1 + (5 / 2192 : ℝ)) / (1 - (5 / 2192 : ℝ))) := by
    have h1 : Real.log ((39 : ℝ) ^ 3) = 3 * Real.log 39 := by
      rw [Real.log_pow]
      norm_num
    have h2 : Real.log ((3 : ℝ) ^ 10) = 10 * Real.log 3 := by
      rw [Real.log_pow]
      norm_num
    have hmul := Real.log_mul (by norm_num : (3 : ℝ) ^ 10 ≠ 0)
      (by norm_num : (1 + (5 / 2192 : ℝ)) / (1 - (5 / 2192 : ℝ)) ≠ 0)
    rw [← h39_eq, h1, h2] at hmul
    exact hmul
  have hx0 : (0 : ℝ) ≤ 5 / 2192 := by norm_num
  have hx1 : (5 / 2192 : ℝ) < 1 := by norm_num
  have hlow := Real.sum_range_le_log_div hx0 hx1 1
  have hhigh := Real.log_div_le_sum_range_add hx0 hx1 1
  simp only [Finset.sum_range_one, mul_zero, zero_add, pow_one, Nat.cast_zero,
    div_one] at hlow hhigh
  have hlog3_low : (1.0986122885 : ℝ) < Real.log 3 := Real.log_three_gt_d9
  have hlog3_high : Real.log 3 < (1.0986122888 : ℝ) := Real.log_three_lt_d9
  constructor <;> linarith

/-- Tight verified rational bounds $7.3271 < 2 \log 39 < 7.32714$ (justifying the paper's
wavelength approximation $\approx 7.32\, a$ in Equation `(4cc)`). -/
theorem two_mul_log_39_bounds :
    (7.3271 : ℝ) < 2 * Real.log 39 ∧ 2 * Real.log 39 < 7.32714 := by
  rcases log_39_bounds with ⟨hlo, hhi⟩
  constructor <;> linarith

/-! ### Sum-of-logistics model, peel-off residual, RMSE, and Italy parameters -/

/-- Multi-logistic superposition model (Equation `(4bb)`):
$$f(t) = \sum_{i=1}^{k} \frac{x_{i,\max}}{1 + e^{-(t - b_i)/a_i}}.$$ -/
noncomputable def logisticSum {k : ℕ} (xMax a b : Fin k → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin k, logisticFun (xMax i) (a i)⁻¹ (b i) t

/-- Unapplied defining equation for `logisticSum`. -/
theorem logisticSum_def {k : ℕ} (xMax a b : Fin k → ℝ) :
    logisticSum xMax a b =
      fun t : ℝ ↦ ∑ i : Fin k, logisticFun (xMax i) (a i)⁻¹ (b i) t := by
  rfl

/-- Pointwise defining equation for `logisticSum`. -/
@[simp, grind =]
theorem logisticSum_apply {k : ℕ} (xMax a b : Fin k → ℝ) (t : ℝ) :
    logisticSum xMax a b t = ∑ i : Fin k, logisticFun (xMax i) (a i)⁻¹ (b i) t := by
  rfl

/-- Every finite sum of logistic functions is smooth (`ContDiff`) of every order on `ℝ`. -/
theorem contDiff_logisticSum {k : ℕ} (xMax a b : Fin k → ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (logisticSum xMax a b) := by
  rw [logisticSum_def]
  exact ContDiff.sum fun i _ ↦ contDiff_logisticFun (xMax i) (a i)⁻¹ (b i)

/-- If $k > 0$ and each component saturation level $x_{i,\max}$ is strictly positive, then the
multi-logistic model `logisticSum` is strictly positive everywhere on `ℝ`. -/
theorem logisticSum_pos {k : ℕ} [NeZero k] {xMax : Fin k → ℝ}
    (hxMax : ∀ i : Fin k, 0 < xMax i) (a b : Fin k → ℝ) (t : ℝ) :
    0 < logisticSum xMax a b t := by
  rw [logisticSum_apply]
  exact Finset.sum_pos (fun i _ ↦ logisticFun_pos (hxMax i) (a i)⁻¹ (b i) t)
    Finset.univ_nonempty

/-- Iterative residual peel-off operator subtracting a fitted logistic wave from a discrete time
series: $y_n^{(1)} = y_n - x_{\max}/(1 + e^{-(n - b)/a})$. -/
noncomputable def peelWave (y : ℤ → ℝ) (xMax a b : ℝ) (n : ℤ) : ℝ :=
  y n - logisticFun xMax a⁻¹ b (n : ℝ)

/-- Unapplied defining equation for `peelWave`. -/
theorem peelWave_def (y : ℤ → ℝ) (xMax a b : ℝ) :
    peelWave y xMax a b = fun n : ℤ ↦ y n - logisticFun xMax a⁻¹ b (n : ℝ) := by
  rfl

/-- Pointwise defining equation for `peelWave`. -/
@[simp, grind =]
theorem peelWave_apply (y : ℤ → ℝ) (xMax a b : ℝ) (n : ℤ) :
    peelWave y xMax a b n = y n - logisticFun xMax a⁻¹ b (n : ℝ) := by
  rfl

/-- Second discrete difference of a peeled residual decomposes linearly as the difference of the
second discrete differences of `y` and the sampled logistic wave. -/
theorem secondDiff_peelWave_logistic (y : ℤ → ℝ) (xMax a b : ℝ) (n : ℤ) :
    secondDiff (peelWave y xMax a b) n =
      secondDiff y n - secondDiff (fun m : ℤ ↦ logisticFun xMax a⁻¹ b (m : ℝ)) n := by
  have hfun : peelWave y xMax a b =
      y - fun m : ℤ ↦ logisticFun xMax a⁻¹ b (m : ℝ) := by
    ext m
    rfl
  rw [hfun, secondDiff_sub]

/-- Root-mean-square error over `N` observations:
$$\mathrm{RMSE} = \sqrt{\frac{1}{N} \sum_{i=0}^{N-1} (y_i - f_i)^2}$$
(totalized to `0` when `N = 0`). -/
noncomputable def rmse (N : ℕ) (y f : ℕ → ℝ) : ℝ :=
  Real.sqrt ((N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (y i - f i) ^ 2)

/-- Unapplied defining equation for `rmse`. -/
theorem rmse_def (N : ℕ) (y : ℕ → ℝ) :
    rmse N y = fun f : ℕ → ℝ ↦
      Real.sqrt ((N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (y i - f i) ^ 2) := by
  rfl

/-- Pointwise defining equation for `rmse`. -/
@[simp, grind =]
theorem rmse_apply (N : ℕ) (y f : ℕ → ℝ) :
    rmse N y f = Real.sqrt ((N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (y i - f i) ^ 2) := by
  rfl

/-- The root-mean-square error `rmse N y f` is always nonnegative. -/
theorem rmse_nonneg (N : ℕ) (y f : ℕ → ℝ) : 0 ≤ rmse N y f :=
  Real.sqrt_nonneg _

/-- For `0 < N`, the root-mean-square error vanishes if and only if the model matches the time
series on every index `i < N`. -/
theorem rmse_eq_zero_iff {N : ℕ} (hN : 0 < N) (y f : ℕ → ℝ) :
    rmse N y f = 0 ↔ ∀ i < N, y i = f i := by
  rw [rmse_apply]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hinv_pos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr hNpos
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range N, (y i - f i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hprod_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (y i - f i) ^ 2 :=
    mul_nonneg hinv_pos.le hsum_nn
  rw [Real.sqrt_eq_zero hprod_nn, mul_eq_zero, or_iff_right hinv_pos.ne']
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (y i - f i))]
  constructor
  · intro h i hi
    have hsq := h i (Finset.mem_range.mpr hi)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h i hi
    rw [h i (Finset.mem_range.mp hi), sub_self, sq, mul_zero]

/-- Saturation levels $(x_{1,\max}, \dots, x_{5,\max}) = (15519, 6782, 10692, 2098, 269)$ of the
five logistic waves in the Italy COVID-19 model (Eq. (20)). -/
def italyWaveXMax : Fin 5 → ℝ
  | 0 => 15519
  | 1 => 6782
  | 2 => 10692
  | 3 => 2098
  | 4 => 269

/-- Unfolding lemma for `italyWaveXMax`. -/
theorem italyWaveXMax_eq :
    italyWaveXMax = ![15519, 6782, 10692, 2098, 269] := by
  ext i
  fin_cases i <;> rfl

/-- Scale parameters $(a_1, \dots, a_5) = (6.4, 6.3, 14.1, 4.4, 2.3)$ of the five logistic waves
in the Italy COVID-19 model (Eq. (20)). -/
def italyWaveA : Fin 5 → ℝ
  | 0 => 6.4
  | 1 => 6.3
  | 2 => 14.1
  | 3 => 4.4
  | 4 => 2.3

/-- Unfolding lemma for `italyWaveA`. -/
theorem italyWaveA_eq :
    italyWaveA = ![6.4, 6.3, 14.1, 4.4, 2.3] := by
  ext i
  fin_cases i <;> rfl

/-- Inflection times $(b_1, \dots, b_5) = (33, 54, 71, 27, 172)$ (days) of the five logistic waves
in the Italy COVID-19 model (Eq. (20)). -/
def italyWaveB : Fin 5 → ℝ
  | 0 => 33
  | 1 => 54
  | 2 => 71
  | 3 => 27
  | 4 => 172

/-- Unfolding lemma for `italyWaveB`. -/
theorem italyWaveB_eq :
    italyWaveB = ![33, 54, 71, 27, 172] := by
  ext i
  fin_cases i <;> rfl

/-- Five-wave sum-of-logistics model `f(t)` for the first wave of COVID-19 deaths in Italy
(Eq. (20)). -/
noncomputable def italyCovidModel (t : ℝ) : ℝ :=
  logisticSum italyWaveXMax italyWaveA italyWaveB t

/-- Unapplied defining equation for `italyCovidModel`. -/
theorem italyCovidModel_def :
    italyCovidModel = logisticSum italyWaveXMax italyWaveA italyWaveB := by
  rfl

/-- Pointwise defining equation for `italyCovidModel`. -/
@[simp, grind =]
theorem italyCovidModel_apply (t : ℝ) :
    italyCovidModel t = logisticSum italyWaveXMax italyWaveA italyWaveB t := by
  rfl

/-- All five saturation levels of `italyCovidModel` are strictly positive, so `italyCovidModel`
is strictly positive everywhere on `ℝ`. -/
theorem italyCovidModel_pos (t : ℝ) : 0 < italyCovidModel t := by
  rw [italyCovidModel_apply]
  refine logisticSum_pos (fun i ↦ ?_) italyWaveA italyWaveB t
  fin_cases i <;> simp [italyWaveXMax]

/-- The five-wave Italy COVID-19 model `italyCovidModel` is smooth (`ContDiff`) of every order
on `ℝ`. -/
theorem contDiff_italyCovidModel {m : WithTop ℕ∞} : ContDiff ℝ m italyCovidModel := by
  rw [italyCovidModel_def]
  exact contDiff_logisticSum italyWaveXMax italyWaveA italyWaveB

/-- Verification of the Wave #1 saturation-level calculation (`logist_norm_gr.tex:308-310`):
$$15519 < \sqrt{30} \cdot 6.4^{3/2} \cdot 175 < 15520.$$ -/
theorem waveOne_saturationLevel_bounds :
    (15519 : ℝ) < saturationLevelFromIndex 6.4 175 ∧
      saturationLevelFromIndex 6.4 175 < 15520 := by
  rw [saturationLevelFromIndex_apply]
  have ha_pos : (0 : ℝ) < 6.4 := by norm_num
  have hsqrt_pos : 0 < Real.sqrt 6.4 := Real.sqrt_pos.mpr ha_pos
  have hrpow : (6.4 : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt 6.4 * 6.4 := by
    have hsplit : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
    rw [hsplit, Real.rpow_add ha_pos, Real.sqrt_eq_rpow, Real.rpow_one]
  have hval : Real.sqrt 30 * (6.4 : ℝ) ^ (3 / 2 : ℝ) * 175 =
      (175 * 6.4) * Real.sqrt (30 * 6.4) := by
    rw [hrpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 30)]
    ring
  rw [hval]
  have hmul_pos : 0 < (175 * 6.4 : ℝ) := by norm_num
  constructor
  · have hlt_sq : (15519 : ℝ) ^ 2 < ((175 * 6.4 : ℝ) * Real.sqrt (30 * 6.4)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hmul_pos.le (Real.sqrt_nonneg _)) hlt_sq
  · have hlt_sq : ((175 * 6.4 : ℝ) * Real.sqrt (30 * 6.4)) ^ 2 < (15520 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hlt_sq

/-- Verification of the Section 4 wavelength and peak-separation summaries
(`logist_norm_gr.tex:355-356`): wave #3 has wavelength within `0.5` of `103` days, waves #1 and
#2 have wavelengths within `0.5` of `47` and `46` days respectively, and their peaks are
$b_2 - b_1 = 54 - 33 = 21$ days apart. -/
theorem italyWave_wavelengths_approx :
    |2 * Real.log 39 * italyWaveA 2 - 103| < 1 / 2 ∧
      |2 * Real.log 39 * italyWaveA 0 - 47| < 1 / 2 ∧
      |2 * Real.log 39 * italyWaveA 1 - 46| < 1 / 2 ∧
      italyWaveB 1 - italyWaveB 0 = 21 := by
  rcases two_mul_log_39_bounds with ⟨hlo, hhi⟩
  have ha0 : italyWaveA 0 = 6.4 := by simp [italyWaveA]
  have ha1 : italyWaveA 1 = 6.3 := by simp [italyWaveA]
  have ha2 : italyWaveA 2 = 14.1 := by simp [italyWaveA]
  have hb0 : italyWaveB 0 = 33 := by simp [italyWaveB]
  have hb1 : italyWaveB 1 = 54 := by simp [italyWaveB]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ha2, abs_lt]
    constructor <;> linarith
  · rw [ha0, abs_lt]
    constructor <;> linarith
  · rw [ha1, abs_lt]
    constructor <;> linarith
  · rw [hb0, hb1]
    norm_num

end Papers.arxiv_2305_05620
