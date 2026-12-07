module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Puguang An, Peng Yang, Xianbin Cao, Kun Guo,
Yue Gao, and Tony Q. S. Quek, "Energy-Efficient URLLC Service Provision via a Near-Space
Information Network", arXiv:2304.04163 (v6), https://arxiv.org/abs/2304.04163. Original paper
copyright (c) 2023-2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Distributions.MonotonePushforward
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2304_04163.SystemModel
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Linear DEP Approximation and Rayleigh UtG Expected DEP (Section IV.A)

This module formalizes Section IV.A (Eqs. (30)–(33) in the numbered sequence / lines 874–916)
of *Energy-Efficient URLLC Service Provision via a Near-Space Information Network*
(`arXiv:2304.04163v6`), covering:

1. **First-order Taylor parameters of the finite-blocklength URLLC DEP**: the Shannon threshold
   `shannonThreshold R = 2^R - 1`, slope magnitude
   `depSlopeParam b R = √(b / (2π)) * (2^(2R) - 1)^(-1/2)`, exact derivative proof
   `hasDerivAt_urllcDep_shannonThreshold` computing
   $\frac{\mathrm{d}}{\mathrm{d}\,\mathrm{SNR}} Q(f(b, \mathrm{SNR}))\big|_{\gamma} = -\chi$ via
   `ProbabilityTheory.hasDerivAt_gaussianQ`, and transition endpoints
   `snrLow = γ - 1/χ`, `snrUp = γ + 1/χ`.
2. **Continuous piecewise-linear DEP approximation**: `omegaDepApprox` with middle affine branch
   $\frac{1}{2} - \frac{\chi}{2}(\mathrm{SNR} - \gamma)$ (continuity, antitonicity, range $[0, 1]$,
   strict decrease on $[\mathrm{SNR}_{\mathrm{low}}, \mathrm{SNR}_{\mathrm{up}}]$), alongside
   the printed formula `omegaDepVerbatim` with slope $-\frac{1}{2\chi}$ and its jump-discontinuity
   characterization.
3. **Rayleigh-fading UtG SNR law and exact integration by parts**: bridge between
   `ProbabilityTheory.cdf (expMeasure snrBar⁻¹)` and `expSnrCdf`, pushforward `HasLaw` proof for
   `robotSnr Pu (gL * h ω) σkSq` when `h` has law `stdComplexGaussianMeasure`, exact integration by
   parts `integral_omegaDepApprox_expMeasure` showing
   $\mathbb{E}[\Omega(\mathrm{SNR}_k)] = \frac{\chi_k}{2}
   \int_{\mathrm{SNR}_{\mathrm{low}}}^{\mathrm{SNR}_{\mathrm{up}}} F_{\mathrm{SNR}_k}(x)\,
   \mathrm{d}x \in [0, 1]$, counterexample `exists_verbatim_ibp_expSnrCdf_gt_one` when the factor
   $1/2$ is omitted, and the high-SNR linearized approximations `exactHighSnrExpectedDep`
   ($\gamma_k / \overline{\mathrm{SNR}}_k$) and `highSnrExpectedDep`
   ($2\gamma_k / \overline{\mathrm{SNR}}_k$).

## Source correspondence

* Section IV.A, lines 878–888: `Papers.arxiv_2304_04163.shannonThreshold`,
  `Papers.arxiv_2304_04163.depSlopeParam`,
  `Papers.arxiv_2304_04163.hasDerivAt_urllcDep_shannonThreshold`,
  `Papers.arxiv_2304_04163.snrLow`, `Papers.arxiv_2304_04163.snrUp`,
  `Papers.arxiv_2304_04163.omegaDepApprox`, `Papers.arxiv_2304_04163.omegaDepVerbatim`.
* Section IV.A, lines 893–916: `Papers.arxiv_2304_04163.expSnrCdf`,
  `Papers.arxiv_2304_04163.cdf_expMeasure_inv_eq_expSnrCdf`,
  `Papers.arxiv_2304_04163.hasLaw_robotSnr_of_stdComplexGaussian`,
  `Papers.arxiv_2304_04163.integral_omegaDepApprox_expMeasure`,
  `Papers.arxiv_2304_04163.exists_verbatim_ibp_expSnrCdf_gt_one`,
  `Papers.arxiv_2304_04163.exactHighSnrExpectedDep`,
  `Papers.arxiv_2304_04163.highSnrExpectedDep`,
  `Papers.arxiv_2304_04163.half_mul_integral_linearized_expSnrCdf`,
  `Papers.arxiv_2304_04163.mul_integral_linearized_expSnrCdf`,
  `Papers.arxiv_2304_04163.mul_integral_expSnrCdf_le_highSnrExpectedDep`.

## Formalization Notes

* In Section IV.A (lines 878–888), the middle linear branch of $\Omega(\mathrm{SNR}_u)$ is
  printed as $\frac{1}{2} - \frac{1}{2\chi_u}(\mathrm{SNR}_u - \gamma_u)$ rather than
  $\frac{1}{2} - \frac{\chi_u}{2}(\mathrm{SNR}_u - \gamma_u)$ across the interval
  $[\gamma_u - 1/\chi_u, \gamma_u + 1/\chi_u]$, leaving a jump at $\mathrm{SNR}_{\mathrm{up}}$
  whenever $\chi_u^2 \neq 1$ (`verbatim_linear_branch_at_snrUp_eq_zero_iff`).
* In Section IV.A (Eqs. (31) and (33), lines 898 & 912), the integration-by-parts prefactor is
  written as $\chi_k$ instead of
  $-\Omega'(x) = \chi_k / 2$ (yielding $2\gamma_k / \overline{\mathrm{SNR}}_k$ instead of
  $\gamma_k / \overline{\mathrm{SNR}}_k$ under linearization). With the unhalved prefactor
  $\chi_k$, the integral expression can exceed $1$ even when $0 < \mathrm{SNR}_{\mathrm{low}}$
  (`exists_verbatim_ibp_expSnrCdf_gt_one`), whereas the exact expectation of `omegaDepApprox`
  always lies in $[0, 1]$ (`integral_omegaDepApprox_expMeasure_le_one`). We preserve
  `highSnrExpectedDep = 2 * γ / snrBar` for direct fidelity with Section IV.B.2's downstream
  formulas alongside `exactHighSnrExpectedDep = γ / snrBar`.
-/

public section

namespace Papers.arxiv_2304_04163

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Interval

/-! ### Section IV.A: Shannon Threshold, Slope Parameter, and Piecewise Linear DEP -/

/-- Shannon threshold SNR $\gamma_* = 2^{R_*} - 1$ around which the finite-blocklength URLLC
decoding error probability is linearized. -/
@[nolint defsWithUnderscore]
noncomputable def shannonThreshold (R : ℝ) : ℝ :=
  (2 : ℝ) ^ R - 1

/-- Definitional unfolding of `shannonThreshold`. -/
theorem shannonThreshold_def (R : ℝ) :
    shannonThreshold R = (2 : ℝ) ^ R - 1 := by
  rfl

/-- For any positive coding rate $R > 0$, the Shannon threshold $\gamma_* = 2^R - 1$ is strictly
positive. -/
theorem shannonThreshold_pos {R : ℝ} (hR : 0 < R) :
    0 < shannonThreshold R := by
  rw [shannonThreshold_def]
  have h : (1 : ℝ) < (2 : ℝ) ^ R := Real.one_lt_rpow (by norm_num) hR
  linarith

/-- For any nonnegative coding rate $R \ge 0$, the Shannon threshold is nonnegative. -/
theorem shannonThreshold_nonneg {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ shannonThreshold R := by
  rw [shannonThreshold_def]
  have h : (1 : ℝ) ≤ (2 : ℝ) ^ R := Real.one_le_rpow (by norm_num) hR
  linarith

/-- The Shannon threshold $R \mapsto 2^R - 1$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_shannonThreshold : StrictMono shannonThreshold := by
  intro R₁ R₂ h
  rw [shannonThreshold_def, shannonThreshold_def]
  linarith [Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h]

/-- Magnitude parameter $\chi_* = \sqrt{\frac{b_*}{2\pi}}(2^{2R_*} - 1)^{-1/2}$ of the first-order
Taylor approximation of the finite-blocklength URLLC decoding error probability at the Shannon
threshold. -/
@[nolint defsWithUnderscore]
noncomputable def depSlopeParam (b R : ℝ) : ℝ :=
  Real.sqrt (b / (2 * Real.pi)) * ((2 : ℝ) ^ (2 * R) - 1) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `depSlopeParam`. -/
theorem depSlopeParam_def (b R : ℝ) :
    depSlopeParam b R =
      Real.sqrt (b / (2 * Real.pi)) * ((2 : ℝ) ^ (2 * R) - 1) ^ (-(1 / 2 : ℝ)) := by
  rfl

/-- For positive blocklength $b > 0$ and positive coding rate $R > 0$, the DEP slope parameter
$\chi_*$ is strictly positive. -/
theorem depSlopeParam_pos {b R : ℝ} (hb : 0 < b) (hR : 0 < R) :
    0 < depSlopeParam b R := by
  rw [depSlopeParam_def]
  have hsqrt : 0 < Real.sqrt (b / (2 * Real.pi)) :=
    Real.sqrt_pos.mpr (div_pos hb (by positivity))
  have h2R : (1 : ℝ) < (2 : ℝ) ^ (2 * R) :=
    Real.one_lt_rpow (by norm_num) (by linarith)
  have hrpow : 0 < ((2 : ℝ) ^ (2 * R) - 1) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_pos_of_pos (by linarith) _
  exact mul_pos hsqrt hrpow

/-- Exact first-order derivative of `urllcDep F b` at the Shannon threshold
$\gamma = 2^{R} - 1$ ($R = F/b > 0$, $b > 0$): differentiating $Q(f(b, \mathrm{SNR}))$ with
respect to $\mathrm{SNR}$ at $\mathrm{SNR} = \gamma$ yields
$-\chi = -\mathrm{depSlopeParam}\, b\, R$. -/
theorem hasDerivAt_urllcDep_shannonThreshold {F b : ℝ} (hF : 0 < F) (hb : 0 < b) :
    HasDerivAt (urllcDep F b) (-depSlopeParam b (codingRate F b))
      (shannonThreshold (codingRate F b)) := by
  let R := codingRate F b
  let γ := shannonThreshold R
  have hR : 0 < R := codingRate_pos hF hb
  have hγ : 0 < γ := shannonThreshold_pos hR
  have h1γ : 0 < 1 + γ := by linarith
  have hV : 0 < channelDispersion γ := channelDispersion_pos hγ
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hsq : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ 2) (2 * (1 + γ)) γ := by
    have h1 := ((hasDerivAt_id γ).const_add 1).fun_pow 2
    convert h1 using 1
    · rfl
    · simp only [id_eq]
      norm_num
  have h_inv_sq_deriv : HasDerivAt (fun x : ℝ ↦ ((1 + x) ^ 2)⁻¹)
      (-(2 * (1 + γ)) / ((1 + γ) ^ 2) ^ 2) γ :=
    hsq.inv (pow_ne_zero 2 h1γ.ne')
  have hV_deriv : HasDerivAt channelDispersion
      ((2 * (1 + γ)) / ((1 + γ) ^ 2) ^ 2) γ := by
    have hsub := h_inv_sq_deriv.const_sub 1
    have heq : (fun x : ℝ ↦ 1 - ((1 + x) ^ 2)⁻¹) = channelDispersion := by
      ext x
      rw [channelDispersion_def, zpow_neg, zpow_two]
      ring
    rw [heq] at hsub
    convert hsub using 1
    ring
  have hdiv_deriv : HasDerivAt (fun x : ℝ ↦ b / channelDispersion x)
      (-(b * ((2 * (1 + γ)) / ((1 + γ) ^ 2) ^ 2)) / channelDispersion γ ^ 2) γ := by
    have hd := (hasDerivAt_const γ b).fun_div hV_deriv hV.ne'
    simpa only [zero_mul, zero_sub] using hd
  have hsqrt_deriv := (Real.hasDerivAt_sqrt (div_pos hb hV).ne').comp γ hdiv_deriv
  have hlog_deriv : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x) - R * Real.log 2)
      ((1 + γ)⁻¹) γ := by
    have h1 := ((hasDerivAt_id γ).const_add 1).log h1γ.ne'
    simpa only [Function.comp_def, id_eq, one_div, mul_one] using h1.sub_const (R * Real.log 2)
  have hlog_at_γ : Real.log (1 + γ) - R * Real.log 2 = 0 := by
    have h1 : 1 + γ = (2 : ℝ) ^ R := by
      dsimp only [γ, shannonThreshold]
      ring
    rw [h1, Real.log_rpow (by norm_num), sub_self]
  have hscore_eq : (fun x : ℝ ↦ Real.sqrt (b / channelDispersion x) *
      (Real.log (1 + x) - R * Real.log 2)) = urllcScore F b := by
    ext x
    rw [urllcScore_def, Real.logb, mul_assoc, sub_mul, div_mul_cancel₀ _ hlog2]
  have hscore_deriv : HasDerivAt (urllcScore F b)
      (Real.sqrt (b / channelDispersion γ) * (1 + γ)⁻¹) γ := by
    have hmul := hsqrt_deriv.fun_mul hlog_deriv
    convert hmul using 1
    · exact hscore_eq.symm
    · simp only [Function.comp_apply, hlog_at_γ, mul_zero, zero_add]
  have hQ_deriv : HasDerivAt gaussianQ (-gaussianPDFReal 0 1 0) (urllcScore F b γ) := by
    have hzero : urllcScore F b γ = 0 := urllcScore_two_rpow_codingRate_sub_one F b
    rw [hzero]
    exact hasDerivAt_gaussianQ 0
  have hcomp := hQ_deriv.comp γ hscore_deriv
  have hdep_eq : (fun x : ℝ ↦ gaussianQ (urllcScore F b x)) = urllcDep F b := by
    ext x; rw [urllcDep_def]
  convert hcomp using 1
  · exact hdep_eq.symm
  have h1γ_rpow : 1 + γ = (2 : ℝ) ^ R := by
    dsimp only [γ, shannonThreshold]
    ring
  have h2R_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * R) := Real.one_lt_rpow (by norm_num) (by linarith)
  have h2R_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * R) - 1 := by linarith
  have h2R_sq : ((2 : ℝ) ^ R) ^ 2 = (2 : ℝ) ^ (2 * R) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    ring_nf
  have h2R_sub : (1 : ℝ) - ((2 : ℝ) ^ (2 * R))⁻¹ =
      ((2 : ℝ) ^ (2 * R) - 1) / (2 : ℝ) ^ (2 * R) := by
    field_simp [h2R_gt.ne']
  have hV_eq : channelDispersion γ = ((2 : ℝ) ^ (2 * R) - 1) / ((2 : ℝ) ^ R) ^ 2 := by
    rw [channelDispersion_def, h1γ_rpow, zpow_neg, zpow_two, ← sq, h2R_sq, h2R_sub, ← h2R_sq]
  have hratio : Real.sqrt (b / channelDispersion γ) * (1 + γ)⁻¹ =
      Real.sqrt b * ((2 : ℝ) ^ (2 * R) - 1) ^ (-(1 / 2 : ℝ)) := by
    rw [hV_eq, div_div_eq_mul_div, h1γ_rpow, Real.sqrt_div (by positivity),
      Real.sqrt_mul hb.le, Real.sqrt_sq (by positivity), ← div_eq_mul_inv, div_right_comm,
      mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (by norm_num) R).ne',
      Real.rpow_neg h2R_pos.le, ← div_eq_mul_inv, ← Real.sqrt_eq_rpow]
  rw [gaussianPDFReal_zero_one_zero, hratio, depSlopeParam_def,
    Real.sqrt_div hb.le]
  ring

/-- Lower SNR endpoint $\mathrm{SNR}_{\mathrm{low}} = \gamma_* - 1/\chi_*$ of the linear DEP
approximation interval. -/
@[nolint defsWithUnderscore]
noncomputable def snrLow (γ χ : ℝ) : ℝ :=
  γ - 1 / χ

/-- Definitional unfolding of `snrLow`. -/
theorem snrLow_def (γ χ : ℝ) :
    snrLow γ χ = γ - 1 / χ := by
  rfl

/-- Upper SNR endpoint $\mathrm{SNR}_{\mathrm{up}} = \gamma_* + 1/\chi_*$ of the linear DEP
approximation interval. -/
@[nolint defsWithUnderscore]
noncomputable def snrUp (γ χ : ℝ) : ℝ :=
  γ + 1 / χ

/-- Definitional unfolding of `snrUp`. -/
theorem snrUp_def (γ χ : ℝ) :
    snrUp γ χ = γ + 1 / χ := by
  rfl

/-- For $\chi > 0$, the lower SNR endpoint is strictly less than the Shannon threshold $\gamma$. -/
theorem snrLow_lt_gamma (γ : ℝ) {χ : ℝ} (hχ : 0 < χ) :
    snrLow γ χ < γ := by
  rw [snrLow_def]
  linarith [one_div_pos.mpr hχ]

/-- For $\chi > 0$, the Shannon threshold $\gamma$ is strictly less than the upper SNR endpoint. -/
theorem gamma_lt_snrUp (γ : ℝ) {χ : ℝ} (hχ : 0 < χ) :
    γ < snrUp γ χ := by
  rw [snrUp_def]
  linarith [one_div_pos.mpr hχ]

/-- For $\chi > 0$, the lower SNR endpoint is strictly less than the upper SNR endpoint. -/
theorem snrLow_lt_snrUp (γ : ℝ) {χ : ℝ} (hχ : 0 < χ) :
    snrLow γ χ < snrUp γ χ :=
  lt_trans (snrLow_lt_gamma γ hχ) (gamma_lt_snrUp γ hχ)

/-- Width $\mathrm{SNR}_{\mathrm{up}} - \mathrm{SNR}_{\mathrm{low}} = 2/\chi$ of the linear DEP
transition region. -/
theorem snrUp_sub_snrLow (γ χ : ℝ) :
    snrUp γ χ - snrLow γ χ = 2 / χ := by
  rw [snrUp_def, snrLow_def]
  ring

/-- Continuous piecewise-linear decoding error probability approximation $\Omega(\mathrm{SNR})$
interpolating linearly from $1$ at $\mathrm{SNR}_{\mathrm{low}} = \gamma - 1/\chi$ to $0$ at
$\mathrm{SNR}_{\mathrm{up}} = \gamma + 1/\chi$ with midpoint value $1/2$ at $\gamma$ and slope
$-\chi/2$. -/
@[nolint defsWithUnderscore]
noncomputable def omegaDepApprox (γ χ snr : ℝ) : ℝ :=
  if snr ≤ snrLow γ χ then 1
  else if snrUp γ χ ≤ snr then 0
  else 1 / 2 - (χ / 2) * (snr - γ)

/-- Definitional unfolding of `omegaDepApprox`. -/
theorem omegaDepApprox_def (γ χ snr : ℝ) :
    omegaDepApprox γ χ snr =
      if snr ≤ snrLow γ χ then 1
      else if snrUp γ χ ≤ snr then 0
      else 1 / 2 - (χ / 2) * (snr - γ) := by
  rfl

/-- Below or at $\mathrm{SNR}_{\mathrm{low}}$, `omegaDepApprox` saturates at `1`. -/
theorem omegaDepApprox_of_le_snrLow {γ χ snr : ℝ} (h : snr ≤ snrLow γ χ) :
    omegaDepApprox γ χ snr = 1 := by
  simp [omegaDepApprox_def, h]

/-- At the lower endpoint $\mathrm{SNR}_{\mathrm{low}}$, `omegaDepApprox` evaluates to `1`. -/
@[simp, grind =]
theorem omegaDepApprox_snrLow (γ χ : ℝ) :
    omegaDepApprox γ χ (snrLow γ χ) = 1 :=
  omegaDepApprox_of_le_snrLow le_rfl

/-- Above or at $\mathrm{SNR}_{\mathrm{up}}$ (with $\chi > 0$), `omegaDepApprox` vanishes. -/
theorem omegaDepApprox_of_snrUp_le {γ χ snr : ℝ} (hχ : 0 < χ) (h : snrUp γ χ ≤ snr) :
    omegaDepApprox γ χ snr = 0 := by
  have hnot : ¬ snr ≤ snrLow γ χ := not_le.mpr (lt_of_lt_of_le (snrLow_lt_snrUp γ hχ) h)
  simp [omegaDepApprox_def, hnot, h]

/-- At the upper endpoint $\mathrm{SNR}_{\mathrm{up}}$ (with $\chi > 0$), `omegaDepApprox`
evaluates to `0`. -/
@[simp, grind =]
theorem omegaDepApprox_snrUp (γ : ℝ) {χ : ℝ} (hχ : 0 < χ) :
    omegaDepApprox γ χ (snrUp γ χ) = 0 :=
  omegaDepApprox_of_snrUp_le hχ le_rfl

/-- Strictly inside $(\mathrm{SNR}_{\mathrm{low}}, \mathrm{SNR}_{\mathrm{up}})$, `omegaDepApprox`
is given by the affine branch $\frac{1}{2} - \frac{\chi}{2}(\mathrm{SNR} - \gamma)$. -/
theorem omegaDepApprox_of_mem_Ioo {γ χ snr : ℝ}
    (hlow : snrLow γ χ < snr) (hup : snr < snrUp γ χ) :
    omegaDepApprox γ χ snr = 1 / 2 - (χ / 2) * (snr - γ) := by
  simp [omegaDepApprox_def, not_le.mpr hlow, not_le.mpr hup]

/-- On the half-open/closed transition interval $(\mathrm{SNR}_{\mathrm{low}},
\mathrm{SNR}_{\mathrm{up}}]$ (with $\chi > 0$), `omegaDepApprox` equals the affine branch
$\frac{1}{2} - \frac{\chi}{2}(\mathrm{SNR} - \gamma)$. -/
theorem omegaDepApprox_of_mem_Ioc {γ χ snr : ℝ} (hχ : 0 < χ)
    (hlow : snrLow γ χ < snr) (hup : snr ≤ snrUp γ χ) :
    omegaDepApprox γ χ snr = 1 / 2 - (χ / 2) * (snr - γ) := by
  rcases eq_or_lt_of_le hup with rfl | hlt
  · rw [omegaDepApprox_snrUp γ hχ, snrUp_def]
    have hχne : χ ≠ 0 := hχ.ne'
    field_simp [hχne]
    ring
  · exact omegaDepApprox_of_mem_Ioo hlow hlt

/-- On the closed transition interval $[\mathrm{SNR}_{\mathrm{low}}, \mathrm{SNR}_{\mathrm{up}}]$
(with $\chi > 0$), `omegaDepApprox` equals $\frac{1}{2} - \frac{\chi}{2}(\mathrm{SNR} - \gamma)$.
-/
theorem omegaDepApprox_of_mem_Icc {γ χ snr : ℝ} (hχ : 0 < χ)
    (hlow : snrLow γ χ ≤ snr) (hup : snr ≤ snrUp γ χ) :
    omegaDepApprox γ χ snr = 1 / 2 - (χ / 2) * (snr - γ) := by
  rcases eq_or_lt_of_le hlow with rfl | hlt
  · rw [omegaDepApprox_snrLow, snrLow_def]
    have hχne : χ ≠ 0 := hχ.ne'
    field_simp [hχne]
    ring
  · exact omegaDepApprox_of_mem_Ioc hχ hlt hup

/-- At the Shannon threshold $\mathrm{SNR} = \gamma$ (with $\chi > 0$), `omegaDepApprox` evaluates
to $1/2 = Q(0)$. -/
@[simp, grind =]
theorem omegaDepApprox_self (γ : ℝ) {χ : ℝ} (hχ : 0 < χ) :
    omegaDepApprox γ χ γ = 1 / 2 := by
  rw [omegaDepApprox_of_mem_Ioo (snrLow_lt_gamma γ hχ) (gamma_lt_snrUp γ hχ)]
  ring

/-- For $\chi > 0$, `omegaDepApprox` coincides everywhere with the clamped affine function
$\max(0, \min(1, \frac{1}{2} - \frac{\chi}{2}(\mathrm{SNR} - \gamma)))$. -/
theorem omegaDepApprox_eq_max_min {γ χ : ℝ} (hχ : 0 < χ) (snr : ℝ) :
    omegaDepApprox γ χ snr = max 0 (min 1 (1 / 2 - (χ / 2) * (snr - γ))) := by
  have hχne : χ ≠ 0 := hχ.ne'
  rw [omegaDepApprox_def]
  split_ifs with h1 h2
  · rw [snrLow_def] at h1
    have hsub : snr - γ ≤ -(1 / χ) := by linarith
    have hmul : (χ / 2) * (snr - γ) ≤ (χ / 2) * (-(1 / χ)) :=
      mul_le_mul_of_nonneg_left hsub (by positivity)
    have hsimp : (χ / 2) * (-(1 / χ)) = -(1 / 2) := by field_simp [hχne]
    rw [hsimp] at hmul
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  · rw [snrUp_def] at h2
    have hsub : 1 / χ ≤ snr - γ := by linarith
    have hmul : (χ / 2) * (1 / χ) ≤ (χ / 2) * (snr - γ) :=
      mul_le_mul_of_nonneg_left hsub (by positivity)
    have hsimp : (χ / 2) * (1 / χ) = 1 / 2 := by field_simp [hχne]
    rw [hsimp] at hmul
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  · push Not at h1 h2
    rw [snrLow_def] at h1
    rw [snrUp_def] at h2
    have hsub1 : -(1 / χ) < snr - γ := by linarith
    have hsub2 : snr - γ < 1 / χ := by linarith
    have hmul1 : (χ / 2) * (-(1 / χ)) < (χ / 2) * (snr - γ) :=
      mul_lt_mul_of_pos_left hsub1 (by positivity)
    have hmul2 : (χ / 2) * (snr - γ) < (χ / 2) * (1 / χ) :=
      mul_lt_mul_of_pos_left hsub2 (by positivity)
    have hsimp1 : (χ / 2) * (-(1 / χ)) = -(1 / 2) := by field_simp [hχne]
    have hsimp2 : (χ / 2) * (1 / χ) = 1 / 2 := by field_simp [hχne]
    rw [hsimp1] at hmul1
    rw [hsimp2] at hmul2
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- For $\chi > 0$, `omegaDepApprox γ χ` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_omegaDepApprox {γ χ : ℝ} (hχ : 0 < χ) :
    Continuous (omegaDepApprox γ χ) := by
  have h : omegaDepApprox γ χ =
      fun snr ↦ max 0 (min 1 (1 / 2 - (χ / 2) * (snr - γ))) :=
    funext (omegaDepApprox_eq_max_min hχ)
  rw [h]
  fun_prop

/-- For $\chi > 0$, `omegaDepApprox γ χ` is monotonically nonincreasing (`Antitone`) on
$\mathbb{R}$. -/
theorem antitone_omegaDepApprox {γ χ : ℝ} (hχ : 0 < χ) :
    Antitone (omegaDepApprox γ χ) := by
  intro x y hxy
  rw [omegaDepApprox_eq_max_min hχ x, omegaDepApprox_eq_max_min hχ y]
  refine max_le_max le_rfl (min_le_min le_rfl ?_)
  have hmul : (χ / 2) * (x - γ) ≤ (χ / 2) * (y - γ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- For $\chi > 0$, `omegaDepApprox γ χ` is nonnegative for all real arguments. -/
theorem omegaDepApprox_nonneg {γ χ : ℝ} (hχ : 0 < χ) (snr : ℝ) :
    0 ≤ omegaDepApprox γ χ snr := by
  rw [omegaDepApprox_eq_max_min hχ]
  exact le_max_left 0 _

/-- For $\chi > 0$, `omegaDepApprox γ χ` is bounded above by `1` for all real arguments. -/
theorem omegaDepApprox_le_one {γ χ : ℝ} (hχ : 0 < χ) (snr : ℝ) :
    omegaDepApprox γ χ snr ≤ 1 := by
  rw [omegaDepApprox_eq_max_min hχ]
  exact max_le (by norm_num) (min_le_left 1 _)

/-- For $\chi > 0$, `omegaDepApprox γ χ snr` always lies in the unit interval $[0, 1]$. -/
theorem omegaDepApprox_mem_Icc {γ χ : ℝ} (hχ : 0 < χ) (snr : ℝ) :
    omegaDepApprox γ χ snr ∈ Set.Icc 0 1 :=
  ⟨omegaDepApprox_nonneg hχ snr, omegaDepApprox_le_one hχ snr⟩

/-- For $\chi > 0$, `omegaDepApprox γ χ` is strictly decreasing on the closed transition interval
$[\mathrm{SNR}_{\mathrm{low}}, \mathrm{SNR}_{\mathrm{up}}]$. -/
theorem strictAntiOn_omegaDepApprox {γ χ : ℝ} (hχ : 0 < χ) :
    StrictAntiOn (omegaDepApprox γ χ) (Set.Icc (snrLow γ χ) (snrUp γ χ)) := by
  intro x hx y hy hxy
  rw [omegaDepApprox_of_mem_Icc hχ hx.1 hx.2, omegaDepApprox_of_mem_Icc hχ hy.1 hy.2]
  have hmul : (χ / 2) * (x - γ) < (χ / 2) * (y - γ) :=
    mul_lt_mul_of_pos_left (by linarith) (by positivity)
  linarith

/-- Verbatim piecewise DEP formula with middle affine branch factor $\frac{1}{2\chi}$ instead of
$\frac{\chi}{2}$. -/
@[nolint defsWithUnderscore]
noncomputable def omegaDepVerbatim (γ χ snr : ℝ) : ℝ :=
  if snr ≤ snrLow γ χ then 1
  else if snrUp γ χ ≤ snr then 0
  else 1 / 2 - (1 / (2 * χ)) * (snr - γ)

/-- Definitional unfolding of `omegaDepVerbatim`. -/
theorem omegaDepVerbatim_def (γ χ snr : ℝ) :
    omegaDepVerbatim γ χ snr =
      if snr ≤ snrLow γ χ then 1
      else if snrUp γ χ ≤ snr then 0
      else 1 / 2 - (1 / (2 * χ)) * (snr - γ) := by
  rfl

/-- Evaluating the verbatim middle linear branch $\frac{1}{2} - \frac{1}{2\chi}(\mathrm{SNR} -
\gamma)$ at the upper endpoint $\mathrm{SNR}_{\mathrm{up}} = \gamma + 1/\chi$ yields
$\frac{1}{2} - \frac{1}{2\chi^2}$. -/
theorem verbatim_linear_branch_at_snrUp (γ χ : ℝ) :
    1 / 2 - (1 / (2 * χ)) * (snrUp γ χ - γ) = 1 / 2 - 1 / (2 * χ ^ 2) := by
  rw [snrUp_def]
  ring

/-- For $\chi \neq 0$, the verbatim middle linear branch matches the upper branch value $0$ at
$\mathrm{SNR}_{\mathrm{up}} = \gamma + 1/\chi$ if and only if $\chi^2 = 1$. -/
theorem verbatim_linear_branch_at_snrUp_eq_zero_iff (γ : ℝ) {χ : ℝ} (hχ : χ ≠ 0) :
    1 / 2 - (1 / (2 * χ)) * (snrUp γ χ - γ) = 0 ↔ χ ^ 2 = 1 := by
  rw [verbatim_linear_branch_at_snrUp]
  have hsq : χ ^ 2 ≠ 0 := pow_ne_zero 2 hχ
  have hid : (1 / 2 - 1 / (2 * χ ^ 2)) * (2 * χ ^ 2) = χ ^ 2 - 1 := by field_simp [hsq]
  constructor
  · intro h
    have h0 : (1 / 2 - 1 / (2 * χ ^ 2)) * (2 * χ ^ 2) = 0 := by rw [h, zero_mul]
    linarith
  · intro h
    rw [h]
    norm_num

/-- At $\chi = 2$, the verbatim middle linear branch evaluated at $\mathrm{SNR}_{\mathrm{up}}$
equals $3/8 \neq 0$, demonstrating a jump discontinuity of size $3/8$ at the upper endpoint. -/
theorem verbatim_linear_branch_at_snrUp_counterexample (γ : ℝ) :
    1 / 2 - (1 / (2 * (2 : ℝ))) * (snrUp γ 2 - γ) = 3 / 8 ∧ (3 / 8 : ℝ) ≠ 0 := by
  rw [verbatim_linear_branch_at_snrUp]
  norm_num

/-! ### Section IV.A: Rayleigh-Fading UtG SNR Law, IBP, and High-SNR Expected DEP -/

/-- Exponential cumulative distribution function
$F_{\mathrm{SNR}_k}(x) = (1 - e^{-x/\overline{\mathrm{SNR}}_k}) \mathbf{1}_{(0, \infty)}(x)$
of the instantaneous UtG SNR under Rayleigh small-scale fading. -/
@[nolint defsWithUnderscore]
noncomputable def expSnrCdf (snrBar x : ℝ) : ℝ :=
  if 0 < x then 1 - Real.exp (-x / snrBar) else 0

/-- Definitional unfolding of `expSnrCdf`. -/
theorem expSnrCdf_def (snrBar x : ℝ) :
    expSnrCdf snrBar x = if 0 < x then 1 - Real.exp (-x / snrBar) else 0 := by
  rfl

/-- For $x \le 0$, the exponential SNR CDF vanishes. -/
@[simp, grind =]
theorem expSnrCdf_of_le_zero (snrBar : ℝ) {x : ℝ} (hx : x ≤ 0) :
    expSnrCdf snrBar x = 0 := by
  simp [expSnrCdf_def, not_lt.mpr hx]

/-- For $x > 0$, the exponential SNR CDF equals $1 - \exp(-x / \overline{\mathrm{SNR}}_k)$. -/
theorem expSnrCdf_of_pos (snrBar : ℝ) {x : ℝ} (hx : 0 < x) :
    expSnrCdf snrBar x = 1 - Real.exp (-x / snrBar) := by
  simp [expSnrCdf_def, hx]

/-- For positive average SNR $\overline{\mathrm{SNR}}_k > 0$, `expSnrCdf` is nonnegative everywhere
on $\mathbb{R}$. -/
theorem expSnrCdf_nonneg {snrBar : ℝ} (hsnr : 0 < snrBar) (x : ℝ) :
    0 ≤ expSnrCdf snrBar x := by
  rw [expSnrCdf_def]
  split_ifs with hx
  · have hneg : -x / snrBar ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hsnr.le
    linarith [Real.exp_le_one_iff.mpr hneg]
  · exact le_rfl

/-- The exponential SNR CDF never exceeds `1`. -/
theorem expSnrCdf_le_one (snrBar x : ℝ) :
    expSnrCdf snrBar x ≤ 1 := by
  rw [expSnrCdf_def]
  split_ifs with hx
  · linarith [Real.exp_pos (-x / snrBar)]
  · norm_num

/-- For positive average SNR $\overline{\mathrm{SNR}}_k > 0$, `expSnrCdf snrBar` is monotonically
nondecreasing on $\mathbb{R}$. -/
theorem monotone_expSnrCdf {snrBar : ℝ} (hsnr : 0 < snrBar) :
    Monotone (expSnrCdf snrBar) := by
  intro x y hxy
  by_cases hx : 0 < x
  · have hy : 0 < y := lt_of_lt_of_le hx hxy
    rw [expSnrCdf_of_pos snrBar hx, expSnrCdf_of_pos snrBar hy]
    have hdiv : -y / snrBar ≤ -x / snrBar :=
      div_le_div_of_nonneg_right (by linarith) hsnr.le
    linarith [Real.exp_le_exp.mpr hdiv]
  · rw [expSnrCdf_of_le_zero snrBar (not_lt.mp hx)]
    exact expSnrCdf_nonneg hsnr y

/-- Exact bridge between `expSnrCdf snrBar` and the CDF of Mathlib's exponential distribution
`ProbabilityTheory.expMeasure snrBar⁻¹` for every `x : ℝ`. -/
theorem cdf_expMeasure_inv_eq_expSnrCdf {snrBar : ℝ} (hsnr : 0 < snrBar) (x : ℝ) :
    ProbabilityTheory.cdf (expMeasure snrBar⁻¹) x = expSnrCdf snrBar x := by
  rw [cdf_expMeasure_eq (inv_pos.mpr hsnr), expSnrCdf_def]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [ite_eq_right (not_le.mpr hx), ite_eq_right (not_lt.mpr hx.le)]
  · simp
  · rw [ite_eq_left hx.le, ite_eq_left hx, neg_div, inv_mul_eq_div]

/-- Rayleigh small-scale fading law for the instantaneous UtG SNR: if the normalized small-scale
Rayleigh fading coefficient $h : \Omega \to \mathbb{C}$ follows `stdComplexGaussianMeasure`
($\mathcal{CN}(0, 1)$), and $P_u > 0$, $g_k^L \neq 0$, $\sigma_k^2 > 0$, then the instantaneous
UtG SNR `robotSnr Pu (gL * h ω) σkSq` has exponential law `expMeasure (robotSnr Pu gL σkSq)⁻¹`. -/
theorem hasLaw_robotSnr_of_stdComplexGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → ℂ} (hh : HasLaw h stdComplexGaussianMeasure P) {Pu σkSq : ℝ} (hPu : 0 < Pu)
    (hσ : 0 < σkSq) {gL : ℂ} (hg : gL ≠ 0) :
    HasLaw (fun ω ↦ robotSnr Pu (gL * h ω) σkSq)
      (expMeasure (robotSnr Pu gL σkSq)⁻¹) P := by
  have hsnr : 0 < robotSnr Pu gL σkSq := by
    rw [robotSnr_def]
    exact div_pos (mul_pos hPu (sq_pos_of_pos (norm_pos_iff.mpr hg))) hσ
  have heq : (fun ω ↦ robotSnr Pu (gL * h ω) σkSq) =
      fun ω ↦ robotSnr Pu gL σkSq * ‖h ω‖ ^ 2 := by
    ext ω
    rw [robotSnr_def, robotSnr_def, norm_mul, mul_pow]
    ring
  rw [heq]
  exact hasLaw_mul_norm_sq_of_stdComplexGaussian hh hsnr

/-- Consequently, the tail probability `P.real {ω | robotSnr Pu (gL * h ω) σkSq ≤ x}` of the
Rayleigh-faded UtG SNR equals `expSnrCdf (robotSnr Pu gL σkSq) x`. -/
theorem prob_robotSnr_le_eq_expSnrCdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → ℂ} (hh : HasLaw h stdComplexGaussianMeasure P) {Pu σkSq : ℝ} (hPu : 0 < Pu)
    (hσ : 0 < σkSq) {gL : ℂ} (hg : gL ≠ 0) (x : ℝ) :
    P.real {ω | robotSnr Pu (gL * h ω) σkSq ≤ x} =
      expSnrCdf (robotSnr Pu gL σkSq) x := by
  have hlaw := hasLaw_robotSnr_of_stdComplexGaussian hh hPu hσ hg
  have hsnr : 0 < robotSnr Pu gL σkSq := by
    rw [robotSnr_def]
    exact div_pos (mul_pos hPu (sq_pos_of_pos (norm_pos_iff.mpr hg))) hσ
  have _ : IsProbabilityMeasure (expMeasure (robotSnr Pu gL σkSq)⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr hsnr)
  rw [hlaw.measureReal_eq measurableSet_Iic]
  change (expMeasure (robotSnr Pu gL σkSq)⁻¹).real (Set.Iic x) =
    expSnrCdf (robotSnr Pu gL σkSq) x
  rw [← cdf_eq_real, cdf_expMeasure_inv_eq_expSnrCdf hsnr x]

/-- Exact integration-by-parts identity for the expected piecewise-linear DEP under the
exponential UtG SNR distribution (`expMeasure snrBar⁻¹`): for $0 < \chi$,
$0 < \overline{\mathrm{SNR}}$, and $0 \le \mathrm{SNR}_{\mathrm{low}} = \gamma - 1/\chi$,
$$\mathbb{E}[\Omega(\mathrm{SNR})] = \frac{\chi}{2}
  \int_{\mathrm{SNR}_{\mathrm{low}}}^{\mathrm{SNR}_{\mathrm{up}}}
  F_{\mathrm{SNR}}(x)\,\mathrm{d}x.$$ -/
theorem integral_omegaDepApprox_expMeasure {γ χ snrBar : ℝ}
    (hχ : 0 < χ) (hsnr : 0 < snrBar) (hlow : 0 ≤ snrLow γ χ) :
    ∫ x : ℝ, omegaDepApprox γ χ x ∂(expMeasure snrBar⁻¹) =
      (χ / 2) * ∫ x in (snrLow γ χ)..(snrUp γ χ), expSnrCdf snrBar x := by
  let r : ℝ := snrBar⁻¹
  have hr : 0 < r := inv_pos.mpr hsnr
  let a : ℝ := snrLow γ χ
  let b : ℝ := snrUp γ χ
  have hab : a < b := snrLow_lt_snrUp γ hχ
  have h0b : 0 < b := lt_of_le_of_lt hlow hab
  have hcont_ω : Continuous (omegaDepApprox γ χ) := continuous_omegaDepApprox hχ
  let g : ℝ → ℝ := fun x ↦ (r * Real.exp (-(r * x))) * omegaDepApprox γ χ x
  have hcont_g : Continuous g := by fun_prop
  have hg_zero : ∀ x ∈ Set.Ioi b, g x = 0 := by
    intro x hx
    simp only [g, omegaDepApprox_of_snrUp_le hχ (le_of_lt hx), mul_zero]
  have hint_ioc : IntegrableOn g (Set.Ioc 0 b) volume := hcont_g.integrableOn_Ioc
  have hint_ioi : IntegrableOn g (Set.Ioi b) volume :=
    (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ioi b) volume).congr_fun
      (fun x hx ↦ (hg_zero x hx).symm) measurableSet_Ioi
  have hunion : Set.Ioc 0 b ∪ Set.Ioi b = Set.Ioi 0 := by
    ext x
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro (⟨h0x, _⟩ | hbx)
      · exact h0x
      · exact lt_trans h0b hbx
    · intro hx
      by_cases hxb : x ≤ b
      · exact Or.inl ⟨hx, hxb⟩
      · exact Or.inr (lt_of_not_ge hxb)
  have hdisj : Disjoint (Set.Ioc 0 b) (Set.Ioi b) := Set.Ioc_disjoint_Ioi le_rfl
  have h_to_interval : ∫ x : ℝ, omegaDepApprox γ χ x ∂(expMeasure r) = ∫ x in (0 : ℝ)..b, g x := by
    rw [integral_expMeasure_eq_integral_Ioi hr (omegaDepApprox γ χ)]
    simp only [smul_eq_mul]
    change ∫ x in Set.Ioi 0, g x = ∫ x in (0 : ℝ)..b, g x
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hint_ioc hint_ioi,
      setIntegral_eq_zero_of_forall_eq_zero hg_zero, add_zero,
      ← intervalIntegral.integral_of_le h0b.le]
  have h_split : ∫ x in (0 : ℝ)..b, g x =
      (∫ x in (0 : ℝ)..a, g x) + ∫ x in a..b, g x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_g.intervalIntegrable 0 a) (hcont_g.intervalIntegrable a b)).symm
  let F : ℝ → ℝ := fun x ↦ 1 - Real.exp (-(r * x))
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (r * Real.exp (-(r * x))) x := by
    intro x
    have h1 := ((hasDerivAt_id x).const_mul (-r)).exp
    have h2 := h1.const_sub 1
    convert h2 using 1
    · ext t; simp [F, neg_mul]
    · simp only [id_eq, neg_mul, mul_one]; ring
  have h_first : ∫ x in (0 : ℝ)..a, g x = F a := by
    have hcongr : ∫ x in (0 : ℝ)..a, g x = ∫ x in (0 : ℝ)..a, r * Real.exp (-(r * x)) := by
      refine intervalIntegral.integral_congr (fun x hx ↦ ?_)
      rw [Set.uIcc_of_le hlow] at hx
      simp [g, omegaDepApprox_of_le_snrLow hx.2]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF_deriv x)
      ((by fun_prop : Continuous fun x ↦ r * Real.exp (-(r * x))).intervalIntegrable 0 a)]
    simp [F]
  let u : ℝ → ℝ := fun x ↦ 1 / 2 - (χ / 2) * (x - γ)
  have hu_deriv : ∀ x : ℝ, HasDerivAt u (-(χ / 2)) x := by
    intro x
    have h1 := ((hasDerivAt_id x).sub_const γ).const_mul (χ / 2)
    have h2 := h1.const_sub (1 / 2)
    convert h2 using 1
    · ext t; simp [u]
    · ring
  have hu_a : u a = 1 := by
    dsimp only [u, a]
    rw [snrLow_def]
    field_simp [hχ.ne']
    ring
  have hu_b : u b = 0 := by
    dsimp only [u, b]
    rw [snrUp_def]
    field_simp [hχ.ne']
    ring
  have h_second : ∫ x in a..b, g x = -F a + (χ / 2) * ∫ x in a..b, F x := by
    have hcongr : ∫ x in a..b, g x = ∫ x in a..b, u x * (r * Real.exp (-(r * x))) := by
      refine intervalIntegral.integral_congr (fun x hx ↦ ?_)
      rw [Set.uIcc_of_le hab.le] at hx
      simp only [g, u, omegaDepApprox_of_mem_Icc hχ hx.1 hx.2, mul_comm]
    rw [hcongr]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := u) (v := F) (u' := fun _ ↦ -(χ / 2)) (v' := fun x ↦ r * Real.exp (-(r * x)))
      (by fun_prop) (by fun_prop) (fun x _ ↦ hu_deriv x) (fun x _ ↦ hF_deriv x)
      (continuous_const.intervalIntegrable a b)
      ((by fun_prop : Continuous fun x ↦ r * Real.exp (-(r * x))).intervalIntegrable a b)
    rw [hibp, hu_b, hu_a, zero_mul, one_mul, intervalIntegral.integral_const_mul, zero_sub]
    ring
  have hF_cdf : ∫ x in a..b, F x = ∫ x in a..b, expSnrCdf snrBar x := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
    refine setIntegral_congr_fun measurableSet_Ioc (fun x hx ↦ ?_)
    have hx_pos : 0 < x := lt_of_le_of_lt hlow hx.1
    rw [expSnrCdf_of_pos snrBar hx_pos]
    simp only [F, r, neg_div, inv_mul_eq_div]
  rw [h_to_interval, h_split, h_first, h_second, hF_cdf]
  ring

/-- Because `0 ≤ omegaDepApprox γ χ x ≤ 1` everywhere and `expMeasure snrBar⁻¹` is a
probability measure, the exact expected piecewise-linear DEP always lies in $[0, 1]$ (in
particular $\frac{\chi}{2}\int_{\mathrm{SNR}_{\mathrm{low}}}^{\mathrm{SNR}_{\mathrm{up}}}
F_{\mathrm{SNR}}(x)\,\mathrm{d}x \le 1$). -/
theorem integral_omegaDepApprox_expMeasure_le_one {γ χ snrBar : ℝ}
    (hχ : 0 < χ) (hsnr : 0 < snrBar) :
    ∫ x : ℝ, omegaDepApprox γ χ x ∂(expMeasure snrBar⁻¹) ≤ 1 := by
  let μ := expMeasure snrBar⁻¹
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure (inv_pos.mpr hsnr)
  have hint : Integrable (omegaDepApprox γ χ) μ :=
    Integrable.of_bound (continuous_omegaDepApprox hχ).aestronglyMeasurable 1
      (ae_of_all _ (fun x ↦ by
        rw [Real.norm_of_nonneg (omegaDepApprox_nonneg hχ x)]
        exact omegaDepApprox_le_one hχ x))
  have hle : ∫ x : ℝ, omegaDepApprox γ χ x ∂μ ≤ ∫ _ : ℝ, (1 : ℝ) ∂μ :=
    integral_mono hint (integrable_const (1 : ℝ)) (omegaDepApprox_le_one hχ)
  simpa only [integral_const, probReal_univ, smul_eq_mul, mul_one] using hle

/-- Pushforward version of `integral_omegaDepApprox_expMeasure`: for a Rayleigh-faded UtG channel
$g_k = g_k^L h_k$ with `HasLaw h stdComplexGaussianMeasure P`, `P`-expectation of
`omegaDepApprox γ χ (robotSnr Pu (gL * h ω) σkSq)` equals
$\frac{\chi}{2} \int_{\mathrm{SNR}_{\mathrm{low}}}^{\mathrm{SNR}_{\mathrm{up}}}
F_{\mathrm{SNR}}(x)\,\mathrm{d}x$. -/
theorem integral_omegaDepApprox_robotSnr_of_stdComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → ℂ} (hh : HasLaw h stdComplexGaussianMeasure P)
    {Pu σkSq γ χ : ℝ} (hPu : 0 < Pu) (hσ : 0 < σkSq) {gL : ℂ} (hg : gL ≠ 0)
    (hχ : 0 < χ) (hlow : 0 ≤ snrLow γ χ) :
    ∫ ω : Ω, omegaDepApprox γ χ (robotSnr Pu (gL * h ω) σkSq) ∂P =
      (χ / 2) * ∫ x in (snrLow γ χ)..(snrUp γ χ),
        expSnrCdf (robotSnr Pu gL σkSq) x := by
  have hlaw := hasLaw_robotSnr_of_stdComplexGaussian hh hPu hσ hg
  have hsnr : 0 < robotSnr Pu gL σkSq := by
    rw [robotSnr_def]
    exact div_pos (mul_pos hPu (sq_pos_of_pos (norm_pos_iff.mpr hg))) hσ
  have hmap := integral_map (μ := P)
    (φ := fun ω ↦ robotSnr Pu (gL * h ω) σkSq) (f := omegaDepApprox γ χ)
    hlaw.aemeasurable (continuous_omegaDepApprox hχ).aestronglyMeasurable
  rw [hlaw.map_eq] at hmap
  rw [← hmap, integral_omegaDepApprox_expMeasure hχ hsnr hlow]

/-- Counterexample showing that omitting the factor $1/2$ in Eq. `(31)`:
$\chi \int_{\gamma - 1/\chi}^{\gamma + 1/\chi} F_{\mathrm{SNR}}(x)\,\mathrm{d}x$ can strictly
exceed $1$ even on valid positive parameters with $0 < \mathrm{SNR}_{\mathrm{low}}$ (here
$\gamma = 3$, $\chi = 1$, $\overline{\mathrm{SNR}} = 1$, giving value $> 4/3 > 1$, whereas
$\mathbb{E}[\Omega(\mathrm{SNR})] \le 1$). -/
theorem exists_verbatim_ibp_expSnrCdf_gt_one :
    1 < (1 : ℝ) * ∫ x in (snrLow 3 1)..(snrUp 3 1), expSnrCdf 1 x := by
  have hlow : snrLow 3 1 = 2 := by rw [snrLow_def]; norm_num
  have hup : snrUp 3 1 = 4 := by rw [snrUp_def]; norm_num
  rw [hlow, hup, one_mul]
  have hexp2 : (3 : ℝ) < Real.exp 2 := by
    linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
  have hbound : ∀ x ∈ Set.Icc (2 : ℝ) 4, (2 / 3 : ℝ) ≤ 1 - Real.exp (-x / 1) := by
    intro x hx
    rw [div_one]
    have h1 : Real.exp (-x) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith [hx.1])
    have h2 : Real.exp (-2) < 1 / 3 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
      linarith
    linarith
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (2 / 3 : ℝ)) volume 2 4 :=
    continuous_const.intervalIntegrable 2 4
  have hint2 : IntervalIntegrable (fun x ↦ 1 - Real.exp (-x / 1)) volume 2 4 :=
    (by fun_prop : Continuous fun x ↦ 1 - Real.exp (-x / 1)).intervalIntegrable 2 4
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (2 : ℝ) ≤ 4) hint1 hint2
    (by simpa [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 4)] using hbound)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hcongr : ∫ x in (2 : ℝ)..4, (1 - Real.exp (-x / 1)) =
      ∫ x in (2 : ℝ)..4, expSnrCdf 1 x := by
    refine intervalIntegral.integral_congr (fun x hx ↦ ?_)
    rw [Set.uIcc_of_le (by norm_num)] at hx
    exact (expSnrCdf_of_pos 1 (lt_of_lt_of_le (by norm_num) hx.1)).symm
  linarith

/-- Corrected linearized expected decoding error probability approximation
$\gamma_k / \overline{\mathrm{SNR}}_k$ obtained from the exact IBP prefactor $\chi_k / 2$
multiplying $\int_{\gamma_k - 1/\chi_k}^{\gamma_k + 1/\chi_k} (x / \overline{\mathrm{SNR}}_k)\,
\mathrm{d}x$. -/
@[nolint defsWithUnderscore]
noncomputable def exactHighSnrExpectedDep (γ snrBar : ℝ) : ℝ :=
  γ / snrBar

/-- Definitional unfolding of `exactHighSnrExpectedDep`. -/
theorem exactHighSnrExpectedDep_def (γ snrBar : ℝ) :
    exactHighSnrExpectedDep γ snrBar = γ / snrBar := by
  rfl

/-- High-SNR linearized expected decoding error probability approximation
$\bar{\varepsilon}_k \approx 2\gamma_k / \overline{\mathrm{SNR}}_k$ printed in Eq. (33)
(line 912) and used throughout Section IV.B.2. -/
@[nolint defsWithUnderscore]
noncomputable def highSnrExpectedDep (γ snrBar : ℝ) : ℝ :=
  2 * γ / snrBar

/-- Definitional unfolding of `highSnrExpectedDep`. -/
theorem highSnrExpectedDep_def (γ snrBar : ℝ) :
    highSnrExpectedDep γ snrBar = 2 * γ / snrBar := by
  rfl

/-- For $\gamma > 0$ and $\overline{\mathrm{SNR}}_k > 0$, the high-SNR expected DEP is strictly
positive. -/
theorem highSnrExpectedDep_pos {γ snrBar : ℝ} (hγ : 0 < γ) (hsnr : 0 < snrBar) :
    0 < highSnrExpectedDep γ snrBar := by
  rw [highSnrExpectedDep_def]
  positivity

/-- Exact linearized integral identity with the true IBP prefactor $\chi / 2$:
$\frac{\chi}{2} \int_{\gamma - 1/\chi}^{\gamma + 1/\chi} (x / \overline{\mathrm{SNR}}_k)\,
\mathrm{d}x = \gamma / \overline{\mathrm{SNR}}_k$ for every $\chi \neq 0$. -/
theorem half_mul_integral_linearized_expSnrCdf (γ : ℝ) {χ : ℝ} (hχ : χ ≠ 0) (snrBar : ℝ) :
    (χ / 2) * (∫ x in (γ - 1 / χ)..(γ + 1 / χ), (x / snrBar)) =
      exactHighSnrExpectedDep γ snrBar := by
  rw [intervalIntegral.integral_div, integral_id, exactHighSnrExpectedDep_def]
  field_simp [hχ]
  ring

/-- High-SNR linearized integral identity matching the paper's prefactor $\chi$:
$\chi \int_{\gamma - 1/\chi}^{\gamma + 1/\chi} (x / \overline{\mathrm{SNR}}_k)\,\mathrm{d}x =
2\gamma / \overline{\mathrm{SNR}}_k$ for every $\chi \neq 0$. -/
theorem mul_integral_linearized_expSnrCdf (γ : ℝ) {χ : ℝ} (hχ : χ ≠ 0) (snrBar : ℝ) :
    χ * (∫ x in (γ - 1 / χ)..(γ + 1 / χ), (x / snrBar)) = highSnrExpectedDep γ snrBar := by
  rw [intervalIntegral.integral_div, integral_id, highSnrExpectedDep_def]
  field_simp [hχ]
  ring

/-- For positive average SNR $\overline{\mathrm{SNR}}_k > 0$ and nonnegative argument $x \ge 0$,
$1 - \exp(-x / \overline{\mathrm{SNR}}_k)$ lies in $[0, x / \overline{\mathrm{SNR}}_k]$. -/
theorem one_sub_exp_neg_div_mem_Icc {snrBar x : ℝ} (hsnr : 0 < snrBar) (hx : 0 ≤ x) :
    1 - Real.exp (-x / snrBar) ∈ Set.Icc 0 (x / snrBar) := by
  refine ⟨?_, ?_⟩
  · have hneg : -x / snrBar ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hsnr.le
    linarith [Real.exp_le_one_iff.mpr hneg]
  · have h := Real.add_one_le_exp (-(x / snrBar))
    rw [neg_div]
    linarith

/-- For positive average SNR $\overline{\mathrm{SNR}}_k > 0$ and nonnegative argument $x \ge 0$,
$1 - \exp(-x / \overline{\mathrm{SNR}}_k) \le x / \overline{\mathrm{SNR}}_k$. -/
theorem one_sub_exp_neg_div_le {snrBar x : ℝ} (hsnr : 0 < snrBar) (hx : 0 ≤ x) :
    1 - Real.exp (-x / snrBar) ≤ x / snrBar :=
  (one_sub_exp_neg_div_mem_Icc hsnr hx).2

/-- Exact upper bound on the expected piecewise-linear DEP under the exponential UtG SNR law:
$\mathbb{E}[\Omega(\mathrm{SNR}_k)] \le \gamma_k / \overline{\mathrm{SNR}}_k$. -/
theorem integral_omegaDepApprox_expMeasure_le_exactHighSnrExpectedDep {γ χ snrBar : ℝ}
    (hχ : 0 < χ) (hsnr : 0 < snrBar) (hlow : 0 ≤ snrLow γ χ) :
    ∫ x : ℝ, omegaDepApprox γ χ x ∂(expMeasure snrBar⁻¹) ≤
      exactHighSnrExpectedDep γ snrBar := by
  rw [integral_omegaDepApprox_expMeasure hχ hsnr hlow,
    ← half_mul_integral_linearized_expSnrCdf γ hχ.ne' snrBar]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hab : snrLow γ χ ≤ snrUp γ χ := (snrLow_lt_snrUp γ hχ).le
  have hint1 : IntervalIntegrable (expSnrCdf snrBar) volume (snrLow γ χ) (snrUp γ χ) := by
    have hcont : IntervalIntegrable (fun x ↦ 1 - Real.exp (-x / snrBar)) volume
        (snrLow γ χ) (snrUp γ χ) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    refine hcont.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    rw [Set.uIoc_of_le hab] at hx
    exact (expSnrCdf_of_pos snrBar (lt_of_le_of_lt hlow hx.1)).symm
  have hint2 : IntervalIntegrable (fun x ↦ x / snrBar) volume (snrLow γ χ) (snrUp γ χ) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  refine intervalIntegral.integral_mono_on hab hint1 hint2 (fun x hx ↦ ?_)
  by_cases hxp : 0 < x
  · rw [expSnrCdf_of_pos snrBar hxp]
    exact one_sub_exp_neg_div_le hsnr hxp.le
  · have hx0 : x = 0 := le_antisymm (not_lt.mp hxp) (le_trans hlow hx.1)
    subst hx0
    simp

/-- For $\chi > 0$, $\overline{\mathrm{SNR}}_k > 0$, and $0 \le \gamma - 1/\chi$, the integral
$\chi \int_{\gamma - 1/\chi}^{\gamma + 1/\chi} (1 - e^{-x/\overline{\mathrm{SNR}}_k})\,\mathrm{d}x$
is bounded above by `highSnrExpectedDep γ snrBar = 2 * γ / snrBar`. -/
theorem mul_integral_expSnrCdf_le_highSnrExpectedDep {γ χ snrBar : ℝ}
    (hχ : 0 < χ) (hsnr : 0 < snrBar) (hlow : 0 ≤ γ - 1 / χ) :
    χ * (∫ x in (γ - 1 / χ)..(γ + 1 / χ), (1 - Real.exp (-x / snrBar))) ≤
      highSnrExpectedDep γ snrBar := by
  rw [← mul_integral_linearized_expSnrCdf γ hχ.ne' snrBar]
  refine mul_le_mul_of_nonneg_left ?_ hχ.le
  have hab : γ - 1 / χ ≤ γ + 1 / χ := by linarith [one_div_pos.mpr hχ]
  have hint1 : IntervalIntegrable (fun x ↦ 1 - Real.exp (-x / snrBar)) volume
      (γ - 1 / χ) (γ + 1 / χ) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint2 : IntervalIntegrable (fun x ↦ x / snrBar) volume
      (γ - 1 / χ) (γ + 1 / χ) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  exact intervalIntegral.integral_mono_on hab hint1 hint2
    (fun x hx ↦ one_sub_exp_neg_div_le hsnr (le_trans hlow hx.1))

end Papers.arxiv_2304_04163
end
