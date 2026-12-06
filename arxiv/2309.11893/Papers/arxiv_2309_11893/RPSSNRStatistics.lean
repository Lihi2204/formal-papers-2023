module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Selimis, Kostas P. Peppas, George
   C. Alexandropoulos, Fotis I. Lazarakis, "On the Performance Analysis of RIS-Empowered
   Communications Over Nakagami-m Fading", arXiv:2309.11893 (v1),
   https://arxiv.org/abs/2309.11893. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.PfaffExtension
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2309_11893.SystemModel
public import TauCeti.Probability.Distributions.Nakagami.Basic
public import TauCeti.Probability.Distributions.Nakagami.Moments
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# End-to-End SNR Statistics for Random Phase Shifting (RPS)

This module formalizes the double Nakagami-$m$ moment formulas, global Hankel transforms, decay
estimates, and large-$N$ exponential asymptotics from Section III of
Selimis, Peppas, Alexandropoulos, and Lazarakis, *On the Performance Analysis of RIS-Empowered
Communications Over Nakagami-$m$ Fading* (`arXiv:2309.11893v1`). See
`Papers.arxiv_2309_11893.RPSInversion` for the single-integral PDF/CDF relation, moment
extraction at $t = 0$, and Rayleigh integrability results.

## Main declarations

- `doubleNakagamiScale` & `doubleNakagamiMoment`: Cascaded scale factor $\Lambda_n$ and $k$-th
  moment $\mu_{X_n}(k)$ of $X_n = |h_n||g_n|$ (Eq. (4)), proved via
  `integral_rpow_mul_of_hasLaw_nakagamiMeasure`.
- `nakagamiHankelTransform` & `doubleNakagamiHankelTransform`: Closed-form Hankel transforms
  $\Phi_{|h_d|}(t) = {}_1F_1(m_{h_d}; 1; -\frac{1}{4}\Lambda_d t^2)$ and
  $\Phi_{X_n}(t) = {}_2F_1(m_{h_n}, m_{g_n}; 1; -\frac{1}{4}\Lambda_n t^2)$ (Eqs. (6a)–(6b)),
  proved globally for all $t \in \mathbb{R}$ via `hankelTransform_nakagamiPDFReal_eq_kummerM`
  and `hankelTransform_doubleNakagami_eq_ordinaryHypergeometric`.
- `rpsCharacteristicHankel` & `rpsCharacteristicHankelNoDirect`: Product Hankel characteristic
  functions $\mathcal{H}(t)$ with and without a direct link (Eq. (5)).
- `doubleNakagamiHankelTransform_abs_le`, `doubleNakagamiHankelTransform_abs_le_rpow`, and
  `integrableOn_mul_rpsCharacteristicHankel_noDirect`: Global polynomial-logarithmic and power
  decay bounds for $\Phi_{X_n}(t)$, and integrability of $t \mapsto t\,\|\mathcal{H}(t)\|$ on
  $(0, \infty)$ when $\sum_{n \in s} \min(m_{h_n}, m_{g_n}) > 1$.
- `rpsLargeNVariance`, `rpsLargeNExpRate`, `rpsLargeN_gaussian_sq_sum_law`: Large-$N$
  exponential distribution of $|Y|^2$ under CLT Gaussian quadratures (Section III).

## Source correspondence

- Eq. (4) (`RISCOMMLsubmitted.tex:101`): `doubleNakagamiScale`, `doubleNakagamiMoment`,
  `integral_rpow_mul_of_hasLaw_nakagamiMeasure`.
- Eqs. (5)–(6) (`RISCOMMLsubmitted.tex:118-131`): `nakagamiHankelTransform`,
  `doubleNakagamiHankelTransform`, `rpsCharacteristicHankel`, `rpsCharacteristicHankelNoDirect`,
  `hankelTransform_nakagamiPDFReal_eq_kummerM`,
  `hankelTransform_doubleNakagami_eq_ordinaryHypergeometric`.
- Large-$N$ RPS (`RISCOMMLsubmitted.tex:141-143`): `rpsLargeNVariance`, `rpsLargeNExpRate`,
  `rpsLargeN_gaussian_sq_sum_law`.

## Formalization Notes

1. Eq. (6a) (`RISCOMMLsubmitted.tex:125`) prints ${}_1F_1(m_{h_d}; 1; -0.25 \Lambda_d t)$ with
   $t$ instead of $t^2$; `hankelTransform_nakagamiPDFReal_eq_kummerM` establishes the exact $t^2$
   law and `nakagamiHankelTransform_erratum_counterexample` refutes the linear-$t$ exponent at
   $t = 2$.
-/

namespace Papers.arxiv_2309_11893

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Nat Topology NNReal

public section

/-! ### Double Nakagami-$m$ Moments (Section III, Eq. (4)) -/

/-- Cascaded scale parameter $\Lambda_n = \frac{\Omega_{h_n}\Omega_{g_n}}{m_{h_n} m_{g_n}}$
(Section III, Eq. (4)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def doubleNakagamiScale (mH mG ΩH ΩG : ℝ) : ℝ :=
  (ΩH * ΩG) / (mH * mG)

/-- Unfolding lemma for `doubleNakagamiScale`. -/
theorem doubleNakagamiScale_def (mH mG ΩH ΩG : ℝ) :
    doubleNakagamiScale mH mG ΩH ΩG = (ΩH * ΩG) / (mH * mG) :=
  rfl

/-- Positivity of `doubleNakagamiScale` when all parameters are positive. -/
theorem doubleNakagamiScale_pos {mH mG ΩH ΩG : ℝ} (hmH : 0 < mH) (hmG : 0 < mG)
    (hΩH : 0 < ΩH) (hΩG : 0 < ΩG) :
    0 < doubleNakagamiScale mH mG ΩH ΩG := by
  unfold doubleNakagamiScale
  positivity

/-- Closed-form $k$-th moment $\mu_{X_n}(k) = \Lambda_n^{k/2}
\frac{\Gamma(m_{h_n} + k/2)\Gamma(m_{g_n} + k/2)}{\Gamma(m_{h_n})\Gamma(m_{g_n})}$
of a double Nakagami-$m$ random variable $X_n = |h_n||g_n|$ (Section III, Eq. (4)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def doubleNakagamiMoment (mH mG ΩH ΩG k : ℝ) : ℝ :=
  doubleNakagamiScale mH mG ΩH ΩG ^ (k / 2) *
    (Real.Gamma (mH + k / 2) * Real.Gamma (mG + k / 2)) / (Real.Gamma mH * Real.Gamma mG)

/-- Unfolding lemma for `doubleNakagamiMoment`. -/
theorem doubleNakagamiMoment_def (mH mG ΩH ΩG k : ℝ) :
    doubleNakagamiMoment mH mG ΩH ΩG k =
      doubleNakagamiScale mH mG ΩH ΩG ^ (k / 2) *
        (Real.Gamma (mH + k / 2) * Real.Gamma (mG + k / 2)) / (Real.Gamma mH * Real.Gamma mG) :=
  rfl

/-- Second moment of a double Nakagami-$m$ variable equals $\Omega_h \Omega_g$
(Eq. (4) at $k = 2$). -/
theorem doubleNakagamiMoment_two {mH mG ΩH ΩG : ℝ} (hmH : 0 < mH) (hmG : 0 < mG) :
    doubleNakagamiMoment mH mG ΩH ΩG 2 = ΩH * ΩG := by
  unfold doubleNakagamiMoment doubleNakagamiScale
  have h1 : (2 : ℝ) / 2 = 1 := by norm_num
  rw [h1, rpow_one, Real.Gamma_add_one hmH.ne', Real.Gamma_add_one hmG.ne']
  have hΓH : Real.Gamma mH ≠ 0 := (Real.Gamma_pos_of_pos hmH).ne'
  have hΓG : Real.Gamma mG ≠ 0 := (Real.Gamma_pos_of_pos hmG).ne'
  field_simp [hmH.ne', hmG.ne', hΓH, hΓG]

/-- Exact $k$-th moment of the product $X_n = H_n G_n$ of independent Nakagami-$m$ random variables
$H_n \sim \mathrm{Nakagami}(m_{h_n}, \Omega_{h_n})$ and
$G_n \sim \mathrm{Nakagami}(m_{g_n}, \Omega_{g_n})$ for all $k > -2 \min(m_{h_n}, m_{g_n})$
(Section III, Eq. (4)). -/
theorem integral_rpow_mul_of_hasLaw_nakagamiMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {H G : Ω₀ → ℝ} {mH mG ΩH ΩG k : ℝ}
    (hmH : 0 < mH) (hmG : 0 < mG) (hΩH : 0 < ΩH) (hΩG : 0 < ΩG)
    (hkH : -2 * mH < k) (hkG : -2 * mG < k)
    (hH : HasLaw H (TauCeti.Probability.nakagamiMeasure mH ΩH) P)
    (hG : HasLaw G (TauCeti.Probability.nakagamiMeasure mG ΩG) P)
    (hindep : IndepFun H G P) :
    ∫ ω, (H ω * G ω) ^ k ∂P = doubleNakagamiMoment mH mG ΩH ΩG k := by
  have hH_pos : ∀ᵐ ω ∂P, 0 < H ω :=
    (hH.ae_iff measurableSet_Ioi.mem).mpr (TauCeti.Probability.ae_pos_nakagamiMeasure mH ΩH)
  have hG_pos : ∀ᵐ ω ∂P, 0 < G ω :=
    (hG.ae_iff measurableSet_Ioi.mem).mpr (TauCeti.Probability.ae_pos_nakagamiMeasure mG ΩG)
  have hae_mul : (fun ω ↦ (H ω * G ω) ^ k) =ᵐ[P] fun ω ↦ H ω ^ k * G ω ^ k := by
    filter_upwards [hH_pos, hG_pos] with ω hωH hωG; exact mul_rpow hωH.le hωG.le
  rw [integral_congr_ae hae_mul]
  have hm : Measurable fun x : ℝ ↦ x ^ k := measurable_id.pow_const k
  have hintH : Integrable (fun ω ↦ H ω ^ k) P :=
    (integrable_map_measure hm.aestronglyMeasurable hH.aemeasurable).mp (by
      rw [hH.map_eq]
      exact (TauCeti.Probability.integrable_rpow_nakagamiMeasure_iff hmH hΩH k).mpr hkH)
  have hintG : Integrable (fun ω ↦ G ω ^ k) P :=
    (integrable_map_measure hm.aestronglyMeasurable hG.aemeasurable).mp (by
      rw [hG.map_eq]
      exact (TauCeti.Probability.integrable_rpow_nakagamiMeasure_iff hmG hΩG k).mpr hkG)
  have hindep_pow : IndepFun (fun ω ↦ H ω ^ k) (fun ω ↦ G ω ^ k) P := hindep.comp hm hm
  have hIH : ∫ ω, H ω ^ k ∂P =
      (ΩH / mH) ^ (k / 2) * Real.Gamma (mH + k / 2) / Real.Gamma mH :=
    (hH.integral_comp hm.aestronglyMeasurable).trans
      (TauCeti.Probability.integral_rpow_nakagamiMeasure hmH hΩH hkH)
  have hIG : ∫ ω, G ω ^ k ∂P =
      (ΩG / mG) ^ (k / 2) * Real.Gamma (mG + k / 2) / Real.Gamma mG :=
    (hG.integral_comp hm.aestronglyMeasurable).trans
      (TauCeti.Probability.integral_rpow_nakagamiMeasure hmG hΩG hkG)
  rw [hindep_pow.integral_fun_mul_eq_mul_integral hintH.1 hintG.1, hIH, hIG]
  unfold doubleNakagamiMoment doubleNakagamiScale
  rw [show (ΩH / mH) ^ (k / 2) * Real.Gamma (mH + k / 2) / Real.Gamma mH *
      ((ΩG / mG) ^ (k / 2) * Real.Gamma (mG + k / 2) / Real.Gamma mG) =
      ((ΩH / mH) ^ (k / 2) * (ΩG / mG) ^ (k / 2)) *
        (Real.Gamma (mH + k / 2) * Real.Gamma (mG + k / 2)) /
        (Real.Gamma mH * Real.Gamma mG) by ring,
    ← mul_rpow (by positivity) (by positivity),
    show (ΩH / mH) * (ΩG / mG) = (ΩH * ΩG) / (mH * mG) by ring]

/-- Natural-number moment specialization of `integral_rpow_mul_of_hasLaw_nakagamiMeasure`
(Section III, Eq. (4)). -/
theorem integral_pow_mul_of_hasLaw_nakagamiMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {H G : Ω₀ → ℝ} {mH mG ΩH ΩG : ℝ}
    (hmH : 0 < mH) (hmG : 0 < mG) (hΩH : 0 < ΩH) (hΩG : 0 < ΩG) (k : ℕ)
    (hH : HasLaw H (TauCeti.Probability.nakagamiMeasure mH ΩH) P)
    (hG : HasLaw G (TauCeti.Probability.nakagamiMeasure mG ΩG) P)
    (hindep : IndepFun H G P) :
    ∫ ω, (H ω * G ω) ^ k ∂P = doubleNakagamiMoment mH mG ΩH ΩG k := by
  rw [show (fun ω ↦ (H ω * G ω) ^ k) = fun ω ↦ (H ω * G ω) ^ (k : ℝ) by ext ω; rw [rpow_natCast]]
  exact integral_rpow_mul_of_hasLaw_nakagamiMeasure hmH hmG hΩH hΩG
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    hH hG hindep

/-! ### Hankel Transforms of Nakagami-$m$ and Double Nakagami-$m$ Densities (Eq. (6)) -/

/-- Hankel transform $\Phi_{|h_d|}(t) = {}_1F_1(m_{h_d}; 1; -\frac{1}{4}\Lambda_d t^2)$
of a Nakagami-$m$ envelope with parameters $(m, \Omega)$ and $\Lambda = \Omega / m$
(Section III, Eq. (6a)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def nakagamiHankelTransform (m Ω t : ℝ) : ℝ :=
  Real.kummerM m 1 (-0.25 * (Ω / m) * t ^ 2)

/-- Unfolding lemma for `nakagamiHankelTransform`. -/
theorem nakagamiHankelTransform_def (m Ω t : ℝ) :
    nakagamiHankelTransform m Ω t = Real.kummerM m 1 (-0.25 * (Ω / m) * t ^ 2) :=
  rfl

/-- At $t = 0$, `nakagamiHankelTransform m Ω 0 = 1`. -/
@[simp]
theorem nakagamiHankelTransform_zero (m Ω : ℝ) :
    nakagamiHankelTransform m Ω 0 = 1 := by
  simp [nakagamiHankelTransform_def]

/-- Hankel transform $\Phi_{X_n}(t) = {}_2F_1(m_{h_n}, m_{g_n}; 1; -\frac{1}{4}\Lambda_n t^2)$
of a double Nakagami-$m$ envelope $X_n = |h_n||g_n|$ represented globally on $\mathbb{R}$ via
its Pfaff analytic continuation `Real.ordinaryHypergeometricPfaff` (Section III, Eq. (6b)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def doubleNakagamiHankelTransform (mH mG ΩH ΩG t : ℝ) : ℝ :=
  Real.ordinaryHypergeometricPfaff mH mG 1
    (-0.25 * doubleNakagamiScale mH mG ΩH ΩG * t ^ 2)

/-- Unfolding lemma for `doubleNakagamiHankelTransform`. -/
theorem doubleNakagamiHankelTransform_def (mH mG ΩH ΩG t : ℝ) :
    doubleNakagamiHankelTransform mH mG ΩH ΩG t =
      Real.ordinaryHypergeometricPfaff mH mG 1
        (-0.25 * doubleNakagamiScale mH mG ΩH ΩG * t ^ 2) :=
  rfl

/-- At $t = 0$, `doubleNakagamiHankelTransform mH mG ΩH ΩG 0 = 1`. -/
@[simp]
theorem doubleNakagamiHankelTransform_zero (mH mG ΩH ΩG : ℝ) :
    doubleNakagamiHankelTransform mH mG ΩH ΩG 0 = 1 := by
  simp [doubleNakagamiHankelTransform_def]

/-- Within the convergence disk $|0.25 \Lambda_n t^2| < 1$, `doubleNakagamiHankelTransform`
coincides with the hypergeometric power series `ordinaryHypergeometric`. -/
theorem doubleNakagamiHankelTransform_eq_ordinaryHypergeometric {mH mG ΩH ΩG t : ℝ}
    (hmH : 0 < mH) (hmG : 0 < mG) (hΩH : 0 < ΩH) (hΩG : 0 < ΩG)
    (ht : |0.25 * doubleNakagamiScale mH mG ΩH ΩG * t ^ 2| < 1) :
    doubleNakagamiHankelTransform mH mG ΩH ΩG t =
      ordinaryHypergeometric mH mG 1 (-0.25 * doubleNakagamiScale mH mG ΩH ΩG * t ^ 2) := by
  have hΛ : 0 < doubleNakagamiScale mH mG ΩH ΩG := doubleNakagamiScale_pos hmH hmG hΩH hΩG
  have hx1 : -1 < -0.25 * doubleNakagamiScale mH mG ΩH ΩG * t ^ 2 := by
    have := (abs_lt.mp ht).2
    linarith
  have hx2 : -0.25 * doubleNakagamiScale mH mG ΩH ΩG * t ^ 2 < 1 / 2 := by
    have : 0 ≤ 0.25 * doubleNakagamiScale mH mG ΩH ΩG * t ^ 2 := by positivity
    linarith
  have hc : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  exact Real.ordinaryHypergeometricPfaff_eq_of_Ioo mH mG hc hx1 hx2

/-- Link symmetry `(mH, ΩH) ↔ (mG, ΩG)` for `doubleNakagamiHankelTransform` on all `t : ℝ`. -/
theorem doubleNakagamiHankelTransform_symm {mH mG ΩH ΩG : ℝ}
    (hmH : 0 < mH) (hmG : 0 < mG) (hΩH : 0 < ΩH) (hΩG : 0 < ΩG) (t : ℝ) :
    doubleNakagamiHankelTransform mH mG ΩH ΩG t =
      doubleNakagamiHankelTransform mG mH ΩG ΩH t := by
  have hΛ : 0 < doubleNakagamiScale mH mG ΩH ΩG := doubleNakagamiScale_pos hmH hmG hΩH hΩG
  have hΛ_sym : doubleNakagamiScale mH mG ΩH ΩG = doubleNakagamiScale mG mH ΩG ΩH := by
    rw [doubleNakagamiScale_def, doubleNakagamiScale_def]; ring
  have hx2 : -0.25 * doubleNakagamiScale mH mG ΩH ΩG * t ^ 2 < 1 / 2 := by
    have : 0 ≤ 0.25 * doubleNakagamiScale mH mG ΩH ΩG * t ^ 2 := by positivity
    linarith
  have hc : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  rw [doubleNakagamiHankelTransform_def, doubleNakagamiHankelTransform_def, hΛ_sym]
  exact Real.ordinaryHypergeometricPfaff_symm mH mG hc (by rwa [hΛ_sym] at hx2)

/-- Closed-form Rayleigh-product ($m_h = m_g = 1$) double Nakagami Hankel transform:
$\Phi_{X_n}(t) = (1 + \frac{1}{4}\Omega_h\Omega_g t^2)^{-1}$ for all $t \in \mathbb{R}$. -/
theorem doubleNakagamiHankelTransform_one_one (ΩH ΩG t : ℝ) :
    doubleNakagamiHankelTransform 1 1 ΩH ΩG t = (1 + 0.25 * (ΩH * ΩG) * t ^ 2)⁻¹ := by
  rw [doubleNakagamiHankelTransform_def, Real.ordinaryHypergeometricPfaff_def,
    doubleNakagamiScale_def]
  have hterm : ordinaryHypergeometric (1 : ℝ) 0 1
      (-0.25 * (ΩH * ΩG / (1 * 1)) * t ^ 2 / (-0.25 * (ΩH * ΩG / (1 * 1)) * t ^ 2 - 1)) = 1 := by
    rw [ordinaryHypergeometric_symm, ordinaryHypergeometric_eq_tsum]
    dsimp only
    rw [tsum_eq_single 0 fun n hn ↦ by
      have hp : (ascPochhammer ℝ n).eval 0 = 0 := by
        rw [ascPochhammer_eval_eq_zero_iff]
        exact ⟨0, Nat.pos_of_ne_zero hn, by simp⟩
      simp [hp]]
    simp
  rw [sub_self, hterm, mul_one,
    show 1 - -0.25 * (ΩH * ΩG / (1 * 1)) * t ^ 2 = 1 + 0.25 * (ΩH * ΩG) * t ^ 2 by ring,
    Real.rpow_neg_one]

private lemma hasSum_besselJ_zero_real (u : ℝ) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * (u / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2))
      (Real.besselJ 0 u) := by
  have hc := Complex.hasSum_besselJ_natCast 0 (u : ℂ)
  have hre := Complex.reCLM.hasSum hc
  have h0 : Complex.reCLM (Complex.besselJ ((0 : ℕ) : ℂ) (u : ℂ)) = Real.besselJ 0 u := by
    rw [Nat.cast_zero, Real.besselJ_def]
    rfl
  rw [h0] at hre
  refine hre.congr_fun fun j ↦ ?_
  simp only [Complex.reCLM_apply, add_zero]
  have hnum :
      (-1 : ℂ) ^ j * ((u : ℂ) / 2) ^ (2 * j) / ((j.factorial : ℂ) * (j.factorial : ℂ)) =
      (((-1 : ℝ) ^ j * (u / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hnum, Complex.ofReal_re]

private lemma ascPochhammer_eval_one (j : ℕ) :
    (ascPochhammer ℝ j).eval (1 : ℝ) = (j.factorial : ℝ) := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma ofReal_ascPochhammer_eval (a : ℝ) (j : ℕ) :
    (ascPochhammer ℂ j).eval (a : ℂ) = (((ascPochhammer ℝ j).eval a : ℝ) : ℂ) := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast
    rfl

private lemma hasSum_real_kummerM (a : ℝ) {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (x : ℝ) :
    HasSum (fun j : ℕ ↦ (ascPochhammer ℝ j).eval a /
      ((ascPochhammer ℝ j).eval b * (j.factorial : ℝ)) * x ^ j) (Real.kummerM a b x) := by
  have hbC : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast hb n
  have hc := Complex.hasSum_kummerM (a : ℂ) hbC (x : ℂ)
  have hre := Complex.reCLM.hasSum hc
  rw [Complex.reCLM_apply, ← Real.kummerM_def] at hre
  refine hre.congr_fun fun j ↦ ?_
  simp only [Complex.reCLM_apply]
  have hnum :
      (ascPochhammer ℂ j).eval (a : ℂ) /
        ((ascPochhammer ℂ j).eval (b : ℂ) * (j.factorial : ℂ)) * (x : ℂ) ^ j =
      (((ascPochhammer ℝ j).eval a /
        ((ascPochhammer ℝ j).eval b * (j.factorial : ℝ)) * x ^ j : ℝ) : ℂ) := by
    rw [ofReal_ascPochhammer_eval a j, ofReal_ascPochhammer_eval b j]
    push_cast
    rfl
  rw [hnum, Complex.ofReal_re]

private lemma gamma_add_natCast_eq_pochhammer {m : ℝ} (hm : 0 < m) (j : ℕ) :
    Real.Gamma (m + (j : ℝ)) = (ascPochhammer ℝ j).eval m * Real.Gamma m := by
  induction j with
  | zero => simp
  | succ k ih =>
    have hmk : m + (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hsucc : m + ((k + 1 : ℕ) : ℝ) = (m + (k : ℝ)) + 1 := by push_cast; ring
    rw [hsucc, Real.Gamma_add_one hmk, ih, ascPochhammer_succ_eval]
    ring

private lemma integral_nakagamiPDFReal_pow (m Ω : ℝ) (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ k * TauCeti.Probability.nakagamiPDFReal m Ω x =
      ∫ x, x ^ k ∂TauCeti.Probability.nakagamiMeasure m Ω := by
  rw [TauCeti.Probability.nakagamiMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_nakagamiPDF m Ω)
      (ae_of_all _ fun x ↦ by simp [TauCeti.Probability.nakagamiPDF_eq_ofReal])]
  have h_ae :
      (fun x ↦ (TauCeti.Probability.nakagamiPDF m Ω x).toReal • x ^ k) =ᵐ[volume]
        Set.indicator (Ioi 0) (fun x ↦ x ^ k * TauCeti.Probability.nakagamiPDFReal m Ω x) := by
    filter_upwards with x
    rw [TauCeti.Probability.toReal_nakagamiPDF, smul_eq_mul, mul_comm]
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx,
        TauCeti.Probability.nakagamiPDFReal_of_nonpos (not_lt.mp hx), mul_zero]
  rw [integral_congr_ae h_ae, integral_indicator measurableSet_Ioi]

private lemma nakagami_even_moment_pochhammer {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) (j : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ (2 * j) * TauCeti.Probability.nakagamiPDFReal m Ω x =
      (Ω / m) ^ j * ((ascPochhammer ℝ j).eval m) := by
  rw [integral_nakagamiPDFReal_pow m Ω (2 * j),
    TauCeti.Probability.integral_pow_nakagamiMeasure hm hΩ (2 * j)]
  have hpow : (Ω / m) ^ (((2 * j : ℕ) : ℝ) / 2) = (Ω / m) ^ j := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero, rpow_natCast]
  have hgam : Real.Gamma (m + ((2 * j : ℕ) : ℝ) / 2) =
      (ascPochhammer ℝ j).eval m * Real.Gamma m := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero]
    exact gamma_add_natCast_eq_pochhammer hm j
  rw [hpow, hgam]
  have hΓ : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  field_simp [hΓ]

/-- Exact closed-form Hankel transform of the Nakagami-$m$ PDF:
$\Phi_{|h_d|}(t) = \int_0^\infty J_0(tx) f_{|h_d|}(x)\,\mathrm{d}x =
{}_1F_1(m; 1; -\frac{1}{4}\frac{\Omega}{m} t^2)$ (Section III, Eq. (6a), corrected $t^2$). -/
theorem hankelTransform_nakagamiPDFReal_eq_kummerM {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) (t : ℝ) :
    hankelTransform (TauCeti.Probability.nakagamiPDFReal m Ω) t =
      nakagamiHankelTransform m Ω t := by
  rw [hankelTransform_apply, nakagamiHankelTransform_def]
  let F : ℕ → ℝ → ℝ := fun j x ↦
    ((-1 : ℝ) ^ j * (t * x / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2)) *
      TauCeti.Probability.nakagamiPDFReal m Ω x
  have hrew : ∀ j : ℕ, F j = fun x ↦
      ((-1 : ℝ) ^ j * (t / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2)) *
        (x ^ (2 * j) * TauCeti.Probability.nakagamiPDFReal m Ω x) := fun j ↦ by
    ext x; dsimp only [F]
    rw [show t * x / 2 = t / 2 * x by ring, mul_pow]; ring
  have h_term_int : ∀ j : ℕ, ∫ x in Ioi (0 : ℝ), F j x =
      (ascPochhammer ℝ j).eval m / ((ascPochhammer ℝ j).eval (1 : ℝ) * (j.factorial : ℝ)) *
        (-0.25 * (Ω / m) * t ^ 2) ^ j := fun j ↦ by
    rw [hrew j, integral_const_mul, nakagami_even_moment_pochhammer hm hΩ j, ascPochhammer_eval_one]
    rw [show -0.25 * (Ω / m) * t ^ 2 = (-1 : ℝ) * (t / 2) ^ 2 * (Ω / m) by ring,
      mul_pow, mul_pow, ← pow_mul]
    ring
  have h_norm_eq : ∀ j : ℕ, (fun x ↦ ‖F j x‖) = fun x ↦
      ((t / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2)) *
        (x ^ (2 * j) * TauCeti.Probability.nakagamiPDFReal m Ω x) := fun j ↦ by
    ext x; dsimp only [F]
    have hsq : (t * x / 2) ^ (2 * j) = ((t / 2) ^ 2) ^ j * (x ^ 2) ^ j := by
      rw [← pow_mul, ← pow_mul, ← mul_pow]; congr 1; ring
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, hsq, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (TauCeti.Probability.nakagamiPDFReal_nonneg m Ω x), ← pow_mul, ← pow_mul]
    ring
  have h_norm_int : ∀ j : ℕ, ∫ x in Ioi (0 : ℝ), ‖F j x‖ =
      (ascPochhammer ℝ j).eval m / ((ascPochhammer ℝ j).eval (1 : ℝ) * (j.factorial : ℝ)) *
        (0.25 * (Ω / m) * t ^ 2) ^ j := fun j ↦ by
    rw [h_norm_eq j, integral_const_mul, nakagami_even_moment_pochhammer hm hΩ j,
      ascPochhammer_eval_one, show 0.25 * (Ω / m) * t ^ 2 = (t / 2) ^ 2 * (Ω / m) by ring,
      mul_pow, ← pow_mul]
    ring
  have h_int : ∀ j : ℕ, IntegrableOn (F j) (Ioi 0) := by
    intro j
    have hm1 : Measurable fun x : ℝ ↦
        (-1 : ℝ) ^ j * (t * x / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2) := by fun_prop
    have h_meas : AEStronglyMeasurable (F j) (volume.restrict (Ioi 0)) :=
      (hm1.mul (TauCeti.Probability.measurable_nakagamiPDFReal m Ω)).aestronglyMeasurable
    have h_pow_int : IntegrableOn
        (fun x ↦ x ^ (2 * j) * TauCeti.Probability.nakagamiPDFReal m Ω x) (Ioi 0) := by
      have hint := TauCeti.Probability.integrable_pow_nakagamiMeasure m Ω (2 * j)
      rw [TauCeti.Probability.nakagamiMeasure_eq_withDensity,
        integrable_withDensity_iff_integrable_smul₀'
          (TauCeti.Probability.measurable_nakagamiPDF m Ω).aemeasurable
          (ae_of_all _ fun x ↦ by simp [TauCeti.Probability.nakagamiPDF_eq_ofReal])] at hint
      have h_ae :
          (fun x ↦ (TauCeti.Probability.nakagamiPDF m Ω x).toReal • x ^ (2 * j)) =ᵐ[volume]
            Set.indicator (Ioi 0)
              (fun x ↦ x ^ (2 * j) * TauCeti.Probability.nakagamiPDFReal m Ω x) := by
        filter_upwards with x
        rw [TauCeti.Probability.toReal_nakagamiPDF, smul_eq_mul, mul_comm]
        by_cases hx : x ∈ Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx,
            TauCeti.Probability.nakagamiPDFReal_of_nonpos (not_lt.mp hx), mul_zero]
      rwa [integrable_congr h_ae, integrable_indicator_iff measurableSet_Ioi] at hint
    have h_norm_intOn : IntegrableOn (fun x ↦ ‖F j x‖) (Ioi 0) := by
      rw [h_norm_eq j]; exact h_pow_int.const_mul _
    exact ⟨h_meas, (hasFiniteIntegral_norm_iff (F j)).mp h_norm_intOn.2⟩
  have hb1 : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h_sum_norm : Summable (fun j : ℕ ↦ ∫ x in Ioi (0 : ℝ), ‖F j x‖) := by
    simp_rw [h_norm_int]; exact (hasSum_real_kummerM m hb1 (0.25 * (Ω / m) * t ^ 2)).summable
  have h_pw : ∀ x : ℝ, ∑' j : ℕ, F j x =
      Real.besselJ 0 (t * x) * TauCeti.Probability.nakagamiPDFReal m Ω x :=
    fun x ↦ ((hasSum_besselJ_zero_real (t * x)).mul_right _).tsum_eq
  have h_total := hasSum_integral_of_summable_integral_norm h_int h_sum_norm
  simp_rw [h_term_int, h_pw] at h_total
  exact h_total.unique (hasSum_real_kummerM m hb1 (-0.25 * (Ω / m) * t ^ 2))

private lemma hankelTransform_doubleNakagami_eq_of_small {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {P : Measure Ω₀} {H G : Ω₀ → ℝ}
    {mH mG ΩH ΩG t : ℝ} (hmH : 0 < mH) (hmG : 0 < mG) (hΩH : 0 < ΩH) (hΩG : 0 < ΩG)
    (ht : |0.25 * doubleNakagamiScale mH mG ΩH ΩG * t ^ 2| < 1)
    (hH : HasLaw H (TauCeti.Probability.nakagamiMeasure mH ΩH) P)
    (hG : HasLaw G (TauCeti.Probability.nakagamiMeasure mG ΩG) P)
    (hindep : IndepFun H G P) :
    ∫ ω, Real.besselJ 0 (t * (H ω * G ω)) ∂P =
      doubleNakagamiHankelTransform mH mG ΩH ΩG t := by
  rw [doubleNakagamiHankelTransform_eq_ordinaryHypergeometric hmH hmG hΩH hΩG ht]
  let Λ := doubleNakagamiScale mH mG ΩH ΩG
  let F : ℕ → Ω₀ → ℝ := fun j ω ↦
    (-1 : ℝ) ^ j * (t * (H ω * G ω) / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2)
  have h_even_int : ∀ j : ℕ, Integrable (fun ω ↦ (H ω * G ω) ^ (2 * j)) P := fun j ↦ by
    have hm : Measurable fun x : ℝ ↦ x ^ (2 * j) := measurable_id.pow_const (2 * j)
    have hintH : Integrable (fun ω ↦ H ω ^ (2 * j)) P :=
      (integrable_map_measure hm.aestronglyMeasurable hH.aemeasurable).mp
        (by rw [hH.map_eq]; exact TauCeti.Probability.integrable_pow_nakagamiMeasure mH ΩH (2 * j))
    have hintG : Integrable (fun ω ↦ G ω ^ (2 * j)) P :=
      (integrable_map_measure hm.aestronglyMeasurable hG.aemeasurable).mp
        (by rw [hG.map_eq]; exact TauCeti.Probability.integrable_pow_nakagamiMeasure mG ΩG (2 * j))
    refine ((hindep.comp hm hm).integrable_mul hintH hintG).congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only [Pi.mul_apply, Function.comp_def]; ring
  have h_even_mom : ∀ j : ℕ, ∫ ω, (H ω * G ω) ^ (2 * j) ∂P =
      Λ ^ j * ((ascPochhammer ℝ j).eval mH * (ascPochhammer ℝ j).eval mG) := fun j ↦ by
    rw [integral_pow_mul_of_hasLaw_nakagamiMeasure hmH hmG hΩH hΩG (2 * j) hH hG hindep,
      doubleNakagamiMoment_def]
    have hpow : Λ ^ (((2 * j : ℕ) : ℝ) / 2) = Λ ^ j := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero, rpow_natCast]
    have hgamH : Real.Gamma (mH + ((2 * j : ℕ) : ℝ) / 2) =
        (ascPochhammer ℝ j).eval mH * Real.Gamma mH := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero]
      exact gamma_add_natCast_eq_pochhammer hmH j
    have hgamG : Real.Gamma (mG + ((2 * j : ℕ) : ℝ) / 2) =
        (ascPochhammer ℝ j).eval mG * Real.Gamma mG := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero]
      exact gamma_add_natCast_eq_pochhammer hmG j
    rw [hpow, hgamH, hgamG]
    field_simp [(Real.Gamma_pos_of_pos hmH).ne', (Real.Gamma_pos_of_pos hmG).ne']
  have hrew : ∀ j : ℕ, F j = fun ω ↦
      ((-1 : ℝ) ^ j * (t / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2)) * (H ω * G ω) ^ (2 * j) :=
    fun j ↦ by ext ω; dsimp only [F]; rw [show t * (H ω * G ω) / 2 = t / 2 * (H ω * G ω) by ring,
      mul_pow]; ring
  have h_term_int : ∀ j : ℕ, ∫ ω, F j ω ∂P =
      ordinaryHypergeometricCoefficient mH mG 1 j * (-0.25 * Λ * t ^ 2) ^ j := fun j ↦ by
    rw [hrew j, integral_const_mul, h_even_mom j, ordinaryHypergeometricCoefficient,
      ascPochhammer_eval_one,
      show -0.25 * Λ * t ^ 2 = (-1 : ℝ) * (t / 2) ^ 2 * Λ by ring, mul_pow, mul_pow, ← pow_mul]
    field_simp [Nat.cast_ne_zero.mpr j.factorial_ne_zero]
  have h_norm_int : ∀ j : ℕ, ∫ ω, ‖F j ω‖ ∂P =
      ordinaryHypergeometricCoefficient mH mG 1 j * (0.25 * Λ * t ^ 2) ^ j := fun j ↦ by
    have hnorm : (fun ω ↦ ‖F j ω‖) = fun ω ↦
        ((t / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2)) * (H ω * G ω) ^ (2 * j) := by
      ext ω; dsimp only [F]
      have hsq : (t * (H ω * G ω) / 2) ^ (2 * j) =
          ((t / 2) ^ 2) ^ j * ((H ω * G ω) ^ 2) ^ j := by
        rw [← pow_mul, ← pow_mul, ← mul_pow]; congr 1; ring
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        hsq, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _), ← pow_mul, ← pow_mul]
      ring
    rw [hnorm, integral_const_mul, h_even_mom j, ordinaryHypergeometricCoefficient,
      ascPochhammer_eval_one, show 0.25 * Λ * t ^ 2 = (t / 2) ^ 2 * Λ by ring, mul_pow, ← pow_mul]
    field_simp [Nat.cast_ne_zero.mpr j.factorial_ne_zero]
  have hΛ : 0 < Λ := doubleNakagamiScale_pos hmH hmG hΩH hΩG
  have ht_pos : |0.25 * Λ * t ^ 2| < 1 := ht
  have ht_neg : ‖-0.25 * Λ * t ^ 2‖ < 1 := by
    rwa [Real.norm_eq_abs, show -0.25 * Λ * t ^ 2 = -(0.25 * Λ * t ^ 2) by ring, abs_neg]
  have h_sum_norm : Summable (fun j : ℕ ↦ ∫ ω, ‖F j ω‖ ∂P) := by
    simp_rw [h_norm_int]; exact (hasSum_ordinaryHypergeometric mH mG 1 ht_pos).summable
  have h_pw : ∀ ω : Ω₀, ∑' j : ℕ, F j ω = Real.besselJ 0 (t * (H ω * G ω)) :=
    fun ω ↦ (hasSum_besselJ_zero_real (t * (H ω * G ω))).tsum_eq
  have h_total := hasSum_integral_of_summable_integral_norm
    (fun j ↦ (hrew j ▸ (h_even_int j).const_mul _)) h_sum_norm
  simp_rw [h_term_int, h_pw] at h_total
  exact h_total.unique (hasSum_ordinaryHypergeometric mH mG 1 ht_neg)

private lemma norm_complex_besselJ_int_le (n : ℤ) (z : ℂ) :
    ‖Complex.besselJ n z‖ ≤ Real.exp |z.im| := by
  rw [Complex.besselJ_int_eq_integral, norm_mul, norm_inv]
  have h2pi : ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hint_le : ‖∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (z * Real.sin θ - n * θ))‖ ≤
      Real.exp |z.im| * |Real.pi - -Real.pi| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
    have hre : (Complex.I * (z * (Real.sin θ : ℂ) - (n : ℂ) * (θ : ℂ))).re =
        -(z.im * Real.sin θ) := by
      simp only [Complex.I_re, Complex.I_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
        Complex.intCast_im]
      ring
    rw [Complex.norm_exp, hre]
    refine Real.exp_le_exp.mpr ((neg_le_abs _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg _) |>.trans_eq (mul_one _)
  rw [h2pi]
  rw [show |Real.pi - -Real.pi| = 2 * Real.pi by
    rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]] at hint_le
  calc (2 * Real.pi)⁻¹ *
        ‖∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (z * Real.sin θ - n * θ))‖
    _ ≤ (2 * Real.pi)⁻¹ * (Real.exp |z.im| * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = Real.exp |z.im| := by field_simp [Real.pi_ne_zero]

private lemma nakagamiPDFReal_mul_exp {m Ω x : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) :
    TauCeti.Probability.nakagamiPDFReal m Ω x * Real.exp ((m / (2 * Ω)) * x ^ 2) =
      (2 : ℝ) ^ m * TauCeti.Probability.nakagamiPDFReal m (2 * Ω) x := by
  by_cases hx : 0 < x
  · rw [TauCeti.Probability.nakagamiPDFReal_of_pos hm hΩ hx,
      TauCeti.Probability.nakagamiPDFReal_of_pos hm (by positivity : 0 < 2 * Ω) hx]
    have hmΩ : (m / Ω) ^ m = (2 : ℝ) ^ m * (m / (2 * Ω)) ^ m := by
      rw [← mul_rpow (by positivity) (by positivity)]; congr 1; field_simp [hΩ.ne']
    have hexp : Real.exp (-(m / Ω * x ^ 2)) * Real.exp ((m / (2 * Ω)) * x ^ 2) =
        Real.exp (-(m / (2 * Ω) * x ^ 2)) := by
      rw [← Real.exp_add]; congr 1; field_simp [hΩ.ne']; ring
    calc (2 * (m / Ω) ^ m / Real.Gamma m * x ^ (2 * m - 1) * Real.exp (-(m / Ω * x ^ 2))) *
          Real.exp ((m / (2 * Ω)) * x ^ 2)
      _ = 2 * ((2 : ℝ) ^ m * (m / (2 * Ω)) ^ m) / Real.Gamma m * x ^ (2 * m - 1) *
            (Real.exp (-(m / Ω * x ^ 2)) * Real.exp ((m / (2 * Ω)) * x ^ 2)) := by
          rw [hmΩ]; ring
      _ = (2 : ℝ) ^ m * (2 * (m / (2 * Ω)) ^ m / Real.Gamma m * x ^ (2 * m - 1) *
            Real.exp (-(m / (2 * Ω) * x ^ 2))) := by rw [hexp]; ring
  · rw [TauCeti.Probability.nakagamiPDFReal_of_nonpos (not_lt.mp hx),
      TauCeti.Probability.nakagamiPDFReal_of_nonpos (not_lt.mp hx), zero_mul, mul_zero]

private lemma integrable_exp_hasLaw_nakagami {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {X : Ω₀ → ℝ} {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω)
    (hX : HasLaw X (TauCeti.Probability.nakagamiMeasure m Ω) P) :
    Integrable (fun ω ↦ Real.exp ((m / (2 * Ω)) * X ω ^ 2)) P := by
  refine (integrable_map_measure (by fun_prop : Measurable fun x : ℝ ↦
    Real.exp ((m / (2 * Ω)) * x ^ 2)).aestronglyMeasurable hX.aemeasurable).mp ?_
  rw [hX.map_eq, TauCeti.Probability.nakagamiMeasure_eq_withDensity,
    integrable_withDensity_iff_integrable_smul₀'
      (TauCeti.Probability.measurable_nakagamiPDF m Ω).aemeasurable
      (ae_of_all _ fun x ↦ by simp [TauCeti.Probability.nakagamiPDF_eq_ofReal])]
  have h_eq : (fun x : ℝ ↦
        (TauCeti.Probability.nakagamiPDF m Ω x).toReal • Real.exp ((m / (2 * Ω)) * x ^ 2)) =
      fun x : ℝ ↦ (2 : ℝ) ^ m * TauCeti.Probability.nakagamiPDFReal m (2 * Ω) x := by
    ext x; rw [smul_eq_mul, TauCeti.Probability.toReal_nakagamiPDF, nakagamiPDFReal_mul_exp hm hΩ]
  rw [h_eq]
  exact ((lintegral_ofReal_ne_top_iff_integrable
    (TauCeti.Probability.measurable_nakagamiPDFReal m (2 * Ω)).aestronglyMeasurable
    (ae_of_all _ (TauCeti.Probability.nakagamiPDFReal_nonneg m (2 * Ω)))).mp (by
      simp_rw [← TauCeti.Probability.nakagamiPDF_eq_ofReal]
      rw [TauCeti.Probability.lintegral_nakagamiPDF_eq_one hm (by positivity)]
      exact ENNReal.one_ne_top)).const_mul _

private lemma integrable_exp_doubleNakagami {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {H G : Ω₀ → ℝ} {mH mG ΩH ΩG : ℝ}
    (hmH : 0 < mH) (hmG : 0 < mG) (hΩH : 0 < ΩH) (hΩG : 0 < ΩG)
    (hH : HasLaw H (TauCeti.Probability.nakagamiMeasure mH ΩH) P)
    (hG : HasLaw G (TauCeti.Probability.nakagamiMeasure mG ΩG) P)
    (hindep : IndepFun H G P) :
    Integrable (fun ω ↦ Real.exp ((1 / Real.sqrt (doubleNakagamiScale mH mG ΩH ΩG)) *
      (H ω * G ω))) P := by
  let Λ := doubleNakagamiScale mH mG ΩH ΩG
  have hΛ : 0 < Λ := doubleNakagamiScale_pos hmH hmG hΩH hΩG
  have hindep_exp : IndepFun (fun ω ↦ Real.exp ((mH / (2 * ΩH)) * H ω ^ 2))
      (fun ω ↦ Real.exp ((mG / (2 * ΩG)) * G ω ^ 2)) P :=
    hindep.comp (by fun_prop : Measurable fun x : ℝ ↦ Real.exp ((mH / (2 * ΩH)) * x ^ 2))
      (by fun_prop : Measurable fun y : ℝ ↦ Real.exp ((mG / (2 * ΩG)) * y ^ 2))
  have hprod := hindep_exp.integrable_mul
    (integrable_exp_hasLaw_nakagami hmH hΩH hH) (integrable_exp_hasLaw_nakagami hmG hΩG hG)
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ Real.exp ((1 / Real.sqrt Λ) * (H ω * G ω))) P :=
    (Real.continuous_exp.measurable.comp_aemeasurable
      ((hH.aemeasurable.mul hG.aemeasurable).const_mul (1 / Real.sqrt Λ))).aestronglyMeasurable
  refine hprod.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsqrt : 1 / Real.sqrt Λ = Real.sqrt (mH / ΩH) * Real.sqrt (mG / ΩG) := by
    rw [← Real.sqrt_mul (by positivity), one_div, ← Real.sqrt_inv]
    congr 1; dsimp [Λ]; rw [doubleNakagamiScale_def]; field_simp
  have hamgm : (H ω * Real.sqrt (mH / ΩH)) * (G ω * Real.sqrt (mG / ΩG)) ≤
      ((H ω * Real.sqrt (mH / ΩH)) ^ 2 + (G ω * Real.sqrt (mG / ΩG)) ^ 2) / 2 := by
    nlinarith [sq_nonneg (H ω * Real.sqrt (mH / ΩH) - G ω * Real.sqrt (mG / ΩG))]
  have hsqH : (H ω * Real.sqrt (mH / ΩH)) ^ 2 / 2 = (mH / (2 * ΩH)) * H ω ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hsqG : (G ω * Real.sqrt (mG / ΩG)) ^ 2 / 2 = (mG / (2 * ΩG)) * G ω ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hexp_le : (1 / Real.sqrt Λ) * (H ω * G ω) ≤
      (mH / (2 * ΩH)) * H ω ^ 2 + (mG / (2 * ΩG)) * G ω ^ 2 := by
    calc (1 / Real.sqrt Λ) * (H ω * G ω)
      _ = (H ω * Real.sqrt (mH / ΩH)) * (G ω * Real.sqrt (mG / ΩG)) := by rw [hsqrt]; ring
      _ ≤ ((H ω * Real.sqrt (mH / ΩH)) ^ 2 + (G ω * Real.sqrt (mG / ΩG)) ^ 2) / 2 := hamgm
      _ = (mH / (2 * ΩH)) * H ω ^ 2 + (mG / (2 * ΩG)) * G ω ^ 2 := by rw [add_div, hsqH, hsqG]
  simpa [Pi.mul_apply, Real.exp_add] using Real.exp_le_exp.mpr hexp_le

/-- Exact closed-form Hankel transform of a double Nakagami-$m$ random variable $X_n = H_n G_n$:
$\mathbb{E}[J_0(t X_n)] = {}_2F_1(m_{h_n}, m_{g_n}; 1; -\frac{1}{4}\Lambda_n t^2)$ for all
$t \in \mathbb{R}$, proved via dominated complex differentiation and analytic continuation on the
horizontal strip $|\mathrm{Im}(w)| < \Lambda_n^{-1/2}$ (Section III, Eq. (6b)). -/
theorem hankelTransform_doubleNakagami_eq_ordinaryHypergeometric {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {P : Measure Ω₀} {H G : Ω₀ → ℝ}
    {mH mG ΩH ΩG t : ℝ} (hmH : 0 < mH) (hmG : 0 < mG) (hΩH : 0 < ΩH) (hΩG : 0 < ΩG)
    (hH : HasLaw H (TauCeti.Probability.nakagamiMeasure mH ΩH) P)
    (hG : HasLaw G (TauCeti.Probability.nakagamiMeasure mG ΩG) P)
    (hindep : IndepFun H G P) :
    ∫ ω, Real.besselJ 0 (t * (H ω * G ω)) ∂P =
      doubleNakagamiHankelTransform mH mG ΩH ΩG t := by
  let Λ : ℝ := doubleNakagamiScale mH mG ΩH ΩG
  have hΛ : 0 < Λ := doubleNakagamiScale_pos hmH hmG hΩH hΩG
  have hR_pos : 0 < 1 / Real.sqrt Λ := by positivity
  let S : Set ℂ := {w : ℂ | |w.im| < 1 / Real.sqrt Λ}
  have hS_open : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hS_conv : Convex ℝ S := fun x hx y hy a b ha hb hab ↦ by
    change |(a • x + b • y).im| < 1 / Real.sqrt Λ
    have hx' : |x.im| < 1 / Real.sqrt Λ := hx
    have hy' : |y.im| < 1 / Real.sqrt Λ := hy
    rw [show (a • x + b • y).im = a * x.im + b * y.im by simp]
    have hle : |a * x.im + b * y.im| ≤ a * |x.im| + b * |y.im| := by
      simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x.im) (b * y.im)
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hy'
    · have h1 := mul_lt_mul_of_pos_left hx' ha_pos
      have h2 := mul_le_mul_of_nonneg_left hy'.le hb
      linarith [show a * (1 / Real.sqrt Λ) + b * (1 / Real.sqrt Λ) = 1 / Real.sqrt Λ by
        linear_combination (1 / Real.sqrt Λ) * hab]
  let f₁ : ℂ → ℂ := fun w ↦ ∫ ω, Complex.besselJ 0 (w * ((H ω * G ω : ℝ) : ℂ)) ∂P
  let f₂ : ℂ → ℂ := fun w ↦
    Complex.ordinaryHypergeometricPfaff (mH : ℂ) (mG : ℂ) 1 (-0.25 * (Λ : ℂ) * w ^ 2)
  have h_ae_nonneg : ∀ᵐ ω ∂P, 0 ≤ H ω * G ω := by
    have hH_pos : ∀ᵐ ω ∂P, 0 < H ω :=
      (hH.ae_iff measurableSet_Ioi.mem).mpr (TauCeti.Probability.ae_pos_nakagamiMeasure mH ΩH)
    have hG_pos : ∀ᵐ ω ∂P, 0 < G ω :=
      (hG.ae_iff measurableSet_Ioi.mem).mpr (TauCeti.Probability.ae_pos_nakagamiMeasure mG ΩG)
    filter_upwards [hH_pos, hG_pos] with ω hωH hωG
    exact mul_nonneg hωH.le hωG.le
  have hint_exp := integrable_exp_doubleNakagami hmH hmG hΩH hΩG hH hG hindep
  have hf₁_diff : DifferentiableOn ℂ f₁ S := by
    intro w₀ hw₀
    have hw₀' : |w₀.im| < 1 / Real.sqrt Λ := hw₀
    let r : ℝ := (1 / Real.sqrt Λ - |w₀.im|) / 2
    let c : ℝ := (|w₀.im| + 1 / Real.sqrt Λ) / 2
    let ε : ℝ := (1 / Real.sqrt Λ - c) / 2
    have hr : 0 < r := by dsimp [r]; linarith
    have hε : 0 < ε := by dsimp [ε, c]; linarith
    let bound : Ω₀ → ℝ := fun ω ↦ (ε⁻¹ + 1) * Real.exp ((1 / Real.sqrt Λ) * (H ω * G ω))
    have hbound_int : Integrable bound P := hint_exp.const_mul (ε⁻¹ + 1)
    let F : ℂ → Ω₀ → ℂ := fun w ω ↦ Complex.besselJ 0 (w * ((H ω * G ω : ℝ) : ℂ))
    let F' : ℂ → Ω₀ → ℂ := fun w ω ↦
      ((Complex.besselJ (-1 : ℂ) (w * ((H ω * G ω : ℝ) : ℂ)) -
        Complex.besselJ (1 : ℂ) (w * ((H ω * G ω : ℝ) : ℂ))) / 2) * ((H ω * G ω : ℝ) : ℂ)
    have hcontJ : ∀ n : ℤ, Continuous (Complex.besselJ (n : ℂ)) := fun n ↦
      continuous_iff_continuousAt.mpr fun z ↦
        (Complex.analyticOnNhd_besselJ_int n z (Set.mem_univ z)).continuousAt
    have hHG_ae : AEMeasurable (fun ω ↦ ((H ω * G ω : ℝ) : ℂ)) P :=
      Complex.continuous_ofReal.measurable.comp_aemeasurable (hH.aemeasurable.mul hG.aemeasurable)
    have hF_meas : ∀ w : ℂ, AEStronglyMeasurable (F w) P := fun w ↦ by
      simpa only [F, Function.comp_def, Int.cast_zero] using
        ((hcontJ 0).comp (continuous_const_mul w)).measurable.comp_aemeasurable
          hHG_ae |>.aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable (F' w₀) P := by
      have hm1 := ((hcontJ (-1)).comp (continuous_const_mul w₀)).measurable.comp_aemeasurable
        hHG_ae
      have hp1 := ((hcontJ 1).comp (continuous_const_mul w₀)).measurable.comp_aemeasurable hHG_ae
      simpa only [F', Function.comp_def, Pi.sub_def, Pi.mul_def, Int.cast_neg,
        Int.cast_one] using (((hm1.sub hp1).div_const 2).mul hHG_ae).aestronglyMeasurable
    have h_dom_fn : ∀ᵐ ω ∂P, ∀ w ∈ Metric.ball w₀ r,
        (H ω * G ω + 1) * Real.exp (|w.im| * (H ω * G ω)) ≤ bound ω := by
      filter_upwards [h_ae_nonneg] with ω hω w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have him_le : |w.im| ≤ c := by
        have h1 : |w.im - w₀.im| ≤ ‖w - w₀‖ := by
          simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - w₀)
        have h2 : |w.im| ≤ |w.im - w₀.im| + |w₀.im| := by
          simpa [sub_add_cancel] using abs_add_le (w.im - w₀.im) w₀.im
        dsimp only [c, r] at hw ⊢; linarith
      have hlin : H ω * G ω ≤ ε⁻¹ * Real.exp (ε * (H ω * G ω)) := by
        have h2 : ε * (H ω * G ω) ≤ Real.exp (ε * (H ω * G ω)) := by
          linarith [Real.add_one_le_exp (ε * (H ω * G ω))]
        calc H ω * G ω = ε⁻¹ * (ε * (H ω * G ω)) := by field_simp [hε.ne']
          _ ≤ ε⁻¹ * Real.exp (ε * (H ω * G ω)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      have hone : 1 ≤ Real.exp (ε * (H ω * G ω)) := by
        linarith [Real.add_one_le_exp (ε * (H ω * G ω)), mul_nonneg hε.le hω]
      have hexp_le : Real.exp ((|w.im| + ε) * (H ω * G ω)) ≤
          Real.exp ((1 / Real.sqrt Λ) * (H ω * G ω)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by dsimp [ε, c] at him_le ⊢; linarith) hω)
      calc (H ω * G ω + 1) * Real.exp (|w.im| * (H ω * G ω))
        _ ≤ (ε⁻¹ * Real.exp (ε * (H ω * G ω)) + Real.exp (ε * (H ω * G ω))) *
              Real.exp (|w.im| * (H ω * G ω)) := by gcongr
        _ = (ε⁻¹ + 1) * (Real.exp (ε * (H ω * G ω)) * Real.exp (|w.im| * (H ω * G ω))) := by ring
        _ = (ε⁻¹ + 1) * Real.exp ((|w.im| + ε) * (H ω * G ω)) := by
              rw [← Real.exp_add]; congr 2; ring
        _ ≤ bound ω := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hF₀_int : Integrable (F w₀) P := by
      refine hbound_int.mono' (hF_meas w₀) ?_
      filter_upwards [h_ae_nonneg, h_dom_fn] with ω hω hdom
      have hb0 := norm_complex_besselJ_int_le 0 (w₀ * ((H ω * G ω : ℝ) : ℂ))
      have him : (w₀ * ((H ω * G ω : ℝ) : ℂ)).im = w₀.im * (H ω * G ω) := by simp
      rw [Int.cast_zero, him, abs_mul, abs_of_nonneg hω] at hb0
      exact hb0.trans ((le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)).trans
        (hdom w₀ (Metric.mem_ball_self hr)))
    have hF'_bound : ∀ᵐ ω ∂P, ∀ w ∈ Metric.ball w₀ r, ‖F' w ω‖ ≤ bound ω := by
      filter_upwards [h_ae_nonneg, h_dom_fn] with ω hω hdom w hw
      have him : (w * ((H ω * G ω : ℝ) : ℂ)).im = w.im * (H ω * G ω) := by simp
      have hbm1 := norm_complex_besselJ_int_le (-1) (w * ((H ω * G ω : ℝ) : ℂ))
      have hbp1 := norm_complex_besselJ_int_le 1 (w * ((H ω * G ω : ℝ) : ℂ))
      rw [him, abs_mul, abs_of_nonneg hω, Int.cast_neg, Int.cast_one] at hbm1
      rw [him, abs_mul, abs_of_nonneg hω, Int.cast_one] at hbp1
      have hnorm_sub : ‖(Complex.besselJ (-1 : ℂ) (w * ((H ω * G ω : ℝ) : ℂ)) -
            Complex.besselJ (1 : ℂ) (w * ((H ω * G ω : ℝ) : ℂ))) / 2‖ ≤
          Real.exp (|w.im| * (H ω * G ω)) := by
        rw [norm_div, Complex.norm_ofNat]
        calc ‖Complex.besselJ (-1 : ℂ) (w * ((H ω * G ω : ℝ) : ℂ)) -
              Complex.besselJ (1 : ℂ) (w * ((H ω * G ω : ℝ) : ℂ))‖ / 2
          _ ≤ (‖Complex.besselJ (-1 : ℂ) (w * ((H ω * G ω : ℝ) : ℂ))‖ +
                ‖Complex.besselJ (1 : ℂ) (w * ((H ω * G ω : ℝ) : ℂ))‖) / 2 :=
              div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
          _ ≤ Real.exp (|w.im| * (H ω * G ω)) := by linarith
      dsimp only [F']
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hω]
      calc ‖(Complex.besselJ (-1 : ℂ) (w * ((H ω * G ω : ℝ) : ℂ)) -
              Complex.besselJ (1 : ℂ) (w * ((H ω * G ω : ℝ) : ℂ))) / 2‖ * (H ω * G ω)
        _ ≤ Real.exp (|w.im| * (H ω * G ω)) * (H ω * G ω) := mul_le_mul_of_nonneg_right hnorm_sub hω
        _ ≤ (H ω * G ω + 1) * Real.exp (|w.im| * (H ω * G ω)) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ ≤ bound ω := hdom w hw
    have hF_deriv : ∀ᵐ ω ∂P, ∀ w ∈ Metric.ball w₀ r,
        HasDerivAt (fun x ↦ F x ω) (F' w ω) w := ae_of_all _ fun ω w _ ↦ by
      simpa only [F, F', Function.comp_def, Int.cast_zero, zero_sub, zero_add, one_mul] using
        (Complex.hasDerivAt_besselJ_int 0 (w * ((H ω * G ω : ℝ) : ℂ))).comp w
          ((hasDerivAt_id' w).mul_const _)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ hr)
      (Eventually.of_forall hF_meas) hF₀_int hF'_meas hF'_bound hbound_int hF_deriv).2
      |>.differentiableAt.differentiableWithinAt
  have hf₁_ana : AnalyticOnNhd ℂ f₁ S := hf₁_diff.analyticOnNhd hS_open
  have hf₂_ana : AnalyticOnNhd ℂ f₂ S := fun w hw ↦ by
    have hw' : |w.im| < 1 / Real.sqrt Λ := hw
    have him_sq : w.im ^ 2 < 1 / Λ := by
      have h1 : |w.im| ^ 2 < (1 / Real.sqrt Λ) ^ 2 := by nlinarith [abs_nonneg w.im, hw']
      rwa [sq_abs, div_pow, one_pow, Real.sq_sqrt hΛ.le] at h1
    have hre_lt : (-0.25 * (Λ : ℂ) * w ^ 2).re < 1 / 2 := by
      have hre_eq : (-0.25 * (Λ : ℂ) * w ^ 2).re = -0.25 * Λ * (w.re ^ 2 - w.im ^ 2) := by
        simp [sq, Complex.mul_re, Complex.mul_im]
      rw [hre_eq]
      have h1 : -0.25 * Λ * (w.re ^ 2 - w.im ^ 2) ≤ 0.25 * Λ * w.im ^ 2 := by
        nlinarith [sq_nonneg w.re, hΛ]
      have h2 : 0.25 * Λ * w.im ^ 2 < 0.25 * Λ * (1 / Λ) :=
        mul_lt_mul_of_pos_left him_sq (by positivity)
      rw [show (0.25 : ℝ) * Λ * (1 / Λ) = 0.25 by field_simp [hΛ.ne']] at h2
      linarith
    have hinner : AnalyticAt ℂ (fun z : ℂ ↦ -0.25 * (Λ : ℂ) * z ^ 2) w :=
      analyticAt_const.mul (analyticAt_id.pow 2)
    exact AnalyticAt.comp (g := Complex.ordinaryHypergeometricPfaff (mH : ℂ) (mG : ℂ) 1)
      (Complex.analyticOnNhd_ordinaryHypergeometricPfaff (mH : ℂ) (mG : ℂ) 1
        (-0.25 * (Λ : ℂ) * w ^ 2) hre_lt) hinner
  have hf_real : ∀ x : ℝ, f₁ (x : ℂ) =
      ((∫ ω, Real.besselJ 0 (x * (H ω * G ω)) ∂P : ℝ) : ℂ) := fun x ↦ by
    have hcongr : (fun ω ↦ Complex.besselJ 0 ((x : ℂ) * ((H ω * G ω : ℝ) : ℂ))) =
        fun ω ↦ ((Real.besselJ 0 (x * (H ω * G ω)) : ℝ) : ℂ) := by
      ext ω; rw [← Complex.ofReal_mul, ← Int.cast_zero, ← Real.ofReal_besselJ_intCast 0]; simp
    dsimp only [f₁]
    rw [hcongr]
    simpa using integral_ofReal (𝕜 := ℂ) (μ := P) (f := fun ω ↦ Real.besselJ 0 (x * (H ω * G ω)))
  have hf₂_real : ∀ x : ℝ,
      f₂ (x : ℂ) = ((doubleNakagamiHankelTransform mH mG ΩH ΩG x : ℝ) : ℂ) := fun x ↦ by
    have hx_lt : -0.25 * Λ * x ^ 2 < 1 / 2 := by
      linarith [show (0 : ℝ) ≤ 0.25 * Λ * x ^ 2 by positivity]
    simpa [f₂, doubleNakagamiHankelTransform_def, Λ,
      show -0.25 * (Λ : ℂ) * (x : ℂ) ^ 2 = ((-0.25 * Λ * x ^ 2 : ℝ) : ℂ) by push_cast; ring]
      using Real.ordinaryHypergeometricPfaff_ofReal mH mG 1 hx_lt
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), f₁ w = f₂ w := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨δ, hδ, hU_sub⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let x : ℝ := min (δ / 2) (1 / (2 * Real.sqrt Λ))
    have hx_pos : 0 < x := lt_min (by positivity) (by positivity)
    have hx_lt_R : x < 1 / Real.sqrt Λ := (min_le_right _ _).trans_lt (by
      rw [one_div, one_div, inv_lt_inv₀ (by positivity) (by positivity)]
      linarith [Real.sqrt_pos.mpr hΛ])
    have hx_mem : (x : ℂ) ∈ Metric.ball (0 : ℂ) δ ∩ {(0 : ℂ)}ᶜ := ⟨by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
      exact (min_le_left _ _).trans_lt (by linarith), by simp [hx_pos.ne']⟩
    refine ⟨(x : ℂ), hU_sub hx_mem, ?_⟩
    rw [hf_real x, hf₂_real x]
    have hsmall : |0.25 * Λ * x ^ 2| < 1 := by
      have hx2 : x ^ 2 < 1 / Λ := by
        have h1 : x ^ 2 < (1 / Real.sqrt Λ) ^ 2 := by nlinarith [hx_pos, hx_lt_R]
        rwa [div_pow, one_pow, Real.sq_sqrt hΛ.le] at h1
      rw [abs_of_nonneg (by positivity)]
      calc 0.25 * Λ * x ^ 2 < 0.25 * Λ * (1 / Λ) := mul_lt_mul_of_pos_left hx2 (by positivity)
        _ = 0.25 := by field_simp [hΛ.ne']
        _ < 1 := by norm_num
    congr 1
    exact hankelTransform_doubleNakagami_eq_of_small hmH hmG hΩH hΩG hsmall hH hG hindep
  have heqOn := hf₁_ana.eqOn_of_preconnected_of_frequently_eq hf₂_ana hS_conv.isPreconnected
    (by simpa [S] using hR_pos) hfreq
  have hct := heqOn (by simpa [S] using hR_pos : (t : ℂ) ∈ S)
  rw [hf_real t, hf₂_real t] at hct
  exact Complex.ofReal_injective hct

/-- Counterexample refuting the linear-$t$ exponent in `RISCOMMLsubmitted.tex:125` Eq. (6a):
for $m_{h_d} = 1$, $\Omega_{h_d} = 4$ ($\Lambda_d = 4$), and $t = 2$, the exact Hankel transform is
$\Phi_{|h_d|}(2) = \exp(-4)$, whereas ${}_1F_1(1; 1; -0.25 \Lambda_d t) = \exp(-2)
\neq \exp(-4)$. -/
theorem nakagamiHankelTransform_erratum_counterexample :
    hankelTransform (TauCeti.Probability.nakagamiPDFReal 1 4) 2 = Real.exp (-4) ∧
      Real.kummerM 1 1 (-0.25 * (4 / 1) * 2) = Real.exp (-2) ∧
      hankelTransform (TauCeti.Probability.nakagamiPDFReal 1 4) 2 ≠
        Real.kummerM 1 1 (-0.25 * (4 / 1) * 2) := by
  have hb1 : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : hankelTransform (TauCeti.Probability.nakagamiPDFReal 1 4) 2 = Real.exp (-4) := by
    rw [hankelTransform_nakagamiPDFReal_eq_kummerM zero_lt_one (by norm_num),
      nakagamiHankelTransform_def, Real.kummerM_self hb1]
    norm_num
  have h2 : Real.kummerM 1 1 (-0.25 * (4 / 1) * 2) = Real.exp (-2) := by
    rw [Real.kummerM_self hb1]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  exact ne_of_lt (Real.exp_lt_exp.mpr (by norm_num))

/-! ### Product Hankel Characteristic Functions and Global Decay Bounds (Eq. (5)) -/

/-- Product Hankel characteristic function $\mathcal{H}(t) = \Phi_{|h_d|}(t) \prod_{n \in s}
\Phi_{X_n}(t)$ of the cascaded RIS fading channel (Section III, Eq. (5)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def rpsCharacteristicHankel {ι : Type*} (s : Finset ι)
    (mH mG ΩH ΩG : ι → ℝ) (mHd ΩHd t : ℝ) : ℝ :=
  nakagamiHankelTransform mHd ΩHd t *
    ∏ n ∈ s, doubleNakagamiHankelTransform (mH n) (mG n) (ΩH n) (ΩG n) t

/-- Unfolding lemma for `rpsCharacteristicHankel`. -/
theorem rpsCharacteristicHankel_def {ι : Type*} (s : Finset ι)
    (mH mG ΩH ΩG : ι → ℝ) (mHd ΩHd t : ℝ) :
    rpsCharacteristicHankel s mH mG ΩH ΩG mHd ΩHd t =
      nakagamiHankelTransform mHd ΩHd t *
        ∏ n ∈ s, doubleNakagamiHankelTransform (mH n) (mG n) (ΩH n) (ΩG n) t :=
  rfl

/-- Product Hankel characteristic function $\mathcal{H}_{\mathrm{noDirect}}(t) =
\prod_{n \in s} \Phi_{X_n}(t)$ of the cascaded RIS fading channel without a direct link
(Section III, Eq. (5) with $|h_d| = 0$). -/
@[expose, nolint defsWithUnderscore]
noncomputable def rpsCharacteristicHankelNoDirect {ι : Type*} (s : Finset ι)
    (mH mG ΩH ΩG : ι → ℝ) (t : ℝ) : ℝ :=
  ∏ n ∈ s, doubleNakagamiHankelTransform (mH n) (mG n) (ΩH n) (ΩG n) t

/-- Unfolding lemma for `rpsCharacteristicHankelNoDirect`. -/
theorem rpsCharacteristicHankel_noDirect_def {ι : Type*} (s : Finset ι)
    (mH mG ΩH ΩG : ι → ℝ) (t : ℝ) :
    rpsCharacteristicHankelNoDirect s mH mG ΩH ΩG t =
      ∏ n ∈ s, doubleNakagamiHankelTransform (mH n) (mG n) (ΩH n) (ΩG n) t :=
  rfl

/-- At $t = 0$, `rpsCharacteristicHankelNoDirect s mH mG ΩH ΩG 0 = 1`. -/
@[simp]
theorem rpsCharacteristicHankel_noDirect_zero {ι : Type*} (s : Finset ι)
    (mH mG ΩH ΩG : ι → ℝ) :
    rpsCharacteristicHankelNoDirect s mH mG ΩH ΩG 0 = 1 := by
  simp [rpsCharacteristicHankel_noDirect_def]

private lemma log_add_one_le_harmonic (k : ℕ) :
    Real.log ((k : ℝ) + 1) ≤ ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1))
    rw [Real.log_div (by positivity) hk.ne'] at hlog
    have hstep : Real.log ((k : ℝ) + 1 + 1) - Real.log ((k : ℝ) + 1) ≤ ((k : ℝ) + 1)⁻¹ :=
      hlog.trans_eq (by field_simp [hk.ne']; ring)
    linarith

private lemma harmonic_le_one_add_log (k : ℕ) :
    ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹ ≤ 1 + Real.log ((k : ℝ) + 1) := by
  have h_pos : ∀ n : ℕ, 1 ≤ n →
      ∑ j ∈ Finset.range n, ((j : ℝ) + 1)⁻¹ ≤ 1 + Real.log (n : ℝ) := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (k : ℝ) / ((k : ℝ) + 1))
      rw [Real.log_div hk0.ne' hk1.ne'] at hlog
      have h1 : (k : ℝ) / ((k : ℝ) + 1) - 1 = -((k : ℝ) + 1)⁻¹ := by field_simp [hk1.ne']; ring
      linarith
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have h1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    linarith [h_pos k h1, Real.log_le_log (Nat.cast_pos.mpr h1) (by linarith : (k : ℝ) ≤ k + 1)]

private lemma ascPochhammer_eval_eq_prod {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    (ascPochhammer R k).eval x = ∏ j ∈ Finset.range k, (x + (j : R)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

private lemma abs_ascPochhammer_div_factorial_eq_prod (x : ℝ) (k : ℕ) :
    |(ascPochhammer ℝ k).eval x| / (k.factorial : ℝ) =
      ∏ j ∈ Finset.range k, (|x + (j : ℝ)| / ((j : ℝ) + 1)) := by
  rw [ascPochhammer_eval_eq_prod, Finset.abs_prod]
  have hfac : (k.factorial : ℝ) = ∏ j ∈ Finset.range k, ((j : ℝ) + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, ih, Finset.prod_range_succ]; push_cast; ring
  rw [hfac, Finset.prod_div_distrib]

private lemma abs_ascPochhammer_div_factorial_le_of_pos {m : ℝ} (hm : 0 < m) :
    ∃ C > 0, ∀ k : ℕ,
      |(ascPochhammer ℝ k).eval m| / (k.factorial : ℝ) ≤ C * ((k : ℝ) + 1) ^ (m - 1) := by
  refine ⟨Real.exp |m - 1|, Real.exp_pos _, fun k ↦ ?_⟩
  rw [abs_ascPochhammer_div_factorial_eq_prod]
  have hprod : ∏ j ∈ Finset.range k, (|m + (j : ℝ)| / ((j : ℝ) + 1)) ≤
      ∏ j ∈ Finset.range k, Real.exp ((m - 1) / ((j : ℝ) + 1)) := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
    rw [abs_of_pos (by positivity : 0 < m + (j : ℝ)),
      show (m + (j : ℝ)) / ((j : ℝ) + 1) = (m - 1) / ((j : ℝ) + 1) + 1 by
        field_simp [show (j : ℝ) + 1 ≠ 0 by positivity]; ring]
    exact Real.add_one_le_exp _
  rw [← Real.exp_sum] at hprod
  have hsum_eq : ∑ j ∈ Finset.range k, (m - 1) / ((j : ℝ) + 1) =
      (m - 1) * ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹ := by
    simp_rw [div_eq_mul_inv]; rw [← Finset.mul_sum]
  rw [hsum_eq] at hprod
  have hexp_le : (m - 1) * ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹ ≤
      |m - 1| + (m - 1) * Real.log ((k : ℝ) + 1) := by
    rcases le_or_gt 1 m with hm1 | hm1
    · linarith [mul_le_mul_of_nonneg_left (harmonic_le_one_add_log k) (sub_nonneg.mpr hm1),
        le_abs_self (m - 1)]
    · linarith [mul_le_mul_of_nonpos_left (log_add_one_le_harmonic k) (sub_nonpos.mpr hm1.le),
        abs_nonneg (m - 1)]
  calc ∏ j ∈ Finset.range k, (|m + (j : ℝ)| / ((j : ℝ) + 1))
    _ ≤ Real.exp ((m - 1) * ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹) := hprod
    _ ≤ Real.exp (|m - 1| + (m - 1) * Real.log ((k : ℝ) + 1)) := Real.exp_le_exp.mpr hexp_le
    _ = Real.exp |m - 1| * ((k : ℝ) + 1) ^ (m - 1) := by
        rw [Real.exp_add, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < k + 1), mul_comm (m - 1)]

private lemma abs_ascPochhammer_one_sub_div_factorial_le {m : ℝ} (hm : 0 < m) :
    ∃ C > 0, ∀ k : ℕ,
      |(ascPochhammer ℝ k).eval (1 - m)| / (k.factorial : ℝ) ≤ C * ((k : ℝ) + 1) ^ (-m) := by
  let K : ℕ := Nat.ceil m
  have hKm : m ≤ (K : ℝ) := Nat.le_ceil m
  let f : ℕ → ℝ := fun k ↦ |(ascPochhammer ℝ k).eval (1 - m)| / (k.factorial : ℝ)
  let P₀ : ℝ := ∏ j ∈ Finset.range K, (|1 - m + (j : ℝ)| / ((j : ℝ) + 1))
  let M₀ : ℝ := ∑ k ∈ Finset.range K, f k * ((k : ℝ) + 1) ^ m
  let HK : ℝ := ∑ j ∈ Finset.range K, ((j : ℝ) + 1)⁻¹
  let C : ℝ := max 1 (max M₀ (P₀ * Real.exp (m * HK)))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun k ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  by_cases hkK : k < K
  · have hsingle : f k * ((k : ℝ) + 1) ^ m ≤ M₀ :=
      Finset.single_le_sum (f := fun j ↦ f j * ((j : ℝ) + 1) ^ m)
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr hkK)
    have hleC : f k * ((k : ℝ) + 1) ^ m ≤ C :=
      hsingle.trans ((le_max_left _ _).trans (le_max_right _ _))
    calc f k = (f k * ((k : ℝ) + 1) ^ m) * ((k : ℝ) + 1) ^ (-m) := by
          rw [mul_assoc, ← Real.rpow_add hk_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ C * ((k : ℝ) + 1) ^ (-m) :=
          mul_le_mul_of_nonneg_right hleC (Real.rpow_nonneg hk_pos.le _)
  · have hKk : K ≤ k := not_lt.mp hkK
    have hsplit : f k = P₀ * ∏ j ∈ Finset.Ico K k, (|1 - m + (j : ℝ)| / ((j : ℝ) + 1)) := by
      dsimp [f, P₀]
      rw [abs_ascPochhammer_div_factorial_eq_prod, Finset.range_eq_Ico, Finset.range_eq_Ico]
      exact (Finset.prod_Ico_consecutive _ (Nat.zero_le K) hKk).symm
    have htail : ∏ j ∈ Finset.Ico K k, (|1 - m + (j : ℝ)| / ((j : ℝ) + 1)) ≤
        ∏ j ∈ Finset.Ico K k, Real.exp (-m / ((j : ℝ) + 1)) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
      have hpos : 0 < 1 - m + (j : ℝ) := by
        linarith [show (K : ℝ) ≤ (j : ℝ) from Nat.cast_le.mpr (Finset.mem_Ico.mp hj).1]
      rw [abs_of_pos hpos, show (1 - m + (j : ℝ)) / ((j : ℝ) + 1) =
          (-m / ((j : ℝ) + 1)) + 1 by field_simp [show (j : ℝ) + 1 ≠ 0 by positivity]; ring]
      exact Real.add_one_le_exp _
    rw [← Real.exp_sum] at htail
    have hsum_split : HK + ∑ j ∈ Finset.Ico K k, ((j : ℝ) + 1)⁻¹ =
        ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹ := by
      dsimp [HK]; simp_rw [Finset.range_eq_Ico]
      exact Finset.sum_Ico_consecutive _ (Nat.zero_le K) hKk
    have harg : (∑ j ∈ Finset.Ico K k, -m / ((j : ℝ) + 1)) =
        m * HK - m * ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹ := by
      simp_rw [div_eq_mul_inv]; rw [← Finset.mul_sum, ← hsum_split]; ring
    rw [harg] at htail
    have hexp_tail : ∏ j ∈ Finset.Ico K k, (|1 - m + (j : ℝ)| / ((j : ℝ) + 1)) ≤
        Real.exp (m * HK) * ((k : ℝ) + 1) ^ (-m) := by
      calc ∏ j ∈ Finset.Ico K k, (|1 - m + (j : ℝ)| / ((j : ℝ) + 1))
        _ ≤ Real.exp (m * HK - m * ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹) := htail
        _ ≤ Real.exp (m * HK + (-m) * Real.log ((k : ℝ) + 1)) :=
            Real.exp_le_exp.mpr (by nlinarith [hm, log_add_one_le_harmonic k])
        _ = Real.exp (m * HK) * ((k : ℝ) + 1) ^ (-m) := by
            rw [Real.exp_add, Real.rpow_def_of_pos hk_pos, mul_comm (-m)]
    have hleC : P₀ * Real.exp (m * HK) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    calc f k = P₀ * ∏ j ∈ Finset.Ico K k, (|1 - m + (j : ℝ)| / ((j : ℝ) + 1)) := hsplit
      _ ≤ P₀ * (Real.exp (m * HK) * ((k : ℝ) + 1) ^ (-m)) :=
          mul_le_mul_of_nonneg_left hexp_tail (Finset.prod_nonneg fun _ _ ↦ by positivity)
      _ = (P₀ * Real.exp (m * HK)) * ((k : ℝ) + 1) ^ (-m) := by ring
      _ ≤ C * ((k : ℝ) + 1) ^ (-m) :=
          mul_le_mul_of_nonneg_right hleC (Real.rpow_nonneg hk_pos.le _)

private lemma doubleNakagamiHankelTransform_abs_le_of_le {mH mG ΩH ΩG : ℝ}
    (hmH : 0 < mH) (hmG : 0 < mG) (hle : mH ≤ mG) (hΩH : 0 < ΩH) (hΩG : 0 < ΩG) :
    ∃ C > 0, ∀ t : ℝ,
      |doubleNakagamiHankelTransform mH mG ΩH ΩG t| ≤
        C * (1 + t ^ 2) ^ (-mH) * (1 + Real.log (1 + t ^ 2)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := abs_ascPochhammer_div_factorial_le_of_pos hmH
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := abs_ascPochhammer_one_sub_div_factorial_le hmG
  let Λ : ℝ := doubleNakagamiScale mH mG ΩH ΩG
  have hΛ : 0 < Λ := doubleNakagamiScale_pos hmH hmG hΩH hΩG
  let c₀ : ℝ := 0.25 * Λ
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  let a₀ : ℝ := min 1 c₀
  have ha₀ : 0 < a₀ := lt_min zero_lt_one hc₀
  let b₀ : ℝ := max 1 c₀
  have hb₀ : 1 ≤ b₀ := le_max_left _ _
  have hlog_b₀ : 0 ≤ Real.log b₀ := Real.log_nonneg hb₀
  let C : ℝ := C₁ * C₂ * a₀ ^ (-mH) * (1 + Real.log b₀)
  refine ⟨C, by dsimp [C]; positivity, fun t ↦ ?_⟩
  let u : ℝ := c₀ * t ^ 2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have h1u : 0 < 1 + u := by linarith
  let w : ℝ := u / (1 + u)
  have hw0 : 0 ≤ w := div_nonneg hu h1u.le
  have hw1 : w < 1 := by rw [div_lt_one h1u]; linarith
  have hw_abs : |w| < 1 := by rwa [abs_of_nonneg hw0]
  have h1w : 1 - w = (1 + u)⁻¹ := by dsimp [w]; field_simp [h1u.ne']; ring
  have hg_log : HasSum (fun m : ℕ ↦ w ^ (m + 1) / ((m : ℝ) + 1)) (Real.log (1 + u)) := by
    have hs := Real.hasSum_pow_div_log_of_abs_lt_one hw_abs
    rwa [h1w, Real.log_inv, neg_neg] at hs
  let g : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹ * w ^ k
  have hg_shift_le : ∀ m : ℕ, g (m + 1) ≤ w ^ (m + 1) / ((m : ℝ) + 1) := fun m ↦ by
    dsimp [g]; rw [div_eq_mul_inv, mul_comm (w ^ (m + 1)), Nat.cast_succ]
    exact mul_le_mul_of_nonneg_right
      ((inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)) (pow_nonneg hw0 _)
  have hg_shift : Summable (fun m : ℕ ↦ g (m + 1)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by dsimp [g]; positivity) hg_shift_le hg_log.summable
  have hg_sum : Summable g := (summable_nat_add_iff 1).mp hg_shift
  have hg_tsum : ∑' k : ℕ, g k ≤ 1 + Real.log (1 + u) := by
    rw [hg_sum.tsum_eq_zero_add]
    have hg0 : g 0 = 1 := by simp [g]
    have hshift_le : ∑' m : ℕ, g (m + 1) ≤ Real.log (1 + u) := by
      rw [← hg_log.tsum_eq]; exact hg_shift.tsum_le_tsum hg_shift_le hg_log.summable
    linarith
  let f : ℕ → ℝ := fun k ↦ ordinaryHypergeometricCoefficient mH (1 - mG) 1 k * w ^ k
  have hf_le : ∀ k : ℕ, ‖f k‖ ≤ (C₁ * C₂) * g k := fun k ↦ by
    dsimp only [f, ordinaryHypergeometricCoefficient]
    rw [ascPochhammer_eval_one, Real.norm_eq_abs]
    simp only [abs_mul, abs_inv, Nat.abs_cast, abs_pow, abs_of_nonneg hw0]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hrpow : ((k : ℝ) + 1) ^ (mH - 1) * ((k : ℝ) + 1) ^ (-mG) =
        ((k : ℝ) + 1) ^ (mH - mG) * ((k : ℝ) + 1)⁻¹ := by
      rw [← Real.rpow_add hk_pos, ← Real.rpow_neg_one, ← Real.rpow_add hk_pos]; congr 1; ring
    have hrpow_le : ((k : ℝ) + 1) ^ (mH - mG) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (sub_nonpos.mpr hle)
    calc (k ! : ℝ)⁻¹ * |(ascPochhammer ℝ k).eval mH| *
            |(ascPochhammer ℝ k).eval (1 - mG)| * (k ! : ℝ)⁻¹ * w ^ k
      _ = (|(ascPochhammer ℝ k).eval mH| / (k.factorial : ℝ)) *
            (|(ascPochhammer ℝ k).eval (1 - mG)| / (k.factorial : ℝ)) * w ^ k := by ring
      _ ≤ (C₁ * ((k : ℝ) + 1) ^ (mH - 1)) * (C₂ * ((k : ℝ) + 1) ^ (-mG)) * w ^ k := by
          gcongr
          · exact hC₁ k
          · exact hC₂ k
      _ = (C₁ * C₂) * (((k : ℝ) + 1) ^ (mH - mG) * ((k : ℝ) + 1)⁻¹) * w ^ k := by
          rw [← hrpow]; ring
      _ ≤ (C₁ * C₂) * (1 * ((k : ℝ) + 1)⁻¹) * w ^ k := by gcongr
      _ = (C₁ * C₂) * g k := by dsimp [g]; ring
  have hf_norm_sum : Summable (fun k : ℕ ↦ ‖f k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf_le (hg_sum.mul_left (C₁ * C₂))
  have hF_abs : |ordinaryHypergeometric mH (1 - mG) 1 w| ≤ C₁ * C₂ * (1 + Real.log (1 + u)) := by
    rw [← (hasSum_ordinaryHypergeometric mH (1 - mG) 1 (by rwa [Real.norm_eq_abs])).tsum_eq,
      ← Real.norm_eq_abs]
    calc ‖∑' k : ℕ, f k‖ ≤ ∑' k : ℕ, ‖f k‖ := norm_tsum_le_tsum_norm hf_norm_sum
      _ ≤ ∑' k : ℕ, (C₁ * C₂) * g k :=
          hf_norm_sum.tsum_le_tsum hf_le (hg_sum.mul_left (C₁ * C₂))
      _ = (C₁ * C₂) * ∑' k : ℕ, g k := tsum_mul_left
      _ ≤ (C₁ * C₂) * (1 + Real.log (1 + u)) := by gcongr
  have hpfaff : doubleNakagamiHankelTransform mH mG ΩH ΩG t =
      (1 + u) ^ (-mH) * ordinaryHypergeometric mH (1 - mG) 1 w := by
    have hneg : -0.25 * Λ * t ^ 2 = -u := by dsimp [u, c₀]; ring
    rw [doubleNakagamiHankelTransform_def, Real.ordinaryHypergeometricPfaff_def, hneg,
      sub_neg_eq_add, show -u / (-u - 1) = w by
        dsimp [w]; rw [show -u - 1 = -(1 + u) by ring, neg_div_neg_eq]]
  have h1t : 0 < 1 + t ^ 2 := by positivity
  have hpow_le : (1 + u) ^ (-mH) ≤ a₀ ^ (-mH) * (1 + t ^ 2) ^ (-mH) := by
    have hmin : a₀ * (1 + t ^ 2) ≤ 1 + u := by
      dsimp [u]; nlinarith [min_le_left (1 : ℝ) c₀, min_le_right (1 : ℝ) c₀, sq_nonneg t]
    calc (1 + u) ^ (-mH)
      _ ≤ (a₀ * (1 + t ^ 2)) ^ (-mH) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos ha₀ h1t) hmin (by linarith)
      _ = a₀ ^ (-mH) * (1 + t ^ 2) ^ (-mH) := Real.mul_rpow ha₀.le h1t.le
  have hlog_le : 1 + Real.log (1 + u) ≤ (1 + Real.log b₀) * (1 + Real.log (1 + t ^ 2)) := by
    have hmax : 1 + u ≤ b₀ * (1 + t ^ 2) := by
      dsimp [u]; nlinarith [le_max_left (1 : ℝ) c₀, le_max_right (1 : ℝ) c₀, sq_nonneg t]
    have hlog1 := (Real.log_le_log h1u hmax).trans_eq (Real.log_mul (by linarith) h1t.ne')
    nlinarith [Real.log_nonneg (by linarith [sq_nonneg t] : 1 ≤ 1 + t ^ 2)]
  rw [hpfaff, abs_mul, abs_of_nonneg (Real.rpow_nonneg h1u.le _)]
  calc (1 + u) ^ (-mH) * |ordinaryHypergeometric mH (1 - mG) 1 w|
    _ ≤ (a₀ ^ (-mH) * (1 + t ^ 2) ^ (-mH)) * (C₁ * C₂ * (1 + Real.log (1 + u))) := by gcongr
    _ ≤ (a₀ ^ (-mH) * (1 + t ^ 2) ^ (-mH)) *
          (C₁ * C₂ * ((1 + Real.log b₀) * (1 + Real.log (1 + t ^ 2)))) := by gcongr
    _ = C * (1 + t ^ 2) ^ (-mH) * (1 + Real.log (1 + t ^ 2)) := by dsimp [C]; ring

/-- Global polynomial-logarithmic decay bound for `doubleNakagamiHankelTransform`:
$|\Phi_{X_n}(t)| \le C (1 + t^2)^{-\min(m_{h_n}, m_{g_n})} (1 + \log(1 + t^2))$ for all
$t \in \mathbb{R}$. -/
theorem doubleNakagamiHankelTransform_abs_le {mH mG ΩH ΩG : ℝ}
    (hmH : 0 < mH) (hmG : 0 < mG) (hΩH : 0 < ΩH) (hΩG : 0 < ΩG) :
    ∃ C > 0, ∀ t : ℝ,
      |doubleNakagamiHankelTransform mH mG ΩH ΩG t| ≤
        C * (1 + t ^ 2) ^ (-min mH mG) * (1 + Real.log (1 + t ^ 2)) := by
  rcases le_total mH mG with hle | hle
  · obtain ⟨C, hC, hb⟩ := doubleNakagamiHankelTransform_abs_le_of_le hmH hmG hle hΩH hΩG
    exact ⟨C, hC, fun t ↦ by simpa [min_eq_left hle] using hb t⟩
  · obtain ⟨C, hC, hb⟩ := doubleNakagamiHankelTransform_abs_le_of_le hmG hmH hle hΩG hΩH
    exact ⟨C, hC, fun t ↦ by
      rw [doubleNakagamiHankelTransform_symm hmH hmG hΩH hΩG t, min_eq_right hle]; exact hb t⟩

/-- Global polynomial decay bound for `doubleNakagamiHankelTransform`: for every $\varepsilon > 0$,
$|\Phi_{X_n}(t)| \le C (1 + t^2)^{-(\min(m_{h_n}, m_{g_n}) - \varepsilon)}$ for all
$t \in \mathbb{R}$. -/
theorem doubleNakagamiHankelTransform_abs_le_rpow {mH mG ΩH ΩG ε : ℝ}
    (hmH : 0 < mH) (hmG : 0 < mG) (hΩH : 0 < ΩH) (hΩG : 0 < ΩG) (hε : 0 < ε) :
    ∃ C > 0, ∀ t : ℝ,
      |doubleNakagamiHankelTransform mH mG ΩH ΩG t| ≤
        C * (1 + t ^ 2) ^ (-(min mH mG - ε)) := by
  obtain ⟨C₀, hC₀, hbound⟩ := doubleNakagamiHankelTransform_abs_le hmH hmG hΩH hΩG
  refine ⟨C₀ * (1 + ε⁻¹), by positivity, fun t ↦ ?_⟩
  have h1t_pos : 0 < 1 + t ^ 2 := by positivity
  have hpow_ge : 1 ≤ (1 + t ^ 2) ^ ε := Real.one_le_rpow (by linarith [sq_nonneg t]) hε.le
  have hlog_le : Real.log (1 + t ^ 2) ≤ ε⁻¹ * (1 + t ^ 2) ^ ε := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h1t_pos ε)
    rw [Real.log_rpow h1t_pos] at h1
    calc Real.log (1 + t ^ 2) = ε⁻¹ * (ε * Real.log (1 + t ^ 2)) := by field_simp [hε.ne']
      _ ≤ ε⁻¹ * (1 + t ^ 2) ^ ε := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc |doubleNakagamiHankelTransform mH mG ΩH ΩG t|
    _ ≤ C₀ * (1 + t ^ 2) ^ (-min mH mG) * (1 + Real.log (1 + t ^ 2)) := hbound t
    _ ≤ C₀ * (1 + t ^ 2) ^ (-min mH mG) * ((1 + ε⁻¹) * (1 + t ^ 2) ^ ε) := by gcongr; linarith
    _ = C₀ * (1 + ε⁻¹) * ((1 + t ^ 2) ^ (-min mH mG) * (1 + t ^ 2) ^ ε) := by ring
    _ = C₀ * (1 + ε⁻¹) * (1 + t ^ 2) ^ (-(min mH mG - ε)) := by
        rw [← Real.rpow_add h1t_pos, show -min mH mG + ε = -(min mH mG - ε) by ring]

/-- Continuity and integrability of $H(t) = \mathcal{H}_{\mathrm{noDirect}}(t)$ and
$t \mapsto t\,\|H(t)\|$ on $(0, \infty)$ for double Nakagami-$m$ RIS links without a direct link
whenever $\sum_{n \in s} \min(m_{h_n}, m_{g_n}) > 1$. -/
theorem integrableOn_mul_rpsCharacteristicHankel_noDirect {ι : Type*} (s : Finset ι)
    {mH mG ΩH ΩG : ι → ℝ} (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n)
    (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n)
    (hsum : 1 < ∑ n ∈ s, min (mH n) (mG n)) :
    let H := rpsCharacteristicHankelNoDirect s mH mG ΩH ΩG
    Continuous H ∧
      IntegrableOn H (Ioi 0) ∧
      IntegrableOn (fun t ↦ t * ‖H t‖) (Ioi 0) := by
  intro H
  have hs_ne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h; subst h; norm_num at hsum
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
  have hH_cont : Continuous H := by
    dsimp only [H]; rw [funext (rpsCharacteristicHankel_noDirect_def s mH mG ΩH ΩG)]
    refine continuous_finsetProd s fun n hn ↦ ?_
    have hΛn := doubleNakagamiScale_pos (hmH n hn) (hmG n hn) (hΩH n hn) (hΩG n hn)
    have hcont_pf : ContinuousOn (Real.ordinaryHypergeometricPfaff (mH n) (mG n) 1)
        (Iio (1 / 2 : ℝ)) :=
      (Real.contDiffOn_ordinaryHypergeometricPfaff (mH n) (mG n) 1 (n := 0)).continuousOn
    refine hcont_pf.comp_continuous (by fun_prop : Continuous fun t : ℝ ↦
        -0.25 * doubleNakagamiScale (mH n) (mG n) (ΩH n) (ΩG n) * t ^ 2) fun t ↦ ?_
    change -0.25 * doubleNakagamiScale (mH n) (mG n) (ΩH n) (ΩG n) * t ^ 2 < 1 / 2
    linarith [show 0 ≤ 0.25 * doubleNakagamiScale (mH n) (mG n) (ΩH n) (ΩG n) * t ^ 2 by positivity]
  let S : ℝ := ∑ n ∈ s, min (mH n) (mG n)
  let δ : ℝ := (S - 1) / 2
  let ε : ℝ := δ / (s.card : ℝ)
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hε : 0 < ε := div_pos hδ hcard_pos
  have hex : ∀ n : ι, ∃ C : ℝ, 0 < C ∧ (n ∈ s → ∀ t : ℝ,
      |doubleNakagamiHankelTransform (mH n) (mG n) (ΩH n) (ΩG n) t| ≤
        C * (1 + t ^ 2) ^ (-(min (mH n) (mG n) - ε))) := fun n ↦ by
    by_cases hn : n ∈ s
    · obtain ⟨C, hC, hb⟩ := doubleNakagamiHankelTransform_abs_le_rpow
        (hmH n hn) (hmG n hn) (hΩH n hn) (hΩG n hn) hε
      exact ⟨C, hC, fun _ ↦ hb⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hn⟩
  choose C hC_pos hC_bound using hex
  let M : ℝ := ∏ n ∈ s, C n
  have hM_pos : 0 < M := Finset.prod_pos fun n _ ↦ hC_pos n
  let α : ℝ := (S + 1) / 2
  have hα : 1 < α := by dsimp [α]; linarith
  have hH_bound : ∀ t : ℝ, ‖H t‖ ≤ M * (1 + t ^ 2) ^ (-α) := fun t ↦ by
    have h1t : 0 < 1 + t ^ 2 := by positivity
    have hexp_sum : ∑ n ∈ s, -(min (mH n) (mG n) - ε) = -α := by
      have hcard_eps : ∑ _n ∈ s, ε = δ := by
        rw [Finset.sum_const, nsmul_eq_mul]; dsimp [ε]; field_simp [hcard_pos.ne']
      calc ∑ n ∈ s, -(min (mH n) (mG n) - ε)
        _ = (∑ _n ∈ s, ε) - ∑ n ∈ s, min (mH n) (mG n) := by
            simp_rw [neg_sub, Finset.sum_sub_distrib]
        _ = -α := by rw [hcard_eps]; dsimp [α, δ]; ring
    dsimp only [H]
    rw [rpsCharacteristicHankel_noDirect_def, Real.norm_eq_abs, Finset.abs_prod]
    calc ∏ n ∈ s, |doubleNakagamiHankelTransform (mH n) (mG n) (ΩH n) (ΩG n) t|
      _ ≤ ∏ n ∈ s, (C n * (1 + t ^ 2) ^ (-(min (mH n) (mG n) - ε))) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun n hn ↦ hC_bound n hn t
      _ = M * ∏ n ∈ s, (1 + t ^ 2) ^ (-(min (mH n) (mG n) - ε)) := Finset.prod_mul_distrib
      _ = M * (1 + t ^ 2) ^ (-α) := by rw [← Real.rpow_sum_of_pos h1t, hexp_sum]
  have hcont_rpow : Continuous fun t : ℝ ↦ (1 + t ^ 2) ^ (-α) :=
    (continuous_const.add (continuous_pow 2)).rpow_const fun t ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'
  have hpow_le : ∀ t : ℝ, 0 < t → (1 + t ^ 2) ^ (-α) ≤ t ^ (-2 * α) := fun t ht0 ↦
    (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ht0) (by linarith) (by linarith)).trans_eq (by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring)
  have hint_Ioc : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2) ^ (-α)) (Ioc 0 1) :=
    hcont_rpow.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_t_Ioc : IntegrableOn (fun t : ℝ ↦ t * (1 + t ^ 2) ^ (-α)) (Ioc 0 1) :=
    (continuous_id.mul hcont_rpow).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_Ioi1 : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2) ^ (-α)) (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : -2 * α < -1) zero_lt_one).mono'
      hcont_rpow.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact hpow_le t (lt_trans zero_lt_one ht)
  have hint_t_Ioi1 : IntegrableOn (fun t : ℝ ↦ t * (1 + t ^ 2) ^ (-α)) (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : 1 - 2 * α < -1) zero_lt_one).mono'
      (continuous_id.mul hcont_rpow).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_of_nonneg (mul_nonneg ht0.le (Real.rpow_nonneg (by positivity) _))]
    calc t * (1 + t ^ 2) ^ (-α) ≤ t * t ^ (-2 * α) :=
          mul_le_mul_of_nonneg_left (hpow_le t ht0) ht0.le
      _ = t ^ (1 - 2 * α) := by
          nth_rw 1 [← Real.rpow_one t]
          rw [← Real.rpow_add ht0]; congr 1; ring
  have hint_H : IntegrableOn H (Ioi 0) := by
    have hbase : IntegrableOn (fun t : ℝ ↦ M * (1 + t ^ 2) ^ (-α)) (Ioi 0) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]
      exact (hint_Ioc.union hint_Ioi1).const_mul M
    exact hbase.mono' hH_cont.aestronglyMeasurable (ae_of_all _ hH_bound)
  have hint_tH : IntegrableOn (fun t ↦ t * ‖H t‖) (Ioi 0) := by
    have hbase : IntegrableOn (fun t : ℝ ↦ M * (t * (1 + t ^ 2) ^ (-α))) (Ioi 0) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]
      exact (hint_t_Ioc.union hint_t_Ioi1).const_mul M
    refine hbase.mono' (continuous_id.mul hH_cont.norm).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_of_nonneg (mul_nonneg ht.le (norm_nonneg _))]
    calc t * ‖H t‖ ≤ t * (M * (1 + t ^ 2) ^ (-α)) :=
          mul_le_mul_of_nonneg_left (hH_bound t) ht.le
      _ = M * (t * (1 + t ^ 2) ^ (-α)) := by ring
  exact ⟨hH_cont, hint_H, hint_tH⟩

/-! ### Large-$N$ RPS Exponential Distribution & Linear $N$-Scaling (Section III) -/

/-- Large-$N$ quadrature variance $\sigma_1^2 = N \rho \Omega_g \Omega_h / 2$ of the real and
imaginary parts of $Y = \sqrt{\rho}\sum_{n=1}^N X_n \exp(\jmath \phi_n)$ (Section III). -/
@[expose, nolint defsWithUnderscore]
noncomputable def rpsLargeNVariance (N : ℕ) (ρ ΩH ΩG : ℝ) : ℝ :=
  (N : ℝ) * ρ * ΩG * ΩH / 2

/-- Unfolding lemma for `rpsLargeNVariance`. -/
theorem rpsLargeNVariance_def (N : ℕ) (ρ ΩH ΩG : ℝ) :
    rpsLargeNVariance N ρ ΩH ΩG = (N : ℝ) * ρ * ΩG * ΩH / 2 :=
  rfl

/-- Exponential rate parameter $1 / (2\sigma_1^2)$ of $|Y|^2$ in the large-$N$ RPS Gaussian
limit (Section III). -/
@[expose, nolint defsWithUnderscore]
noncomputable def rpsLargeNExpRate (N : ℕ) (ρ ΩH ΩG : ℝ) : ℝ :=
  1 / (2 * rpsLargeNVariance N ρ ΩH ΩG)

/-- Unfolding lemma for `rpsLargeNExpRate`. -/
theorem rpsLargeNExpRate_def (N : ℕ) (ρ ΩH ΩG : ℝ) :
    rpsLargeNExpRate N ρ ΩH ΩG = 1 / (2 * rpsLargeNVariance N ρ ΩH ΩG) :=
  rfl

/-- Mean of $|Y|^2$ equals $2\sigma_1^2 = N \Omega_g \Omega_h \rho$, proving linear scaling of
end-to-end SNR with the number $N$ of RIS elements (Section III). -/
theorem two_mul_rpsLargeNVariance (N : ℕ) (ρ ΩH ΩG : ℝ) :
    2 * rpsLargeNVariance N ρ ΩH ΩG = (N : ℝ) * ΩG * ΩH * ρ := by
  unfold rpsLargeNVariance; ring

/-- In the large-$N$ CLT regime where
$\mathrm{Re}\{Y\}, \mathrm{Im}\{Y\} \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, \sigma_1^2)$
with $\sigma_1^2 > 0$, the squared envelope $|Y|^2 = (\mathrm{Re}\{Y\})^2 + (\mathrm{Im}\{Y\})^2$
follows the exponential law `ProbabilityTheory.expMeasure (1 / (2 * σ₁ ^ 2))` with PDF
$\frac{1}{2\sigma_1^2} e^{-x/(2\sigma_1^2)}$, CDF $1 - e^{-x/(2\sigma_1^2)}$, and
characteristic function $(1 - 2\jmath \sigma_1^2 t)^{-1}$ (Section III). -/
theorem rpsLargeN_gaussian_sq_sum_law {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {YR YI : Ω₀ → ℝ} {σ₁ : ℝ} (hσ : 0 < σ₁)
    (hYR : HasLaw YR (gaussianReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hYI : HasLaw YI (gaussianReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hindep : IndepFun YR YI P) :
    HasLaw (fun ω ↦ YR ω ^ 2 + YI ω ^ 2) (expMeasure (1 / (2 * σ₁ ^ 2))) P ∧
      (∀ x ≥ 0, cdf (expMeasure (1 / (2 * σ₁ ^ 2))) x = 1 - Real.exp (-x / (2 * σ₁ ^ 2))) ∧
      (∀ t : ℝ, charFun (expMeasure (1 / (2 * σ₁ ^ 2))) t =
        (1 - 2 * Complex.I * (σ₁ ^ 2 : ℝ) * t)⁻¹) := by
  have hm2 : Measurable (fun x : ℝ ↦ x ^ 2) := measurable_id.pow_const 2
  have h_sum_law :
      HasLaw (fun ω ↦ YR ω ^ 2 + YI ω ^ 2) (expMeasure (1 / (2 * σ₁ ^ 2))) P := by
    have hmap : (gaussianReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩).map (fun x : ℝ ↦ x ^ 2) =
        gammaMeasure (1 / 2) (1 / (2 * σ₁ ^ 2)) := by
      have hscale : gaussianReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ =
          (gaussianReal 0 1).map (fun x : ℝ ↦ σ₁ * x) := by
        rw [gaussianReal_map_const_mul]
        congr 1
        · ring
        · rw [mul_one]; rfl
      rw [hscale, Measure.map_map hm2 (measurable_const_mul σ₁),
        show ((fun x : ℝ ↦ x ^ 2) ∘ fun x : ℝ ↦ σ₁ * x) =
            ((fun x : ℝ ↦ σ₁ ^ 2 * x) ∘ fun x : ℝ ↦ x ^ 2) by ext x; dsimp; ring,
        ← Measure.map_map (measurable_const_mul (σ₁ ^ 2)) hm2,
        TauCeti.Probability.gaussianReal_map_sq,
        TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure (by norm_num : (0 : ℝ) < 1),
        TauCeti.Probability.gammaMeasure_map_const_mul (sq_pos_of_pos hσ)]
      congr 1; field_simp [hσ.ne']
    have h1 : HasLaw (fun ω ↦ YR ω ^ 2) (gammaMeasure (1 / 2) (1 / (2 * σ₁ ^ 2))) P :=
      ⟨hm2.comp_aemeasurable hYR.aemeasurable, by
        change Measure.map ((fun x : ℝ ↦ x ^ 2) ∘ YR) P = _
        rw [← AEMeasurable.map_map_of_aemeasurable hm2.aemeasurable hYR.aemeasurable,
          hYR.map_eq, hmap]⟩
    have h2 : HasLaw (fun ω ↦ YI ω ^ 2) (gammaMeasure (1 / 2) (1 / (2 * σ₁ ^ 2))) P :=
      ⟨hm2.comp_aemeasurable hYI.aemeasurable, by
        change Measure.map ((fun x : ℝ ↦ x ^ 2) ∘ YI) P = _
        rw [← AEMeasurable.map_map_of_aemeasurable hm2.aemeasurable hYI.aemeasurable,
          hYI.map_eq, hmap]⟩
    have hsum := (hindep.comp hm2 hm2).hasLaw_add h1 h2
    have hconv : (gammaMeasure (1 / 2) (1 / (2 * σ₁ ^ 2))).conv
          (gammaMeasure (1 / 2) (1 / (2 * σ₁ ^ 2))) = expMeasure (1 / (2 * σ₁ ^ 2)) := by
      rw [TauCeti.Probability.gammaMeasure_conv_gammaMeasure (by norm_num) (by norm_num)
        (by positivity), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]; rfl
    rwa [hconv] at hsum
  refine ⟨h_sum_law, ?_, ?_⟩
  · intro x hx
    rw [cdf_expMeasure_eq (by positivity) x, ite_eq_left_iff.mpr fun h ↦ absurd hx h, neg_div]
    congr 2; ring
  · intro t
    rw [TauCeti.Probability.charFun_expMeasure (by positivity) t]
    have hne1 : ((2 * σ₁ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * σ₁ ^ 2 ≠ 0)
    have hne2 : (1 - 2 * Complex.I * (σ₁ ^ 2 : ℝ) * t) ≠ 0 := by
      by_cases ht : t = 0
      · simp [ht]
      · intro h0; have him := congrArg Complex.im h0; simp [ht, sq, hσ.ne'] at him
    have hσC : (σ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    push_cast; field_simp [hne1, hne2, hσC]

end

end Papers.arxiv_2309_11893
