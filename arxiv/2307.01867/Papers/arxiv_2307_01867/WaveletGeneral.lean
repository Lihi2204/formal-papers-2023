module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Rzadkowski, "Normalized Gompertz
   wavelets and their application", arXiv:2307.01867, https://arxiv.org/abs/2307.01867. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# General Continuous Wavelet Theory (Section 3.1)

This module formalizes the general wavelet definitions and admissibility properties from
Section 3.1 of Grzegorz Rządkowski, *"Normalized Gompertz wavelets and their application"*
(`Gompertz_G_Rzadkowski.tex`, lines 154–176, `arXiv:2307.01867`).

## Main declarations

* `Papers.arxiv_2307_01867.unitaryFourierTransform`: the unitary Fourier transform
  $\widehat{\psi}(\xi) = \frac{1}{\sqrt{2\pi}} \int_{-\infty}^{\infty} \psi(x) e^{-i\xi x}\,dx$.
* `Papers.arxiv_2307_01867.admissibilityConst`,
  `Papers.arxiv_2307_01867.IsAdmissibleWavelet`: the wavelet admissibility constant
  $C_\psi = 2\pi \int_{-\infty}^{\infty} |\xi|^{-1} |\widehat{\psi}(\xi)|^2\,d\xi$ and the
  admissibility predicate $\psi \in L^1(\mathbb{R})$ with $C_\psi < \infty$.
* `Papers.arxiv_2307_01867.unitaryFourierTransform_zero_of_isAdmissible`,
  `Papers.arxiv_2307_01867.integral_eq_zero_of_isAdmissible`: necessary vanishing-mean
  condition $\widehat{\psi}(0) = 0$ and $\int_{-\infty}^{\infty} \psi(x)\,dx = 0$ for any
  admissible wavelet.
* `Papers.arxiv_2307_01867.isAdmissibleWavelet_of_integral_zero_moment`: Daubechies's sufficient
  condition for admissibility when $\psi \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$,
  $\int_{-\infty}^{\infty} \psi(x)\,dx = 0$, and
  $\int_{-\infty}^{\infty} |\psi(x)|(1 + |x|)^\alpha\,dx < \infty$ for some $\alpha > 0$.
* `Papers.arxiv_2307_01867.childWavelet`,
  `Papers.arxiv_2307_01867.integral_sq_childWavelet`: dilated and translated child wavelets
  $\psi^{a,b}(x) = |a|^{-1/2}\psi((x - b)/a)$ and their $L^2$-norm invariance.
* `Papers.arxiv_2307_01867.cwt`, `Papers.arxiv_2307_01867.cwt_self_of_norm_sq_eq_one`,
  `Papers.arxiv_2307_01867.abs_cwt_le_norm_mul_norm`: the continuous wavelet transform
  $(T^{\mathrm{wav}} f)(a, b) = \int_{-\infty}^{\infty} f(x)\psi^{a,b}(x)\,dx$ and its basic
  normalization and Cauchy–Schwarz bounds.

## Source correspondence

* `Gompertz_G_Rzadkowski.tex` (Section 3.1, lines 154–176):
  * Eq.  & line 163: `unitaryFourierTransform`, `admissibilityConst`,
    `IsAdmissibleWavelet`
  * Line 165 (necessary condition): `unitaryFourierTransform_zero_of_isAdmissible`,
    `integral_eq_zero_of_isAdmissible`
  * Line 165 (sufficient condition, citing Daubechies p. 24):
    `isAdmissibleWavelet_of_integral_zero_moment`
  * Line 169: `childWavelet`, `integrable_childWavelet`, `memLp_childWavelet`,
    `integral_sq_childWavelet`
  * Eq.  (line 174): `cwt`, `cwt_self_of_norm_sq_eq_one`, `abs_cwt_le_norm_mul_norm`

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology ENNReal FourierTransform InnerProductSpace

namespace Papers.arxiv_2307_01867

/-! ### Unitary Fourier Transform and Wavelet Admissibility -/

/-- The unitary Fourier transform
`𝓕_u ψ (ξ) = (2π)⁻¹/² ∫ x, ψ(x) exp (-i ξ x) dx` on `ℝ`
(Section 3.1, eq. on line 163 of `arXiv:2307.01867`). -/
def unitaryFourierTransform (ψ : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, (ψ x : ℂ) * Complex.exp (-Complex.I * ξ * x)

/-- Definitional unfolding of `unitaryFourierTransform`. -/
theorem unitaryFourierTransform_def (ψ : ℝ → ℝ) (ξ : ℝ) :
    unitaryFourierTransform ψ ξ =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, (ψ x : ℂ) * Complex.exp (-Complex.I * ξ * x) :=
  rfl

/-- Agreement of `unitaryFourierTransform ψ` with `MeasureTheory.bochnerFourier` applied to
`x ↦ (ψ x : ℂ)`. -/
theorem unitaryFourierTransform_eq_bochnerFourier (ψ : ℝ → ℝ) (ξ : ℝ) :
    unitaryFourierTransform ψ ξ = MeasureTheory.bochnerFourier (fun x : ℝ ↦ (ψ x : ℂ)) ξ := by
  rw [unitaryFourierTransform_def, MeasureTheory.bochnerFourier_def]
  have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  have hpi_nonneg : 0 ≤ 2 * Real.pi := by positivity
  have hscale : (2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) = (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [hfin, neg_div, Real.rpow_neg hpi_nonneg, ← Real.sqrt_eq_rpow]
  rw [hscale, Complex.real_smul]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm (ψ x : ℂ)]
  congr 2
  have hinner : (⟪x, ξ⟫_ℝ : ℂ) = (x : ℂ) * (ξ : ℂ) := by
    simp [RCLike.inner_apply, mul_comm]
  rw [hinner]
  ring

/-- Evaluation of `unitaryFourierTransform` at zero frequency `ξ = 0`. -/
@[simp]
theorem unitaryFourierTransform_zero_arg (ψ : ℝ → ℝ) :
    unitaryFourierTransform ψ 0 =
      (Real.sqrt (2 * Real.pi))⁻¹ * ((∫ x : ℝ, ψ x : ℝ) : ℂ) := by
  simp only [unitaryFourierTransform_def, Complex.ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero, mul_one, integral_complex_ofReal]

/-- Real scalar multiplication commutes with `unitaryFourierTransform`. -/
@[simp]
theorem unitaryFourierTransform_const_smul (c : ℝ) (ψ : ℝ → ℝ) (ξ : ℝ) :
    unitaryFourierTransform (c • ψ) ξ = (c : ℂ) * unitaryFourierTransform ψ ξ := by
  simp only [unitaryFourierTransform_def, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  have hmul : (∫ x : ℝ, (c : ℂ) * (ψ x : ℂ) * Complex.exp (-Complex.I * ξ * x)) =
      (c : ℂ) * ∫ x : ℝ, (ψ x : ℂ) * Complex.exp (-Complex.I * ξ * x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  rw [hmul]
  ring

/-- Constant multiplication commutes with `unitaryFourierTransform`. -/
theorem unitaryFourierTransform_const_mul (c : ℝ) (ψ : ℝ → ℝ) (ξ : ℝ) :
    unitaryFourierTransform (fun x ↦ c * ψ x) ξ = (c : ℂ) * unitaryFourierTransform ψ ξ :=
  unitaryFourierTransform_const_smul c ψ ξ

/-- Pointwise uniform bound `‖unitaryFourierTransform ψ ξ‖ ≤ (2π)⁻¹/² ∫ |ψ|` for `ψ ∈ L¹(ℝ)`. -/
theorem norm_unitaryFourierTransform_le {ψ : ℝ → ℝ} (hψ : Integrable ψ) (ξ : ℝ) :
    ‖unitaryFourierTransform ψ ξ‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, |ψ x| := by
  rw [unitaryFourierTransform_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  gcongr
  have hint_norm : Integrable (fun x : ℝ ↦ ‖(ψ x : ℂ) * Complex.exp (-Complex.I * ξ * x)‖) := by
    refine hψ.norm.congr (.of_forall fun x ↦ ?_)
    dsimp only
    have hexp : -Complex.I * (ξ : ℂ) * (x : ℂ) = (((-(ξ * x) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
  calc ‖∫ x : ℝ, (ψ x : ℂ) * Complex.exp (-Complex.I * ξ * x)‖
      ≤ ∫ x : ℝ, ‖(ψ x : ℂ) * Complex.exp (-Complex.I * ξ * x)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, |ψ x| := by
        refine integral_mono hint_norm hψ.norm fun x ↦ ?_
        have hexp : -Complex.I * (ξ : ℂ) * (x : ℂ) = (((-(ξ * x) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs]

/-- Continuity of `unitaryFourierTransform ψ` whenever `ψ ∈ L¹(ℝ)` (Section 3.1, line 165). -/
theorem continuous_unitaryFourierTransform {ψ : ℝ → ℝ} (hψ : Integrable ψ) :
    Continuous (unitaryFourierTransform ψ) := by
  have heq : unitaryFourierTransform ψ =
      fun ξ : ℝ ↦ ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
        𝓕 (fun x : ℝ ↦ (ψ x : ℂ)) ((2 * Real.pi)⁻¹ • ξ) := by
    ext ξ
    rw [unitaryFourierTransform_eq_bochnerFourier, MeasureTheory.bochnerFourier_eq_smul_fourier]
    simp
  rw [heq]
  have hcontF : Continuous (𝓕 (fun x : ℝ ↦ (ψ x : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hψ.ofReal
  have hcont_c : Continuous fun _ : ℝ ↦ ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) := continuous_const
  exact hcont_c.smul (hcontF.comp (continuous_const_smul (2 * Real.pi)⁻¹))

/-- Plancherel $L^2$-membership for `unitaryFourierTransform ψ` when `ψ ∈ L¹(ℝ) ∩ L²(ℝ)`. -/
theorem memLp_unitaryFourierTransform {ψ : ℝ → ℝ} (hL1 : Integrable ψ) (hL2 : MemLp ψ 2 volume) :
    MemLp (unitaryFourierTransform ψ) 2 volume := by
  have heq : unitaryFourierTransform ψ = MeasureTheory.bochnerFourier (fun x : ℝ ↦ (ψ x : ℂ)) :=
    funext (unitaryFourierTransform_eq_bochnerFourier ψ)
  rw [heq]
  exact hL1.ofReal.memLp_bochnerFourier_two hL2.ofReal

/-- The wavelet admissibility constant
`C_ψ = 2π ∫_{-∞}^{∞} |ξ|⁻¹ ‖𝓕_u ψ (ξ)‖² dξ`
(Section 3.1, Eq.  of `arXiv:2307.01867`). -/
def admissibilityConst (ψ : ℝ → ℝ) : ℝ :=
  2 * Real.pi * ∫ ξ : ℝ, |ξ|⁻¹ * ‖unitaryFourierTransform ψ ξ‖ ^ 2

/-- Definitional unfolding of `admissibilityConst`. -/
theorem admissibilityConst_def (ψ : ℝ → ℝ) :
    admissibilityConst ψ = 2 * Real.pi * ∫ ξ : ℝ, |ξ|⁻¹ * ‖unitaryFourierTransform ψ ξ‖ ^ 2 :=
  rfl

/-- Non-negativity of the wavelet admissibility constant. -/
theorem admissibilityConst_nonneg (ψ : ℝ → ℝ) : 0 ≤ admissibilityConst ψ := by
  rw [admissibilityConst_def]
  refine mul_nonneg (by positivity) (integral_nonneg fun ξ ↦ ?_)
  positivity

/-- A real-valued function `ψ : ℝ → ℝ` is an admissible mother wavelet when `ψ ∈ L¹(ℝ)` and
`ξ ↦ |ξ|⁻¹ ‖𝓕_u ψ (ξ)‖²` is integrable on `ℝ`, i.e. `C_ψ < ∞`
(Section 3.1, lines 156–160 of `arXiv:2307.01867`). -/
def IsAdmissibleWavelet (ψ : ℝ → ℝ) : Prop :=
  Integrable ψ ∧ Integrable (fun ξ : ℝ ↦ |ξ|⁻¹ * ‖unitaryFourierTransform ψ ξ‖ ^ 2)

/-- Definitional unfolding of `IsAdmissibleWavelet`. -/
theorem isAdmissibleWavelet_def (ψ : ℝ → ℝ) :
    IsAdmissibleWavelet ψ ↔
      Integrable ψ ∧ Integrable (fun ξ : ℝ ↦ |ξ|⁻¹ * ‖unitaryFourierTransform ψ ξ‖ ^ 2) :=
  Iff.rfl

/-- Scalar multiples of an admissible wavelet remain admissible. -/
theorem isAdmissibleWavelet_const_smul {ψ : ℝ → ℝ} (hψ : IsAdmissibleWavelet ψ) (c : ℝ) :
    IsAdmissibleWavelet (c • ψ) := by
  refine ⟨hψ.1.smul c, ?_⟩
  have heq : (fun ξ : ℝ ↦ |ξ|⁻¹ * ‖unitaryFourierTransform (c • ψ) ξ‖ ^ 2) =
      fun ξ : ℝ ↦ c ^ 2 * (|ξ|⁻¹ * ‖unitaryFourierTransform ψ ξ‖ ^ 2) := by
    ext ξ
    rw [unitaryFourierTransform_const_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  rw [heq]
  exact hψ.2.const_mul (c ^ 2)

/-! ### Necessary and Sufficient Conditions for Admissibility -/

private lemma not_integrableOn_inv_Ioo {δ : ℝ} (hδ : 0 < δ) :
    ¬ IntegrableOn (fun ξ : ℝ ↦ ξ⁻¹) (Ioo 0 δ) := by
  intro hint
  have hint_ioc : IntegrableOn (fun ξ : ℝ ↦ ξ⁻¹) (Ioc 0 δ) :=
    hint.congr_set_ae Ioo_ae_eq_Ioc.symm
  set M₀ : ℝ := ∫ ξ : ℝ in Ioc 0 δ, ξ⁻¹
  have hbound : ∀ ε ∈ Ioo (0 : ℝ) δ, Real.log (δ / ε) ≤ M₀ := by
    intro ε hε
    rw [← integral_inv_of_pos hε.1 hδ, intervalIntegral.integral_of_le hε.2.le]
    refine setIntegral_mono_set hint_ioc ?_ (.of_forall (Ioc_subset_Ioc_left hε.1.le))
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) δ))]
      with ξ hξ
    exact inv_nonneg.mpr hξ.1.le
  have htend_div : Tendsto (fun ε : ℝ ↦ δ / ε) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop hδ tendsto_inv_nhdsGT_zero
  have htend_log : Tendsto (fun ε : ℝ ↦ Real.log (δ / ε)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp htend_div
  have hev_gt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), M₀ < Real.log (δ / ε) :=
    htend_log.eventually (eventually_gt_atTop M₀)
  have hev_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Real.log (δ / ε) ≤ M₀ := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    exact hbound ε hε
  obtain ⟨ε, hgt, hle⟩ := (hev_gt.and hev_le).exists
  linarith

/-- **Necessary condition for wavelet admissibility** (Section 3.1, line 165):
if `ψ` is an admissible wavelet, then `𝓕_u ψ (0) = 0`. -/
theorem unitaryFourierTransform_zero_of_isAdmissible {ψ : ℝ → ℝ} (hψ : IsAdmissibleWavelet ψ) :
    unitaryFourierTransform ψ 0 = 0 := by
  by_contra h0
  set c : ℝ := ‖unitaryFourierTransform ψ 0‖ / 2
  have hc_pos : 0 < c := half_pos (norm_pos_iff.mpr h0)
  have hc_lt : c < ‖unitaryFourierTransform ψ 0‖ := half_lt_self (norm_pos_iff.mpr h0)
  have hcont : Continuous fun ξ : ℝ ↦ ‖unitaryFourierTransform ψ ξ‖ :=
    (continuous_unitaryFourierTransform hψ.1).norm
  have hnhds : ∀ᶠ ξ in 𝓝 (0 : ℝ), c < ‖unitaryFourierTransform ψ ξ‖ :=
    hcont.continuousAt.eventually (Ioi_mem_nhds hc_lt)
  rcases Metric.eventually_nhds_iff.mp hnhds with ⟨δ, hδ, hball⟩
  have hdom : ∀ ξ ∈ Ioo (0 : ℝ) δ,
      c ^ 2 * ξ⁻¹ ≤ |ξ|⁻¹ * ‖unitaryFourierTransform ψ ξ‖ ^ 2 := by
    intro ξ hξ
    have hmem : dist ξ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]
      exact hξ.2
    have hnorm : c ≤ ‖unitaryFourierTransform ψ ξ‖ := (hball hmem).le
    have hsq : c ^ 2 ≤ ‖unitaryFourierTransform ψ ξ‖ ^ 2 := by nlinarith
    rw [abs_of_pos hξ.1, mul_comm (c ^ 2)]
    exact mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hξ.1.le)
  have hs_meas : MeasurableSet (Ioo (0 : ℝ) δ) := measurableSet_Ioo
  have hint_dom : IntegrableOn (fun ξ : ℝ ↦ c ^ 2 * ξ⁻¹) (Ioo 0 δ) := by
    refine hψ.2.integrableOn.mono' ?_ ?_
    · exact ((continuousOn_id.inv₀ fun ξ hξ ↦ (mem_Ioo.mp hξ).1.ne').const_mul
        (c ^ 2)).aestronglyMeasurable hs_meas
    · filter_upwards [ae_restrict_mem hs_meas] with ξ hξ
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg c) (inv_nonneg.mpr hξ.1.le))]
      exact hdom ξ hξ
  have hint_inv : IntegrableOn (fun ξ : ℝ ↦ ξ⁻¹) (Ioo 0 δ) := by
    have hmul : IntegrableOn (fun ξ : ℝ ↦ (c ^ 2)⁻¹ * (c ^ 2 * ξ⁻¹)) (Ioo 0 δ) :=
      hint_dom.const_mul (c ^ 2)⁻¹
    refine hmul.congr (.of_forall fun ξ ↦ ?_)
    simp [hc_pos.ne']
  exact not_integrableOn_inv_Ioo hδ hint_inv

/-- **Zero-mean necessary condition** (Section 3.1, line 165):
every admissible mother wavelet satisfies `∫ x, ψ(x) dx = 0`. -/
theorem integral_eq_zero_of_isAdmissible {ψ : ℝ → ℝ} (hψ : IsAdmissibleWavelet ψ) :
    ∫ x : ℝ, ψ x = 0 := by
  have h0 := unitaryFourierTransform_zero_of_isAdmissible hψ
  rw [unitaryFourierTransform_zero_arg] at h0
  have hpi : (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
  have hint_c : ((∫ x : ℝ, ψ x : ℝ) : ℂ) = 0 := (mul_eq_zero.mp h0).resolve_left hpi
  exact Complex.ofReal_eq_zero.mp hint_c

private lemma norm_cexp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hderiv : ∀ t ∈ (univ : Set ℝ),
      HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
        (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) (1 * Complex.I) t :=
      Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
    rw [one_mul] at h1
    exact (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp t h1
  have hbound : ∀ t ∈ (univ : Set ℝ),
      ‖Complex.exp ((t : ℂ) * Complex.I) * Complex.I‖ ≤ (1 : ℝ) := by
    intro t _
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  have hmv := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hbound (mem_univ (0 : ℝ)) (mem_univ θ)
  simpa [Real.norm_eq_abs] using hmv

private lemma norm_cexp_ofReal_mul_I_sub_one_le_two_mul_rpow {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ 2 * |θ| ^ β := by
  rcases le_or_gt |θ| 1 with hle | hgt
  · have h1 : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| :=
      norm_cexp_ofReal_mul_I_sub_one_le θ
    have h2 : |θ| ≤ |θ| ^ β := by
      rcases eq_or_lt_of_le (abs_nonneg θ) with hzero | hpos
      · rw [← hzero, Real.zero_rpow hβ0.ne']
      · conv_lhs => rw [← Real.rpow_one |θ|]
        exact Real.rpow_le_rpow_of_exponent_ge hpos hle hβ1
    have h3 : 0 ≤ |θ| ^ β := Real.rpow_nonneg (abs_nonneg θ) β
    linarith
  · have htri : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ 2 := by
      calc ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖
          ≤ ‖Complex.exp ((θ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]
        _ = 2 := by norm_num
    have hpow : 1 ≤ |θ| ^ β := Real.one_le_rpow hgt.le hβ0.le
    linarith

private lemma integrableOn_abs_rpow_Ioo_neg_one_one {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun ξ : ℝ ↦ |ξ| ^ r) (Ioo (-1) 1) := by
  have hpos : IntegrableOn (fun ξ : ℝ ↦ |ξ| ^ r) (Ioo 0 1) := by
    have h01 : IntegrableOn (fun ξ : ℝ ↦ ξ ^ r) (Ioo 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' hr)
    refine h01.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Ioo
    rw [abs_of_pos hξ.1]
  have hneg : IntegrableOn (fun ξ : ℝ ↦ |ξ| ^ r) (Ioo (-1) 0) := by
    have hpre : (Neg.neg ⁻¹' Ioo (0 : ℝ) 1) = Ioo (-1 : ℝ) 0 := by
      ext ξ
      simp only [mem_preimage, mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hcomp := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (f := fun ξ : ℝ ↦ |ξ| ^ r) (s := Ioo (0 : ℝ) 1)).mpr hpos
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun ξ _ ↦ ?_) measurableSet_Ioo
    simp
  have hunion : Ioo (-1 : ℝ) 1 =ᵐ[volume] Ioo (-1 : ℝ) 0 ∪ Ioo 0 1 := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with ξ hξ0
    simp only [mem_compl_iff, mem_singleton_iff] at hξ0
    simp only [mem_Ioo, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
      · exact Or.inl ⟨h1, hlt⟩
      · exact (hξ0 rfl).elim
      · exact Or.inr ⟨hgt, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
  exact (hneg.union hpos).congr_set_ae hunion

/-- **Daubechies's sufficient condition for wavelet admissibility** (Section 3.1, line 165,
citing Daubechies, *Ten Lectures on Wavelets*, p. 24): if `ψ ∈ L¹(ℝ) ∩ L²(ℝ)`,
`∫ x, ψ(x) dx = 0`, and `∫ x, |ψ(x)| (1 + |x|) ^ α dx < ∞` for some `α > 0`, then `ψ` is an
admissible mother wavelet. -/
theorem isAdmissibleWavelet_of_integral_zero_moment
    {ψ : ℝ → ℝ} {α : ℝ} (hα : 0 < α) (hL1 : Integrable ψ) (hL2 : MemLp ψ 2 volume)
    (hzero : ∫ x : ℝ, ψ x = 0)
    (hmom : Integrable (fun x : ℝ ↦ |ψ x| * (1 + |x|) ^ α)) :
    IsAdmissibleWavelet ψ := by
  refine ⟨hL1, ?_⟩
  let g : ℝ → ℝ := fun ξ ↦ |ξ|⁻¹ * ‖unitaryFourierTransform ψ ξ‖ ^ 2
  have hg_meas : AEStronglyMeasurable g volume := by
    have hcont := continuous_unitaryFourierTransform hL1
    exact ((continuous_abs.measurable.inv).mul
      (hcont.norm.measurable.pow_const 2)).aestronglyMeasurable
  -- Far-field integrability on `(-∞, -1]` and `[1, ∞)` via Plancherel (`MemLp ψ 2 volume`).
  have hF2 : MemLp (unitaryFourierTransform ψ) 2 volume :=
    memLp_unitaryFourierTransform hL1 hL2
  have hF_sq_int : Integrable (fun ξ : ℝ ↦ ‖unitaryFourierTransform ψ ξ‖ ^ 2) volume := by
    have hr := hF2.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hr
  have hfar_bound : ∀ ξ : ℝ, 1 ≤ |ξ| → ‖g ξ‖ ≤ ‖unitaryFourierTransform ψ ξ‖ ^ 2 := by
    intro ξ hξ
    rw [Real.norm_of_nonneg (by positivity)]
    have hinv_le : |ξ|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hξ
    calc |ξ|⁻¹ * ‖unitaryFourierTransform ψ ξ‖ ^ 2
        ≤ 1 * ‖unitaryFourierTransform ψ ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
      _ = ‖unitaryFourierTransform ψ ξ‖ ^ 2 := one_mul _
  have hint_Ici : IntegrableOn g (Ici 1) := by
    refine hF_sq_int.integrableOn.mono' hg_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with ξ hξ
    exact hfar_bound ξ (le_abs_self ξ |>.trans' hξ)
  have hint_Iic : IntegrableOn g (Iic (-1)) := by
    refine hF_sq_int.integrableOn.mono' hg_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with ξ hξ
    refine hfar_bound ξ ?_
    rw [abs_of_nonpos (by linarith [mem_Iic.mp hξ])]
    linarith [mem_Iic.mp hξ]
  -- Near-field bound on `(-1, 1)` using vanishing zero-th moment and the `(1 + |x|) ^ α` moment.
  set β : ℝ := min α 1
  have hβ0 : 0 < β := lt_min hα zero_lt_one
  have hβ1 : β ≤ 1 := min_le_right α 1
  have hβα : β ≤ α := min_le_left α 1
  set M : ℝ := ∫ x : ℝ, |ψ x| * (1 + |x|) ^ α
  have hM_nonneg : 0 ≤ M := integral_nonneg fun x ↦ by positivity
  set C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * (2 * M)
  have hC_nonneg : 0 ≤ C := by positivity
  have hF_near : ∀ ξ : ℝ, ‖unitaryFourierTransform ψ ξ‖ ≤ C * |ξ| ^ β := by
    intro ξ
    have hsub_eq : unitaryFourierTransform ψ ξ =
        (Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ x : ℝ, (ψ x : ℂ) * (Complex.exp (-Complex.I * ξ * x) - 1) := by
      have hzero_c : ∫ x : ℝ, (ψ x : ℂ) = 0 := by
        rw [integral_complex_ofReal, hzero, Complex.ofReal_zero]
      have hint_exp : Integrable (fun x : ℝ ↦ (ψ x : ℂ) * Complex.exp (-Complex.I * ξ * x)) := by
        have hcont_exp :
            Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) := by
          fun_prop
        refine (integrable_norm_iff
          (hL1.ofReal.aestronglyMeasurable.mul hcont_exp.aestronglyMeasurable)).mp ?_
        refine hL1.norm.congr (.of_forall fun x ↦ ?_)
        simp only [Pi.mul_apply]
        have hexp : -Complex.I * (ξ : ℂ) * (x : ℂ) = (((-(ξ * x) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, RCLike.norm_ofReal,
          Real.norm_eq_abs]
      rw [unitaryFourierTransform_def]
      congr 1
      calc ∫ x : ℝ, (ψ x : ℂ) * Complex.exp (-Complex.I * ξ * x)
          = (∫ x : ℝ, (ψ x : ℂ) * Complex.exp (-Complex.I * ξ * x)) - ∫ x : ℝ, (ψ x : ℂ) := by
            rw [hzero_c, sub_zero]
        _ = ∫ x : ℝ, ((ψ x : ℂ) * Complex.exp (-Complex.I * ξ * x) - (ψ x : ℂ)) :=
            (integral_sub hint_exp hL1.ofReal).symm
        _ = ∫ x : ℝ, (ψ x : ℂ) * (Complex.exp (-Complex.I * ξ * x) - 1) := by
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            ring
    rw [hsub_eq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hpt : ∀ x : ℝ,
        ‖(ψ x : ℂ) * (Complex.exp (-Complex.I * ξ * x) - 1)‖ ≤
          2 * |ξ| ^ β * (|ψ x| * (1 + |x|) ^ α) := by
      intro x
      have hexp : -Complex.I * (ξ : ℂ) * (x : ℂ) = (((-(ξ * x) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      have hphase : ‖Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) - 1‖ ≤
          2 * (|ξ| * |x|) ^ β := by
        rw [hexp]
        have habs : |-(ξ * x)| = |ξ| * |x| := by rw [abs_neg, abs_mul]
        simpa only [habs] using norm_cexp_ofReal_mul_I_sub_one_le_two_mul_rpow hβ0 hβ1 (-(ξ * x))
      have hmom_x : |x| ^ β ≤ (1 + |x|) ^ α := by
        have h1 : |x| ^ β ≤ (1 + |x|) ^ β :=
          Real.rpow_le_rpow (abs_nonneg x) (by linarith) hβ0.le
        have h2 : (1 + |x|) ^ β ≤ (1 + |x|) ^ α :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg x]) hβα
        exact h1.trans h2
      calc ‖(ψ x : ℂ) * (Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) - 1)‖
          = |ψ x| * ‖Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) - 1‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |ψ x| * (2 * (|ξ| * |x|) ^ β) :=
            mul_le_mul_of_nonneg_left hphase (abs_nonneg _)
        _ = 2 * |ξ| ^ β * (|ψ x| * |x| ^ β) := by
            rw [Real.mul_rpow (abs_nonneg ξ) (abs_nonneg x)]
            ring
        _ ≤ 2 * |ξ| ^ β * (|ψ x| * (1 + |x|) ^ α) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hmom_x (abs_nonneg _)) (by positivity)
    have hint_sub :
        Integrable fun x : ℝ ↦ ‖(ψ x : ℂ) * (Complex.exp (-Complex.I * ξ * x) - 1)‖ := by
      have hcont_sub :
          Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) - 1 := by
        fun_prop
      refine (hmom.const_mul (2 * |ξ| ^ β)).mono'
        (hL1.ofReal.aestronglyMeasurable.mul hcont_sub.aestronglyMeasurable).norm ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hpt x
    have hint_bound :
        ∫ x : ℝ, ‖(ψ x : ℂ) * (Complex.exp (-Complex.I * ξ * x) - 1)‖ ≤
          2 * |ξ| ^ β * M := by
      calc ∫ x : ℝ, ‖(ψ x : ℂ) * (Complex.exp (-Complex.I * ξ * x) - 1)‖
          ≤ ∫ x : ℝ, 2 * |ξ| ^ β * (|ψ x| * (1 + |x|) ^ α) :=
            integral_mono hint_sub (hmom.const_mul (2 * |ξ| ^ β)) hpt
        _ = 2 * |ξ| ^ β * M := integral_const_mul _ _
    calc (Real.sqrt (2 * Real.pi))⁻¹ *
            ‖∫ x : ℝ, (ψ x : ℂ) * (Complex.exp (-Complex.I * ξ * x) - 1)‖
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
            ∫ x : ℝ, ‖(ψ x : ℂ) * (Complex.exp (-Complex.I * ξ * x) - 1)‖ := by
          gcongr
          exact norm_integral_le_integral_norm _
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (2 * |ξ| ^ β * M) := by
          gcongr
      _ = C * |ξ| ^ β := by
          dsimp [C]
          ring
  have hint_Ioo : IntegrableOn g (Ioo (-1) 1) := by
    have hr_gt : -1 < 2 * β - 1 := by linarith
    have hdom_int : IntegrableOn (fun ξ : ℝ ↦ C ^ 2 * |ξ| ^ (2 * β - 1)) (Ioo (-1) 1) :=
      (integrableOn_abs_rpow_Ioo_neg_one_one hr_gt).const_mul (C ^ 2)
    refine hdom_int.mono' hg_meas.restrict ?_
    have hne0 : ∀ᶠ ξ : ℝ in ae (volume.restrict (Ioo (-1) 1)), ξ ≠ 0 := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      have hcompl : ({(0 : ℝ)}ᶜ : Set ℝ) ∈ ae volume :=
        compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))
      filter_upwards [hcompl] with ξ hξ _
      exact hξ
    filter_upwards [hne0] with ξ hξ0
    rw [Real.norm_of_nonneg (by positivity)]
    have habs_pos : 0 < |ξ| := abs_pos.mpr hξ0
    have hsq : ‖unitaryFourierTransform ψ ξ‖ ^ 2 ≤ C ^ 2 * |ξ| ^ (2 * β) := by
      calc ‖unitaryFourierTransform ψ ξ‖ ^ 2
          ≤ (C * |ξ| ^ β) ^ 2 := by
            have := hF_near ξ
            nlinarith [norm_nonneg (unitaryFourierTransform ψ ξ),
              Real.rpow_nonneg (abs_nonneg ξ) β]
        _ = C ^ 2 * (|ξ| ^ β) ^ 2 := by ring
        _ = C ^ 2 * |ξ| ^ (2 * β) := by
            rw [← Real.rpow_natCast (|ξ| ^ β) 2, ← Real.rpow_mul (abs_nonneg ξ)]
            congr 2
            ring
    calc |ξ|⁻¹ * ‖unitaryFourierTransform ψ ξ‖ ^ 2
        ≤ |ξ|⁻¹ * (C ^ 2 * |ξ| ^ (2 * β)) :=
          mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (abs_nonneg ξ))
      _ = C ^ 2 * (|ξ| ^ (2 * β) * |ξ|⁻¹) := by ring
      _ = C ^ 2 * |ξ| ^ (2 * β - 1) := by
          rw [← Real.rpow_neg_one |ξ|, ← Real.rpow_add habs_pos, sub_eq_add_neg]
  have hunion : Iic (-1 : ℝ) ∪ (Ioo (-1) 1 ∪ Ici 1) = univ := by
    ext ξ
    simp only [mem_union, mem_Iic, mem_Ioo, mem_Ici, mem_univ, iff_true]
    rcases le_or_gt ξ (-1) with h1 | h1
    · exact Or.inl h1
    · rcases lt_or_ge ξ 1 with h2 | h2
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr h2)
  rw [← integrableOn_univ, ← hunion]
  exact hint_Iic.union (hint_Ioo.union hint_Ici)

/-! ### Child Wavelets and Continuous Wavelet Transform -/

/-- The doubly-indexed family of child wavelets
`ψ^{a,b}(x) = |a|⁻¹/² ψ((x - b) / a)`
generated by dilation `a ≠ 0` and translation `b`
(Section 3.1, line 169 of `arXiv:2307.01867`). -/
def childWavelet (ψ : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  (Real.sqrt |a|)⁻¹ * ψ ((x - b) / a)

/-- Definitional unfolding of `childWavelet`. -/
theorem childWavelet_def (ψ : ℝ → ℝ) (a b x : ℝ) :
    childWavelet ψ a b x = (Real.sqrt |a|)⁻¹ * ψ ((x - b) / a) :=
  rfl

/-- Integrability of `childWavelet ψ a b` when `ψ ∈ L¹(ℝ)` and `a ≠ 0`. -/
theorem integrable_childWavelet {ψ : ℝ → ℝ} (hψ : Integrable ψ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Integrable (childWavelet ψ a b) := by
  have hdiv : Integrable fun y : ℝ ↦ ψ (y / a) := by
    simpa [div_eq_inv_mul] using (integrable_comp_smul_iff volume ψ (inv_ne_zero ha)).mpr hψ
  have hsub : Integrable fun x : ℝ ↦ ψ ((x - b) / a) := hdiv.comp_sub_right b
  exact hsub.const_mul (Real.sqrt |a|)⁻¹

/-- `MemLp · 2 volume` membership for `childWavelet ψ a b` when `ψ ∈ L²(ℝ)` and `a ≠ 0`. -/
theorem memLp_childWavelet {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 volume) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    MemLp (childWavelet ψ a b) 2 volume := by
  have hinv : a⁻¹ ≠ 0 := inv_ne_zero ha
  have hmp_sub : MeasurePreserving (fun x : ℝ ↦ x - b) volume volume :=
    measurePreserving_sub_right volume b
  have hmem_div : MemLp (fun y : ℝ ↦ ψ (y / a)) 2 volume := by
    change eLpNorm (fun y : ℝ ↦ ψ (y / a)) 2 volume < ⊤
    have heq_smul : (fun y : ℝ ↦ ψ (y / a)) = fun y : ℝ ↦ ψ (a⁻¹ • y) := by
      ext y; simp [div_eq_inv_mul]
    rw [heq_smul, eLpNorm_comp_smul_two hψ.aestronglyMeasurable hinv]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hψ.eLpNorm_lt_top
  have hmem_sub : MemLp (fun x : ℝ ↦ ψ ((x - b) / a)) 2 volume :=
    hmem_div.comp_measurePreserving hmp_sub
  exact hmem_sub.const_smul (Real.sqrt |a|)⁻¹

/-- **$L^2$-norm invariance of child wavelets** (Section 3.1, line 171):
`∫ x, (ψ^{a,b}(x))² dx = ∫ x, (ψ(x))² dx` for all `a ≠ 0` and `b ∈ ℝ`. -/
theorem integral_sq_childWavelet {ψ : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∫ x : ℝ, (childWavelet ψ a b x) ^ 2 = ∫ x : ℝ, (ψ x) ^ 2 := by
  have heq : (fun x : ℝ ↦ (childWavelet ψ a b x) ^ 2) =
      fun x : ℝ ↦ |a|⁻¹ * (ψ ((x - b) / a)) ^ 2 := by
    ext x
    rw [childWavelet_def, mul_pow, inv_pow, Real.sq_sqrt (abs_nonneg a)]
  rw [heq, integral_const_mul,
    integral_sub_right_eq_self (fun y : ℝ ↦ (ψ (y / a)) ^ 2) b,
    Measure.integral_comp_div (fun y : ℝ ↦ (ψ y) ^ 2) a,
    smul_eq_mul, inv_mul_cancel_left₀ (abs_ne_zero.mpr ha)]

/-- The continuous wavelet transform (CWT) of `f : ℝ → ℝ` with respect to mother wavelet `ψ`
at scale `a` and shift `b`:
`(T^{wav} f)(a, b) = ∫_{-∞}^{∞} f(x) ψ^{a,b}(x) dx`
(Section 3.1, Eq.  of `arXiv:2307.01867`). -/
def cwt (ψ f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ x : ℝ, f x * childWavelet ψ a b x

/-- Definitional unfolding of `cwt`. -/
theorem cwt_def (ψ f : ℝ → ℝ) (a b : ℝ) :
    cwt ψ f a b = ∫ x : ℝ, f x * childWavelet ψ a b x :=
  rfl

/-- Real scalar multiplication in the signal argument of `cwt`. -/
theorem cwt_smul_right (ψ f : ℝ → ℝ) (c a b : ℝ) :
    cwt ψ (c • f) a b = c * cwt ψ f a b := by
  simp only [cwt_def, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

/-- Self-transform identity: when `‖ψ‖_{L²} = 1` and `a ≠ 0`, `(T^{wav} ψ^{a,b})(a, b) = 1`
(Section 3.1, lines 171–174). -/
theorem cwt_self_of_norm_sq_eq_one {ψ : ℝ → ℝ} (h1 : ∫ x : ℝ, (ψ x) ^ 2 = 1)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    cwt ψ (childWavelet ψ a b) a b = 1 := by
  rw [cwt_def]
  have hsq : (fun x : ℝ ↦ childWavelet ψ a b x * childWavelet ψ a b x) =
      fun x : ℝ ↦ (childWavelet ψ a b x) ^ 2 := by
    ext x
    rw [sq]
  rw [hsq, integral_sq_childWavelet ha b, h1]

/-- Cauchy–Schwarz bound on the continuous wavelet transform for `f, ψ ∈ L²(ℝ)` and `a ≠ 0`:
`|(T^{wav} f)(a, b)| ≤ ‖f‖_{L²} ‖ψ‖_{L²}` (Section 3.1, Eq. ). -/
theorem abs_cwt_le_norm_mul_norm {ψ f : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hψ : MemLp ψ 2 volume) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    |cwt ψ f a b| ≤ Real.sqrt (∫ x : ℝ, (f x) ^ 2) * Real.sqrt (∫ x : ℝ, (ψ x) ^ 2) := by
  have hψab : MemLp (childWavelet ψ a b) 2 volume := memLp_childWavelet hψ ha b
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf hψab
  rw [← cwt_def, integral_sq_childWavelet ha b] at hcs
  have hf_nonneg : 0 ≤ ∫ x : ℝ, (f x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  calc |cwt ψ f a b|
      = Real.sqrt ((cwt ψ f a b) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∫ x : ℝ, (f x) ^ 2) * ∫ x : ℝ, (ψ x) ^ 2) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (∫ x : ℝ, (f x) ^ 2) * Real.sqrt (∫ x : ℝ, (ψ x) ^ 2) :=
        Real.sqrt_mul hf_nonneg (∫ x : ℝ, (ψ x) ^ 2)

end Papers.arxiv_2307_01867
