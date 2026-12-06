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

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# General Wavelet Admissibility and Continuous Wavelet Transform

This module formalizes the foundational continuous wavelet transform (CWT) framework and
admissibility theory over `L²(ℝ)` from Section 2.1 of Grzegorz Rządkowski,
"Normalized logistic wavelets: Applications to COVID-19 data in Italy" (`arXiv:2305.05620v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_05620.unitaryFourier`: The unitary angular-frequency Fourier transform
  `ψ̂(ξ) = (2π)⁻¹ᐟ² ∫ ψ(x) e^{-iξx} dx`.
* `Papers.arxiv_2305_05620.unitaryFourier_eq_fourierIntegral`: Bridge between `unitaryFourier`
  and Mathlib's Fourier integral `𝓕`.
* `Papers.arxiv_2305_05620.continuous_unitaryFourier`: Continuity of `unitaryFourier ψ` for
  `ψ ∈ L¹(ℝ)`.
* `Papers.arxiv_2305_05620.norm_unitaryFourier_sub_zero_le`: Hölder-type decay bound at the
  origin under weighted integrability `∫ |ψ(x)| (1 + |x|)^α dx < ∞` (`α > 0`).
* `Papers.arxiv_2305_05620.admissibilityConst` and
  `Papers.arxiv_2305_05620.IsAdmissibleWavelet`: Wavelet admissibility constant `C_ψ` and
  admissibility predicate.
* `Papers.arxiv_2305_05620.integral_eq_zero_of_isAdmissibleWavelet`: Necessity of zero mean
  `∫ ψ(x) dx = 0` (`ψ̂(0) = 0`) for admissibility.
* `Papers.arxiv_2305_05620.isAdmissibleWavelet_of_weighted_integrable`: Daubechies' sufficiency
  criterion for admissibility from zero mean, `ψ ∈ L²(ℝ)`, and weighted `L¹` integrability.
* `Papers.arxiv_2305_05620.waveletChild` and
  `Papers.arxiv_2305_05620.integral_sq_waveletChild`: Dilation-translation family `ψ^{a,b}` and
  preservation of the `L²(ℝ)` norm.
* `Papers.arxiv_2305_05620.continuousWaveletTransform`: Continuous wavelet transform
  `(T^{wav} f)(a, b) = ∫ f(x) ψ^{a,b}(x) dx` and its linearity properties.

## Source correspondence

* Unitary Fourier transform (`logist_norm_gr.tex:118-120`): `unitaryFourier`,
  `unitaryFourier_eq_fourierIntegral`, `continuous_unitaryFourier`, `unitaryFourier_zero`,
  `norm_unitaryFourier_sub_zero_le`.
* Admissibility condition Eq. (6) and necessity/sufficiency (`logist_norm_gr.tex:114-122`):
  `admissibilityConst`, `IsAdmissibleWavelet`, `integral_eq_zero_of_isAdmissibleWavelet`,
  `isAdmissibleWavelet_of_weighted_integrable`.
* Dilation-translation wavelet family (`logist_norm_gr.tex:123-126`): `waveletChild`,
  `waveletChild_one_zero`, `integrable_sq_waveletChild`, `integral_sq_waveletChild`,
  `integral_sq_waveletChild_eq_one`.
* Continuous Wavelet Transform Eq. (7) (`logist_norm_gr.tex:127-129`):
  `continuousWaveletTransform`, `continuousWaveletTransform_add`,
  `continuousWaveletTransform_sub`, `continuousWaveletTransform_smul`.

## Formalization Notes

* `isAdmissibleWavelet_of_weighted_integrable` explicitly includes the square-integrability
  hypothesis `MemLp ψ 2 volume`. In `logist_norm_gr.tex:121`, the prose sentence summarizing
  Daubechies' sufficient admissibility criterion omits $\psi \in L^2(\mathbb{R})$ (before
  introducing $\psi \in L^2(\mathbb{R})$ in the immediately following sentence,
  `logist_norm_gr.tex:121-122`). Mathematically, zero mean and weighted $L^1$ integrability
  only control the admissibility integrand near $\xi = 0$, while square-integrability (or
  comparable high-frequency regularity) is required for integrability on $|\xi| \ge 1$
  (consistent with Daubechies [D, p. 24], where mother wavelets belong to
  $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$).
-/

public section

namespace Papers.arxiv_2305_05620

open MeasureTheory Set Filter
open scoped FourierTransform ENNReal Topology SchwartzMap

/-! ### Unitary Fourier Transform on `ℝ` -/

section UnitaryFourier

/-- The unitary angular-frequency Fourier transform of a real-valued function on `ℝ`,
normalized by `(2 * π)⁻¹ᐟ²`. -/
@[expose]
noncomputable def unitaryFourier (ψ : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
    ∫ x : ℝ, (ψ x : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))

/-- Unfolding lemma for `unitaryFourier`. -/
theorem unitaryFourier_def (ψ : ℝ → ℝ) (ξ : ℝ) :
    unitaryFourier ψ ξ =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        ∫ x : ℝ, (ψ x : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) :=
  rfl

/-- Bridge expressing `unitaryFourier ψ ξ` in terms of Mathlib's Fourier transform `𝓕`
evaluated at `ξ / (2 * π)`. -/
theorem unitaryFourier_eq_fourierIntegral (ψ : ℝ → ℝ) (ξ : ℝ) :
    unitaryFourier ψ ξ =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        𝓕 (fun x : ℝ ↦ (ψ x : ℂ)) (ξ / (2 * Real.pi)) := by
  rw [unitaryFourier_def, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  congr 1
  ext x
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have harg : -2 * Real.pi * x * (ξ / (2 * Real.pi)) = -(ξ * x) := by
    field_simp [h2pi]
  rw [harg, smul_eq_mul, mul_comm]
  congr 1
  congr 1
  push_cast
  ring

/-- The unitary Fourier transform of an integrable function `ψ : ℝ → ℝ` is continuous. -/
theorem continuous_unitaryFourier {ψ : ℝ → ℝ} (hψ : Integrable ψ) :
    Continuous (unitaryFourier ψ) := by
  have hfun : unitaryFourier ψ = fun ξ : ℝ ↦
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        𝓕 (fun x : ℝ ↦ (ψ x : ℂ)) (ξ / (2 * Real.pi)) :=
    funext (unitaryFourier_eq_fourierIntegral ψ)
  rw [hfun]
  have hψc : Integrable (fun x : ℝ ↦ (ψ x : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hψ
  have hcont : Continuous (𝓕 (fun x : ℝ ↦ (ψ x : ℂ))) :=
    VectorFourier.fourierIntegral_continuous (𝕜 := ℝ) (V := ℝ) (W := ℝ) (E := ℂ)
      Real.continuous_fourierChar (innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).continuous₂ hψc
  exact continuous_const.mul (hcont.comp (continuous_id.div_const (2 * Real.pi)))

/-- Value of the unitary Fourier transform at frequency `0`. -/
@[simp]
theorem unitaryFourier_zero (ψ : ℝ → ℝ) :
    unitaryFourier ψ 0 =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * ∫ x : ℝ, (ψ x : ℂ) := by
  simp [unitaryFourier_def]

/-- Characterization of `unitaryFourier ψ 0 = 0` in terms of the real integral of `ψ`. -/
theorem unitaryFourier_zero_eq_zero_iff (ψ : ℝ → ℝ) :
    unitaryFourier ψ 0 = 0 ↔ ∫ x : ℝ, ψ x = 0 := by
  rw [unitaryFourier_zero]
  have hint : ∫ x : ℝ, (ψ x : ℂ) = ((∫ x : ℝ, ψ x : ℝ) : ℂ) := integral_ofReal
  rw [hint]
  simp only [mul_eq_zero, inv_eq_zero, Complex.ofReal_eq_zero, Real.sqrt_eq_zero']
  constructor
  · rintro (h | h)
    · linarith [Real.two_pi_pos]
    · exact h
  · intro h
    exact Or.inr h

private lemma norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) θ,
      HasDerivWithinAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
        (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) (Set.uIcc (0 : ℝ) θ) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) (1 * Complex.I) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    have h2 : HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
        (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
      simpa [Function.comp_def, mul_comm] using
        (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp t h1
    exact h2.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.uIcc (0 : ℝ) θ,
      ‖Complex.exp ((t : ℂ) * Complex.I) * Complex.I‖ ≤ 1 := by
    intro t _
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_exp_ofReal_mul_I]
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (convex_uIcc 0 θ) (Set.left_mem_uIcc) (Set.right_mem_uIcc)
  simpa [Real.norm_eq_abs] using hmv

private lemma norm_exp_ofReal_mul_I_sub_one_le_rpow (θ : ℝ) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ 2 * |θ| ^ β := by
  by_cases hθ : |θ| ≤ 1
  · have h1 : |θ| ≤ |θ| ^ β := Real.self_le_rpow_of_le_one (abs_nonneg θ) hθ hβ1
    have h2 : |θ| ^ β ≤ 2 * |θ| ^ β := by
      linarith [Real.rpow_nonneg (abs_nonneg θ) β]
    exact (norm_exp_ofReal_mul_I_sub_one_le θ).trans (h1.trans h2)
  · push Not at hθ
    have htri : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ 2 := by
      calc ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖
          ≤ ‖Complex.exp ((θ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]
        _ = 2 := by norm_num
    have hpow : 1 ≤ |θ| ^ β := Real.one_le_rpow hθ.le hβ0.le
    linarith

/-- Hölder-type continuity bound for `unitaryFourier ψ` near `0` when `ψ` satisfies the
weighted integrability condition `∫ |ψ(x)| (1 + |x|)^α dx < ∞` for some `α > 0`. -/
theorem norm_unitaryFourier_sub_zero_le {ψ : ℝ → ℝ} (hψ : Integrable ψ)
    {α : ℝ} (hα : 0 < α) (hψα : Integrable (fun x : ℝ ↦ |ψ x| * (1 + |x|) ^ α)) :
    ∃ C > 0, ∀ ξ : ℝ,
      ‖unitaryFourier ψ ξ - unitaryFourier ψ 0‖ ≤ C * |ξ| ^ min α 1 := by
  set β : ℝ := min α 1
  have hβ0 : 0 < β := lt_min hα zero_lt_one
  have hβ1 : β ≤ 1 := min_le_right α 1
  have hβα : β ≤ α := min_le_left α 1
  set c0 : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hc0 : 0 ≤ c0 := inv_nonneg.mpr (Real.sqrt_nonneg _)
  set Iα : ℝ := ∫ x : ℝ, |ψ x| * (1 + |x|) ^ α
  have hIα : 0 ≤ Iα :=
    integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)
  refine ⟨c0 * 2 * Iα + 1, by positivity, fun ξ ↦ ?_⟩
  have hψc : Integrable (fun x : ℝ ↦ (ψ x : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hψ
  have hψcexp :
      Integrable (fun x : ℝ ↦ (ψ x : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))) := by
    have hconv := (Real.fourierIntegral_convergent_iff (μ := volume) (f := fun x : ℝ ↦ (ψ x : ℂ))
      (ξ / (2 * Real.pi))).mpr hψc
    refine hconv.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    simp only [inner, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    have harg : 2 * Real.pi * -RCLike.re (ξ / (2 * Real.pi) * star x) = -(ξ * x) := by
      simp
      field_simp [h2pi]
    rw [harg, mul_comm]
    congr 1
    congr 1
    push_cast
    ring
  have hdiff : unitaryFourier ψ ξ - unitaryFourier ψ 0 =
      ((c0 : ℂ)) * ∫ x : ℝ, (ψ x : ℂ) * (Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) - 1) := by
    rw [unitaryFourier_def, unitaryFourier_zero, Complex.ofReal_inv, ← mul_sub,
      ← integral_sub hψcexp hψc]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    ring
  have hsub_int :
      Integrable (fun x : ℝ ↦ (ψ x : ℂ) * (Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) - 1)) := by
    refine (hψcexp.sub hψc).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [mul_sub]
  rw [hdiff, norm_mul, Complex.norm_of_nonneg hc0]
  have hint_le :
      ‖∫ x : ℝ, (ψ x : ℂ) * (Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) - 1)‖ ≤
        2 * |ξ| ^ β * Iα := by
    calc ‖∫ x : ℝ, (ψ x : ℂ) * (Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) - 1)‖
        ≤ ∫ x : ℝ, ‖(ψ x : ℂ) * (Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) - 1)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ, (2 * |ξ| ^ β) * (|ψ x| * (1 + |x|) ^ α) := by
          refine integral_mono hsub_int.norm (hψα.const_mul (2 * |ξ| ^ β)) fun x ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hexp : -Complex.I * (ξ : ℂ) * (x : ℂ) = ((-(ξ * x) : ℝ) : ℂ) * Complex.I := by
            push_cast
            ring
          rw [hexp]
          have h1 := norm_exp_ofReal_mul_I_sub_one_le_rpow (-(ξ * x)) hβ0 hβ1
          rw [abs_neg, abs_mul, Real.mul_rpow (abs_nonneg ξ) (abs_nonneg x)] at h1
          have h2 : |x| ^ β ≤ (1 + |x|) ^ α := by
            calc |x| ^ β ≤ (1 + |x|) ^ β :=
                  Real.rpow_le_rpow (abs_nonneg x) (by linarith) hβ0.le
              _ ≤ (1 + |x|) ^ α :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg x]) hβα
          have h3 : ‖Complex.exp (((-(ξ * x) : ℝ) : ℂ) * Complex.I) - 1‖ ≤
              2 * (|ξ| ^ β * (1 + |x|) ^ α) :=
            h1.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (abs_nonneg ξ) β)) (by norm_num))
          calc |ψ x| * ‖Complex.exp (((-(ξ * x) : ℝ) : ℂ) * Complex.I) - 1‖
              ≤ |ψ x| * (2 * (|ξ| ^ β * (1 + |x|) ^ α)) :=
                mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
            _ = 2 * |ξ| ^ β * (|ψ x| * (1 + |x|) ^ α) := by ring
      _ = 2 * |ξ| ^ β * Iα := integral_const_mul _ _
  have h1 : c0 * ‖∫ x : ℝ, (ψ x : ℂ) * (Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) - 1)‖ ≤
      c0 * (2 * |ξ| ^ β * Iα) :=
    mul_le_mul_of_nonneg_left hint_le hc0
  have h2 : c0 * (2 * |ξ| ^ β * Iα) ≤ (c0 * 2 * Iα + 1) * |ξ| ^ β := by
    have : 0 ≤ |ξ| ^ β := Real.rpow_nonneg (abs_nonneg ξ) β
    nlinarith
  exact h1.trans h2

end UnitaryFourier

/-! ### Wavelet Admissibility Condition -/

section Admissibility

/-- The wavelet admissibility constant `C_ψ = 2π ∫_{-∞}^{∞} |ξ|⁻¹ |ψ̂(ξ)|² dξ`. -/
@[expose]
noncomputable def admissibilityConst (ψ : ℝ → ℝ) : ℝ :=
  2 * Real.pi * ∫ ξ : ℝ, |ξ|⁻¹ * ‖unitaryFourier ψ ξ‖ ^ 2

/-- Unfolding lemma for `admissibilityConst`. -/
theorem admissibilityConst_def (ψ : ℝ → ℝ) :
    admissibilityConst ψ = 2 * Real.pi * ∫ ξ : ℝ, |ξ|⁻¹ * ‖unitaryFourier ψ ξ‖ ^ 2 :=
  rfl

/-- A real-valued function `ψ : ℝ → ℝ` is an admissible mother wavelet if `ψ ∈ L¹(ℝ)` and
`ξ ↦ |ξ|⁻¹ * ‖unitaryFourier ψ ξ‖ ^ 2` is integrable on `ℝ`. -/
def IsAdmissibleWavelet (ψ : ℝ → ℝ) : Prop :=
  Integrable ψ ∧ Integrable (fun ξ : ℝ ↦ |ξ|⁻¹ * ‖unitaryFourier ψ ξ‖ ^ 2)

/-- Simplification of `IsAdmissibleWavelet`. -/
@[simp]
theorem isAdmissibleWavelet_iff (ψ : ℝ → ℝ) :
    IsAdmissibleWavelet ψ ↔
      Integrable ψ ∧ Integrable (fun ξ : ℝ ↦ |ξ|⁻¹ * ‖unitaryFourier ψ ξ‖ ^ 2) :=
  Iff.rfl

/-- Necessity of zero mean: any admissible mother wavelet `ψ` satisfies `unitaryFourier ψ 0 = 0`
and `∫ x : ℝ, ψ x = 0`. -/
theorem integral_eq_zero_of_isAdmissibleWavelet {ψ : ℝ → ℝ} (hψ : IsAdmissibleWavelet ψ) :
    unitaryFourier ψ 0 = 0 ∧ ∫ x : ℝ, ψ x = 0 := by
  suffices h0 : unitaryFourier ψ 0 = 0 from
    ⟨h0, (unitaryFourier_zero_eq_zero_iff ψ).mp h0⟩
  by_contra hne
  set c : ℝ := ‖unitaryFourier ψ 0‖ / 2
  have hc : 0 < c := half_pos (norm_pos_iff.mpr hne)
  have hcont := (continuous_unitaryFourier hψ.1).continuousAt (x := 0)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont c hc
  set r : ℝ := min (δ / 2) 1
  have hr : 0 < r := lt_min (half_pos hδ) zero_lt_one
  have hint_on : IntegrableOn (fun ξ : ℝ ↦ |ξ|⁻¹ * ‖unitaryFourier ψ ξ‖ ^ 2) (Ioo 0 r) :=
    hψ.2.integrableOn
  have hdom : ∀ ξ ∈ Ioo (0 : ℝ) r,
      ‖c ^ 2 * ξ ^ (-1 : ℝ)‖ ≤ |ξ|⁻¹ * ‖unitaryFourier ψ ξ‖ ^ 2 := by
    intro ξ hξ
    have hξ0 : 0 < ξ := hξ.1
    have hξr : ξ < r := hξ.2
    have hξδ : dist ξ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hξ0]
      linarith [min_le_left (δ / 2) 1]
    have hnear : ‖unitaryFourier ψ ξ - unitaryFourier ψ 0‖ < c := by
      simpa [dist_eq_norm] using hball hξδ
    have hnorm_ge : c ≤ ‖unitaryFourier ψ ξ‖ := by
      have htri : ‖unitaryFourier ψ 0‖ - ‖unitaryFourier ψ ξ‖ ≤
          ‖unitaryFourier ψ 0 - unitaryFourier ψ ξ‖ := norm_sub_norm_le _ _
      rw [norm_sub_rev] at htri
      have hc2 : ‖unitaryFourier ψ 0‖ = 2 * c := by dsimp [c]; ring
      linarith
    have hsq : c ^ 2 ≤ ‖unitaryFourier ψ ξ‖ ^ 2 :=
      pow_le_pow_left₀ hc.le hnorm_ge 2
    rw [Real.rpow_neg_one, Real.norm_of_nonneg (mul_nonneg (sq_nonneg c) (inv_nonneg.mpr hξ0.le)),
      abs_of_pos hξ0, mul_comm (c ^ 2) ξ⁻¹]
    exact mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hξ0.le)
  have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦ c ^ 2 * ξ ^ (-1 : ℝ))
      (volume.restrict (Ioo 0 r)) :=
    ((measurable_id.pow_const (-1 : ℝ)).const_mul (c ^ 2)).aestronglyMeasurable
  have hint_pow : IntegrableOn (fun ξ : ℝ ↦ c ^ 2 * ξ ^ (-1 : ℝ)) (Ioo 0 r) :=
    hint_on.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioo hdom)
  have hint_inv : IntegrableOn (fun ξ : ℝ ↦ ξ ^ (-1 : ℝ)) (Ioo 0 r) := by
    refine (hint_pow.const_mul (c ^ 2)⁻¹).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp [inv_mul_cancel_left₀ (pow_ne_zero 2 hc.ne')]
  have hnot := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -1) hr).mp hint_inv
  linarith

private lemma memLp_two_fourier_of_integrable_of_memLp {f : ℝ → ℂ}
    (hf1 : Integrable f) (hf2 : MemLp f 2 volume) :
    MemLp (𝓕 f) 2 volume := by
  have hmem1 : MemLp f 1 volume := (memLp_one_iff_integrable).mpr hf1
  set f₁ : Lp ℂ 1 volume := hmem1.toLp f
  set f₂ : Lp ℂ 2 volume := hf2.toLp f
  have htd_eq : Lp.toTemperedDistribution (E := ℝ) (F := ℂ) (μ := volume) f₁ =
      Lp.toTemperedDistribution (E := ℝ) (F := ℂ) (μ := volume) f₂ := by
    ext g
    simp only [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hmem1.coeFn_toLp, hf2.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
  have hfourier_td : ∀ g : SchwartzMap ℝ ℂ,
      ∫ x : ℝ, g x • ((𝓕 f₂ : Lp ℂ 2 volume) x) = ∫ x : ℝ, g x • (𝓕 f x) := by
    intro g
    have h1 : (𝓕 (Lp.toTemperedDistribution (E := ℝ) (F := ℂ) (μ := volume) f₂)) g =
        ∫ x : ℝ, g x • ((𝓕 f₂ : Lp ℂ 2 volume) x) := by
      rw [Lp.fourier_toTemperedDistribution_eq f₂, Lp.toTemperedDistribution_apply]
    have h2 : (𝓕 (Lp.toTemperedDistribution (E := ℝ) (F := ℂ) (μ := volume) f₁)) g =
        ∫ x : ℝ, g x • (𝓕 f x) := by
      rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
      have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
        (μ := volume) (ν := volume)
        Real.continuous_fourierChar (innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).continuous₂
        (SchwartzMap.integrable g) hf1
      have hflip : (innerₛₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₛₗ ℝ :=
        LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ by simp [innerₛₗ, mul_comm]
      rw [hflip] at hswap
      calc ∫ x : ℝ, (𝓕 g x) • f₁ x
          = ∫ x : ℝ, (𝓕 g x) • f x := by
              refine integral_congr_ae ?_
              filter_upwards [hmem1.coeFn_toLp] with x hx
              rw [hx]
        _ = ∫ x : ℝ, g x • (𝓕 f x) := hswap
    rw [← h1, ← htd_eq, h2]
  have hcont_Ff : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous (𝕜 := ℝ) (V := ℝ) (W := ℝ) (E := ℂ)
      Real.continuous_fourierChar (innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).continuous₂ hf1
  have hae : (fun x : ℝ ↦ ((𝓕 f₂ : Lp ℂ 2 volume) x - 𝓕 f x)) =ᵐ[volume] 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
    · exact ((Lp.memLp (𝓕 f₂)).locallyIntegrable (by norm_num)).sub
        hcont_Ff.locallyIntegrable
    · intro g hg_smooth hg_cpt
      have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg_cpt.comp_left rfl
      have hg₂ : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ g) :=
        Complex.ofRealCLM.contDiff.comp hg_smooth
      set gs : SchwartzMap ℝ ℂ := hg₁.toSchwartzMap hg₂
      have hint1 : Integrable (fun x : ℝ ↦ gs x • ((𝓕 f₂ : Lp ℂ 2 volume) x)) := by
        have hgs2 : MemLp (gs : ℝ → ℂ) 2 volume := gs.memLp 2 volume
        refine (hgs2.integrable_mul (Lp.memLp (𝓕 f₂))).congr
          (Filter.Eventually.of_forall fun x ↦ ?_)
        simp [smul_eq_mul]
      have hint2 : Integrable (fun x : ℝ ↦ gs x • (𝓕 f x)) := by
        have hgs1 : Integrable (gs : ℝ → ℂ) := gs.integrable
        have hbnd : ∀ᵐ x ∂volume, ‖gs x • (𝓕 f x)‖ ≤ (∫ y : ℝ, ‖f y‖) * ‖gs x‖ := by
          refine Filter.Eventually.of_forall fun x ↦ ?_
          rw [norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_right (Real.norm_fourier_le_integral_norm f x) (norm_nonneg _)
        exact (hgs1.norm.const_mul _).mono'
          (gs.continuous.aestronglyMeasurable.smul hcont_Ff.aestronglyMeasurable) hbnd
      have hsub : ∫ x : ℝ, g x • (((𝓕 f₂ : Lp ℂ 2 volume) x - 𝓕 f x)) =
          (∫ x : ℝ, gs x • ((𝓕 f₂ : Lp ℂ 2 volume) x)) - ∫ x : ℝ, gs x • (𝓕 f x) := by
        rw [← integral_sub hint1 hint2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        simp only [gs, HasCompactSupport.toSchwartzMap_toFun, Function.comp_apply,
          Complex.ofRealCLM_apply, Complex.real_smul, smul_eq_mul]
        ring
      rw [hsub, hfourier_td gs, sub_self]
  have hae' : ((𝓕 f₂ : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] 𝓕 f :=
    hae.mono fun x hx ↦ sub_eq_zero.mp hx
  exact (Lp.memLp (𝓕 f₂)).ae_eq hae'

private lemma integrable_norm_sq_unitaryFourier {ψ : ℝ → ℝ}
    (hψ1 : Integrable ψ) (hψ2 : MemLp ψ 2 volume) :
    Integrable (fun ξ : ℝ ↦ ‖unitaryFourier ψ ξ‖ ^ 2) := by
  have hf1 : Integrable (fun x : ℝ ↦ (ψ x : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hψ1
  have hf2 : MemLp (fun x : ℝ ↦ (ψ x : ℂ)) 2 volume := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (ψ x : ℂ)) volume :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hψ2.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    simpa [Complex.norm_real] using hψ2.integrable_norm_rpow (by norm_num) (by norm_num)
  have hFf2 : MemLp (𝓕 (fun x : ℝ ↦ (ψ x : ℂ))) 2 volume :=
    memLp_two_fourier_of_integrable_of_memLp hf1 hf2
  have hFf_sq : Integrable (fun w : ℝ ↦ ‖𝓕 (fun x : ℝ ↦ (ψ x : ℂ)) w‖ ^ 2) := by
    simpa using hFf2.integrable_norm_rpow (by norm_num) (by norm_num)
  have hscale : Integrable (fun ξ : ℝ ↦ ‖𝓕 (fun x : ℝ ↦ (ψ x : ℂ)) (ξ / (2 * Real.pi))‖ ^ 2) := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    have hr : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero h2pi
    have hemb : MeasurableEmbedding (fun ξ : ℝ ↦ (2 * Real.pi)⁻¹ • ξ) :=
      (Homeomorph.smulOfNeZero (2 * Real.pi)⁻¹ hr).measurableEmbedding
    have hmap : Measure.map (fun ξ : ℝ ↦ (2 * Real.pi)⁻¹ • ξ) volume =
        ENNReal.ofReal |(2 * Real.pi : ℝ)| • volume := by
      rw [Measure.map_addHaar_smul volume hr]
      simp [Module.finrank_self]
    have hint_map : Integrable (fun w : ℝ ↦ ‖𝓕 (fun x : ℝ ↦ (ψ x : ℂ)) w‖ ^ 2)
        (Measure.map (fun ξ : ℝ ↦ (2 * Real.pi)⁻¹ • ξ) volume) := by
      rw [hmap]
      exact hFf_sq.smul_measure ENNReal.ofReal_ne_top
    have hcomp := (hemb.integrable_map_iff).mp hint_map
    refine hcomp.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp [div_eq_inv_mul, smul_eq_mul]
  have hfun : (fun ξ : ℝ ↦ ‖unitaryFourier ψ ξ‖ ^ 2) =
      fun ξ : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹) ^ 2 *
        ‖𝓕 (fun x : ℝ ↦ (ψ x : ℂ)) (ξ / (2 * Real.pi))‖ ^ 2 := by
    ext ξ
    rw [unitaryFourier_eq_fourierIntegral, norm_mul, mul_pow, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [hfun]
  exact hscale.const_mul _

private lemma integrableOn_abs_rpow_Icc {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun ξ : ℝ ↦ |ξ| ^ s) (Icc (-1 : ℝ) 1) := by
  have hpos : IntegrableOn (fun ξ : ℝ ↦ |ξ| ^ s) (Ioo (0 : ℝ) 1) := by
    refine ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := s) zero_lt_one).mpr hs).congr_fun
      (fun ξ hξ ↦ ?_) measurableSet_Ioo
    rw [abs_of_pos hξ.1]
  have hneg : IntegrableOn (fun ξ : ℝ ↦ |ξ| ^ s) (Ioo (-1 : ℝ) 0) := by
    have hcomp := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hpos
    have hpre : (fun ξ : ℝ ↦ -ξ) ⁻¹' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 0 := by
      ext ξ
      simp only [mem_preimage, mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun ξ _ ↦ ?_) measurableSet_Ioo
    simp [Function.comp_apply, abs_neg]
  have hunion : IntegrableOn (fun ξ : ℝ ↦ |ξ| ^ s) (Ioo (-1 : ℝ) 0 ∪ Ioo 0 1) :=
    hneg.union hpos
  refine hunion.congr_set_ae ?_
  have hdiff : Icc (-1 : ℝ) 1 \ (Ioo (-1 : ℝ) 0 ∪ Ioo 0 1) ⊆ ({-1, 0, 1} : Set ℝ) := by
    intro ξ hξ
    rw [Set.mem_sdiff] at hξ
    simp only [mem_Icc, mem_union, mem_Ioo, not_or, not_and_or, not_lt,
      mem_insert_iff, mem_singleton_iff] at hξ ⊢
    rcases hξ with ⟨⟨h1, h2⟩, h3, h4⟩
    by_cases hm1 : ξ = -1
    · exact Or.inl hm1
    · by_cases h0 : ξ = 0
      · exact Or.inr (Or.inl h0)
      · right; right
        have hgt1 : -1 < ξ := lt_of_le_of_ne h1 (Ne.symm hm1)
        have hgt0 : 0 < ξ := by
          rcases h3 with h3 | h3
          · linarith
          · exact lt_of_le_of_ne h3 (Ne.symm h0)
        rcases h4 with h4 | h4 <;> linarith
  have hfin : ({-1, 0, 1} : Set ℝ).Finite := by simp
  have hnull : volume (Icc (-1 : ℝ) 1 \ (Ioo (-1 : ℝ) 0 ∪ Ioo 0 1)) = 0 :=
    measure_mono_null hdiff (hfin.measure_zero volume)
  have hsub : Ioo (-1 : ℝ) 0 ∪ Ioo 0 1 ⊆ Icc (-1 : ℝ) 1 := by
    intro ξ hξ
    rcases hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  exact (ae_eq_set.mpr ⟨measure_mono_null (sdiff_eq_empty.mpr hsub).subset (by simp), hnull⟩).symm

/-- Daubechies' sufficient condition for wavelet admissibility: if `ψ ∈ L²(ℝ)`, `∫ ψ(x) dx = 0`,
and `∫ |ψ(x)| (1 + |x|)^α dx < ∞` for some `α > 0`, then `ψ` is an admissible mother wavelet. -/
theorem isAdmissibleWavelet_of_weighted_integrable {ψ : ℝ → ℝ}
    (hmean : ∫ x : ℝ, ψ x = 0) (hψ2 : MemLp ψ 2 volume)
    {α : ℝ} (hα : 0 < α) (hψα : Integrable (fun x : ℝ ↦ |ψ x| * (1 + |x|) ^ α)) :
    IsAdmissibleWavelet ψ := by
  have hψ1 : Integrable ψ := by
    refine hψα.mono' hψ2.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    have hpow : 1 ≤ (1 + |x|) ^ α := Real.one_le_rpow (by linarith [abs_nonneg x]) hα.le
    calc |ψ x| = |ψ x| * 1 := (mul_one _).symm
      _ ≤ |ψ x| * (1 + |x|) ^ α := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
  refine ⟨hψ1, ?_⟩
  have hcont : Continuous (unitaryFourier ψ) := continuous_unitaryFourier hψ1
  have hmeas_all : AEStronglyMeasurable (fun ξ : ℝ ↦ |ξ|⁻¹ * ‖unitaryFourier ψ ξ‖ ^ 2) volume :=
    ((continuous_abs.measurable.inv).mul (hcont.norm.pow 2).measurable).aestronglyMeasurable
  obtain ⟨C, hC, hholder⟩ := norm_unitaryFourier_sub_zero_le hψ1 hα hψα
  have hzero : unitaryFourier ψ 0 = 0 := (unitaryFourier_zero_eq_zero_iff ψ).mpr hmean
  set β : ℝ := min α 1
  have hβ0 : 0 < β := lt_min hα zero_lt_one
  have hs : -1 < 2 * β - 1 := by linarith
  have hint_near :
      IntegrableOn (fun ξ : ℝ ↦ |ξ|⁻¹ * ‖unitaryFourier ψ ξ‖ ^ 2) (Icc (-1 : ℝ) 1) := by
    have hdom : IntegrableOn (fun ξ : ℝ ↦ C ^ 2 * |ξ| ^ (2 * β - 1)) (Icc (-1 : ℝ) 1) :=
      (integrableOn_abs_rpow_Icc hs).const_mul (C ^ 2)
    refine hdom.mono' hmeas_all.restrict (ae_restrict_of_forall_mem measurableSet_Icc fun ξ _ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (sq_nonneg _))]
    by_cases hξ0 : ξ = 0
    · simp only [hξ0, abs_zero, inv_zero, zero_mul]
      positivity
    · have habs : 0 < |ξ| := abs_pos.mpr hξ0
      have hbd : ‖unitaryFourier ψ ξ‖ ≤ C * |ξ| ^ β := by
        simpa [hzero] using hholder ξ
      have hsq : ‖unitaryFourier ψ ξ‖ ^ 2 ≤ C ^ 2 * (|ξ| ^ β) ^ 2 := by
        calc ‖unitaryFourier ψ ξ‖ ^ 2 ≤ (C * |ξ| ^ β) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hbd 2
          _ = C ^ 2 * (|ξ| ^ β) ^ 2 := mul_pow _ _ _
      have hexp2 : |ξ| ^ (β * (2 : ℕ)) = |ξ| ^ (2 * β) := by
        push_cast
        congr 1
        ring
      calc |ξ|⁻¹ * ‖unitaryFourier ψ ξ‖ ^ 2
          ≤ |ξ|⁻¹ * (C ^ 2 * (|ξ| ^ β) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr habs.le)
        _ = C ^ 2 * (|ξ| ^ (-1 : ℝ) * |ξ| ^ (2 * β)) := by
            rw [Real.rpow_neg_one, ← Real.rpow_natCast (|ξ| ^ β) 2,
              ← Real.rpow_mul habs.le, hexp2]
            ring
        _ = C ^ 2 * |ξ| ^ (2 * β - 1) := by
            rw [← Real.rpow_add habs]
            congr 2
            ring
  have hint_far :
      IntegrableOn (fun ξ : ℝ ↦ |ξ|⁻¹ * ‖unitaryFourier ψ ξ‖ ^ 2) (Icc (-1 : ℝ) 1)ᶜ := by
    have hL2 : IntegrableOn (fun ξ : ℝ ↦ ‖unitaryFourier ψ ξ‖ ^ 2) (Icc (-1 : ℝ) 1)ᶜ :=
      (integrable_norm_sq_unitaryFourier hψ1 hψ2).integrableOn
    refine hL2.mono' hmeas_all.restrict
      (ae_restrict_of_forall_mem measurableSet_Icc.compl fun ξ hξ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (sq_nonneg _))]
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hξ
    have habs_ge : 1 ≤ |ξ| := by
      rcases hξ with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hinv_le : |ξ|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ habs_ge
    calc |ξ|⁻¹ * ‖unitaryFourier ψ ξ‖ ^ 2
        ≤ 1 * ‖unitaryFourier ψ ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
      _ = ‖unitaryFourier ψ ξ‖ ^ 2 := one_mul _
  have hunion : IntegrableOn (fun ξ : ℝ ↦ |ξ|⁻¹ * ‖unitaryFourier ψ ξ‖ ^ 2)
      (Icc (-1 : ℝ) 1 ∪ (Icc (-1 : ℝ) 1)ᶜ) :=
    hint_near.union hint_far
  rwa [union_compl_self, integrableOn_univ] at hunion

end Admissibility

/-! ### Dilation-Translation Wavelet Family and `L²` Isometry -/

section WaveletFamily

/-- The dilated and translated child wavelet `ψ^{a,b}(x) = |a|⁻¹ᐟ² ψ((x - b) / a)`
associated to a mother wavelet `ψ` with scale `a` and shift `b`. -/
@[expose]
noncomputable def waveletChild (ψ : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  (Real.sqrt |a|)⁻¹ * ψ ((x - b) / a)

/-- Unfolding lemma for `waveletChild`. -/
theorem waveletChild_def (ψ : ℝ → ℝ) (a b x : ℝ) :
    waveletChild ψ a b x = (Real.sqrt |a|)⁻¹ * ψ ((x - b) / a) :=
  rfl

/-- At unit scale `a = 1` and zero shift `b = 0`, `waveletChild ψ 1 0` recovers `ψ`. -/
@[simp]
theorem waveletChild_one_zero (ψ : ℝ → ℝ) :
    waveletChild ψ 1 0 = ψ := by
  ext x
  simp [waveletChild_def]

private lemma integrable_comp_div_sub {g : ℝ → ℝ} (hg : Integrable g)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Integrable (fun x : ℝ ↦ g ((x - b) / a)) := by
  have hr : a⁻¹ ≠ 0 := inv_ne_zero ha
  have hemb : MeasurableEmbedding (fun x : ℝ ↦ a⁻¹ • x) :=
    (Homeomorph.smulOfNeZero a⁻¹ hr).measurableEmbedding
  have hmap : Measure.map (fun x : ℝ ↦ a⁻¹ • x) volume =
      ENNReal.ofReal |a| • volume := by
    rw [Measure.map_addHaar_smul volume hr]
    simp [Module.finrank_self]
  have hint_map : Integrable g (Measure.map (fun x : ℝ ↦ a⁻¹ • x) volume) := by
    rw [hmap]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  have hscale : Integrable (fun x : ℝ ↦ g (a⁻¹ * x)) := by
    simpa [Function.comp_def, smul_eq_mul] using (hemb.integrable_map_iff).mp hint_map
  have hshift := hscale.comp_sub_right b
  refine hshift.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [div_eq_inv_mul]

private lemma integral_comp_div_sub (g : ℝ → ℝ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∫ x : ℝ, g ((x - b) / a) = |a| * ∫ y : ℝ, g y := by
  have hr : a⁻¹ ≠ 0 := inv_ne_zero ha
  have hemb : MeasurableEmbedding (fun x : ℝ ↦ a⁻¹ • x) :=
    (Homeomorph.smulOfNeZero a⁻¹ hr).measurableEmbedding
  have hmap : Measure.map (fun x : ℝ ↦ a⁻¹ • x) volume =
      ENNReal.ofReal |a| • volume := by
    rw [Measure.map_addHaar_smul volume hr]
    simp [Module.finrank_self]
  have hscale : ∫ x : ℝ, g (a⁻¹ * x) = |a| * ∫ y : ℝ, g y := by
    have him := hemb.integral_map (μ := volume) g
    rw [hmap, integral_smul_measure] at him
    simpa [smul_eq_mul, ENNReal.toReal_ofReal (abs_nonneg a)] using him.symm
  have hshift : ∫ x : ℝ, g (a⁻¹ * (x - b)) = ∫ x : ℝ, g (a⁻¹ * x) :=
    integral_sub_right_eq_self (fun x : ℝ ↦ g (a⁻¹ * x)) b
  calc ∫ x : ℝ, g ((x - b) / a)
      = ∫ x : ℝ, g (a⁻¹ * (x - b)) := by simp [div_eq_inv_mul]
    _ = ∫ x : ℝ, g (a⁻¹ * x) := hshift
    _ = |a| * ∫ y : ℝ, g y := hscale

/-- Square-integrability of `waveletChild ψ a b` when `ψ ^ 2` is integrable and `a ≠ 0`. -/
theorem integrable_sq_waveletChild {ψ : ℝ → ℝ} (hψ : Integrable (fun x : ℝ ↦ ψ x ^ 2))
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Integrable (fun x : ℝ ↦ waveletChild ψ a b x ^ 2) := by
  have hfun : (fun x : ℝ ↦ waveletChild ψ a b x ^ 2) =
      fun x : ℝ ↦ |a|⁻¹ * (ψ ((x - b) / a) ^ 2) := by
    ext x
    rw [waveletChild_def, mul_pow, inv_pow, Real.sq_sqrt (abs_nonneg a)]
  rw [hfun]
  exact (integrable_comp_div_sub hψ ha b).const_mul _

/-- `MemLp` preservation in `L²(ℝ)` under wavelet dilation and translation for `a ≠ 0`. -/
theorem memLp_two_waveletChild {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 volume)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    MemLp (waveletChild ψ a b) 2 volume := by
  have hsq : Integrable (fun x : ℝ ↦ ψ x ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using hψ.integrable_norm_rpow (by norm_num) (by norm_num)
  have hchild_sq := integrable_sq_waveletChild hsq ha b
  have hmeas : AEStronglyMeasurable (waveletChild ψ a b) volume := by
    have hr : a⁻¹ ≠ 0 := inv_ne_zero ha
    have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ a⁻¹ • x) volume volume :=
      Measure.quasiMeasurePreserving_smul volume hr
    have hm1 : AEStronglyMeasurable (fun x : ℝ ↦ ψ (a⁻¹ * x)) volume := by
      simpa [Function.comp_def, smul_eq_mul] using
        hψ.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
    have hm2 : AEStronglyMeasurable (fun x : ℝ ↦ ψ ((x - b) / a)) volume := by
      have hshift : MeasurePreserving (fun x : ℝ ↦ x - b) volume volume :=
        measurePreserving_sub_right volume b
      simpa [Function.comp_def, div_eq_inv_mul] using hm1.comp_measurePreserving hshift
    exact hm2.const_mul _
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  simpa [Real.norm_eq_abs, sq_abs] using hchild_sq

/-- `L²` energy invariance under dilation and translation: `∫ (ψ^{a,b}(x))² dx = ∫ ψ(x)² dx`
for every `a ≠ 0` and `b ∈ ℝ`. -/
theorem integral_sq_waveletChild (ψ : ℝ → ℝ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∫ x : ℝ, waveletChild ψ a b x ^ 2 = ∫ x : ℝ, ψ x ^ 2 := by
  have hfun : (fun x : ℝ ↦ waveletChild ψ a b x ^ 2) =
      fun x : ℝ ↦ |a|⁻¹ * (ψ ((x - b) / a) ^ 2) := by
    ext x
    rw [waveletChild_def, mul_pow, inv_pow, Real.sq_sqrt (abs_nonneg a)]
  rw [hfun, integral_const_mul, integral_comp_div_sub (fun x : ℝ ↦ ψ x ^ 2) ha b,
    inv_mul_cancel_left₀ (abs_ne_zero.mpr ha)]

/-- Unit `L²` normalization preservation: if `∫ ψ(x)² dx = 1` and `a ≠ 0`, then
`∫ (ψ^{a,b}(x))² dx = 1`. -/
theorem integral_sq_waveletChild_eq_one {ψ : ℝ → ℝ} (hψ : ∫ x : ℝ, ψ x ^ 2 = 1)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∫ x : ℝ, waveletChild ψ a b x ^ 2 = 1 := by
  rw [integral_sq_waveletChild ψ ha b, hψ]

end WaveletFamily

/-! ### Continuous Wavelet Transform (CWT) -/

section CWT

/-- The Continuous Wavelet Transform `(T^{wav} f)(a, b) = ∫_{-∞}^{∞} f(x) ψ^{a,b}(x) dx`
of a signal `f : ℝ → ℝ` with respect to a mother wavelet `ψ : ℝ → ℝ` at scale `a` and shift `b`. -/
@[expose]
noncomputable def continuousWaveletTransform (ψ f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ x : ℝ, f x * waveletChild ψ a b x

/-- Unfolding lemma for `continuousWaveletTransform`. -/
theorem continuousWaveletTransform_def (ψ f : ℝ → ℝ) (a b : ℝ) :
    continuousWaveletTransform ψ f a b = ∫ x : ℝ, f x * waveletChild ψ a b x :=
  rfl

/-- Integrability of the CWT integrand `x ↦ f x * waveletChild ψ a b x` for `f, ψ ∈ L²(ℝ)`
and `a ≠ 0`. -/
theorem integrable_mul_waveletChild {ψ f : ℝ → ℝ}
    (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Integrable (fun x : ℝ ↦ f x * waveletChild ψ a b x) :=
  hf.integrable_mul (memLp_two_waveletChild hψ ha b)

/-- Additivity of the Continuous Wavelet Transform in the input signal `f`. -/
theorem continuousWaveletTransform_add (ψ : ℝ → ℝ) {f₁ f₂ : ℝ → ℝ} {a b : ℝ}
    (hf₁ : Integrable (fun x : ℝ ↦ f₁ x * waveletChild ψ a b x))
    (hf₂ : Integrable (fun x : ℝ ↦ f₂ x * waveletChild ψ a b x)) :
    continuousWaveletTransform ψ (f₁ + f₂) a b =
      continuousWaveletTransform ψ f₁ a b + continuousWaveletTransform ψ f₂ a b := by
  simp only [continuousWaveletTransform_def, Pi.add_apply, add_mul]
  exact integral_add hf₁ hf₂

/-- Subtractivity of the Continuous Wavelet Transform in the input signal `f`. -/
theorem continuousWaveletTransform_sub (ψ : ℝ → ℝ) {f₁ f₂ : ℝ → ℝ} {a b : ℝ}
    (hf₁ : Integrable (fun x : ℝ ↦ f₁ x * waveletChild ψ a b x))
    (hf₂ : Integrable (fun x : ℝ ↦ f₂ x * waveletChild ψ a b x)) :
    continuousWaveletTransform ψ (f₁ - f₂) a b =
      continuousWaveletTransform ψ f₁ a b - continuousWaveletTransform ψ f₂ a b := by
  simp only [continuousWaveletTransform_def, Pi.sub_apply, sub_mul]
  exact integral_sub hf₁ hf₂

/-- Scalar homogeneity of the Continuous Wavelet Transform in the input signal `f`. -/
theorem continuousWaveletTransform_smul (ψ f : ℝ → ℝ) (c a b : ℝ) :
    continuousWaveletTransform ψ (c • f) a b = c * continuousWaveletTransform ψ f a b := by
  simp only [continuousWaveletTransform_def, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

end CWT

end Papers.arxiv_2305_05620
