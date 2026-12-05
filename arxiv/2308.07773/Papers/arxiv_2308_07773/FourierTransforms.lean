module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex E. Kossovsky, Wayne M. Lawton, "A
   Mathematical Analysis of Benford's Law and its Generalization", arXiv:2308.07773 (v1),
   https://arxiv.org/abs/2308.07773. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Papers.arxiv_2308_07773.Distributions
public import TauCeti.Probability.Distributions.Gumbel.Transforms

/-!
# Fourier Transforms of Log-Densities and the Fejér Squared-Sinc Density

This module formalizes the Fourier transform of probability densities on `ℝ`, the explicit
Fourier transforms of the normal and reflected Gumbel densities (together with a concrete
counterexample to the printed linear-exponent formula for the normal Fourier transform and its
quadratic-exponent repair), the Fourier inversion formula on `ℝ`, and the explicit box, tent, and
Fejér squared-sinc density construction from Kossovsky and Lawton, *A Mathematical Analysis of
Benford's Law and its Generalization* (`arXiv:2308.07773v1`).

## Main definitions

* `Papers.arxiv_2308_07773.fourierTransformDensity`: the Fourier transform
  `p̂(y) = ∫ x : ℝ, p(x) e^{-2π i y x} dx` of a real-valued function `p : ℝ → ℝ`.
* `Papers.arxiv_2308_07773.inverseFourierTransform`: the inverse Fourier integral
  `∫ y : ℝ, f(y) e^{2π i y x} dy` of a complex-valued function `f : ℝ → ℂ`.
* `Papers.arxiv_2308_07773.fejerBox`, `Papers.arxiv_2308_07773.fejerTent`, and
  `Papers.arxiv_2308_07773.fejerSincDensity`: the normalized box function `h_K`, its
  self-convolution tent function `f_K(x) = max(0, 1 - |x| / K)`, and the Fejér squared-sinc
  probability density `p_K(x) = K⁻¹ (sin(π K x) / (π x))^2` (equal to `K` at `x = 0`).

## Main results

* `Papers.arxiv_2308_07773.fourierTransformDensity_eq_fourierIntegral` and
  `Papers.arxiv_2308_07773.fourierTransformDensity_eq_charFun`: bridges from
  `fourierTransformDensity` to `FourierTransform.fourier` (`𝓕`) and `MeasureTheory.charFun`.
* `Papers.arxiv_2308_07773.fourierTransformDensity_normalDensity`,
  `Papers.arxiv_2308_07773.fourierTransformDensity_normalDensity_ne_zero`, and
  `Papers.arxiv_2308_07773.counterexample_normal_fourier_paper_exponent`: the repaired normal
  Fourier transform `exp(-2π i μ y) exp(-2π^2 σ^2 y^2)`, its nonvanishing, and a concrete
  counterexample at `μ = 0, σ = 1, y = -1` to the printed linear exponent `-2π^2 σ^2 y`.
* `Papers.arxiv_2308_07773.fourierTransformDensity_reflectedGumbelDensity`,
  `Papers.arxiv_2308_07773.fourierTransformDensity_reflectedGumbelDensity_ne_zero`, and
  `Papers.arxiv_2308_07773.gamma_mul_gamma_one_sub`: the reflected Gumbel Fourier transform
  `exp(2π i μ y) Γ(1 - 2π i β y)`, its nonvanishing, and Euler's reflection identity.
* `Papers.arxiv_2308_07773.fourierIntegral_inverseFourierTransform_eq` and
  `Papers.arxiv_2308_07773.fourierTransformDensity_of_eq_inverseFourierTransform`: the Fourier
  inversion theorem on `ℝ`.
* `Papers.arxiv_2308_07773.fejerTent_eq_conv_fejerBox`,
  `Papers.arxiv_2308_07773.inverseFourierTransform_fejerBox_norm_sq`,
  `Papers.arxiv_2308_07773.inverseFourierTransform_fejerTent_eq`,
  `Papers.arxiv_2308_07773.fourierTransformDensity_fejerSincDensity`,
  `Papers.arxiv_2308_07773.integral_fejerSincDensity_eq_one`, and
  `Papers.arxiv_2308_07773.fourierTransformDensity_fejerSincDensity_eq_zero_of_log_le`: the
  Fejér squared-sinc density integrates to `1`, has compactly supported tent Fourier transform
  `p̂_K = f_K`, and vanishes at every nonzero lattice frequency `j / ln F` whenever `ln F ≤ 1 / K`.

## Source correspondence

* Section 6, Definition 2 (`\label{FourierTransform}`, lines 690--693):
  `fourierTransformDensity`, `fourierTransformDensity_def`,
  `fourierTransformDensity_eq_fourierIntegral`, `fourierTransformDensity_eq_charFun`,
  `fourierTransformDensity_zero`, `continuous_fourierTransformDensity`,
  `norm_fourierTransformDensity_le`.
* Section 6, Lemma 5 (`\label{FTdistributions}`, Equation (33) `\label{FTrefGumbeleqn}`,
  lines 695--723): `fourierTransformDensity_normalDensity`,
  `fourierTransformDensity_normalDensity_ne_zero`,
  `counterexample_normal_fourier_paper_exponent`,
  `fourierTransformDensity_reflectedGumbelDensity`,
  `fourierTransformDensity_reflectedGumbelDensity_ne_zero`, `gamma_mul_gamma_one_sub`.
* Section 6, Lemma 6 (`\label{FourierInversion}`, lines 725--730):
  `inverseFourierTransform`, `inverseFourierTransform_eq_fourierIntegralInv`,
  `fourierIntegral_inverseFourierTransform_eq`,
  `fourierTransformDensity_of_eq_inverseFourierTransform`.
* Section 6, Theorem 2 (`\label{nonexistence1}`, lines 766--790):
  `fejerBox`, `fejerTent`, `fejerSincDensity`, `fejerTent_eq_cases`,
  `fejerTent_eq_conv_fejerBox`, `continuous_fejerTent`, `integrable_fejerTent`,
  `fejerTent_zero`, `fejerTent_eq_zero_of_le_abs`, `fejerSincDensity_nonneg`,
  `continuous_fejerSincDensity`, `integrable_fejerSincDensity`,
  `inverseFourierTransform_fejerBox_norm_sq`, `inverseFourierTransform_fejerTent_eq`,
  `fourierTransformDensity_fejerSincDensity`, `integral_fejerSincDensity_eq_one`,
  `fourierTransformDensity_fejerSincDensity_eq_zero_of_log_le`.

## Implementation notes

All proofs in this module are unconditionally verified under standard Lean axioms by reusing
the Fourier transform, Fourier inversion, Gaussian characteristic function, complex Gamma
reflection, and Gumbel characteristic function theories from `Mathlib` and `TauCeti`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_07773

open Complex Filter FourierTransform MeasureTheory ProbabilityTheory Real Set
open TauCeti TauCeti.Probability
open scoped ENNReal FourierTransform NNReal RealInnerProductSpace Topology

/-! ### Definition 2: Fourier Transform of a Density on `ℝ` -/

/-- The Fourier transform `p̂(y) = ∫ x : ℝ, p(x) exp(-2π i y x) dx` of a real-valued function
`p : ℝ → ℝ`. -/
def fourierTransformDensity (p : ℝ → ℝ) (y : ℝ) : ℂ :=
  ∫ x : ℝ, (p x : ℂ) * Complex.exp (-2 * ↑Real.pi * Complex.I * ↑y * ↑x)

/-- Definitional expansion of `fourierTransformDensity`. -/
theorem fourierTransformDensity_def (p : ℝ → ℝ) (y : ℝ) :
    fourierTransformDensity p y =
      ∫ x : ℝ, (p x : ℂ) * Complex.exp (-2 * ↑Real.pi * Complex.I * ↑y * ↑x) := by
  rfl

/-- `fourierTransformDensity p` agrees with the canonical Mathlib Fourier transform
`FourierTransform.fourier` (`𝓕`) applied to `x ↦ (p x : ℂ)`. -/
theorem fourierTransformDensity_eq_fourierIntegral (p : ℝ → ℝ) (y : ℝ) :
    fourierTransformDensity p y = 𝓕 (fun x : ℝ ↦ (p x : ℂ)) y := by
  rw [fourierTransformDensity_def, Real.fourier_real_eq_integral_exp_smul]
  refine MeasureTheory.integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

/-- For a measurable nonnegative density `p : ℝ → ℝ`, `fourierTransformDensity p y` equals the
characteristic function of `volume.withDensity (fun x ↦ ENNReal.ofReal (p x))` evaluated at
`-2π y`. -/
theorem fourierTransformDensity_eq_charFun {p : ℝ → ℝ}
    (hp_meas : Measurable p) (hp_nonneg : ∀ x, 0 ≤ p x) (y : ℝ) :
    fourierTransformDensity p y =
      MeasureTheory.charFun
        (MeasureTheory.volume.withDensity (fun x ↦ ENNReal.ofReal (p x)))
        (-2 * Real.pi * y) := by
  rw [MeasureTheory.charFun_apply_real,
    TauCeti.Probability.integral_withDensity_ofReal hp_meas.aemeasurable (.of_forall hp_nonneg),
    fourierTransformDensity_def]
  refine MeasureTheory.integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Complex.real_smul]
  congr 2
  push_cast
  ring

/-- At frequency `y = 0`, the Fourier transform of `p` equals the real integral of `p` cast to
`ℂ`. -/
@[simp]
theorem fourierTransformDensity_zero (p : ℝ → ℝ) :
    fourierTransformDensity p 0 = (∫ x : ℝ, p x : ℝ) := by
  rw [fourierTransformDensity_def]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  exact integral_ofReal

/-- The Fourier transform of an integrable density `p : ℝ → ℝ` is continuous on `ℝ`. -/
theorem continuous_fourierTransformDensity {p : ℝ → ℝ} (hp : Integrable p) :
    Continuous (fourierTransformDensity p) := by
  have hfun : fourierTransformDensity p = 𝓕 (fun x : ℝ ↦ (p x : ℂ)) :=
    funext (fourierTransformDensity_eq_fourierIntegral p)
  rw [hfun]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hp.ofReal

/-- For a nonnegative function `p : ℝ → ℝ`, the norm of `fourierTransformDensity p y` is bounded
above by `∫ x, p x`. -/
theorem norm_fourierTransformDensity_le {p : ℝ → ℝ}
    (hp_nonneg : ∀ x, 0 ≤ p x) (y : ℝ) :
    ‖fourierTransformDensity p y‖ ≤ ∫ x, p x := by
  rw [fourierTransformDensity_eq_fourierIntegral]
  refine (Real.norm_fourier_le_integral_norm (fun x : ℝ ↦ (p x : ℂ)) y).trans (le_of_eq ?_)
  refine MeasureTheory.integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Complex.norm_real, Real.norm_of_nonneg (hp_nonneg x)]

/-! ### Lemma 5: Fourier Transforms of Normal and Reflected Gumbel Densities -/

/-- The Fourier transform of `normalDensity μ σ` with `σ > 0` is
`exp(-2π i μ y) * exp(-2π^2 σ^2 y^2)`. -/
theorem fourierTransformDensity_normalDensity {μ σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    fourierTransformDensity (normalDensity μ σ) y =
      Complex.exp (-2 * ↑Real.pi * Complex.I * ↑μ * ↑y) *
        Complex.exp (-2 * (↑Real.pi) ^ 2 * (↑σ) ^ 2 * (↑y) ^ 2) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h ↦ (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal h)
  have hfun : normalDensity μ σ = ProbabilityTheory.gaussianPDFReal μ v :=
    funext (normalDensity_eq_gaussianPDFReal hσ)
  have hmeas : MeasureTheory.volume.withDensity
      (fun x ↦ ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal μ v x)) =
      ProbabilityTheory.gaussianReal μ v :=
    (ProbabilityTheory.gaussianReal_of_var_ne_zero μ hv).symm
  rw [hfun, fourierTransformDensity_eq_charFun (measurable_gaussianPDFReal μ v)
    (gaussianPDFReal_nonneg μ v) y, hmeas, ProbabilityTheory.charFun_gaussianReal,
    ← Complex.exp_add]
  congr 1
  change ↑(-2 * Real.pi * y) * ↑μ * Complex.I - (σ ^ 2 : ℝ) * ↑(-2 * Real.pi * y) ^ 2 / 2 = _
  push_cast
  ring

/-- The Fourier transform of `normalDensity μ σ` with `σ > 0` never vanishes on `ℝ`. -/
theorem fourierTransformDensity_normalDensity_ne_zero {μ σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    fourierTransformDensity (normalDensity μ σ) y ≠ 0 := by
  rw [fourierTransformDensity_normalDensity hσ y]
  exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

/-- Concrete counterexample at `μ = 0`, `σ = 1`, `y = -1` showing that the Fourier transform of the
standard normal density does not equal the linear-exponent expression
`exp(-2π i μ y) exp(-2π^2 σ^2 y)` printed in the source paper. -/
theorem counterexample_normal_fourier_paper_exponent :
    fourierTransformDensity (normalDensity 0 1) (-1) ≠
      Complex.exp (-2 * ↑Real.pi * Complex.I * (0 : ℂ) * (-1 : ℂ)) *
        Complex.exp (-2 * (↑Real.pi) ^ 2 * (1 : ℂ) ^ 2 * (-1 : ℂ)) := by
  rw [fourierTransformDensity_normalDensity zero_lt_one (-1)]
  intro h
  have hL : Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(0 : ℝ) * ↑(-1 : ℝ)) *
      Complex.exp (-2 * (↑Real.pi) ^ 2 * ↑(1 : ℝ) ^ 2 * ↑(-1 : ℝ) ^ 2) =
      (Real.exp (-2 * Real.pi ^ 2) : ℂ) := by
    simp only [Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one,
      mul_zero, zero_mul, Complex.exp_zero, one_mul, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hR : Complex.exp (-2 * ↑Real.pi * Complex.I * (0 : ℂ) * (-1 : ℂ)) *
      Complex.exp (-2 * (↑Real.pi) ^ 2 * (1 : ℂ) ^ 2 * (-1 : ℂ)) =
      (Real.exp (2 * Real.pi ^ 2) : ℂ) := by
    simp only [mul_zero, zero_mul, Complex.exp_zero, one_mul, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hL, hR, Complex.ofReal_inj, Real.exp_eq_exp] at h
  linarith [sq_pos_of_pos Real.pi_pos]

/-- The Fourier transform of `reflectedGumbelDensity μ β` with `β > 0` is
`exp(2π i μ y) * Γ(1 - 2π i β y)`. -/
theorem fourierTransformDensity_reflectedGumbelDensity {μ β : ℝ} (hβ : 0 < β) (y : ℝ) :
    fourierTransformDensity (reflectedGumbelDensity μ β) y =
      Complex.exp (2 * ↑Real.pi * Complex.I * ↑μ * ↑y) *
        Complex.Gamma (1 - 2 * ↑Real.pi * Complex.I * ↑β * ↑y) := by
  have hmeas : Measurable (reflectedGumbelDensity μ β) := by
    have hfun : reflectedGumbelDensity μ β =
        fun x ↦ TauCeti.Probability.gumbelPDFReal μ β (-x) :=
      funext (reflectedGumbelDensity_eq_gumbelPDFReal_neg μ β)
    rw [hfun]
    exact (TauCeti.Probability.measurable_gumbelPDFReal μ β).comp measurable_neg
  have hnn : ∀ x, 0 ≤ reflectedGumbelDensity μ β x := fun x ↦ by
    rw [reflectedGumbelDensity_eq_gumbelPDFReal_neg]
    exact TauCeti.Probability.gumbelPDFReal_nonneg μ β (-x)
  have hwith : MeasureTheory.volume.withDensity
      (fun x ↦ ENNReal.ofReal (reflectedGumbelDensity μ β x)) =
      (TauCeti.Probability.gumbelMeasure μ β).map (fun x : ℝ ↦ (-1 : ℝ) * x) := by
    have haff : (TauCeti.Probability.gumbelMeasure μ β).map (fun x : ℝ ↦ (-1 : ℝ) * x) =
        (TauCeti.Probability.gumbelMeasure μ β).map (fun x : ℝ ↦ 0 + (-1 : ℝ) * x) := by
      congr 1
      ext x
      ring
    rw [haff, TauCeti.Probability.gumbelMeasure_eq_withDensity,
      TauCeti.Probability.map_affine_withDensity_volume _ (by norm_num : (-1 : ℝ) ≠ 0)]
    refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
    simp only [TauCeti.Probability.affineDensity_apply, abs_neg, abs_one, inv_one,
      ENNReal.ofReal_one, one_mul, sub_zero, div_neg, div_one,
      TauCeti.Probability.gumbelPDF_eq_ofReal, reflectedGumbelDensity_eq_gumbelPDFReal_neg]
  rw [fourierTransformDensity_eq_charFun hmeas hnn y, hwith, MeasureTheory.charFun_map_mul,
    TauCeti.Probability.charFun_gumbelMeasure hβ]
  congr 2 <;> · push_cast; ring

/-- The Fourier transform of `reflectedGumbelDensity μ β` with `β > 0` never vanishes on `ℝ`. -/
theorem fourierTransformDensity_reflectedGumbelDensity_ne_zero {μ β : ℝ} (hβ : 0 < β) (y : ℝ) :
    fourierTransformDensity (reflectedGumbelDensity μ β) y ≠ 0 := by
  rw [fourierTransformDensity_reflectedGumbelDensity hβ y]
  refine mul_ne_zero (Complex.exp_ne_zero _) (Complex.Gamma_ne_zero_of_re_pos ?_)
  have hre : (1 - 2 * ↑Real.pi * Complex.I * ↑β * ↑y).re = 1 := by simp
  exact hre ▸ zero_lt_one

/-- Euler's reflection identity `Γ(z) Γ(1 - z) = π / sin(π z)` for the complex Gamma function. -/
theorem gamma_mul_gamma_one_sub (z : ℂ) :
    Complex.Gamma z * Complex.Gamma (1 - z) = ↑Real.pi / Complex.sin (↑Real.pi * z) :=
  Complex.Gamma_mul_Gamma_one_sub z

/-! ### Lemma 6: Fourier Inversion Theorem on `ℝ` -/

/-- The inverse Fourier integral `∫ y : ℝ, f(y) exp(2π i y x) dy` of `f : ℝ → ℂ`. -/
def inverseFourierTransform (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y : ℝ, f y * Complex.exp (2 * ↑Real.pi * Complex.I * ↑y * ↑x)

/-- Definitional expansion of `inverseFourierTransform`. -/
theorem inverseFourierTransform_def (f : ℝ → ℂ) (x : ℝ) :
    inverseFourierTransform f x =
      ∫ y : ℝ, f y * Complex.exp (2 * ↑Real.pi * Complex.I * ↑y * ↑x) := by
  rfl

/-- `inverseFourierTransform f` agrees with the canonical Mathlib inverse Fourier transform
`FourierTransformInv.fourierInv` (`𝓕⁻`). -/
theorem inverseFourierTransform_eq_fourierIntegralInv (f : ℝ → ℂ) (x : ℝ) :
    inverseFourierTransform f x = 𝓕⁻ f x := by
  rw [inverseFourierTransform, Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul]
  refine MeasureTheory.integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

/-- Fourier inversion formula on `ℝ`: if `f : ℝ → ℂ` is continuous and integrable and its inverse
Fourier transform `inverseFourierTransform f` is integrable, then
`𝓕 (inverseFourierTransform f) = f`. -/
theorem fourierIntegral_inverseFourierTransform_eq {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf_int : Integrable f)
    (hinv_int : Integrable (inverseFourierTransform f)) :
    𝓕 (inverseFourierTransform f) = f := by
  have hfun : inverseFourierTransform f = 𝓕⁻ f :=
    funext (inverseFourierTransform_eq_fourierIntegralInv f)
  rw [hfun] at hinv_int ⊢
  have hfourier_int : Integrable (𝓕 f) := by
    have hcomp : 𝓕 f = fun x : ℝ ↦ 𝓕⁻ f (-x) :=
      funext fun x ↦ by rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    exact hcomp ▸ hinv_int.comp_neg
  exact hf_cont.fourier_fourierInv_eq hf_int hfourier_int

/-- Fourier inversion for a real-valued density `h : ℝ → ℝ`: if `f : ℝ → ℂ` is continuous and
integrable, `h` is integrable, and `(h x : ℂ) = inverseFourierTransform f x` for all `x`, then
`fourierTransformDensity h y = f y` for all `y`. -/
theorem fourierTransformDensity_of_eq_inverseFourierTransform {f : ℝ → ℂ} {h : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_int : Integrable f) (hh_int : Integrable h)
    (hh_eq : ∀ x, (h x : ℂ) = inverseFourierTransform f x) (y : ℝ) :
    fourierTransformDensity h y = f y := by
  rw [fourierTransformDensity_eq_fourierIntegral]
  have hfun : (fun x : ℝ ↦ (h x : ℂ)) = inverseFourierTransform f := funext hh_eq
  have hinv_int : Integrable (inverseFourierTransform f) := hfun ▸ hh_int.ofReal
  rw [hfun, fourierIntegral_inverseFourierTransform_eq hf_cont hf_int hinv_int]

/-! ### Explicit Fejér / Squared-Sinc Density Construction for Theorem 2 -/

/-- The normalized box function `h_K(x) = K^{-1/2}` on `[-K/2, K/2]` and `0` outside. -/
def fejerBox (K x : ℝ) : ℝ :=
  if x ∈ Set.Icc (-K / 2) (K / 2) then 1 / √K else 0

/-- Definitional expansion of `fejerBox`. -/
theorem fejerBox_def (K x : ℝ) :
    fejerBox K x = if x ∈ Set.Icc (-K / 2) (K / 2) then 1 / √K else 0 := by
  rfl

/-- The tent function `f_K(x) = 1 - |x| / K` on `[-K, K]` and `0` outside. -/
def fejerTent (K x : ℝ) : ℝ :=
  if x ∈ Set.Icc (-K) K then 1 - |x| / K else 0

/-- Definitional expansion of `fejerTent`. -/
theorem fejerTent_def (K x : ℝ) :
    fejerTent K x = if x ∈ Set.Icc (-K) K then 1 - |x| / K else 0 := by
  rfl

/-- The Fejér / squared-sinc probability density `p_K(x) = K⁻¹ (sin(π K x) / (π x))^2` for `x ≠ 0`
and `p_K(0) = K`. -/
def fejerSincDensity (K x : ℝ) : ℝ :=
  if x = 0 then K else (1 / K) * (Real.sin (Real.pi * K * x) / (Real.pi * x)) ^ 2

/-- Definitional expansion of `fejerSincDensity`. -/
theorem fejerSincDensity_def (K x : ℝ) :
    fejerSincDensity K x =
      if x = 0 then K else (1 / K) * (Real.sin (Real.pi * K * x) / (Real.pi * x)) ^ 2 := by
  rfl

/-- Two-branch piecewise representation of `fejerTent K` matching `1 + x / K` on `[-K, 0]` and
`1 - x / K` on `[0, K]`. -/
theorem fejerTent_eq_cases {K : ℝ} (hK : 0 < K) (x : ℝ) :
    fejerTent K x =
      if x ∈ Set.Icc (-K) 0 then 1 + x / K
      else if x ∈ Set.Icc 0 K then 1 - x / K
      else 0 := by
  unfold fejerTent
  by_cases h1 : x ∈ Set.Icc (-K) 0
  · have hIcc : x ∈ Set.Icc (-K) K := ⟨h1.1, h1.2.trans hK.le⟩
    rw [ite_eq_left hIcc, ite_eq_left h1, abs_of_nonpos h1.2, neg_div, sub_neg_eq_add]
  · rw [ite_eq_right h1]
    by_cases h2 : x ∈ Set.Icc 0 K
    · have hIcc : x ∈ Set.Icc (-K) K := ⟨(neg_nonpos.mpr hK.le).trans h2.1, h2.2⟩
      rw [ite_eq_left hIcc, ite_eq_left h2, abs_of_nonneg h2.1]
    · have hIcc : x ∉ Set.Icc (-K) K := fun hx ↦
        (le_total x 0).elim (fun hx0 ↦ h1 ⟨hx.1, hx0⟩) (fun hx0 ↦ h2 ⟨hx0, hx.2⟩)
      rw [ite_eq_right hIcc, ite_eq_right h2]

/-- At `x = 0`, the tent function `fejerTent K 0` equals `1` for `K > 0`. -/
@[simp]
theorem fejerTent_zero {K : ℝ} (hK : 0 < K) : fejerTent K 0 = 1 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-K) K := ⟨by linarith, hK.le⟩
  simp [fejerTent, h0]

/-- For `K > 0`, `fejerTent K x = 0` whenever `K ≤ |x|`. -/
theorem fejerTent_eq_zero_of_le_abs {K x : ℝ} (hK : 0 < K) (hx : K ≤ |x|) :
    fejerTent K x = 0 := by
  unfold fejerTent
  by_cases hmem : x ∈ Set.Icc (-K) K
  · rw [ite_eq_left hmem, le_antisymm (abs_le.mpr hmem) hx, div_self hK.ne', sub_self]
  · exact ite_eq_right hmem

private lemma fejerTent_eq_max {K : ℝ} (hK : 0 < K) (x : ℝ) :
    fejerTent K x = max 0 (1 - |x| / K) := by
  unfold fejerTent
  by_cases hmem : x ∈ Set.Icc (-K) K
  · rw [ite_eq_left hmem, max_eq_right]
    have hdiv : |x| / K ≤ 1 := (div_le_one hK).mpr (abs_le.mpr hmem)
    linarith
  · rw [ite_eq_right hmem, max_eq_left]
    have habs : K < |x| := not_le.mp (fun h ↦ hmem (abs_le.mp h))
    have hdiv : 1 < |x| / K := (one_lt_div hK).mpr habs
    linarith

/-- For `K > 0`, the tent function `fejerTent K` is continuous on `ℝ`. -/
theorem continuous_fejerTent {K : ℝ} (hK : 0 < K) : Continuous (fejerTent K) := by
  rw [funext (fejerTent_eq_max hK)]
  fun_prop

/-- For `K > 0`, the tent function `fejerTent K` is integrable on `ℝ`. -/
theorem integrable_fejerTent {K : ℝ} (hK : 0 < K) : Integrable (fejerTent K) := by
  have hfun : fejerTent K = (Set.Icc (-K) K).indicator (fejerTent K) := by
    ext x
    by_cases hx : x ∈ Set.Icc (-K) K
    · exact (Set.indicator_of_mem hx _).symm
    · rw [Set.indicator_of_notMem hx, fejerTent, ite_eq_right hx]
  rw [hfun, integrable_indicator_iff measurableSet_Icc]
  exact (continuous_fejerTent hK).integrableOn_Icc

/-- For `K > 0`, the self-convolution of `fejerBox K` equals `fejerTent K`. -/
theorem fejerTent_eq_conv_fejerBox {K : ℝ} (hK : 0 < K) (x : ℝ) :
    ∫ y : ℝ, fejerBox K (x - y) * fejerBox K y = fejerTent K x := by
  have hprod : (fun y : ℝ ↦ fejerBox K (x - y) * fejerBox K y) =
      (Set.Icc (max (x - K / 2) (-K / 2)) (min (x + K / 2) (K / 2))).indicator
        (fun _ ↦ 1 / K) := by
    ext y
    unfold fejerBox
    rw [← Set.Icc_inter_Icc, Set.indicator_apply]
    have hmem : (x - y ∈ Set.Icc (-K / 2) (K / 2) ∧ y ∈ Set.Icc (-K / 2) (K / 2)) ↔
        y ∈ Set.Icc (x - K / 2) (x + K / 2) ∩ Set.Icc (-K / 2) (K / 2) := by
      simp only [Set.mem_Icc, Set.mem_inter_iff]
      constructor <;> intro h <;> constructor <;> constructor <;> linarith
    by_cases hy : y ∈ Set.Icc (x - K / 2) (x + K / 2) ∩ Set.Icc (-K / 2) (K / 2)
    · rcases hmem.mpr hy with ⟨hy1, hy2⟩
      rw [ite_eq_left hy1, ite_eq_left hy2, ite_eq_left hy, one_div_mul_one_div,
        Real.mul_self_sqrt hK.le]
    · rw [ite_eq_right hy]
      by_cases hy1 : x - y ∈ Set.Icc (-K / 2) (K / 2)
      · have hy2 : y ∉ Set.Icc (-K / 2) (K / 2) := fun h ↦ hy (hmem.mp ⟨hy1, h⟩)
        rw [ite_eq_right hy2, mul_zero]
      · rw [ite_eq_right hy1, zero_mul]
  rw [hprod, MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
    Measure.real, Real.volume_Icc, smul_eq_mul, fejerTent_eq_max hK]
  rcases le_total x 0 with hx0 | hx0
  · rw [max_eq_right (by linarith), min_eq_left (by linarith), abs_of_nonpos hx0,
      show x + K / 2 - -K / 2 = K + x by ring]
    by_cases hxK : -K ≤ x
    · have hdiv : -x / K ≤ 1 := (div_le_one hK).mpr (by linarith)
      rw [ENNReal.toReal_ofReal (by linarith), max_eq_right (by linarith)]
      field_simp [hK.ne']
      ring
    · have hdiv : 1 < -x / K := (one_lt_div hK).mpr (by linarith)
      rw [ENNReal.ofReal_eq_zero.mpr (by linarith), ENNReal.toReal_zero, zero_mul,
        max_eq_left (by linarith)]
  · rw [max_eq_left (by linarith), min_eq_right (by linarith), abs_of_nonneg hx0,
      show K / 2 - (x - K / 2) = K - x by ring]
    by_cases hxK : x ≤ K
    · have hdiv : x / K ≤ 1 := (div_le_one hK).mpr hxK
      rw [ENNReal.toReal_ofReal (by linarith), max_eq_right (by linarith)]
      field_simp [hK.ne']
    · have hdiv : 1 < x / K := (one_lt_div hK).mpr (by linarith)
      rw [ENNReal.ofReal_eq_zero.mpr (by linarith), ENNReal.toReal_zero, zero_mul,
        max_eq_left (by linarith)]

/-- For `K > 0`, the Fejér squared-sinc density `fejerSincDensity K` is nonnegative everywhere on
`ℝ`. -/
theorem fejerSincDensity_nonneg {K : ℝ} (hK : 0 < K) (x : ℝ) :
    0 ≤ fejerSincDensity K x := by
  unfold fejerSincDensity
  split_ifs
  · exact hK.le
  · positivity

private lemma hasDerivAt_cexp_mul (c : ℂ) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * ↑t)) (c * Complex.exp (c * ↑y)) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c y := by
    simpa using (hasDerivAt_id y).ofReal_comp.const_mul c
  simpa [mul_comm] using h1.cexp

private lemma cexp_sub_neg_eq_two_I_sin (θ : ℝ) :
    Complex.exp (Complex.I * ↑θ) - Complex.exp (-(Complex.I * ↑θ)) =
      2 * Complex.I * ↑(Real.sin θ) := by
  rw [mul_comm Complex.I (θ : ℂ), ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
  ring

/-- Explicit closed form for the inverse Fourier transform of the box function `fejerBox K`. -/
private theorem inverseFourierTransform_fejerBox_eq {K : ℝ} (hK : 0 < K) (x : ℝ) :
    inverseFourierTransform (fun y ↦ (fejerBox K y : ℂ)) x =
      if x = 0 then (√K : ℂ)
      else ((1 / √K) * (Real.sin (Real.pi * K * x) / (Real.pi * x)) : ℝ) := by
  have hind : (fun y : ℝ ↦ (fejerBox K y : ℂ) *
      Complex.exp (2 * ↑Real.pi * Complex.I * ↑y * ↑x)) =
      (Set.Icc (-K / 2) (K / 2)).indicator
        (fun y : ℝ ↦ ((1 / √K : ℝ) : ℂ) *
          Complex.exp ((2 * ↑Real.pi * Complex.I * ↑x) * ↑y)) := by
    ext y
    unfold fejerBox
    by_cases hy : y ∈ Set.Icc (-K / 2) (K / 2)
    · rw [ite_eq_left hy, Set.indicator_of_mem hy]
      congr 2
      ring
    · rw [ite_eq_right hy, Set.indicator_of_notMem hy, Complex.ofReal_zero, zero_mul]
  have hle : -K / 2 ≤ K / 2 := by linarith
  rw [inverseFourierTransform, hind, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_const_mul]
  by_cases hx : x = 0
  · subst hx
    rw [ite_eq_left (rfl : (0 : ℝ) = 0)]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    norm_cast
    rw [show K / 2 - -K / 2 = √K * √K by rw [Real.mul_self_sqrt hK.le]; ring, ← mul_assoc,
      one_div_mul_cancel (Real.sqrt_ne_zero'.mpr hK), one_mul]
  · rw [ite_eq_right hx]
    set c : ℂ := 2 * ↑Real.pi * Complex.I * ↑x
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hx)
    have hFTC : ∫ y in (-K / 2)..(K / 2), Complex.exp (c * ↑y) =
        Complex.exp (c * ↑(K / 2)) / c - Complex.exp (c * ↑(-K / 2)) / c := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ ↦ Complex.exp (c * ↑y) / c) (fun y _ ↦ ?_)
        ((by fun_prop : Continuous fun y : ℝ ↦ Complex.exp (c * ↑y)).intervalIntegrable _ _)
      exact ((hasDerivAt_cexp_mul c y).div_const c).congr_deriv (mul_div_cancel_left₀ _ hc)
    rw [hFTC, ← sub_div,
      show c * ↑(K / 2) = Complex.I * ↑(Real.pi * K * x) by dsimp [c]; push_cast; ring,
      show c * ↑(-K / 2) = -(Complex.I * ↑(Real.pi * K * x)) by dsimp [c]; push_cast; ring,
      cexp_sub_neg_eq_two_I_sin]
    dsimp [c]
    push_cast
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    field_simp [h2I, hpi, hxC]

/-- For `K > 0`, the squared norm of the inverse Fourier transform of `fejerBox K` equals
`fejerSincDensity K`. -/
theorem inverseFourierTransform_fejerBox_norm_sq {K : ℝ} (hK : 0 < K) (x : ℝ) :
    ‖inverseFourierTransform (fun y ↦ (fejerBox K y : ℂ)) x‖ ^ 2 = fejerSincDensity K x := by
  rw [inverseFourierTransform_fejerBox_eq hK x, fejerSincDensity]
  by_cases hx : x = 0
  · rw [ite_eq_left hx, ite_eq_left hx, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt hK.le]
  · rw [ite_eq_right hx, ite_eq_right hx, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      div_pow, one_pow, Real.sq_sqrt hK.le]

private lemma hasDerivAt_linear_quad {K : ℝ} (hKC : (K : ℂ) ≠ 0) (s : ℂ) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) + s * (t : ℂ) ^ 2 / (2 * ↑K))
      (1 + s * (y : ℂ) / ↑K) y := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 y := by
    simpa using (hasDerivAt_id y).ofReal_comp
  have hd2 := ((hd1.pow 2).const_mul s).div_const (2 * (K : ℂ))
  refine (hd1.add hd2).congr_deriv ?_
  change (1 : ℂ) + s * (↑(2 : ℕ) * (y : ℂ) ^ (2 - 1) * 1) / (2 * ↑K) = _
  push_cast
  field_simp [hKC]

private lemma hasDerivAt_linear_mul_cexp {K : ℝ} {c : ℂ} (hKC : (K : ℂ) ≠ 0) (hc : c ≠ 0)
    (s : ℂ) (y : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ((1 + s * (t : ℂ) / ↑K) / c - s / (↑K * c ^ 2)) * Complex.exp (c * ↑t))
      ((1 + s * (y : ℂ) / ↑K) * Complex.exp (c * ↑y)) y := by
  have hd_id : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 y := by
    simpa using (hasDerivAt_id y).ofReal_comp
  have hd_lin : HasDerivAt (fun t : ℝ ↦ (1 + s * (t : ℂ) / ↑K) / c - s / (↑K * c ^ 2))
      (s * 1 / ↑K / c - 0) y :=
    ((((hd_id.const_mul s).div_const (K : ℂ)).const_add (1 : ℂ)).div_const c).sub
      (hasDerivAt_const y (s / (↑K * c ^ 2)))
  refine (hd_lin.mul (hasDerivAt_cexp_mul c y)).congr_deriv ?_
  field_simp [hKC, hc]
  ring

/-- For `K > 0`, the inverse Fourier transform of the tent function `fejerTent K` equals
`fejerSincDensity K`. -/
theorem inverseFourierTransform_fejerTent_eq {K : ℝ} (hK : 0 < K) (x : ℝ) :
    inverseFourierTransform (fun y ↦ (fejerTent K y : ℂ)) x = (fejerSincDensity K x : ℂ) := by
  have hle1 : -K ≤ (0 : ℝ) := by linarith
  have hle2 : (0 : ℝ) ≤ K := hK.le
  set c : ℂ := 2 * ↑Real.pi * Complex.I * ↑x
  have hind : (fun y : ℝ ↦ (fejerTent K y : ℂ) *
      Complex.exp (2 * ↑Real.pi * Complex.I * ↑y * ↑x)) =
      (Set.Icc (-K) K).indicator (fun y : ℝ ↦ ((1 - |y| / K : ℝ) : ℂ) *
        Complex.exp (c * ↑y)) := by
    ext y
    unfold fejerTent
    by_cases hy : y ∈ Set.Icc (-K) K
    · rw [ite_eq_left hy, Set.indicator_of_mem hy]
      dsimp [c]
      congr 2
      ring
    · rw [ite_eq_right hy, Set.indicator_of_notMem hy, Complex.ofReal_zero, zero_mul]
  have hint_all : Continuous (fun y : ℝ ↦ ((1 - |y| / K : ℝ) : ℂ) * Complex.exp (c * ↑y)) := by
    fun_prop
  rw [inverseFourierTransform, hind, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (hle1.trans hle2),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint_all.intervalIntegrable (-K) 0) (hint_all.intervalIntegrable 0 K)]
  have hleft_congr : (∫ y in (-K)..0, ((1 - |y| / K : ℝ) : ℂ) * Complex.exp (c * ↑y)) =
      ∫ y in (-K)..0, (1 + (1 : ℂ) * (y : ℂ) / ↑K) * Complex.exp (c * ↑y) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le hle1] at hy
    rw [abs_of_nonpos hy.2]
    push_cast
    ring
  have hright_congr : (∫ y in (0 : ℝ)..K, ((1 - |y| / K : ℝ) : ℂ) * Complex.exp (c * ↑y)) =
      ∫ y in (0 : ℝ)..K, (1 + (-1 : ℂ) * (y : ℂ) / ↑K) * Complex.exp (c * ↑y) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le hle2] at hy
    rw [abs_of_nonneg hy.1]
    push_cast
    ring
  rw [hleft_congr, hright_congr, fejerSincDensity]
  have hKC : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK.ne'
  by_cases hx : x = 0
  · subst hx
    rw [ite_eq_left (rfl : (0 : ℝ) = 0)]
    have hc0 : c = 0 := by dsimp [c]; simp
    simp only [hc0, zero_mul, Complex.exp_zero, mul_one]
    have hF1 : ∫ y in (-K)..0, (1 + (1 : ℂ) * (y : ℂ) / ↑K) = (K : ℂ) / 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ hasDerivAt_linear_quad hKC 1 y)
        ((by fun_prop : Continuous fun y : ℝ ↦
          1 + (1 : ℂ) * (y : ℂ) / ↑K).intervalIntegrable _ _)]
      push_cast
      field_simp [hKC]
      ring
    have hF2 : ∫ y in (0 : ℝ)..K, (1 + (-1 : ℂ) * (y : ℂ) / ↑K) = (K : ℂ) / 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ hasDerivAt_linear_quad hKC (-1) y)
        ((by fun_prop : Continuous fun y : ℝ ↦
          1 + (-1 : ℂ) * (y : ℂ) / ↑K).intervalIntegrable _ _)]
      push_cast
      field_simp [hKC]
      ring
    rw [hF1, hF2, add_halves]
  · rw [ite_eq_right hx]
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hx)
    have hF1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -K) (b := 0)
      (fun y _ ↦ hasDerivAt_linear_mul_cexp hKC hc 1 y)
      ((by fun_prop : Continuous fun y : ℝ ↦
        (1 + (1 : ℂ) * (y : ℂ) / ↑K) * Complex.exp (c * ↑y)).intervalIntegrable _ _)
    have hF2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := K)
      (fun y _ ↦ hasDerivAt_linear_mul_cexp hKC hc (-1) y)
      ((by fun_prop : Continuous fun y : ℝ ↦
        (1 + (-1 : ℂ) * (y : ℂ) / ↑K) * Complex.exp (c * ↑y)).intervalIntegrable _ _)
    rw [hF1, hF2]
    set u : ℂ := Complex.I * ↑(Real.pi * K * x)
    have hexp_pos : Complex.exp (c * ↑K) = Complex.exp u ^ 2 := by
      rw [← Complex.exp_nat_mul]
      congr 1
      dsimp [c, u]
      push_cast
      ring
    have hexp_neg : Complex.exp (c * ↑(-K)) = Complex.exp (-u) ^ 2 := by
      rw [← Complex.exp_nat_mul]
      congr 1
      dsimp [c, u]
      push_cast
      ring
    have hmul : Complex.exp u * Complex.exp (-u) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [hexp_pos, hexp_neg]
    simp only [Complex.ofReal_zero, mul_zero, zero_div, add_zero, Complex.exp_zero, mul_one,
      Complex.ofReal_neg, one_mul, neg_one_mul]
    have hsum : ((1 / c - 1 / (↑K * c ^ 2)) - ((1 + -↑K / ↑K) / c - 1 / (↑K * c ^ 2)) *
          Complex.exp (-u) ^ 2) +
        (((1 + -↑K / ↑K) / c - -1 / (↑K * c ^ 2)) * Complex.exp u ^ 2 -
          (1 / c - -1 / (↑K * c ^ 2))) =
        (Complex.exp u - Complex.exp (-u)) ^ 2 / (↑K * c ^ 2) := by
      have hKdiv : -(K : ℂ) / ↑K = -1 := by rw [neg_div, div_self hKC]
      rw [hKdiv]
      calc ((1 / c - 1 / (↑K * c ^ 2)) - ((1 + -1) / c - 1 / (↑K * c ^ 2)) *
            Complex.exp (-u) ^ 2) +
          (((1 + -1) / c - -1 / (↑K * c ^ 2)) * Complex.exp u ^ 2 -
            (1 / c - -1 / (↑K * c ^ 2)))
        _ = (Complex.exp u ^ 2 + Complex.exp (-u) ^ 2 - 2 * (1 : ℂ)) / (↑K * c ^ 2) := by
          ring
        _ = (Complex.exp u - Complex.exp (-u)) ^ 2 / (↑K * c ^ 2) := by
          rw [← hmul]
          ring
    rw [hsum, cexp_sub_neg_eq_two_I_sin]
    dsimp [c]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    field_simp [hKC, hpi, hxC]

/-- For `K > 0`, the Fejér squared-sinc density `fejerSincDensity K` is continuous on `ℝ`. -/
theorem continuous_fejerSincDensity {K : ℝ} (hK : 0 < K) : Continuous (fejerSincDensity K) := by
  have hfun : fejerSincDensity K =
      fun x : ℝ ↦ (𝓕 (fun y : ℝ ↦ (fejerTent K y : ℂ)) (-x)).re := by
    ext x
    have h1 := (inverseFourierTransform_fejerTent_eq hK x).symm
    rw [inverseFourierTransform_eq_fourierIntegralInv, Real.fourierInv_eq_fourier_neg] at h1
    exact (congrArg Complex.re h1).trans (Complex.ofReal_re _)
  rw [hfun]
  have hF : Continuous (𝓕 (fun y : ℝ ↦ (fejerTent K y : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (integrable_fejerTent hK).ofReal
  exact Complex.continuous_re.comp (hF.comp continuous_neg)

private lemma fejerSincDensity_le_self {K : ℝ} (hK : 0 < K) (x : ℝ) :
    fejerSincDensity K x ≤ K := by
  unfold fejerSincDensity
  split_ifs with hx
  · exact le_rfl
  · have hpx : Real.pi * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
    have hsq : (Real.sin (Real.pi * K * x)) ^ 2 ≤ (Real.pi * K * x) ^ 2 :=
      sq_le_sq.mpr Real.abs_sin_le_abs
    calc (1 / K) * (Real.sin (Real.pi * K * x) / (Real.pi * x)) ^ 2
      _ = (Real.sin (Real.pi * K * x)) ^ 2 / (K * (Real.pi * x) ^ 2) := by ring
      _ ≤ (Real.pi * K * x) ^ 2 / (K * (Real.pi * x) ^ 2) := by gcongr
      _ = K := by field_simp [hK.ne', hpx]

private lemma sq_mul_fejerSincDensity_le {K : ℝ} (hK : 0 < K) (x : ℝ) :
    x ^ 2 * fejerSincDensity K x ≤ (K * Real.pi ^ 2)⁻¹ := by
  unfold fejerSincDensity
  split_ifs with hx
  · rw [hx, zero_pow two_ne_zero, zero_mul]
    positivity
  · have hsin : (Real.sin (Real.pi * K * x)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    calc x ^ 2 * (1 / K * (Real.sin (Real.pi * K * x) / (Real.pi * x)) ^ 2)
      _ = (Real.sin (Real.pi * K * x)) ^ 2 / (K * Real.pi ^ 2) := by
        field_simp [hK.ne', Real.pi_ne_zero, hx]
      _ ≤ 1 / (K * Real.pi ^ 2) := by gcongr
      _ = (K * Real.pi ^ 2)⁻¹ := one_div _

/-- For `K > 0`, the Fejér squared-sinc density `fejerSincDensity K` is integrable on `ℝ`. -/
theorem integrable_fejerSincDensity {K : ℝ} (hK : 0 < K) : Integrable (fejerSincDensity K) := by
  refine (integrable_inv_one_add_sq.const_mul (K + (K * Real.pi ^ 2)⁻¹)).mono'
    (continuous_fejerSincDensity hK).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (fejerSincDensity_nonneg hK x)]
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [le_mul_inv_iff₀ hpos]
  calc fejerSincDensity K x * (1 + x ^ 2)
    _ = fejerSincDensity K x + x ^ 2 * fejerSincDensity K x := by ring
    _ ≤ K + (K * Real.pi ^ 2)⁻¹ :=
      add_le_add (fejerSincDensity_le_self hK x) (sq_mul_fejerSincDensity_le hK x)

/-- By Fourier inversion, the Fourier transform of the Fejér squared-sinc density
`fejerSincDensity K` (`K > 0`) is the tent function `fejerTent K`. -/
theorem fourierTransformDensity_fejerSincDensity {K : ℝ} (hK : 0 < K) (y : ℝ) :
    fourierTransformDensity (fejerSincDensity K) y = (fejerTent K y : ℂ) :=
  fourierTransformDensity_of_eq_inverseFourierTransform
    (continuous_ofReal.comp (continuous_fejerTent hK))
    (integrable_fejerTent hK).ofReal
    (integrable_fejerSincDensity hK)
    (fun x ↦ (inverseFourierTransform_fejerTent_eq hK x).symm) y

/-- For `K > 0`, the Fejér squared-sinc density `fejerSincDensity K` integrates to `1` over `ℝ`. -/
theorem integral_fejerSincDensity_eq_one {K : ℝ} (hK : 0 < K) :
    ∫ x : ℝ, fejerSincDensity K x = 1 := by
  have h0 := fourierTransformDensity_fejerSincDensity hK 0
  rw [fourierTransformDensity_zero, fejerTent_zero hK] at h0
  exact_mod_cast h0

/-- For `K > 0` and `F > 1` satisfying `ln F ≤ 1 / K`, the Fourier transform of
`fejerSincDensity K` vanishes at `j / ln F` for every nonzero integer `j`. -/
theorem fourierTransformDensity_fejerSincDensity_eq_zero_of_log_le {K F : ℝ}
    (hK : 0 < K) (hF : 1 < F) (hKF : Real.log F ≤ 1 / K) {j : ℤ} (hj : j ≠ 0) :
    fourierTransformDensity (fejerSincDensity K) ((j : ℝ) / Real.log F) = 0 := by
  rw [fourierTransformDensity_fejerSincDensity hK, Complex.ofReal_eq_zero]
  refine fejerTent_eq_zero_of_le_abs hK ?_
  have hlog_pos : 0 < Real.log F := Real.log_pos hF
  have hj_abs : (1 : ℝ) ≤ |(j : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hj
  rw [abs_div, abs_of_pos hlog_pos, le_div_iff₀ hlog_pos]
  have hKlog : K * Real.log F ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hKF hK.le
    rwa [mul_one_div_cancel hK.ne'] at h1
  exact hKlog.trans hj_abs

end Papers.arxiv_2308_07773
