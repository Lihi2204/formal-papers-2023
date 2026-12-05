module

public import PaperLib.Analysis.Complex.HadamardOrderTwo
public import Papers.arxiv_2312_08637.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cramér's Gaussian Decomposition Theorem and Entire Fourier–Laplace Extension

This module proves Cramér's theorem on the decomposition of Gaussian distributions on `ℝ` and
the entire Fourier–Laplace extension of order at most two for probability distributions on
`ℝ × ZMod 2` whose real marginal is Gaussian, used in Step 1 of Lemma `\ref{lem14}` of
Gennadiy Feldman, *Arithmetic of a certain semigroup of probability distributions on the group
$\mathbb{R} \times \mathbb{Z}(2)$* (`arXiv:2312.08637`).

## Main declarations

* `Papers.arxiv_2312_08637.integrable_exp_mul_gaussianRealParam`,
  `Papers.arxiv_2312_08637.integral_exp_mul_gaussianRealParam`: bilateral Laplace transform
  `∫ x, exp (y * x) ∂(gaussianRealParam β σ) = exp (σ * y ^ 2 + β * y)` for `0 ≤ σ`.
* `Papers.arxiv_2312_08637.fourierLaplaceMeasure`: entire Fourier–Laplace transform
  `z ↦ ∫ x, exp (i x z) ∂μ` of a measure `μ` on `ℝ`.
* `Papers.arxiv_2312_08637.cramer_gaussianRealParam`: Cramér's theorem on `ℝ`: if `μ₁ ∗ μ₂` is a
  Gaussian distribution `gaussianRealParam β σ` (`0 ≤ σ`), then `μ₁` and `μ₂` are Gaussian
  distributions `gaussianRealParam β₁ σ₁` and `gaussianRealParam β₂ σ₂` (`0 ≤ σ₁, 0 ≤ σ₂`).
* `Papers.arxiv_2312_08637.eq_thetaCharFun_of_charFunRZ2_zero_eq_gaussian`: if `μ` is a
  probability measure on `ℝ × ZMod 2` with `charFunRZ2 μ s 0 = exp (-σ s^2 + i β s)` (`0 ≤ σ`)
  whose `l = 1` Fourier–Laplace extension has no zeros on `ℂ`, then `charFunRZ2 μ` has the
  parametric form `thetaCharFun σ σ' β β' κ` with `0 ≤ σ'` and `κ ≠ 0`.

## Source correspondence

* `main.tex` (Section 3, lines 371–415):
  * Cramér's theorem on decomposition of the Gaussian distribution on `\mathbb{R}` (lines 376–381):
    `cramer_gaussianRealParam`.
  * Entire continuation of `\hat\mu_j(s, 1)` of order `\le 2` and quadratic exponential
    representation via Hadamard's theorem (lines 382–405):
    `exists_entire_charFunRZ2_one_orderLE_two`, `eq_thetaCharFun_of_charFunRZ2_zero_eq_gaussian`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Complex Asymptotics Bornology Topology
open scoped ENNReal NNReal Papers.arxiv_2312_08637

namespace Papers.arxiv_2312_08637

/-! ### Bilateral Laplace transform of `gaussianRealParam` -/

private lemma twoMaxZeroNNReal_eq_zero_iff' {σ : ℝ} (hσ : 0 ≤ σ) :
    twoMaxZeroNNReal σ = 0 ↔ σ = 0 := by
  constructor
  · intro h
    have h1 : (twoMaxZeroNNReal σ : ℝ) = 0 := congrArg NNReal.toReal h
    rw [coe_twoMaxZeroNNReal, max_eq_left hσ] at h1
    linarith
  · rintro rfl
    ext
    rw [coe_twoMaxZeroNNReal, max_self, mul_zero, NNReal.coe_zero]

private lemma twoMaxZeroNNReal_ne_zero_iff' {σ : ℝ} (hσ : 0 ≤ σ) :
    twoMaxZeroNNReal σ ≠ 0 ↔ 0 < σ := by
  rw [ne_eq, twoMaxZeroNNReal_eq_zero_iff' hσ]
  exact ⟨fun h ↦ lt_of_le_of_ne hσ (Ne.symm h), fun h ↦ h.ne'⟩

private lemma gaussianPDFReal_twoMaxZero' {σ : ℝ} (hσ : 0 < σ) (β t : ℝ) :
    gaussianPDFReal β (twoMaxZeroNNReal σ) t =
      (1 / (2 * Real.sqrt (Real.pi * σ))) * Real.exp (-((t - β) ^ 2 / (4 * σ))) := by
  have hv : ((twoMaxZeroNNReal σ : ℝ)) = 2 * σ := by
    rw [coe_twoMaxZeroNNReal, max_eq_left hσ.le]
  rw [gaussianPDFReal, hv]
  have hsqrt : Real.sqrt (2 * Real.pi * (2 * σ)) = 2 * Real.sqrt (Real.pi * σ) := by
    have heq : 2 * Real.pi * (2 * σ) = 2 ^ 2 * (Real.pi * σ) := by ring
    rw [heq, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]
  rw [hsqrt, one_div]
  exact congrArg (fun x ↦ (2 * Real.sqrt (Real.pi * σ))⁻¹ * Real.exp x) (by ring)

private lemma exp_mul_gaussianPDFReal_eq {σ : ℝ} (hσ : 0 < σ) (β y x : ℝ) :
    Real.exp (y * x) * gaussianPDFReal β (twoMaxZeroNNReal σ) x =
      Real.exp (σ * y ^ 2 + β * y) *
        gaussianPDFReal (β + 2 * σ * y) (twoMaxZeroNNReal σ) x := by
  rw [gaussianPDFReal_twoMaxZero' hσ β x, gaussianPDFReal_twoMaxZero' hσ (β + 2 * σ * y) x]
  have hexp :
      y * x + -((x - β) ^ 2 / (4 * σ)) =
        (σ * y ^ 2 + β * y) + -((x - (β + 2 * σ * y)) ^ 2 / (4 * σ)) := by
    field_simp [hσ.ne']
    ring
  calc Real.exp (y * x) *
          ((1 / (2 * Real.sqrt (Real.pi * σ))) * Real.exp (-((x - β) ^ 2 / (4 * σ))))
      = (1 / (2 * Real.sqrt (Real.pi * σ))) *
          (Real.exp (y * x) * Real.exp (-((x - β) ^ 2 / (4 * σ)))) := by ring
    _ = (1 / (2 * Real.sqrt (Real.pi * σ))) *
          Real.exp (y * x + -((x - β) ^ 2 / (4 * σ))) := by rw [← Real.exp_add]
    _ = (1 / (2 * Real.sqrt (Real.pi * σ))) *
          Real.exp ((σ * y ^ 2 + β * y) + -((x - (β + 2 * σ * y)) ^ 2 / (4 * σ))) := by
        rw [hexp]
    _ = Real.exp (σ * y ^ 2 + β * y) *
          ((1 / (2 * Real.sqrt (Real.pi * σ))) *
            Real.exp (-((x - (β + 2 * σ * y)) ^ 2 / (4 * σ)))) := by
        rw [Real.exp_add]; ring

private lemma gaussianReal_eq_withDensity_gaussianPDFReal' (β : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal β v = volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal β v x)) := by
  ext s hs
  rw [gaussianReal_apply_eq_integral β hv s,
    withDensity_apply _ hs,
    ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal β v).integrableOn
      (ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg _ _ _)]

/-- Exponential functions `x ↦ Real.exp (y * x)` are integrable with respect to
`gaussianRealParam β σ` for every `σ ≥ 0` and `y : ℝ`. -/
theorem integrable_exp_mul_gaussianRealParam (β : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (y : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (y * x)) (gaussianRealParam β σ) := by
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · rw [gaussianRealParam_def, (twoMaxZeroNNReal_eq_zero_iff' le_rfl).mpr rfl,
      gaussianReal_zero_var]
    exact integrable_dirac (by simp)
  · have hv : twoMaxZeroNNReal σ ≠ 0 := (twoMaxZeroNNReal_ne_zero_iff' hσ).mpr hσ_pos
    rw [gaussianRealParam_def, gaussianReal_eq_withDensity_gaussianPDFReal' β hv,
      integrable_withDensity_iff (measurable_gaussianPDFReal _ _).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have heq : (fun x : ℝ ↦ Real.exp (y * x) *
          (ENNReal.ofReal (gaussianPDFReal β (twoMaxZeroNNReal σ) x)).toReal) =
        fun x : ℝ ↦ Real.exp (σ * y ^ 2 + β * y) *
          gaussianPDFReal (β + 2 * σ * y) (twoMaxZeroNNReal σ) x := by
      ext x
      rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ x),
        exp_mul_gaussianPDFReal_eq hσ_pos β y x]
    rw [heq]
    exact (integrable_gaussianPDFReal (β + 2 * σ * y) (twoMaxZeroNNReal σ)).const_mul _

/-- Bilateral Laplace transform of `gaussianRealParam β σ`:
`∫ x, Real.exp (y * x) ∂(gaussianRealParam β σ) = Real.exp (σ * y ^ 2 + β * y)`. -/
theorem integral_exp_mul_gaussianRealParam (β : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (y : ℝ) :
    ∫ x : ℝ, Real.exp (y * x) ∂(gaussianRealParam β σ) = Real.exp (σ * y ^ 2 + β * y) := by
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · rw [gaussianRealParam_def, (twoMaxZeroNNReal_eq_zero_iff' le_rfl).mpr rfl,
      gaussianReal_zero_var, integral_dirac]
    congr 1
    ring
  · have hv : twoMaxZeroNNReal σ ≠ 0 := (twoMaxZeroNNReal_ne_zero_iff' hσ).mpr hσ_pos
    rw [gaussianRealParam_def, gaussianReal_eq_withDensity_gaussianPDFReal' β hv,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDFReal _ _).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have heq : (fun x : ℝ ↦
          (ENNReal.ofReal (gaussianPDFReal β (twoMaxZeroNNReal σ) x)).toReal • Real.exp (y * x)) =
        fun x : ℝ ↦ Real.exp (σ * y ^ 2 + β * y) *
          gaussianPDFReal (β + 2 * σ * y) (twoMaxZeroNNReal σ) x := by
      ext x
      rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ x),
        smul_eq_mul, mul_comm, exp_mul_gaussianPDFReal_eq hσ_pos β y x]
    rw [heq, integral_const_mul]
    have hone : ∫ x : ℝ, gaussianPDFReal (β + 2 * σ * y) (twoMaxZeroNNReal σ) x = 1 := by
      have hprob := gaussianReal_apply_eq_integral (β + 2 * σ * y) hv Set.univ
      rw [measure_univ, setIntegral_univ] at hprob
      exact (ENNReal.ofReal_eq_one.mp hprob.symm)
    rw [hone, mul_one]

/-! ### Exponential integrability of convolution factors of a Gaussian -/

private lemma integrable_exp_mul_of_conv_eq_gaussianRealParam
    {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {β σ : ℝ} (hσ : 0 ≤ σ) (hconv : μ₁ ∗ μ₂ = gaussianRealParam β σ) (y : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (y * x)) μ₁ ∧
      Integrable (fun x : ℝ ↦ Real.exp (y * x)) μ₂ := by
  let f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (y * x))
  have hf_meas : Measurable f := by
    unfold f
    fun_prop
  have hprod_eq : (∫⁻ x, f x ∂μ₁) * (∫⁻ t, f t ∂μ₂) =
      ENNReal.ofReal (Real.exp (σ * y ^ 2 + β * y)) := by
    have hmap : ∫⁻ u, f u ∂(μ₁ ∗ μ₂) = ∫⁻ p : ℝ × ℝ, f (p.1 + p.2) ∂(μ₁.prod μ₂) := by
      rw [Measure.conv, lintegral_map hf_meas measurable_add]
    have hsep : ∫⁻ p : ℝ × ℝ, f (p.1 + p.2) ∂(μ₁.prod μ₂) =
        (∫⁻ x, f x ∂μ₁) * (∫⁻ t, f t ∂μ₂) := by
      have hmul : (fun p : ℝ × ℝ ↦ f (p.1 + p.2)) = fun p : ℝ × ℝ ↦ f p.1 * f p.2 := by
        ext ⟨x, t⟩
        dsimp [f]
        rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [hmul, lintegral_prod_mul hf_meas.aemeasurable hf_meas.aemeasurable]
    have hg_int := integrable_exp_mul_gaussianRealParam β hσ y
    have hg_lin : ∫⁻ u, f u ∂(gaussianRealParam β σ) =
        ENNReal.ofReal (Real.exp (σ * y ^ 2 + β * y)) := by
      rw [← integral_exp_mul_gaussianRealParam β hσ y,
        ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    rw [← hsep, ← hmap, hconv, hg_lin]
  have hlt_top : (∫⁻ x, f x ∂μ₁) * (∫⁻ t, f t ∂μ₂) < ⊤ := by
    rw [hprod_eq]
    exact ENNReal.ofReal_lt_top
  have hpos1 : (∫⁻ x, f x ∂μ₁) ≠ 0 := by
    intro h0
    have hae := (lintegral_eq_zero_iff hf_meas).mp h0
    have hex : ∃ x, f x = 0 := Filter.Eventually.exists hae
    rcases hex with ⟨x, hx⟩
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hx
  have hpos2 : (∫⁻ t, f t ∂μ₂) ≠ 0 := by
    intro h0
    have hae := (lintegral_eq_zero_iff hf_meas).mp h0
    have hex : ∃ t, f t = 0 := Filter.Eventually.exists hae
    rcases hex with ⟨t, ht⟩
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ht
  have hfin1 : ∫⁻ x, f x ∂μ₁ < ⊤ := by
    by_contra! htop
    rw [top_le_iff] at htop
    rw [htop, ENNReal.top_mul hpos2] at hlt_top
    exact lt_irrefl ⊤ hlt_top
  have hfin2 : ∫⁻ t, f t ∂μ₂ < ⊤ := by
    by_contra! htop
    rw [top_le_iff] at htop
    rw [htop, ENNReal.mul_top hpos1] at hlt_top
    exact lt_irrefl ⊤ hlt_top
  have habs : (fun a : ℝ ↦ ‖Real.exp (y * a)‖ₑ) = f := by
    ext a
    dsimp [f]
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
  refine ⟨⟨by fun_prop, ?_⟩, ⟨by fun_prop, ?_⟩⟩
  · rw [HasFiniteIntegral, habs]
    exact hfin1
  · rw [HasFiniteIntegral, habs]
    exact hfin2

private lemma exists_mgf_gaussian_upper_bound
    {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {β σ : ℝ} (hσ : 0 ≤ σ) (hconv : μ₁ ∗ μ₂ = gaussianRealParam β σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ,
      ∫ x : ℝ, Real.exp (y * x) ∂μ₁ ≤ Real.exp (σ * y ^ 2 + C * |y|) := by
  have hint1 := fun y ↦ (integrable_exp_mul_of_conv_eq_gaussianRealParam hσ hconv y).1
  have hint2 := fun y ↦ (integrable_exp_mul_of_conv_eq_gaussianRealParam hσ hconv y).2
  have hid2 : Integrable (fun x : ℝ ↦ x) μ₂ := by
    refine ((hint2 1).add (hint2 (-1))).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, one_mul, neg_one_mul]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      linarith [Real.add_one_le_exp x, Real.exp_pos (-x)]
    · rw [abs_of_nonpos hx]
      linarith [Real.add_one_le_exp (-x), Real.exp_pos x]
  set m₂ : ℝ := ∫ x : ℝ, x ∂μ₂
  refine ⟨|β - m₂|, abs_nonneg _, fun y ↦ ?_⟩
  have hprod :
      (∫ x : ℝ, Real.exp (y * x) ∂μ₁) * (∫ t : ℝ, Real.exp (y * t) ∂μ₂) =
        Real.exp (σ * y ^ 2 + β * y) := by
    have hmap : ∫ u : ℝ, Real.exp (y * u) ∂(μ₁ ∗ μ₂) =
        ∫ p : ℝ × ℝ, Real.exp (y * (p.1 + p.2)) ∂(μ₁.prod μ₂) := by
      rw [Measure.conv, integral_map measurable_add.aemeasurable (by fun_prop)]
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦ Real.exp (y * p.1) * Real.exp (y * p.2))
        (μ₁.prod μ₂) :=
      (hint1 y).mul_prod (hint2 y)
    have hsep : ∫ p : ℝ × ℝ, Real.exp (y * (p.1 + p.2)) ∂(μ₁.prod μ₂) =
        (∫ x : ℝ, Real.exp (y * x) ∂μ₁) * (∫ t : ℝ, Real.exp (y * t) ∂μ₂) := by
      have heq : (fun p : ℝ × ℝ ↦ Real.exp (y * (p.1 + p.2))) =
          fun p : ℝ × ℝ ↦ Real.exp (y * p.1) * Real.exp (y * p.2) := by
        ext ⟨x, t⟩
        rw [mul_add, Real.exp_add]
      rw [heq, integral_prod _ hint_prod]
      simp_rw [integral_const_mul]
      rw [integral_mul_const]
    rw [← hsep, ← hmap, hconv, integral_exp_mul_gaussianRealParam β hσ y]
  have hjensen : Real.exp (y * m₂) ≤ ∫ t : ℝ, Real.exp (y * t) ∂μ₂ := by
    have hmap := ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn
      isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _) (hid2.const_mul y) (hint2 y)
    have hy : ∫ t : ℝ, y * t ∂μ₂ = y * m₂ := integral_const_mul y (fun t ↦ t)
    rwa [hy] at hmap
  have hpos1 : 0 ≤ ∫ x : ℝ, Real.exp (y * x) ∂μ₁ :=
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hle1 : (∫ x : ℝ, Real.exp (y * x) ∂μ₁) * Real.exp (y * m₂) ≤
      Real.exp (σ * y ^ 2 + β * y) := by
    rw [← hprod]
    exact mul_le_mul_of_nonneg_left hjensen hpos1
  calc ∫ x : ℝ, Real.exp (y * x) ∂μ₁
      = ((∫ x : ℝ, Real.exp (y * x) ∂μ₁) * Real.exp (y * m₂)) * Real.exp (-(y * m₂)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ Real.exp (σ * y ^ 2 + β * y) * Real.exp (-(y * m₂)) :=
        mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le
    _ = Real.exp (σ * y ^ 2 + (β - m₂) * y) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (σ * y ^ 2 + |β - m₂| * |y|) := by
        refine Real.exp_le_exp.mpr ?_
        have hlin : (β - m₂) * y ≤ |β - m₂| * |y| := by
          rw [← abs_mul]
          exact le_abs_self _
        linarith

/-! ### Entire Fourier–Laplace transform of order at most two -/

/-- Complex Fourier–Laplace transform `z ↦ ∫ x, exp (i x z) ∂μ` of a measure `μ` on `ℝ`. -/
@[expose] noncomputable def fourierLaplaceMeasure (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * z) ∂μ

/-- Definitional unfolding of `fourierLaplaceMeasure`. -/
theorem fourierLaplaceMeasure_def (μ : Measure ℝ) (z : ℂ) :
    fourierLaplaceMeasure μ z = ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * z) ∂μ :=
  rfl

/-- On the real axis, `fourierLaplaceMeasure μ s` agrees with `charFun μ s`. -/
theorem fourierLaplaceMeasure_ofReal (μ : Measure ℝ) (s : ℝ) :
    fourierLaplaceMeasure μ s = charFun μ s := by
  rw [fourierLaplaceMeasure_def, charFun_apply_real]
  congr with x
  congr 1
  ring

/-- Hermitian symmetry `fourierLaplaceMeasure μ (-conj z) = conj (fourierLaplaceMeasure μ z)`. -/
theorem fourierLaplaceMeasure_neg_conj (μ : Measure ℝ) (z : ℂ) :
    fourierLaplaceMeasure μ (-starRingEnd ℂ z) = starRingEnd ℂ (fourierLaplaceMeasure μ z) := by
  simp only [fourierLaplaceMeasure_def, ← integral_conj]
  congr with x
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

private lemma norm_cexp_I_mul_ofReal (x : ℝ) (z : ℂ) :
    ‖Complex.exp (Complex.I * (x : ℂ) * z)‖ = Real.exp ((-z.im) * x) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  ring

private lemma integrable_cexp_I_mul_of_bilateral_exp
    {μ : Measure ℝ} (hint : ∀ y : ℝ, Integrable (fun x : ℝ ↦ Real.exp (y * x)) μ) (z : ℂ) :
    Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * z)) μ := by
  refine (hint (-z.im)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [norm_cexp_I_mul_ofReal]

/-- If `x ↦ Real.exp (y * x)` is `μ`-integrable for every `y : ℝ`, then `fourierLaplaceMeasure μ`
is entire (`Differentiable ℂ`). -/
theorem differentiable_fourierLaplaceMeasure {μ : Measure ℝ}
    (hint : ∀ y : ℝ, Integrable (fun x : ℝ ↦ Real.exp (y * x)) μ) :
    Differentiable ℂ (fourierLaplaceMeasure μ) := by
  intro z₀
  let F : ℂ → ℝ → ℂ := fun z x ↦ Complex.exp (Complex.I * (x : ℂ) * z)
  let F' : ℂ → ℝ → ℂ := fun z x ↦ Complex.I * (x : ℂ) * Complex.exp (Complex.I * (x : ℂ) * z)
  let bound : ℝ → ℝ := fun x ↦
    Real.exp ((1 + (-z₀.im + 1)) * x) + Real.exp ((1 + (-z₀.im - 1)) * x) +
      Real.exp ((-1 + (-z₀.im + 1)) * x) + Real.exp ((-1 + (-z₀.im - 1)) * x)
  have hbound_int : Integrable bound μ :=
    (((hint _).add (hint _)).add (hint _)).add (hint _)
  have hderiv : HasDerivAt (fourierLaplaceMeasure μ) (∫ x, F' z₀ x ∂μ) z₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
      (Eventually.of_forall fun z ↦ (integrable_cexp_I_mul_of_bilateral_exp hint z).1)
      (integrable_cexp_I_mul_of_bilateral_exp hint z₀)
      (by fun_prop : AEStronglyMeasurable (F' z₀) μ)
      (ae_of_all _ fun x z hz ↦ ?_) hbound_int
      (ae_of_all _ fun x ↦ ?_)).2
    · rw [Metric.mem_ball, Complex.dist_eq] at hz
      have him_abs : |z.im - z₀.im| ≤ 1 :=
        (Complex.abs_im_le_norm (z - z₀)).trans hz.le
      rw [abs_le] at him_abs
      have him_bound : Real.exp ((-z.im) * x) ≤
          Real.exp ((-z₀.im + 1) * x) + Real.exp ((-z₀.im - 1) * x) := by
        rcases le_total 0 x with hx | hx
        · have hle : (-z.im) * x ≤ (-z₀.im + 1) * x :=
            mul_le_mul_of_nonneg_right (by linarith) hx
          linarith [Real.exp_le_exp.mpr hle, Real.exp_pos ((-z₀.im - 1) * x)]
        · have hle : (-z.im) * x ≤ (-z₀.im - 1) * x :=
            mul_le_mul_of_nonpos_right (by linarith) hx
          linarith [Real.exp_le_exp.mpr hle, Real.exp_pos ((-z₀.im + 1) * x)]
      have hx_bound : |x| ≤ Real.exp (1 * x) + Real.exp ((-1) * x) := by
        rw [one_mul, neg_one_mul]
        rcases le_total 0 x with hx | hx
        · rw [abs_of_nonneg hx]
          linarith [Real.add_one_le_exp x, Real.exp_pos (-x)]
        · rw [abs_of_nonpos hx]
          linarith [Real.add_one_le_exp (-x), Real.exp_pos x]
      have hnorm : ‖F' z x‖ = |x| * Real.exp ((-z.im) * x) := by
        dsimp [F']
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          norm_cexp_I_mul_ofReal]
      rw [hnorm]
      calc |x| * Real.exp ((-z.im) * x)
          ≤ (Real.exp (1 * x) + Real.exp ((-1) * x)) *
              (Real.exp ((-z₀.im + 1) * x) + Real.exp ((-z₀.im - 1) * x)) :=
            mul_le_mul hx_bound him_bound (Real.exp_pos _).le (by positivity)
        _ = bound x := by
            dsimp [bound]
            simp only [add_mul, mul_add, Real.exp_add]
            ring
    · intro z _
      have hlin : HasDerivAt (fun w : ℂ ↦ Complex.I * (x : ℂ) * w) (Complex.I * (x : ℂ)) z := by
        simpa using (hasDerivAt_id z).const_mul (Complex.I * (x : ℂ))
      simpa [F, F', mul_comm, mul_left_comm, mul_assoc] using hlin.cexp
  exact hderiv.differentiableAt

private lemma orderLE_two_of_norm_le_cexp_quadratic {f : ℂ → ℂ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hnorm : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (A * ‖z‖ ^ 2 + B * ‖z‖)) :
    TauCeti.OrderLE f 2 := by
  rw [TauCeti.orderLE_def]
  intro A' hA'
  have ht1 : Tendsto (fun r : ℝ ↦ A * r ^ (2 - A')) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < A' - 2)).const_mul A
  have ht2 : Tendsto (fun r : ℝ ↦ B * r ^ (1 - A')) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < A' - 1)).const_mul B
  have ht3 : Tendsto (fun r : ℝ ↦ A * r ^ (2 - A') + B * r ^ (1 - A') - 1) atTop (𝓝 (-1)) := by
    simpa using (ht1.add ht2).sub_const 1
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp
    (ht3.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0)))
  set R₀ : ℝ := max R₁ 1
  refine IsBigO.of_bound (Real.exp (A * R₀ ^ 2 + B * R₀)) ?_
  filter_upwards [eventually_cobounded_le_norm R₀] with z hz
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le ((le_max_right R₁ 1).trans hz)
  have hneg : A * ‖z‖ ^ (2 - A') + B * ‖z‖ ^ (1 - A') - 1 ≤ 0 :=
    (hR₁ ‖z‖ ((le_max_left R₁ 1).trans hz)).le
  have hsub0 : A * ‖z‖ ^ 2 + B * ‖z‖ - ‖z‖ ^ A' ≤ 0 := by
    have h2 : ‖z‖ ^ A' * ‖z‖ ^ (2 - A') = ‖z‖ ^ 2 := by
      rw [← Real.rpow_add hz_pos, add_sub_cancel, Real.rpow_two]
    have h1 : ‖z‖ ^ A' * ‖z‖ ^ (1 - A') = ‖z‖ := by
      rw [← Real.rpow_add hz_pos, add_sub_cancel, Real.rpow_one]
    have hprod : ‖z‖ ^ A' * (A * ‖z‖ ^ (2 - A') + B * ‖z‖ ^ (1 - A') - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hz_pos A').le hneg
    calc A * ‖z‖ ^ 2 + B * ‖z‖ - ‖z‖ ^ A'
        = A * (‖z‖ ^ A' * ‖z‖ ^ (2 - A')) + B * (‖z‖ ^ A' * ‖z‖ ^ (1 - A')) - ‖z‖ ^ A' := by
          rw [h2, h1]
      _ = ‖z‖ ^ A' * (A * ‖z‖ ^ (2 - A') + B * ‖z‖ ^ (1 - A') - 1) := by ring
      _ ≤ 0 := hprod
  have hnonneg : 0 ≤ A * R₀ ^ 2 + B * R₀ := by positivity
  rw [Real.norm_eq_abs, Real.abs_exp]
  calc ‖f z‖
      ≤ Real.exp (A * ‖z‖ ^ 2 + B * ‖z‖) := hnorm z
    _ ≤ Real.exp ((A * R₀ ^ 2 + B * R₀) + ‖z‖ ^ A') := by
        refine Real.exp_le_exp.mpr ?_
        linarith
    _ = Real.exp (A * R₀ ^ 2 + B * R₀) * Real.exp (‖z‖ ^ A') := Real.exp_add _ _

/-- Growth order at most `2` for `fourierLaplaceMeasure μ` under a sub-Gaussian MGF bound. -/
theorem orderLE_fourierLaplaceMeasure_two {μ : Measure ℝ}
    (_hint : ∀ y : ℝ, Integrable (fun x : ℝ ↦ Real.exp (y * x)) μ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hmgf : ∀ y : ℝ, ∫ x : ℝ, Real.exp (y * x) ∂μ ≤ Real.exp (A * y ^ 2 + B * |y|)) :
    TauCeti.OrderLE (fourierLaplaceMeasure μ) 2 := by
  refine orderLE_two_of_norm_le_cexp_quadratic hA hB fun z ↦ ?_
  calc ‖fourierLaplaceMeasure μ z‖
      ≤ ∫ x : ℝ, ‖Complex.exp (Complex.I * (x : ℂ) * z)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, Real.exp ((-z.im) * x) ∂μ := by simp_rw [norm_cexp_I_mul_ofReal]
    _ ≤ Real.exp (A * (-z.im) ^ 2 + B * |-z.im|) := hmgf (-z.im)
    _ ≤ Real.exp (A * ‖z‖ ^ 2 + B * ‖z‖) := by
        refine Real.exp_le_exp.mpr ?_
        have him : |-z.im| ≤ ‖z‖ := by
          rw [abs_neg]
          exact Complex.abs_im_le_norm z
        have hsq : (-z.im) ^ 2 ≤ ‖z‖ ^ 2 := by
          rw [neg_sq]
          exact sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm z)
        nlinarith

/-! ### Analytic continuation and Cramér's Gaussian factor theorem on `ℝ` -/

private lemma entire_eq_of_eq_on_real {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hR : ∀ s : ℝ, f s = g s) (z : ℂ) :
    f z = g z := by
  have han1 : AnalyticOnNhd ℂ f Set.univ := fun w _ ↦
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (Eventually.filter_mono nhdsWithin_le_nhds (Eventually.of_forall hf)) (hf w).continuousAt
  have han2 : AnalyticOnNhd ℂ g Set.univ := fun w _ ↦
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (Eventually.filter_mono nhdsWithin_le_nhds (Eventually.of_forall hg)) (hg w).continuousAt
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), f w = g w := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [nhdsWithin, Filter.mem_inf_iff] at hU
    rcases hU with ⟨V, hV, W, hW, hVW⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.nhds_basis_ball.mem_iff.mp hV
    have hne : ((δ / 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (half_pos hδ_pos).ne'
    have hmemV : ((δ / 2 : ℝ) : ℂ) ∈ V := by
      refine hδ ?_
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hδ_pos)]
      linarith
    exact ⟨((δ / 2 : ℝ) : ℂ), hVW ▸ ⟨hmemV, hW hne⟩, hR (δ / 2)⟩
  exact han1.eqOn_of_preconnected_of_frequently_eq han2 isPreconnected_univ
    (mem_univ 0) hfreq (mem_univ z)

private lemma quadratic_cexp_hermitian_params {q₁ q₂ : ℂ}
    (hR : ∀ s : ℝ, Complex.exp (q₂ * (s : ℂ) ^ 2 - q₁ * (s : ℂ)) =
      Complex.exp (starRingEnd ℂ q₂ * (s : ℂ) ^ 2 + starRingEnd ℂ q₁ * (s : ℂ))) :
    q₁ = Complex.I * (q₁.im : ℂ) ∧ q₂ = (q₂.re : ℂ) := by
  have hf_eq : ∀ z : ℂ, Complex.exp (q₂ * z ^ 2 - q₁ * z) =
      Complex.exp (starRingEnd ℂ q₂ * z ^ 2 + starRingEnd ℂ q₁ * z) :=
    entire_eq_of_eq_on_real (by fun_prop) (by fun_prop) hR
  set a : ℂ := -q₁ - starRingEnd ℂ q₁
  set b : ℂ := q₂ - starRingEnd ℂ q₂
  have hexp_one : ∀ z : ℂ, Complex.exp (b * z ^ 2 + a * z) = 1 := by
    intro z
    rw [show b * z ^ 2 + a * z =
      (q₂ * z ^ 2 - q₁ * z) - (starRingEnd ℂ q₂ * z ^ 2 + starRingEnd ℂ q₁ * z) by
        dsimp [a, b]; ring, Complex.exp_sub, hf_eq z, div_self (Complex.exp_ne_zero _)]
  have ha0 : a = 0 := by
    have hd1 : deriv (fun z : ℂ ↦ Complex.exp (b * z ^ 2 + a * z)) 0 = 0 := by
      have heq : (fun z : ℂ ↦ Complex.exp (b * z ^ 2 + a * z)) = fun _ ↦ (1 : ℂ) :=
        funext hexp_one
      rw [heq, deriv_const']
    have hhas : HasDerivAt (fun z : ℂ ↦ Complex.exp (b * z ^ 2 + a * z)) a 0 := by
      simpa using
        (((hasDerivAt_pow 2 (0 : ℂ)).const_mul b).add ((hasDerivAt_id (0 : ℂ)).const_mul a)).cexp
    rwa [hhas.deriv] at hd1
  have hb0 : b = 0 := by
    have hexp_b : ∀ z : ℂ, Complex.exp (b * z ^ 2) = 1 := by
      intro z
      simpa [ha0] using hexp_one z
    have hd1_fn : deriv (fun z : ℂ ↦ Complex.exp (b * z ^ 2)) =
        fun z : ℂ ↦ (2 * b * z) * Complex.exp (b * z ^ 2) := by
      ext z
      have hpoly : HasDerivAt (fun u : ℂ ↦ b * u ^ 2) (2 * b * z) z := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using (hasDerivAt_pow 2 z).const_mul b
      rw [hpoly.cexp.deriv, mul_comm]
    have hd2 : deriv (deriv (fun z : ℂ ↦ Complex.exp (b * z ^ 2))) 0 = 0 := by
      have heq0 : deriv (fun z : ℂ ↦ Complex.exp (b * z ^ 2)) = fun _ ↦ (0 : ℂ) := by
        rw [show (fun z : ℂ ↦ Complex.exp (b * z ^ 2)) = fun _ ↦ (1 : ℂ) from funext hexp_b]
        ext z
        exact deriv_const z (1 : ℂ)
      rw [heq0, deriv_const']
    have hhas2 : HasDerivAt (fun z : ℂ ↦ (2 * b * z) * Complex.exp (b * z ^ 2)) (2 * b) 0 := by
      have h1 : HasDerivAt (fun z : ℂ ↦ 2 * b * z) (2 * b) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (2 * b)
      have h2 : HasDerivAt (fun z : ℂ ↦ Complex.exp (b * z ^ 2)) 0 0 := by
        have hp : HasDerivAt (fun z : ℂ ↦ b * z ^ 2) 0 0 := by
          simpa using (hasDerivAt_pow 2 (0 : ℂ)).const_mul b
        simpa [Complex.exp_zero] using hp.cexp
      simpa using h1.fun_mul h2
    rw [hd1_fn, hhas2.deriv] at hd2
    exact (mul_eq_zero.mp hd2).resolve_left two_ne_zero
  refine ⟨?_, ?_⟩
  · have hre : q₁.re = 0 := by have := congrArg Complex.re ha0; simp [a] at this; linarith
    apply Complex.ext <;> simp [hre]
  · have him : q₂.im = 0 := by have := congrArg Complex.im hb0; simp [b] at this; linarith
    apply Complex.ext <;> simp [him]

private lemma charFun_apply_neg (μ : Measure ℝ) (s : ℝ) :
    charFun μ (-s) = starRingEnd ℂ (charFun μ s) := by
  simp only [charFun_apply_real, ← integral_conj]
  congr with x
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

private lemma charFun_eq_gaussian_of_entire_cexp_quadratic
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hquad : ∃ q₀ q₁ q₂ : ℂ, ∀ s : ℝ,
      charFun μ s = Complex.exp (q₀ + q₁ * (s : ℂ) + q₂ * (s : ℂ) ^ 2)) :
    ∃ (β σ : ℝ), 0 ≤ σ ∧ μ = gaussianRealParam β σ := by
  obtain ⟨q₀, q₁, q₂, hcf⟩ := hquad
  have h0 : Complex.exp q₀ = 1 := by
    have h := hcf 0
    rw [charFun_zero] at h
    have huniv1 : μ.real Set.univ = 1 := by simp [measureReal_def]
    rw [huniv1, Complex.ofReal_one] at h
    simpa using h.symm
  have hcf' : ∀ s : ℝ, charFun μ s = Complex.exp (q₂ * (s : ℂ) ^ 2 + q₁ * (s : ℂ)) := by
    intro s
    rw [hcf s, show q₀ + q₁ * (s : ℂ) + q₂ * (s : ℂ) ^ 2 =
      q₀ + (q₂ * (s : ℂ) ^ 2 + q₁ * (s : ℂ)) by ring, Complex.exp_add, h0, one_mul]
  obtain ⟨hq₁_eq, hq₂_eq⟩ := quadratic_cexp_hermitian_params (q₁ := q₁) (q₂ := q₂) fun s ↦ by
    have hsym := charFun_apply_neg μ s
    rw [hcf' (-s), hcf' s] at hsym
    have hl : Complex.exp (q₂ * ((-s : ℝ) : ℂ) ^ 2 + q₁ * ((-s : ℝ) : ℂ)) =
        Complex.exp (q₂ * (s : ℂ) ^ 2 - q₁ * (s : ℂ)) := by
      congr 1; push_cast; ring
    have hr : starRingEnd ℂ (Complex.exp (q₂ * (s : ℂ) ^ 2 + q₁ * (s : ℂ))) =
        Complex.exp (starRingEnd ℂ q₂ * (s : ℂ) ^ 2 + starRingEnd ℂ q₁ * (s : ℂ)) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_add, map_mul, map_pow, Complex.conj_ofReal]
    rw [← hl, ← hr, hsym]
  have hq₂_le : q₂.re ≤ 0 := by
    by_contra! hpos
    have hbd1 : ‖charFun μ 1‖ ≤ 1 := norm_charFun_le_one (μ := μ) (t := 1)
    rw [hcf' 1, hq₁_eq, hq₂_eq, Complex.norm_exp] at hbd1
    simp at hbd1
    linarith [Real.add_one_le_exp q₂.re]
  refine ⟨q₁.im, -q₂.re, neg_nonneg.mpr hq₂_le, Measure.ext_of_charFun (funext fun s ↦ ?_)⟩
  rw [hcf' s, charFun_gaussianRealParam q₁.im (neg_nonneg.mpr hq₂_le) s, hq₁_eq, hq₂_eq]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    one_mul, zero_mul, zero_add]
  push_cast
  congr 1
  ring

/-- **Cramér's Gaussian decomposition theorem on `ℝ`**: if `μ₁, μ₂` are probability measures on
`ℝ` whose convolution `μ₁ ∗ μ₂` is a Gaussian distribution `gaussianRealParam β σ` (`0 ≤ σ`), then
`μ₁` and `μ₂` are Gaussian distributions `gaussianRealParam β₁ σ₁` and `gaussianRealParam β₂ σ₂`
with `0 ≤ σ₁` and `0 ≤ σ₂`. -/
theorem cramer_gaussianRealParam
    {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {β σ : ℝ} (hσ : 0 ≤ σ) (hconv : μ₁ ∗ μ₂ = gaussianRealParam β σ) :
    ∃ (β₁ σ₁ β₂ σ₂ : ℝ), 0 ≤ σ₁ ∧ 0 ≤ σ₂ ∧
      μ₁ = gaussianRealParam β₁ σ₁ ∧ μ₂ = gaussianRealParam β₂ σ₂ := by
  have hint1 := fun y ↦ (integrable_exp_mul_of_conv_eq_gaussianRealParam hσ hconv y).1
  have hint2 := fun y ↦ (integrable_exp_mul_of_conv_eq_gaussianRealParam hσ hconv y).2
  obtain ⟨C₁, hC₁, hmgf1⟩ := exists_mgf_gaussian_upper_bound hσ hconv
  have hconv_symm : μ₂ ∗ μ₁ = gaussianRealParam β σ := by
    rw [Measure.conv_comm]
    exact hconv
  obtain ⟨C₂, hC₂, hmgf2⟩ := exists_mgf_gaussian_upper_bound hσ hconv_symm
  have hdiff1 : Differentiable ℂ (fourierLaplaceMeasure μ₁) :=
    differentiable_fourierLaplaceMeasure hint1
  have hdiff2 : Differentiable ℂ (fourierLaplaceMeasure μ₂) :=
    differentiable_fourierLaplaceMeasure hint2
  have ho1 : TauCeti.OrderLE (fourierLaplaceMeasure μ₁) 2 :=
    orderLE_fourierLaplaceMeasure_two hint1 hσ hC₁ hmgf1
  have ho2 : TauCeti.OrderLE (fourierLaplaceMeasure μ₂) 2 :=
    orderLE_fourierLaplaceMeasure_two hint2 hσ hC₂ hmgf2
  have hprod_C : ∀ z : ℂ, fourierLaplaceMeasure μ₁ z * fourierLaplaceMeasure μ₂ z =
      Complex.exp (-(σ : ℂ) * z ^ 2 + Complex.I * (β : ℂ) * z) :=
    entire_eq_of_eq_on_real (hdiff1.mul hdiff2) (by fun_prop) fun s ↦ by
      rw [fourierLaplaceMeasure_ofReal, fourierLaplaceMeasure_ofReal, ← charFun_conv, hconv,
        charFun_gaussianRealParam β hσ s]
  have hne1 : ∀ z : ℂ, fourierLaplaceMeasure μ₁ z ≠ 0 := by
    intro z hz
    have h := hprod_C z
    rw [hz, zero_mul] at h
    exact Complex.exp_ne_zero _ h.symm
  have hne2 : ∀ z : ℂ, fourierLaplaceMeasure μ₂ z ≠ 0 := by
    intro z hz
    have h := hprod_C z
    rw [hz, mul_zero] at h
    exact Complex.exp_ne_zero _ h.symm
  obtain ⟨q₁₀, q₁₁, q₁₂, hq1⟩ :=
    Complex.exists_eq_cexp_quadratic_of_orderLE_two_ne_zero hdiff1 ho1 hne1
  obtain ⟨q₂₀, q₂₁, q₂₂, hq2⟩ :=
    Complex.exists_eq_cexp_quadratic_of_orderLE_two_ne_zero hdiff2 ho2 hne2
  obtain ⟨β₁, σ₁, hσ₁, hμ₁⟩ := charFun_eq_gaussian_of_entire_cexp_quadratic
    ⟨q₁₀, q₁₁, q₁₂, fun s ↦ by rw [← fourierLaplaceMeasure_ofReal]; exact hq1 s⟩
  obtain ⟨β₂, σ₂, hσ₂, hμ₂⟩ := charFun_eq_gaussian_of_entire_cexp_quadratic
    ⟨q₂₀, q₂₁, q₂₂, fun s ↦ by rw [← fourierLaplaceMeasure_ofReal]; exact hq2 s⟩
  exact ⟨β₁, σ₁, β₂, σ₂, hσ₁, hσ₂, hμ₁, hμ₂⟩

/-! ### Entire Fourier–Laplace extension of `charFunRZ2 μ · 1` on `ℝ × ZMod 2` -/

/-- Entire Fourier–Laplace continuation of `s ↦ charFunRZ2 μ s 1` for a probability distribution `μ`
on `ℝ × ZMod 2` whose first-coordinate marginal is Gaussian (lines 382–395). -/
theorem exists_entire_charFunRZ2_one_orderLE_two
    {μ : Measure (ℝ × ZMod 2)}
    {β₀ σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (hmarg : μ.map Prod.fst = gaussianRealParam β₀ σ₀) :
    ∃ Φ : ℂ → ℂ, Differentiable ℂ Φ ∧ TauCeti.OrderLE Φ 2 ∧
      (∀ s : ℝ, Φ s = charFunRZ2 μ s 1) ∧
      (∀ z : ℂ, Φ (-starRingEnd ℂ z) = starRingEnd ℂ (Φ z)) := by
  let ν : Measure ℝ := μ.map Prod.fst
  have hint_nu : ∀ y : ℝ, Integrable (fun t : ℝ ↦ Real.exp (y * t)) ν := by
    intro y
    change Integrable (fun t : ℝ ↦ Real.exp (y * t)) (μ.map Prod.fst)
    rw [hmarg]
    exact integrable_exp_mul_gaussianRealParam β₀ hσ₀ y
  have hint_mu : ∀ y : ℝ, Integrable (fun x : ℝ × ZMod 2 ↦ Real.exp (y * x.1)) μ := by
    intro y
    exact (integrable_map_measure (by fun_prop) measurable_fst.aemeasurable).mp (hint_nu y)
  let Φ : ℂ → ℂ := fun z ↦
    ∫ x : ℝ × ZMod 2, Complex.exp (Complex.I * (x.1 : ℂ) * z) * z2Sign x.2 1 ∂μ
  have hnorm_term (z : ℂ) (x : ℝ × ZMod 2) :
      ‖Complex.exp (Complex.I * (x.1 : ℂ) * z) * z2Sign x.2 1‖ = Real.exp ((-z.im) * x.1) := by
    rw [norm_mul, norm_z2Sign, mul_one, norm_cexp_I_mul_ofReal]
  have hint_Φ (z : ℂ) :
      Integrable (fun x : ℝ × ZMod 2 ↦
        Complex.exp (Complex.I * (x.1 : ℂ) * z) * z2Sign x.2 1) μ := by
    refine (hint_mu (-z.im)).mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · refine AEStronglyMeasurable.mul (by fun_prop) ?_
      exact ((measurable_of_countable fun k : ZMod 2 ↦ z2Sign k 1).comp
        measurable_snd).aestronglyMeasurable
    · rw [hnorm_term]
  have hdiff : Differentiable ℂ Φ := by
    intro z₀
    let F : ℂ → ℝ × ZMod 2 → ℂ := fun z x ↦
      Complex.exp (Complex.I * (x.1 : ℂ) * z) * z2Sign x.2 1
    let F' : ℂ → ℝ × ZMod 2 → ℂ := fun z x ↦
      Complex.I * (x.1 : ℂ) * Complex.exp (Complex.I * (x.1 : ℂ) * z) * z2Sign x.2 1
    let bound : ℝ × ZMod 2 → ℝ := fun x ↦
      Real.exp ((1 + (-z₀.im + 1)) * x.1) + Real.exp ((1 + (-z₀.im - 1)) * x.1) +
        Real.exp ((-1 + (-z₀.im + 1)) * x.1) + Real.exp ((-1 + (-z₀.im - 1)) * x.1)
    have hbound_int : Integrable bound μ :=
      (((hint_mu _).add (hint_mu _)).add (hint_mu _)).add (hint_mu _)
    have hderiv : HasDerivAt Φ (∫ x, F' z₀ x ∂μ) z₀ := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
        (Eventually.of_forall fun z ↦ (hint_Φ z).1) (hint_Φ z₀)
        (AEStronglyMeasurable.mul (by fun_prop)
          ((measurable_of_countable fun k : ZMod 2 ↦ z2Sign k 1).comp
            measurable_snd).aestronglyMeasurable)
        (ae_of_all _ fun x z hz ↦ ?_) hbound_int
        (ae_of_all _ fun x ↦ ?_)).2
      · rw [Metric.mem_ball, Complex.dist_eq] at hz
        have him_abs : |z.im - z₀.im| ≤ 1 :=
          (Complex.abs_im_le_norm (z - z₀)).trans hz.le
        rw [abs_le] at him_abs
        have him_bound : Real.exp ((-z.im) * x.1) ≤
            Real.exp ((-z₀.im + 1) * x.1) + Real.exp ((-z₀.im - 1) * x.1) := by
          rcases le_total 0 x.1 with hx | hx
          · have hle : (-z.im) * x.1 ≤ (-z₀.im + 1) * x.1 :=
              mul_le_mul_of_nonneg_right (by linarith) hx
            linarith [Real.exp_le_exp.mpr hle, Real.exp_pos ((-z₀.im - 1) * x.1)]
          · have hle : (-z.im) * x.1 ≤ (-z₀.im - 1) * x.1 :=
              mul_le_mul_of_nonpos_right (by linarith) hx
            linarith [Real.exp_le_exp.mpr hle, Real.exp_pos ((-z₀.im + 1) * x.1)]
        have hx_bound : |x.1| ≤ Real.exp (1 * x.1) + Real.exp ((-1) * x.1) := by
          rw [one_mul, neg_one_mul]
          rcases le_total 0 x.1 with hx | hx
          · rw [abs_of_nonneg hx]
            linarith [Real.add_one_le_exp x.1, Real.exp_pos (-x.1)]
          · rw [abs_of_nonpos hx]
            linarith [Real.add_one_le_exp (-x.1), Real.exp_pos x.1]
        have hnorm : ‖F' z x‖ = |x.1| * Real.exp ((-z.im) * x.1) := by
          dsimp [F']
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, norm_cexp_I_mul_ofReal, norm_z2Sign, mul_one]
        rw [hnorm]
        calc |x.1| * Real.exp ((-z.im) * x.1)
            ≤ (Real.exp (1 * x.1) + Real.exp ((-1) * x.1)) *
                (Real.exp ((-z₀.im + 1) * x.1) + Real.exp ((-z₀.im - 1) * x.1)) :=
              mul_le_mul hx_bound him_bound (Real.exp_pos _).le (by positivity)
          _ = bound x := by
              dsimp [bound]
              simp only [add_mul, mul_add, Real.exp_add]
              ring
      · intro z _
        have hlin : HasDerivAt (fun w : ℂ ↦ Complex.I * (x.1 : ℂ) * w)
            (Complex.I * (x.1 : ℂ)) z := by
          simpa using (hasDerivAt_id z).const_mul (Complex.I * (x.1 : ℂ))
        simpa [F, F', mul_comm, mul_left_comm, mul_assoc] using hlin.cexp.mul_const (z2Sign x.2 1)
    exact hderiv.differentiableAt
  have ho : TauCeti.OrderLE Φ 2 := by
    refine orderLE_two_of_norm_le_cexp_quadratic hσ₀ (abs_nonneg β₀) fun z ↦ ?_
    have hmap_int : ∫ x : ℝ × ZMod 2, Real.exp ((-z.im) * x.1) ∂μ =
        Real.exp (σ₀ * (-z.im) ^ 2 + β₀ * (-z.im)) := by
      rw [← integral_map (φ := Prod.fst) (f := fun t : ℝ ↦ Real.exp ((-z.im) * t))
        measurable_fst.aemeasurable (by fun_prop), hmarg,
        integral_exp_mul_gaussianRealParam β₀ hσ₀ (-z.im)]
    calc ‖Φ z‖
        ≤ ∫ x : ℝ × ZMod 2,
            ‖Complex.exp (Complex.I * (x.1 : ℂ) * z) * z2Sign x.2 1‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ = ∫ x : ℝ × ZMod 2, Real.exp ((-z.im) * x.1) ∂μ := by simp_rw [hnorm_term]
      _ = Real.exp (σ₀ * (-z.im) ^ 2 + β₀ * (-z.im)) := hmap_int
      _ ≤ Real.exp (σ₀ * ‖z‖ ^ 2 + |β₀| * ‖z‖) := by
          refine Real.exp_le_exp.mpr ?_
          have him : |-z.im| ≤ ‖z‖ := by
            rw [abs_neg]
            exact Complex.abs_im_le_norm z
          have hsq : (-z.im) ^ 2 ≤ ‖z‖ ^ 2 := by
            rw [neg_sq]
            exact sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm z)
          have hlin : β₀ * (-z.im) ≤ |β₀| * ‖z‖ := by
            calc β₀ * (-z.im) ≤ |β₀ * (-z.im)| := le_abs_self _
              _ = |β₀| * |-z.im| := abs_mul _ _
              _ ≤ |β₀| * ‖z‖ := mul_le_mul_of_nonneg_left him (abs_nonneg _)
          nlinarith
  refine ⟨Φ, hdiff, ho, fun s ↦ ?_, fun z ↦ ?_⟩
  · dsimp [Φ]
    rw [charFunRZ2_def]
    congr with x
  · dsimp [Φ]
    rw [← integral_conj]
    congr with x
    have hsign : starRingEnd ℂ (z2Sign x.2 1) = z2Sign x.2 1 := by
      rcases zmod2_cases x.2 with hx2 | hx2 <;> simp [hx2]
    rw [map_mul, ← Complex.exp_conj, hsign]
    congr 2
    symm
    calc starRingEnd ℂ (Complex.I * (x.1 : ℂ) * z)
        = (starRingEnd ℂ Complex.I * starRingEnd ℂ (x.1 : ℂ)) * starRingEnd ℂ z := by
          rw [map_mul, map_mul]
      _ = (-Complex.I * (x.1 : ℂ)) * starRingEnd ℂ z := by
          rw [Complex.conj_I, Complex.conj_ofReal]
      _ = Complex.I * (x.1 : ℂ) * (-starRingEnd ℂ z) := by ring

/-- If a probability measure `μ` on `ℝ × ZMod 2` has `charFunRZ2 μ s 0 = exp (-σ s^2 + i β s)`
(`0 ≤ σ`) and its entire continuation `Φ` at `l = 1` is nowhere vanishing, then `charFunRZ2 μ`
has the parametric representation `thetaCharFun σ σ' β β' κ` with `0 ≤ σ'` and `κ ≠ 0`
(Equation `\eqref{14.05.3}`). -/
theorem eq_thetaCharFun_of_charFunRZ2_zero_eq_gaussian
    {μ : Measure (ℝ × ZMod 2)} [IsProbabilityMeasure μ]
    {β σ : ℝ} (_hσ : 0 ≤ σ)
    (h0 : ∀ s : ℝ, charFunRZ2 μ s 0 =
      Complex.exp (-(σ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (β : ℂ) * (s : ℂ)))
    {Φ : ℂ → ℂ} (hΦ_diff : Differentiable ℂ Φ) (hΦ_ord : TauCeti.OrderLE Φ 2)
    (hΦ_R : ∀ s : ℝ, Φ s = charFunRZ2 μ s 1)
    (hΦ_ne : ∀ z : ℂ, Φ z ≠ 0) :
    ∃ (σ' β' κ : ℝ), 0 ≤ σ' ∧ κ ≠ 0 ∧
      ∀ (s : ℝ) (l : ZMod 2), charFunRZ2 μ s l = thetaCharFun σ σ' β β' κ s l := by
  obtain ⟨q₀, q₁, q₂, hquad⟩ :=
    Complex.exists_eq_cexp_quadratic_of_orderLE_two_ne_zero hΦ_diff hΦ_ord hΦ_ne
  set κ₀ : ℂ := Complex.exp q₀
  have hκ₀_ne : κ₀ ≠ 0 := Complex.exp_ne_zero q₀
  have hκ₀_eq : κ₀ = Φ 0 := by
    have h := hquad 0
    simpa [κ₀] using h.symm
  have hΦ0 : Φ (0 : ℝ) = κ₀ := by simpa using hκ₀_eq.symm
  have hκ₀_im : κ₀.im = 0 := by
    have hsym := charFunRZ2_neg μ 0 1
    have hneg1 : -(1 : ZMod 2) = 1 := by decide
    rw [neg_zero, hneg1, ← hΦ_R 0, hΦ0] at hsym
    have him := congrArg Complex.im hsym
    simp at him
    linarith
  set κ : ℝ := κ₀.re
  have hκ_cast : (κ : ℂ) = κ₀ := Complex.ext rfl hκ₀_im.symm
  have hκ_ne : κ ≠ 0 := fun h ↦ hκ₀_ne (by rw [← hκ_cast, h, Complex.ofReal_zero])
  have hR_form : ∀ s : ℝ, charFunRZ2 μ s 1 =
      (κ : ℂ) * Complex.exp (q₂ * (s : ℂ) ^ 2 + q₁ * (s : ℂ)) := by
    intro s
    rw [← hΦ_R s, hquad s,
      show q₀ + q₁ * (s : ℂ) + q₂ * (s : ℂ) ^ 2 =
        q₀ + (q₂ * (s : ℂ) ^ 2 + q₁ * (s : ℂ)) by ring,
      Complex.exp_add, hκ_cast]
  obtain ⟨hq₁_eq, hq₂_eq⟩ := quadratic_cexp_hermitian_params (q₁ := q₁) (q₂ := q₂) fun s ↦ by
    have hsym := charFunRZ2_neg μ s 1
    have hneg1 : -(1 : ZMod 2) = 1 := by decide
    rw [hneg1, hR_form (-s), hR_form s] at hsym
    have hl : (κ : ℂ) * Complex.exp (q₂ * ((-s : ℝ) : ℂ) ^ 2 + q₁ * ((-s : ℝ) : ℂ)) =
        (κ : ℂ) * Complex.exp (q₂ * (s : ℂ) ^ 2 - q₁ * (s : ℂ)) := by
      congr 2; push_cast; ring
    have hr : starRingEnd ℂ ((κ : ℂ) * Complex.exp (q₂ * (s : ℂ) ^ 2 + q₁ * (s : ℂ))) =
        (κ : ℂ) * Complex.exp (starRingEnd ℂ q₂ * (s : ℂ) ^ 2 + starRingEnd ℂ q₁ * (s : ℂ)) := by
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      simp only [map_add, map_mul, map_pow, Complex.conj_ofReal]
    rw [hl, hr] at hsym
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hκ_ne) hsym
  have hq₂_le : q₂.re ≤ 0 := by
    by_contra! hpos
    have hκ_pos : 0 < |κ| := abs_pos.mpr hκ_ne
    set s : ℝ := Real.sqrt (max 1 ((Real.log (2 / |κ|)) / q₂.re))
    have hs_sq : max 1 ((Real.log (2 / |κ|)) / q₂.re) ≤ s ^ 2 := by
      dsimp [s]
      rw [Real.sq_sqrt (by positivity)]
    have hlog_le : Real.log (2 / |κ|) ≤ q₂.re * s ^ 2 := by
      have h1 : (Real.log (2 / |κ|)) / q₂.re ≤ s ^ 2 := (le_max_right _ _).trans hs_sq
      exact mul_comm (s ^ 2) q₂.re ▸ (div_le_iff₀ hpos).mp h1
    have hbd := norm_charFunRZ2_le_one μ s 1
    rw [hR_form s, hq₁_eq, hq₂_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp] at hbd
    have hre_s : (((q₂.re : ℂ) * (s : ℂ) ^ 2 + Complex.I * (q₁.im : ℂ) * (s : ℂ))).re =
        q₂.re * s ^ 2 := by
      simp [← Complex.ofReal_pow]
    rw [hre_s] at hbd
    have hexp_ge : 2 / |κ| ≤ Real.exp (q₂.re * s ^ 2) := by
      calc 2 / |κ| = Real.exp (Real.log (2 / |κ|)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (q₂.re * s ^ 2) := Real.exp_le_exp.mpr hlog_le
    have hbig : 2 ≤ |κ| * Real.exp (q₂.re * s ^ 2) := by
      calc (2 : ℝ) = |κ| * (2 / |κ|) := (mul_div_cancel₀ _ hκ_pos.ne').symm
        _ ≤ |κ| * Real.exp (q₂.re * s ^ 2) := mul_le_mul_of_nonneg_left hexp_ge hκ_pos.le
    linarith
  refine ⟨-q₂.re, q₁.im, κ, neg_nonneg.mpr hq₂_le, hκ_ne, fun s l ↦ ?_⟩
  rcases zmod2_cases l with rfl | rfl
  · rw [h0 s, thetaCharFun_zero]
  · rw [hR_form s, thetaCharFun_one, hq₁_eq, hq₂_eq]
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, one_mul, zero_mul, zero_add]
    push_cast
    congr 2
    ring

end Papers.arxiv_2312_08637
