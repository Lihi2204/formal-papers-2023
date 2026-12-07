module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trinh Tuan, "Boundedness in $L_p$ spaces
   for the Hartley-Fourier convolutions operator and their applications", arXiv:2306.12378,
   https://arxiv.org/abs/2306.12378, DOI: https://doi.org/10.1007/s10958-023-06422-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Order.Compact
import PaperLib.Analysis.Fourier.PaleyWienerConvex
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.Analysis.Fourier.Inversion
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Hartley and Fourier Transforms, Generalized Convolutions, and Factorization

This module formalizes Section 2 (Preliminaries, excluding the Wiener-Lévy resolvent lemma which
is proved in `IntegralEquations.lean`) and the weighted $L_p$ and exponentially weighted $L_1$
carriers (Section 2 and Definition 4 in Section 4.1) of Trinh Tuan, *"Boundedness in $L_p$ spaces
for the Hartley-Fourier convolutions operator and their applications"*, `arXiv:2306.12378v3`
(`edited_Boundedness_Lp_for_Hartley_Fourier_convolutions.tex`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_12378

open MeasureTheory Filter Set
open scoped FourierTransform Topology Convolution ContDiff

/-! ### 1. The Hartley Kernel `cas` and `HartleyKind` -/

/-- The Hartley kernel $\mathrm{Cas}(t) = \cos t + \sin t$. -/
noncomputable def cas (t : ℝ) : ℝ := Real.cos t + Real.sin t
/-- Unapplied unfolding equation for `cas`. -/
theorem cas_def : cas = fun t ↦ Real.cos t + Real.sin t := by rfl
/-- Pointwise evaluation of `cas`. -/
@[simp, grind =] theorem cas_apply (t : ℝ) : cas t = Real.cos t + Real.sin t := by rfl
/-- At the origin, $\mathrm{Cas}(0) = 1$. -/
theorem cas_zero : cas 0 = 1 := by simp
/-- The Hartley kernel `cas` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_cas : Continuous cas := by rw [cas_def]; fun_prop

/-- The derivative of `cas` at `t` equals `cas (-t)`. -/
theorem hasDerivAt_cas (t : ℝ) : HasDerivAt cas (cas (-t)) t := by
  have h : HasDerivAt (fun x ↦ Real.cos x + Real.sin x) (-Real.sin t + Real.cos t) t :=
    (Real.hasDerivAt_cos t).add (Real.hasDerivAt_sin t)
  rwa [← cas_def, show -Real.sin t + Real.cos t = cas (-t) by
    simp [cas_apply, Real.cos_neg, Real.sin_neg, add_comm]] at h

/-- Pointwise bound $|\mathrm{Cas}(t)| \le \sqrt{2}$. -/
theorem abs_cas_le_sqrt_two (t : ℝ) : |cas t| ≤ √2 := by
  have h1 : cas t ^ 2 + (Real.cos t - Real.sin t) ^ 2 = 2 := by
    calc cas t ^ 2 + (Real.cos t - Real.sin t) ^ 2
      _ = 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by simp only [cas_apply]; ring
      _ = 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hsq : cas t ^ 2 ≤ √2 ^ 2 := by
    rw [Real.sq_sqrt zero_le_two]; linarith [sq_nonneg (Real.cos t - Real.sin t)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg 2))

/-- Complex norm bound $\|\mathrm{Cas}(t)\| \le \sqrt{2}$. -/
theorem norm_ofReal_cas_le_sqrt_two (t : ℝ) : ‖(cas t : ℂ)‖ ≤ √2 := by
  rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_cas_le_sqrt_two t

private theorem exp_neg_I_mul_ofReal (t : ℝ) :
    Complex.exp (-Complex.I * t) = Real.cos t - Complex.I * Real.sin t := by
  rw [show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg]; ring

private theorem exp_I_mul_ofReal (t : ℝ) :
    Complex.exp (Complex.I * t) = Real.cos t + Complex.I * Real.sin t := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

/-- Expressing $e^{-it}$ as a linear combination of $\mathrm{Cas}(t)$ and $\mathrm{Cas}(-t)$. -/
theorem exp_neg_I_mul_eq_cas (t : ℝ) : Complex.exp (-Complex.I * t) =
    ((1 - Complex.I) / 2) * (cas t : ℂ) + ((1 + Complex.I) / 2) * (cas (-t) : ℂ) := by
  rw [exp_neg_I_mul_ofReal]; simp only [cas_apply, Real.cos_neg, Real.sin_neg]; push_cast; ring

/-- Expressing $\mathrm{Cas}(s t)$ via $e^{-it}$ and $e^{it}$ when $s^2 = 1$. -/
theorem cas_mul_eq_exp_of_sq_eq_one {s : ℝ} (hs : s ^ 2 = 1) (t : ℝ) :
    ((1 + (s : ℂ) * Complex.I) / 2) * Complex.exp (-Complex.I * t) +
      ((1 - (s : ℂ) * Complex.I) / 2) * Complex.exp (Complex.I * t) = (cas (s * t) : ℂ) := by
  rw [exp_neg_I_mul_ofReal, exp_I_mul_ofReal]
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
    simp only [one_mul, neg_one_mul, cas_apply, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_add] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- Trigonometric factorization identity underlying the Hartley–Fourier convolution. -/
theorem cas_hartleyFourier_factorization (u v : ℝ) :
    (cas (u - v) : ℂ) + cas (u + v) + Complex.I * cas (-u - v) - Complex.I * cas (-u + v) =
      2 * (cas u : ℂ) * Complex.exp (-Complex.I * v) := by
  rw [exp_neg_I_mul_ofReal, show -u - v = -(u + v) by ring, show -u + v = -(u - v) by ring]
  simp only [cas_apply, Real.cos_neg, Real.sin_neg, Real.cos_sub, Real.cos_add, Real.sin_sub,
    Real.sin_add]; push_cast; ring

/-- Four-term trigonometric factorization identity for `cas`. -/
theorem cas_add_sub_factorization (a b : ℝ) :
    cas (a - b) + cas (a + b) + cas (b - a) - cas (-b - a) = 2 * cas a * cas b := by
  rw [show b - a = -(a - b) by ring, show -b - a = -(a + b) by ring]
  simp only [cas_apply, Real.cos_neg, Real.sin_neg, Real.cos_sub, Real.cos_add, Real.sin_sub,
    Real.sin_add]; ring

/-- Scaled four-term trigonometric factorization identity underlying the Hartley convolution. -/
theorem cas_mul_factorization (s u v : ℝ) :
    cas (s * (u - v)) + cas (s * (u + v)) + cas (s * (v - u)) - cas (s * (-v - u)) =
      2 * cas (s * u) * cas (s * v) := by
  rw [show s * (u - v) = s * u - s * v by ring, show s * (u + v) = s * u + s * v by ring,
    show s * (v - u) = s * v - s * u by ring, show s * (-v - u) = -(s * v) - s * u by ring,
    cas_add_sub_factorization]

/-- Tag selecting between the two Hartley transforms $H_1$ (`+`) and $H_2$ (`-`). -/
inductive HartleyKind : Type | H1 | H2 deriving DecidableEq, Repr
/-- Sign $+1$ for `H1` and $-1$ for `H2`. -/
def HartleyKind.sign : HartleyKind → ℝ | .H1 => 1 | .H2 => -1
/-- Unapplied unfolding equation for `HartleyKind.sign`. -/
theorem HartleyKind.sign_def :
    HartleyKind.sign = fun k ↦ match k with | .H1 => 1 | .H2 => -1 := by rfl
/-- `H1` carries sign `1`. -/
@[simp, grind =] theorem HartleyKind.sign_H1 : HartleyKind.H1.sign = 1 := by rfl
/-- `H2` carries sign `-1`. -/
@[simp, grind =] theorem HartleyKind.sign_H2 : HartleyKind.H2.sign = -1 := by rfl
/-- For either Hartley transform kind, `k.sign ^ 2 = 1`. -/
@[simp] theorem HartleyKind.sign_sq (k : HartleyKind) : k.sign ^ 2 = 1 := by cases k <;> norm_num
/-- For either Hartley transform kind, `k.sign ≠ 0`. -/
theorem HartleyKind.sign_ne_zero (k : HartleyKind) : k.sign ≠ 0 := by cases k <;> norm_num

/-! ### 2. Normalized Fourier Transform and Fourier Convolution -/

/-- The $(2\pi)^{-1/2}$-normalized Fourier integral transform. -/
noncomputable def fourierTransform (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  (1 / √(2 * Real.pi)) * ∫ x : ℝ, Complex.exp (-Complex.I * x * y) * f x
/-- Unapplied unfolding equation for `fourierTransform`. -/
theorem fourierTransform_def (f : ℝ → ℂ) : fourierTransform f =
    fun (y : ℝ) ↦ (1 / √(2 * Real.pi)) * ∫ x : ℝ, Complex.exp (-Complex.I * x * y) * f x := by rfl
/-- Pointwise evaluation of `fourierTransform`. -/
@[simp, grind =] theorem fourierTransform_apply (f : ℝ → ℂ) (y : ℝ) : fourierTransform f y =
    (1 / √(2 * Real.pi)) * ∫ x : ℝ, Complex.exp (-Complex.I * x * y) * f x := by rfl

/-- Bridge expressing `fourierTransform` in terms of Mathlib's Fourier integral `𝓕`. -/
theorem fourierTransform_eq_fourier (f : ℝ → ℂ) (y : ℝ) :
    fourierTransform f y = (1 / √(2 * Real.pi)) * 𝓕 f (y / (2 * Real.pi)) := by
  rw [fourierTransform_apply, Real.fourier_real_eq_integral_exp_smul]; congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul]; congr 2
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [show -2 * Real.pi * x * (y / (2 * Real.pi)) = -(x * y) by field_simp]; push_cast; ring

/-- Bridge expressing Mathlib's `𝓕` in terms of `fourierTransform`. -/
theorem fourier_eq_fourierTransform (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 f ξ = √(2 * Real.pi) * fourierTransform f (2 * Real.pi * ξ) := by
  rw [fourierTransform_eq_fourier]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hsqrt : (√(2 * Real.pi) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [mul_div_cancel_left₀ ξ hpi]; field_simp

private theorem integrable_exp_I_mul {f : ℝ → ℂ} (hf : Integrable f) (c : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (c * x : ℝ)) * f x) volume := by
  refine hf.norm.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
  · have hc : Continuous (fun x : ℝ ↦ Complex.exp (Complex.I * (c * x : ℝ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))
    exact hc.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]

/-- The Fourier transform of `0` vanishes identically. -/
theorem fourierTransform_zero (y : ℝ) : fourierTransform 0 y = 0 := by
  simp [fourierTransform_apply]

/-- Almost-everywhere congruence of `fourierTransform`. -/
theorem fourierTransform_congr_ae {f g : ℝ → ℂ} (h : f =ᵐ[volume] g) (y : ℝ) :
    fourierTransform f y = fourierTransform g y := by
  rw [fourierTransform_eq_fourier, fourierTransform_eq_fourier, Real.fourier_congr_ae h]

/-- Linearity of `fourierTransform` under addition of integrable functions. -/
theorem fourierTransform_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (y : ℝ) :
    fourierTransform (f + g) y = fourierTransform f y + fourierTransform g y := by
  have hint : ∀ {h : ℝ → ℂ}, Integrable h →
      Integrable (fun x : ℝ ↦ Complex.exp (-Complex.I * x * y) * h x) := fun hh ↦
    (integrable_exp_I_mul hh (-y)).congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp only; congr 2; push_cast; ring)
  have hadd := integral_add (hint hf) (hint hg)
  rw [fourierTransform_apply, fourierTransform_apply, fourierTransform_apply, ← mul_add, ← hadd]
  exact congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_add _ _ _))

/-- Linearity of `fourierTransform` under negation. -/
theorem fourierTransform_neg (f : ℝ → ℂ) (y : ℝ) :
    fourierTransform (-f) y = -fourierTransform f y := by
  simp only [fourierTransform_apply, Pi.neg_apply, mul_neg, integral_neg]

/-- Linearity of `fourierTransform` under subtraction of integrable functions. -/
theorem fourierTransform_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (y : ℝ) :
    fourierTransform (f - g) y = fourierTransform f y - fourierTransform g y := by
  rw [sub_eq_add_neg, fourierTransform_add hf hg.neg, fourierTransform_neg, sub_eq_add_neg]

/-- Scalar multiplication commutes with `fourierTransform`. -/
theorem fourierTransform_smul (c : ℂ) (f : ℝ → ℂ) (y : ℝ) :
    fourierTransform (c • f) y = c * fourierTransform f y := by
  simp only [fourierTransform_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (fun x : ℝ ↦ Complex.exp (-Complex.I * x * y) * (c * f x)) =
      fun x : ℝ ↦ c * (Complex.exp (-Complex.I * x * y) * f x) by ext x; ring,
    integral_const_mul]; ring

/-- Pointwise constant multiplication commutes with `fourierTransform`. -/
theorem fourierTransform_const_mul (c : ℂ) (f : ℝ → ℂ) (y : ℝ) :
    fourierTransform (fun x ↦ c * f x) y = c * fourierTransform f y := fourierTransform_smul c f y

/-- For an integrable function, `fourierTransform f` is continuous on `ℝ`. -/
theorem continuous_fourierTransform {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (fourierTransform f) := by
  have hcont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  rw [show fourierTransform f = fun y ↦ (1 / √(2 * Real.pi) : ℂ) * 𝓕 f (y / (2 * Real.pi)) from
    funext (fourierTransform_eq_fourier f)]
  exact continuous_const.mul (hcont.comp (continuous_id.div_const _))

private theorem norm_inv_sqrt_two_pi : ‖(1 / √(2 * Real.pi) : ℂ)‖ = 1 / √(2 * Real.pi) := by
  rw [one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), one_div]

/-- Uniform $L^1$ bound on `fourierTransform`. -/
theorem norm_fourierTransform_le (f : ℝ → ℂ) (y : ℝ) :
    ‖fourierTransform f y‖ ≤ (1 / √(2 * Real.pi)) * ∫ x : ℝ, ‖f x‖ := by
  rw [fourierTransform_eq_fourier, norm_mul, norm_inv_sqrt_two_pi]
  exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm f _) (by positivity)

/-- Riemann–Lebesgue lemma for `fourierTransform`. -/
theorem tendsto_fourierTransform_cocompact (f : ℝ → ℂ) :
    Tendsto (fourierTransform f) (cocompact ℝ) (𝓝 0) := by
  have hscale : Tendsto (fun y : ℝ ↦ y / (2 * Real.pi)) (cocompact ℝ) (cocompact ℝ) := by
    simpa only [div_eq_mul_inv] using
      Filter.tendsto_cocompact_mul_right₀ (inv_ne_zero (by positivity : (2 * Real.pi) ≠ 0))
  have h0 := ((Real.zero_at_infty_fourier f).comp hscale).const_mul (1 / √(2 * Real.pi) : ℂ)
  rw [mul_zero] at h0; exact h0.congr fun y ↦ (fourierTransform_eq_fourier f y).symm

/-- Uniqueness of `fourierTransform` on $L^1(\mathbb{R})$ under almost-everywhere vanishing. -/
theorem ae_eq_zero_of_fourierTransform_ae_eq_zero {f : ℝ → ℂ} (hf : Integrable f)
    (h : fourierTransform f =ᵐ[volume] 0) : f =ᵐ[volume] 0 := by
  have hzero := ((continuous_fourierTransform hf).ae_eq_iff_eq volume continuous_zero).mp h
  refine hf.ae_eq_zero_of_fourier_ae_eq_zero (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [fourier_eq_fourierTransform, congr_fun hzero, Pi.zero_apply, Pi.zero_apply, mul_zero]

/-- Uniqueness of `fourierTransform` on $L^1(\mathbb{R})$ under pointwise vanishing. -/
theorem ae_eq_zero_of_fourierTransform_eq_zero {f : ℝ → ℂ} (hf : Integrable f)
    (h : ∀ y, fourierTransform f y = 0) : f =ᵐ[volume] 0 :=
  ae_eq_zero_of_fourierTransform_ae_eq_zero hf (Filter.Eventually.of_forall h)

/-- Pointwise uniqueness of `fourierTransform` for continuous integrable functions. -/
theorem eq_zero_of_continuous_of_fourierTransform_eq_zero {f : ℝ → ℂ} (hc : Continuous f)
    (hf : Integrable f) (h : ∀ y, fourierTransform f y = 0) : f = 0 :=
  (hc.ae_eq_iff_eq volume continuous_zero).mp (ae_eq_zero_of_fourierTransform_eq_zero hf h)

/-- The $(2\pi)^{-1/2}$-normalized Fourier convolution. -/
noncomputable def fourierConv (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / √(2 * Real.pi)) * ∫ y : ℝ, f y * g (x - y)
/-- Unapplied unfolding equation for `fourierConv`. -/
theorem fourierConv_def (f g : ℝ → ℂ) :
    fourierConv f g = fun x ↦ (1 / √(2 * Real.pi)) * ∫ y : ℝ, f y * g (x - y) := by rfl
/-- Pointwise evaluation of `fourierConv`. -/
@[simp, grind =] theorem fourierConv_apply (f g : ℝ → ℂ) (x : ℝ) :
    fourierConv f g x = (1 / √(2 * Real.pi)) * ∫ y : ℝ, f y * g (x - y) := by rfl

private theorem fourierConv_eq_convolution (f g : ℝ → ℂ) :
    fourierConv f g = (1 / √(2 * Real.pi) : ℂ) • (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) := by
  ext x; rfl

/-- For $f, g \in L^1(\mathbb{R})$, `fourierConv f g` is integrable on $\mathbb{R}$. -/
theorem integrable_fourierConv {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fourierConv f g) volume := by
  rw [fourierConv_eq_convolution]
  exact (hf.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hg).smul _

/-- Spectral factorization $F(f \underset{F}{*} g)(y) = (Ff)(y)\,(Fg)(y)$ on $L^1(\mathbb{R})$. -/
theorem fourierTransform_fourierConv {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (y : ℝ) :
    fourierTransform (fourierConv f g) y = fourierTransform f y * fourierTransform g y := by
  rw [fourierConv_eq_convolution, fourierTransform_smul, fourierTransform_eq_fourier,
    Real.fourier_mul_convolution_eq hf hg, fourierTransform_eq_fourier,
    fourierTransform_eq_fourier]
  ring

/-! ### 3. The Hartley Transforms $H_1$ and $H_2$ -/

/-- The $(2\pi)^{-1/2}$-normalized Hartley transform. -/
noncomputable def hartleyTransform (k : HartleyKind) (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  (1 / √(2 * Real.pi)) * ∫ x : ℝ, f x * (cas (k.sign * x * y) : ℂ)
/-- Unapplied unfolding equation for `hartleyTransform`. -/
theorem hartleyTransform_def (k : HartleyKind) (f : ℝ → ℂ) : hartleyTransform k f =
    fun y ↦ (1 / √(2 * Real.pi)) * ∫ x : ℝ, f x * (cas (k.sign * x * y) : ℂ) := by rfl
/-- Pointwise evaluation of `hartleyTransform`. -/
@[simp, grind =] theorem hartleyTransform_apply (k : HartleyKind) (f : ℝ → ℂ) (y : ℝ) :
    hartleyTransform k f y =
      (1 / √(2 * Real.pi)) * ∫ x : ℝ, f x * (cas (k.sign * x * y) : ℂ) := by rfl
/-- Shorthand for the first Hartley transform $H_1$ (kernel $\mathrm{Cas}(xy)$). -/
noncomputable abbrev hartley1 : (ℝ → ℂ) → ℝ → ℂ := hartleyTransform .H1
/-- Shorthand for the second Hartley transform $H_2$ (kernel $\mathrm{Cas}(-xy)$). -/
noncomputable abbrev hartley2 : (ℝ → ℂ) → ℝ → ℂ := hartleyTransform .H2

private theorem integrable_mul_cas_affine {h : ℝ → ℂ} (hh : Integrable h) (p q : ℝ) :
    Integrable (fun u : ℝ ↦ h u * (cas (p * u + q) : ℂ)) volume := by
  refine (hh.norm.mul_const √2).mono ?_ (Filter.Eventually.of_forall fun u ↦ ?_)
  · exact hh.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp (continuous_cas.comp (by fun_prop))).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg 2))]
    exact mul_le_mul_of_nonneg_left (norm_ofReal_cas_le_sqrt_two _) (norm_nonneg _)

/-- Integrability of the Hartley integrand for an integrable function $f$. -/
theorem integrable_mul_cas (k : HartleyKind) {f : ℝ → ℂ} (hf : Integrable f) (y : ℝ) :
    Integrable (fun x : ℝ ↦ f x * (cas (k.sign * x * y) : ℂ)) volume :=
  (integrable_mul_cas_affine hf (k.sign * y) 0).congr (Filter.Eventually.of_forall fun x ↦
    congrArg (fun t ↦ f x * (cas t : ℂ)) (by ring))

/-- The Hartley transform of `0` vanishes identically. -/
theorem hartleyTransform_zero (k : HartleyKind) (y : ℝ) : hartleyTransform k 0 y = 0 := by
  simp [hartleyTransform_apply]

/-- Almost-everywhere congruence of `hartleyTransform`. -/
theorem hartleyTransform_congr_ae (k : HartleyKind) {f g : ℝ → ℂ} (h : f =ᵐ[volume] g) (y : ℝ) :
    hartleyTransform k f y = hartleyTransform k g y := by
  rw [hartleyTransform_apply, hartleyTransform_apply]
  exact congrArg _ (integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx]))

/-- Linearity of `hartleyTransform` under addition of integrable functions. -/
theorem hartleyTransform_add (k : HartleyKind) {f g : ℝ → ℂ} (hf : Integrable f)
    (hg : Integrable g) (y : ℝ) :
    hartleyTransform k (f + g) y = hartleyTransform k f y + hartleyTransform k g y := by
  have hadd := integral_add (integrable_mul_cas k hf y) (integrable_mul_cas k hg y)
  rw [hartleyTransform_apply, hartleyTransform_apply, hartleyTransform_apply, ← mul_add, ← hadd]
  exact congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ add_mul _ _ _))

/-- Linearity of `hartleyTransform` under negation. -/
theorem hartleyTransform_neg (k : HartleyKind) (f : ℝ → ℂ) (y : ℝ) :
    hartleyTransform k (-f) y = -hartleyTransform k f y := by
  simp only [hartleyTransform_apply, Pi.neg_apply, neg_mul, integral_neg, mul_neg]

/-- Linearity of `hartleyTransform` under subtraction of integrable functions. -/
theorem hartleyTransform_sub (k : HartleyKind) {f g : ℝ → ℂ} (hf : Integrable f)
    (hg : Integrable g) (y : ℝ) :
    hartleyTransform k (f - g) y = hartleyTransform k f y - hartleyTransform k g y := by
  rw [sub_eq_add_neg, hartleyTransform_add k hf hg.neg, hartleyTransform_neg, sub_eq_add_neg]

/-- Scalar multiplication commutes with `hartleyTransform`. -/
theorem hartleyTransform_smul (k : HartleyKind) (c : ℂ) (f : ℝ → ℂ) (y : ℝ) :
    hartleyTransform k (c • f) y = c * hartleyTransform k f y := by
  simp only [hartleyTransform_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_const_mul]; ring

/-- Pointwise constant multiplication commutes with `hartleyTransform`. -/
theorem hartleyTransform_const_mul (k : HartleyKind) (c : ℂ) (f : ℝ → ℂ) (y : ℝ) :
    hartleyTransform k (fun x ↦ c * f x) y = c * hartleyTransform k f y :=
  hartleyTransform_smul k c f y

/-- Expressing $H_k f$ via `fourierTransform` on a reflection combination. -/
theorem hartleyTransform_eq_fourierTransform (k : HartleyKind) {f : ℝ → ℂ} (hf : Integrable f)
    (y : ℝ) : hartleyTransform k f y = fourierTransform
      (fun x ↦ ((1 + (k.sign : ℂ) * Complex.I) / 2) * f x +
        ((1 - (k.sign : ℂ) * Complex.I) / 2) * f (-x)) y := by
  let c₁ : ℂ := (1 + (k.sign : ℂ) * Complex.I) / 2
  let c₂ : ℂ := (1 - (k.sign : ℂ) * Complex.I) / 2
  have h1 : Integrable (fun x : ℝ ↦ Complex.exp (-Complex.I * x * y) * (c₁ * f x)) :=
    (integrable_exp_I_mul (hf.const_mul c₁) (-y)).congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp only; congr 2; push_cast; ring)
  have h2 : Integrable (fun x : ℝ ↦ Complex.exp (-Complex.I * x * y) * (c₂ * f (-x))) :=
    (integrable_exp_I_mul (hf.comp_neg.const_mul c₂) (-y)).congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp only; congr 2; push_cast; ring)
  have h1' := integrable_exp_I_mul (hf.const_mul c₂) y
  rw [fourierTransform_apply, hartleyTransform_apply]; congr 1
  have hsplit : (∫ x : ℝ, Complex.exp (-Complex.I * x * y) * (c₁ * f x + c₂ * f (-x))) =
      (∫ x : ℝ, Complex.exp (-Complex.I * x * y) * (c₁ * f x)) +
      (∫ x : ℝ, Complex.exp (-Complex.I * x * y) * (c₂ * f (-x))) := by
    simpa only [mul_add] using integral_add h1 h2
  have hneg : (∫ x : ℝ, Complex.exp (-Complex.I * x * y) * (c₂ * f (-x))) =
      ∫ x : ℝ, Complex.exp (Complex.I * (y * x : ℝ)) * (c₂ * f x) := by
    rw [← integral_neg_eq_self
      (fun x : ℝ ↦ Complex.exp (-Complex.I * x * y) * (c₂ * f (-x))) volume]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; simp only [neg_neg]; congr 1; push_cast; ring_nf)
  rw [hsplit, hneg, ← integral_add h1 h1']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [c₁, c₂]
  have hcas := cas_mul_eq_exp_of_sq_eq_one k.sign_sq (x * y)
  rw [show -Complex.I * (x : ℂ) * (y : ℂ) = -Complex.I * ((x * y : ℝ) : ℂ) by push_cast; ring,
    show (y * x : ℝ) = x * y by ring, show k.sign * x * y = k.sign * (x * y) by ring, ← hcas]
  ring

/-- Expressing `fourierTransform f` via $H_k$ on a reflection combination. -/
theorem fourierTransform_eq_hartleyTransform (k : HartleyKind) {f : ℝ → ℂ} (hf : Integrable f)
    (y : ℝ) : fourierTransform f y = hartleyTransform k
      (fun x ↦ ((1 - Complex.I) / 2) * f (k.sign * x) +
        ((1 + Complex.I) / 2) * f (-k.sign * x)) y := by
  have hf1 : Integrable (fun x ↦ f (k.sign * x)) := by cases k <;> simp [hf, hf.comp_neg]
  have hf2 : Integrable (fun x ↦ f (-k.sign * x)) := by cases k <;> simp [hf, hf.comp_neg]
  have hg : Integrable (fun x ↦ ((1 - Complex.I) / 2) * f (k.sign * x) +
      ((1 + Complex.I) / 2) * f (-k.sign * x)) := (hf1.const_mul _).add (hf2.const_mul _)
  rw [hartleyTransform_eq_fourierTransform k hg y]
  congr 1; ext x; cases k <;>
    simp only [HartleyKind.sign_H1, HartleyKind.sign_H2, Complex.ofReal_one, Complex.ofReal_neg,
      one_mul, neg_one_mul, neg_neg] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- On even integrable functions, `hartleyTransform k f` coincides with `fourierTransform f`. -/
theorem hartleyTransform_of_even (k : HartleyKind) {f : ℝ → ℂ} (hf : Integrable f)
    (heven : ∀ x, f (-x) = f x) (y : ℝ) : hartleyTransform k f y = fourierTransform f y := by
  rw [hartleyTransform_eq_fourierTransform k hf y]; congr 1; ext x; rw [heven x]; ring

/-- For an integrable function, `hartleyTransform k f` is continuous on `ℝ`. -/
theorem continuous_hartleyTransform (k : HartleyKind) {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (hartleyTransform k f) := by
  rw [show hartleyTransform k f = fourierTransform
      (fun x ↦ ((1 + (k.sign : ℂ) * Complex.I) / 2) * f x +
        ((1 - (k.sign : ℂ) * Complex.I) / 2) * f (-x)) from
    funext (hartleyTransform_eq_fourierTransform k hf)]
  exact continuous_fourierTransform ((hf.const_mul _).add (hf.comp_neg.const_mul _))

/-- Uniform $L^1$ bound $\|H_k f(y)\| \le \pi^{-1/2} \int_{\mathbb{R}} \|f(x)\|\,dx$. -/
theorem norm_hartleyTransform_le (k : HartleyKind) {f : ℝ → ℂ} (hf : Integrable f) (y : ℝ) :
    ‖hartleyTransform k f y‖ ≤ (1 / √Real.pi) * ∫ x : ℝ, ‖f x‖ := by
  rw [hartleyTransform_apply, norm_mul, norm_inv_sqrt_two_pi]
  have hint_le : ‖∫ x : ℝ, f x * (cas (k.sign * x * y) : ℂ)‖ ≤ √2 * ∫ x : ℝ, ‖f x‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono (integrable_mul_cas k hf y).norm (hf.norm.const_mul √2) fun x ↦ ?_
    dsimp only; rw [norm_mul, mul_comm √2]
    exact mul_le_mul_of_nonneg_left (norm_ofReal_cas_le_sqrt_two _) (norm_nonneg _)
  calc (1 / √(2 * Real.pi)) * ‖∫ x : ℝ, f x * (cas (k.sign * x * y) : ℂ)‖
    _ ≤ (1 / √(2 * Real.pi)) * (√2 * ∫ x : ℝ, ‖f x‖) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (1 / √Real.pi) * ∫ x : ℝ, ‖f x‖ := by
        rw [Real.sqrt_mul zero_le_two]
        have hsqrt2 : (√2 : ℝ) ≠ 0 := by positivity
        field_simp

/-- Riemann–Lebesgue lemma for `hartleyTransform` on $L^1(\mathbb{R})$. -/
theorem tendsto_hartleyTransform_cocompact (k : HartleyKind) {f : ℝ → ℂ} (hf : Integrable f) :
    Tendsto (hartleyTransform k f) (cocompact ℝ) (𝓝 0) :=
  (tendsto_fourierTransform_cocompact _).congr fun y ↦
    (hartleyTransform_eq_fourierTransform k hf y).symm

/-- Uniqueness of `hartleyTransform` on $L^1(\mathbb{R})$ under almost-everywhere vanishing. -/
theorem ae_eq_zero_of_hartleyTransform_ae_eq_zero (k : HartleyKind) {f : ℝ → ℂ}
    (hf : Integrable f) (h : hartleyTransform k f =ᵐ[volume] 0) : f =ᵐ[volume] 0 := by
  let g : ℝ → ℂ := fun x ↦ ((1 + (k.sign : ℂ) * Complex.I) / 2) * f x +
    ((1 - (k.sign : ℂ) * Complex.I) / 2) * f (-x)
  have hg_zero : g =ᵐ[volume] 0 := ae_eq_zero_of_fourierTransform_ae_eq_zero
    ((hf.const_mul _).add (hf.comp_neg.const_mul _))
    (h.mono fun y hy ↦ by rw [← hartleyTransform_eq_fourierTransform k hf y]; exact hy)
  have hg_neg : (fun x ↦ g (-x)) =ᵐ[volume] 0 :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp hg_zero
  filter_upwards [hg_zero, hg_neg] with x hx1 hx2
  have hrec : f x = ((1 - (k.sign : ℂ) * Complex.I) / 2) * g x +
      ((1 + (k.sign : ℂ) * Complex.I) / 2) * g (-x) := by
    dsimp only [g]; cases k <;>
      simp only [HartleyKind.sign_H1, HartleyKind.sign_H2, Complex.ofReal_one,
        Complex.ofReal_neg, neg_neg] <;>
      ring_nf <;> simp only [Complex.I_sq] <;> ring
  rw [hrec, hx1, hx2]; simp

/-- Uniqueness of `hartleyTransform` on $L^1(\mathbb{R})$ under pointwise vanishing. -/
theorem ae_eq_zero_of_hartleyTransform_eq_zero (k : HartleyKind) {f : ℝ → ℂ} (hf : Integrable f)
    (h : ∀ y, hartleyTransform k f y = 0) : f =ᵐ[volume] 0 :=
  ae_eq_zero_of_hartleyTransform_ae_eq_zero k hf (Filter.Eventually.of_forall h)

/-- Pointwise uniqueness of `hartleyTransform` for continuous integrable functions. -/
theorem eq_zero_of_continuous_of_hartleyTransform_eq_zero (k : HartleyKind) {f : ℝ → ℂ}
    (hc : Continuous f) (hf : Integrable f) (h : ∀ y, hartleyTransform k f y = 0) : f = 0 :=
  (hc.ae_eq_iff_eq volume continuous_zero).mp (ae_eq_zero_of_hartleyTransform_eq_zero k hf h)

/-! ### 4. Two-Sided Exponential Evaluations -/

/-- For $a > 0$, the complex-valued two-sided exponential $x \mapsto e^{-a|x|}$ is integrable. -/
theorem integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ (Real.exp (-(a * |x|)) : ℂ)) volume :=
  (TauCeti.integrable_exp_neg_mul_abs ha).ofReal

/-- Complex $L^1$ norm $\int_{\mathbb{R}} \|e^{-a|x|}\|\,dx = 2 / a$ for $a > 0$. -/
theorem integral_norm_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ, ‖(Real.exp (-(a * |x|)) : ℂ)‖) = 2 / a := by
  have hnorm : (fun x : ℝ ↦ ‖(Real.exp (-(a * |x|)) : ℂ)‖) =
      fun x : ℝ ↦ Real.exp (-(a * |x|)) := by
    ext x; rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [hnorm, TauCeti.integral_exp_neg_mul_abs ha]

/-- Normalized Fourier transform of $x \mapsto e^{-a|x|}$ for $a > 0$. -/
theorem fourierTransform_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) (y : ℝ) :
    fourierTransform (fun x : ℝ ↦ (Real.exp (-(a * |x|)) : ℂ)) y =
      ((√(2 / Real.pi) * a / (a ^ 2 + y ^ 2) : ℝ) : ℂ) := by
  rw [fourierTransform_apply]
  have hint : (∫ x : ℝ, Complex.exp (-Complex.I * x * y) * (Real.exp (-(a * |x|)) : ℂ)) =
      ∫ x : ℝ, Complex.exp (((-y : ℝ) : ℂ) * x * Complex.I) * (Real.exp (-(a * |x|)) : ℂ) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; congr 2; push_cast; ring)
  rw [hint, TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs ha (-y), neg_sq]
  have h2 : (1 / √(2 * Real.pi)) * 2 = √(2 / Real.pi) := by
    rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two, one_div_mul_eq_div,
      div_eq_div_iff (by positivity) (by positivity)]
    calc 2 * √Real.pi = (√2 * √2) * √Real.pi := by rw [Real.mul_self_sqrt zero_le_two]
      _ = √2 * (√2 * √Real.pi) := by ring
  exact_mod_cast (show (1 / √(2 * Real.pi)) * (2 * a / (a ^ 2 + y ^ 2)) =
    √(2 / Real.pi) * a / (a ^ 2 + y ^ 2) by rw [← h2]; ring)

/-- Normalized Hartley transform of $x \mapsto e^{-a|x|}$ for $a > 0$. -/
theorem hartleyTransform_exp_neg_mul_abs (k : HartleyKind) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    hartleyTransform k (fun x : ℝ ↦ (Real.exp (-(a * |x|)) : ℂ)) y =
      ((√(2 / Real.pi) * a / (a ^ 2 + y ^ 2) : ℝ) : ℂ) := by
  rw [hartleyTransform_of_even k (integrable_exp_neg_mul_abs ha) (fun x ↦ by simp [abs_neg]) y]
  exact fourierTransform_exp_neg_mul_abs ha y

/-- The standard two-sided exponential kernel $\sqrt{\pi / 2}\,e^{-|x|}$. -/
noncomputable def stdExpKernel (x : ℝ) : ℂ := ((√(Real.pi / 2) * Real.exp (-|x|) : ℝ) : ℂ)
/-- Unapplied unfolding equation for `stdExpKernel`. -/
theorem stdExpKernel_def :
    stdExpKernel = fun x ↦ ((√(Real.pi / 2) * Real.exp (-|x|) : ℝ) : ℂ) := by rfl
/-- Pointwise evaluation of `stdExpKernel`. -/
@[simp, grind =] theorem stdExpKernel_apply (x : ℝ) :
    stdExpKernel x = ((√(Real.pi / 2) * Real.exp (-|x|) : ℝ) : ℂ) := by rfl
/-- `stdExpKernel` is an even function. -/
theorem stdExpKernel_neg (x : ℝ) : stdExpKernel (-x) = stdExpKernel x := by
  simp [stdExpKernel_apply, abs_neg]

/-- `stdExpKernel` is integrable on $\mathbb{R}$. -/
theorem integrable_stdExpKernel : Integrable stdExpKernel volume := by
  rw [show stdExpKernel = fun x : ℝ ↦ (√(Real.pi / 2) : ℂ) * (Real.exp (-(1 * |x|)) : ℂ) by
    ext x; simp [stdExpKernel_apply]]
  exact (integrable_exp_neg_mul_abs zero_lt_one).const_mul _

/-- Total $L^1$ norm $\int_{\mathbb{R}} \|\sqrt{\pi/2}\,e^{-|x|}\|\,dx = \sqrt{2\pi}$. -/
theorem integral_norm_stdExpKernel : (∫ x : ℝ, ‖stdExpKernel x‖) = √(2 * Real.pi) := by
  have hnorm : (fun x : ℝ ↦ ‖stdExpKernel x‖) =
      fun x : ℝ ↦ √(Real.pi / 2) * Real.exp (-(1 * |x|)) := by
    ext x
    rw [stdExpKernel_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_mul]
  rw [hnorm, integral_const_mul, TauCeti.integral_exp_neg_mul_abs zero_lt_one, div_one,
    Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul zero_le_two, div_mul_eq_mul_div,
    div_eq_iff (by positivity : (√2 : ℝ) ≠ 0)]
  calc √Real.pi * 2 = √Real.pi * (√2 * √2) := by rw [Real.mul_self_sqrt zero_le_two]
    _ = √2 * √Real.pi * √2 := by ring

/-- Normalized Fourier transform $F(\sqrt{\pi/2}\,e^{-|x|})(y) = \frac{1}{1 + y^2}$. -/
theorem fourierTransform_stdExpKernel (y : ℝ) :
    fourierTransform stdExpKernel y = 1 / (1 + (y : ℂ) ^ 2) := by
  rw [show stdExpKernel = fun x : ℝ ↦ (√(Real.pi / 2) : ℂ) * (Real.exp (-(1 * |x|)) : ℂ) by
      ext x; simp [stdExpKernel_apply],
    fourierTransform_const_mul, fourierTransform_exp_neg_mul_abs zero_lt_one y,
    ← Complex.ofReal_mul]
  have hprod : √(Real.pi / 2) * √(2 / Real.pi) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show Real.pi / 2 * (2 / Real.pi) = 1 by have := Real.pi_ne_zero; field_simp, Real.sqrt_one]
  rw [show √(Real.pi / 2) * (√(2 / Real.pi) * 1 / (1 ^ 2 + y ^ 2)) = 1 / (1 + y ^ 2) by
    calc √(Real.pi / 2) * (√(2 / Real.pi) * 1 / (1 ^ 2 + y ^ 2))
      _ = (√(Real.pi / 2) * √(2 / Real.pi)) / (1 + y ^ 2) := by ring
      _ = 1 / (1 + y ^ 2) := by rw [hprod]]
  push_cast; rfl

/-- Normalized Hartley transform $H_k(\sqrt{\pi/2}\,e^{-|x|})(y) = \frac{1}{1 + y^2}$. -/
theorem hartleyTransform_stdExpKernel (k : HartleyKind) (y : ℝ) :
    hartleyTransform k stdExpKernel y = 1 / (1 + (y : ℂ) ^ 2) := by
  rw [hartleyTransform_of_even k integrable_stdExpKernel stdExpKernel_neg y]
  exact fourierTransform_stdExpKernel y

/-! ### 5. Hartley–Fourier and Hartley Convolutions and Spectral Factorization -/

/-- The Hartley–Fourier generalized convolution. -/
noncomputable def hartleyFourierConv (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / (2 * √(2 * Real.pi))) *
    ∫ y : ℝ, g y * (f (x + y) + f (x - y) + Complex.I * f (-x - y) - Complex.I * f (-x + y))
/-- Unapplied unfolding equation for `hartleyFourierConv`. -/
theorem hartleyFourierConv_def (f g : ℝ → ℂ) : hartleyFourierConv f g =
    fun x ↦ (1 / (2 * √(2 * Real.pi))) * ∫ y : ℝ, g y *
      (f (x + y) + f (x - y) + Complex.I * f (-x - y) - Complex.I * f (-x + y)) := by rfl
/-- Pointwise evaluation of `hartleyFourierConv`. -/
@[simp, grind =] theorem hartleyFourierConv_apply (f g : ℝ → ℂ) (x : ℝ) :
    hartleyFourierConv f g x = (1 / (2 * √(2 * Real.pi))) * ∫ y : ℝ, g y *
      (f (x + y) + f (x - y) + Complex.I * f (-x - y) - Complex.I * f (-x + y)) := by rfl

/-- The Hartley convolution. -/
noncomputable def hartleyConv (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / (2 * √(2 * Real.pi))) *
    ∫ y : ℝ, f y * (g (x + y) + g (x - y) + g (-x + y) - g (-x - y))
/-- Unapplied unfolding equation for `hartleyConv`. -/
theorem hartleyConv_def (f g : ℝ → ℂ) : hartleyConv f g = fun x ↦ (1 / (2 * √(2 * Real.pi))) *
    ∫ y : ℝ, f y * (g (x + y) + g (x - y) + g (-x + y) - g (-x - y)) := by rfl
/-- Pointwise evaluation of `hartleyConv`. -/
@[simp, grind =] theorem hartleyConv_apply (f g : ℝ → ℂ) (x : ℝ) : hartleyConv f g x =
    (1 / (2 * √(2 * Real.pi))) *
      ∫ y : ℝ, f y * (g (x + y) + g (x - y) + g (-x + y) - g (-x - y)) := by rfl

private noncomputable def fourShift (c₁ c₂ c₃ c₄ : ℂ) (φ ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y : ℝ, φ y * (c₁ * ψ (x + y) + c₂ * ψ (x - y) + c₃ * ψ (-x + y) + c₄ * ψ (-x - y))

private theorem hartleyFourierConv_eq_fourShift (f g : ℝ → ℂ) (x : ℝ) :
    hartleyFourierConv f g x =
      (1 / (2 * √(2 * Real.pi))) * fourShift 1 1 (-Complex.I) Complex.I g f x := by
  rw [hartleyFourierConv_apply]; dsimp only [fourShift]
  exact congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only; ring))

private theorem hartleyFourierConv_eq_fourShift_scaled (f g : ℝ → ℂ) : hartleyFourierConv f g =
    let c : ℂ := 1 / (2 * √(2 * Real.pi))
    fourShift c c (-c * Complex.I) (c * Complex.I) g f := by
  ext x; rw [hartleyFourierConv_apply]; dsimp only [fourShift]; rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only; ring)

private theorem hartleyConv_eq_fourShift (f g : ℝ → ℂ) (x : ℝ) :
    hartleyConv f g x = (1 / (2 * √(2 * Real.pi))) * fourShift 1 1 1 (-1) f g x := by
  rw [hartleyConv_apply]; dsimp only [fourShift]
  exact congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only; ring))

private theorem hartleyConv_eq_fourShift_scaled (f g : ℝ → ℂ) : hartleyConv f g =
    let c : ℂ := 1 / (2 * √(2 * Real.pi)); fourShift c c c (-c) f g := by
  ext x; rw [hartleyConv_apply]; dsimp only [fourShift]; rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only; ring)

private theorem integrable_prod_shift_sub {φ ψ : ℝ → ℂ} (hφ : Integrable φ) (hψ : Integrable ψ) :
    Integrable (fun p : ℝ × ℝ ↦ φ p.2 * ψ (p.1 - p.2)) (volume.prod volume) := by
  simpa [ContinuousLinearMap.mul_apply'] using
    hφ.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hψ

private theorem integrable_prod_shift_neg_add {φ ψ : ℝ → ℂ} (hφ : Integrable φ)
    (hψ : Integrable ψ) :
    Integrable (fun p : ℝ × ℝ ↦ φ p.2 * ψ (-p.1 + p.2)) (volume.prod volume) :=
  (integrable_prod_shift_sub hφ hψ.comp_neg).congr (Filter.Eventually.of_forall fun p ↦ by
    dsimp only; rw [show -(p.1 - p.2) = -p.1 + p.2 by ring])

private theorem integrable_prod_fourShift (c₁ c₂ c₃ c₄ : ℂ) {φ ψ : ℝ → ℂ} (hφ : Integrable φ)
    (hψ : Integrable ψ) : Integrable (fun p : ℝ × ℝ ↦ φ p.2 *
      (c₁ * ψ (p.1 + p.2) + c₂ * ψ (p.1 - p.2) + c₃ * ψ (-p.1 + p.2) + c₄ * ψ (-p.1 - p.2)))
      (volume.prod volume) := by
  have hmp : MeasurePreserving (Prod.map (Neg.neg : ℝ → ℝ) (id : ℝ → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasurePreserving.id (volume : Measure ℝ))
  have h2 := integrable_prod_shift_sub hφ (hψ.const_mul c₂)
  have h3 := integrable_prod_shift_neg_add hφ (hψ.const_mul c₃)
  have h4 := hmp.integrable_comp_of_integrable (integrable_prod_shift_sub hφ (hψ.const_mul c₄))
  have h1 : Integrable (fun p : ℝ × ℝ ↦ φ p.2 * (c₁ * ψ (p.1 + p.2))) (volume.prod volume) :=
    (hmp.integrable_comp_of_integrable (integrable_prod_shift_neg_add hφ (hψ.const_mul c₁))).congr
      (Filter.Eventually.of_forall fun p ↦ by
        change φ p.2 * (c₁ * ψ (-(-p.1) + p.2)) = _; rw [neg_neg])
  refine (((h1.add h2).add h3).add h4).congr (Filter.Eventually.of_forall fun p ↦ ?_)
  change φ p.2 * (c₁ * ψ (p.1 + p.2)) + φ p.2 * (c₂ * ψ (p.1 - p.2)) +
    φ p.2 * (c₃ * ψ (-p.1 + p.2)) + φ p.2 * (c₄ * ψ (-p.1 - p.2)) = _; ring

private theorem integrable_fourShift (c₁ c₂ c₃ c₄ : ℂ) {φ ψ : ℝ → ℂ} (hφ : Integrable φ)
    (hψ : Integrable ψ) : Integrable (fourShift c₁ c₂ c₃ c₄ φ ψ) volume :=
  (integrable_prod_fourShift c₁ c₂ c₃ c₄ hφ hψ).integral_prod_left

private theorem integral_add4 {f₁ f₂ f₃ f₄ : ℝ → ℂ} (h₁ : Integrable f₁) (h₂ : Integrable f₂)
    (h₃ : Integrable f₃) (h₄ : Integrable f₄) : (∫ x, f₁ x + f₂ x + f₃ x + f₄ x) =
      (∫ x, f₁ x) + (∫ x, f₂ x) + (∫ x, f₃ x) + (∫ x, f₄ x) := by
  calc (∫ x, f₁ x + f₂ x + f₃ x + f₄ x)
    _ = (∫ x, f₁ x + f₂ x + f₃ x) + ∫ x, f₄ x :=
        integral_add (f := fun x ↦ f₁ x + f₂ x + f₃ x) ((h₁.add h₂).add h₃) h₄
    _ = ((∫ x, f₁ x + f₂ x) + ∫ x, f₃ x) + ∫ x, f₄ x := by
        rw [integral_add (f := fun x ↦ f₁ x + f₂ x) (h₁.add h₂) h₃]
    _ = (∫ x, f₁ x) + (∫ x, f₂ x) + (∫ x, f₃ x) + (∫ x, f₄ x) := by rw [integral_add h₁ h₂]

private theorem integrable_and_integral_affine_mul_cas {ψ : ℝ → ℂ} (hψ : Integrable ψ) (d : ℂ)
    {a : ℝ} (ha : a ^ 2 = 1) (b s ξ : ℝ) :
    Integrable (fun x : ℝ ↦ (d * ψ (a * x + b)) * (cas (s * x * ξ) : ℂ)) ∧
    Integrable (fun u : ℝ ↦ (d * ψ u) * (cas (s * (a * (u - b)) * ξ) : ℂ)) ∧
    (∫ x : ℝ, (d * ψ (a * x + b)) * (cas (s * x * ξ) : ℂ)) =
      ∫ u : ℝ, (d * ψ u) * (cas (s * (a * (u - b)) * ξ) : ℂ) := by
  refine ⟨?_, (integrable_mul_cas_affine (hψ.const_mul d) (s * a * ξ) (-s * a * b * ξ)).congr
    (Filter.Eventually.of_forall fun u ↦
      congrArg (fun t ↦ (d * ψ u) * (cas t : ℂ)) (by ring)), ?_⟩
  · rcases sq_eq_one_iff.mp ha with rfl | rfl
    · exact (integrable_mul_cas_affine ((hψ.comp_add_right b).const_mul d) (s * ξ) 0).congr
        (Filter.Eventually.of_forall fun x ↦ by
          dsimp only; rw [one_mul]
          exact congrArg (fun t ↦ (d * ψ (x + b)) * (cas t : ℂ)) (by ring))
    · exact (integrable_mul_cas_affine ((hψ.comp_sub_left b).const_mul d) (s * ξ) 0).congr
        (Filter.Eventually.of_forall fun x ↦ by
          dsimp only; rw [show -1 * x + b = b - x by ring]
          exact congrArg (fun t ↦ (d * ψ (b - x)) * (cas t : ℂ)) (by ring))
  · rcases sq_eq_one_iff.mp ha with rfl | rfl
    · rw [← integral_sub_right_eq_self
        (fun x : ℝ ↦ (d * ψ (1 * x + b)) * (cas (s * x * ξ) : ℂ)) b]
      exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
        dsimp only; rw [one_mul, sub_add_cancel])
    · rw [← integral_sub_left_eq_self
        (fun x : ℝ ↦ (d * ψ (-1 * x + b)) * (cas (s * x * ξ) : ℂ)) volume b]
      exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
        dsimp only; rw [show -1 * (b - u) + b = u by ring, show -1 * (u - b) = b - u by ring])

private theorem integral_fourShift_mul_cas (k : HartleyKind) (c₁ c₂ c₃ c₄ : ℂ) {φ ψ : ℝ → ℂ}
    (hφ : Integrable φ) (hψ : Integrable ψ) (ξ : ℝ) :
    (∫ x : ℝ, fourShift c₁ c₂ c₃ c₄ φ ψ x * (cas (k.sign * x * ξ) : ℂ)) =
      ∫ y : ℝ, ∫ u : ℝ, φ y * ψ u *
        (c₁ * (cas (k.sign * (u - y) * ξ) : ℂ) + c₂ * (cas (k.sign * (u + y) * ξ) : ℂ) +
          c₃ * (cas (k.sign * (y - u) * ξ) : ℂ) + c₄ * (cas (k.sign * (-y - u) * ξ) : ℂ)) := by
  let s := k.sign
  have hprod := integrable_prod_fourShift c₁ c₂ c₃ c₄ hφ hψ
  have hprod_cas : Integrable (fun p : ℝ × ℝ ↦ (φ p.2 *
      (c₁ * ψ (p.1 + p.2) + c₂ * ψ (p.1 - p.2) + c₃ * ψ (-p.1 + p.2) + c₄ * ψ (-p.1 - p.2))) *
      (cas (s * p.1 * ξ) : ℂ)) (volume.prod volume) := by
    refine (hprod.norm.mul_const √2).mono ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
    · exact hprod.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp (continuous_cas.comp (by fun_prop))).aestronglyMeasurable
    · rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg 2))]
      exact mul_le_mul_of_nonneg_left (norm_ofReal_cas_le_sqrt_two _) (norm_nonneg _)
  have hpull : (∫ x : ℝ, fourShift c₁ c₂ c₃ c₄ φ ψ x * (cas (s * x * ξ) : ℂ)) =
      ∫ x : ℝ, ∫ y : ℝ, (φ y * (c₁ * ψ (x + y) + c₂ * ψ (x - y) +
        c₃ * ψ (-x + y) + c₄ * ψ (-x - y))) * (cas (s * x * ξ) : ℂ) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [fourShift]; rw [← integral_mul_const])
  rw [hpull, integral_integral_swap hprod_cas]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
  obtain ⟨hi1, hu1, hc1⟩ := integrable_and_integral_affine_mul_cas hψ (φ y * c₁) (one_pow 2) y s ξ
  obtain ⟨hi2, hu2, hc2⟩ := integrable_and_integral_affine_mul_cas hψ (φ y * c₂)
    (one_pow 2) (-y) s ξ
  obtain ⟨hi3, hu3, hc3⟩ := integrable_and_integral_affine_mul_cas hψ (φ y * c₃)
    (by norm_num : (-1 : ℝ) ^ 2 = 1) y s ξ
  obtain ⟨hi4, hu4, hc4⟩ := integrable_and_integral_affine_mul_cas hψ (φ y * c₄)
    (by norm_num : (-1 : ℝ) ^ 2 = 1) (-y) s ξ
  have hsplit : (∫ x : ℝ, (φ y * (c₁ * ψ (x + y) + c₂ * ψ (x - y) +
        c₃ * ψ (-x + y) + c₄ * ψ (-x - y))) * (cas (s * x * ξ) : ℂ)) =
      (∫ x, (φ y * c₁ * ψ (1 * x + y)) * (cas (s * x * ξ) : ℂ)) +
      (∫ x, (φ y * c₂ * ψ (1 * x + -y)) * (cas (s * x * ξ) : ℂ)) +
      (∫ x, (φ y * c₃ * ψ (-1 * x + y)) * (cas (s * x * ξ) : ℂ)) +
      (∫ x, (φ y * c₄ * ψ (-1 * x + -y)) * (cas (s * x * ξ) : ℂ)) := by
    rw [← integral_add4 hi1 hi2 hi3 hi4]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [one_mul, show x + -y = x - y by ring, show -1 * x + y = -x + y by ring,
      show -1 * x + -y = -x - y by ring]; ring
  rw [hsplit, hc1, hc2, hc3, hc4, ← integral_add4 hu1 hu2 hu3 hu4]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_); dsimp only [s]
  rw [show (1 : ℝ) * (u - y) = u - y by ring, show (1 : ℝ) * (u - -y) = u + y by ring,
    show (-1 : ℝ) * (u - y) = y - u by ring, show (-1 : ℝ) * (u - -y) = -y - u by ring]; ring

private theorem fourShift_congr_ae (c₁ c₂ c₃ c₄ : ℂ) {φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℂ}
    (hφ : φ₁ =ᵐ[volume] φ₂) (hψ : ψ₁ =ᵐ[volume] ψ₂) (x : ℝ) :
    fourShift c₁ c₂ c₃ c₄ φ₁ ψ₁ x = fourShift c₁ c₂ c₃ c₄ φ₂ ψ₂ x := by
  have h1 := (measurePreserving_add_left volume x).quasiMeasurePreserving.ae_eq_comp hψ
  have h2 := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hψ
  have h3 := (measurePreserving_add_left volume (-x)).quasiMeasurePreserving.ae_eq_comp hψ
  have h4 := (Measure.measurePreserving_sub_left volume (-x)).quasiMeasurePreserving.ae_eq_comp hψ
  refine integral_congr_ae ?_
  filter_upwards [hφ, h1, h2, h3, h4] with y hy h1y h2y h3y h4y
  dsimp only [Function.comp_apply] at h1y h2y h3y h4y ⊢; rw [hy, h1y, h2y, h3y, h4y]

private theorem fourShift_smul_left (c₁ c₂ c₃ c₄ c : ℂ) (φ ψ : ℝ → ℂ) (x : ℝ) :
    fourShift c₁ c₂ c₃ c₄ (c • φ) ψ x = c * fourShift c₁ c₂ c₃ c₄ φ ψ x := by
  dsimp only [fourShift]; rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
    dsimp only [Pi.smul_apply, smul_eq_mul]; ring)

private theorem fourShift_smul_right (c₁ c₂ c₃ c₄ c : ℂ) (φ ψ : ℝ → ℂ) (x : ℝ) :
    fourShift c₁ c₂ c₃ c₄ φ (c • ψ) x = c * fourShift c₁ c₂ c₃ c₄ φ ψ x := by
  dsimp only [fourShift]; rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
    dsimp only [Pi.smul_apply, smul_eq_mul]; ring)

private theorem fourShift_add_left_ae (c₁ c₂ c₃ c₄ : ℂ) {φ₁ φ₂ ψ : ℝ → ℂ} (hφ₁ : Integrable φ₁)
    (hφ₂ : Integrable φ₂) (hψ : Integrable ψ) :
    fourShift c₁ c₂ c₃ c₄ (φ₁ + φ₂) ψ =ᵐ[volume]
      fourShift c₁ c₂ c₃ c₄ φ₁ ψ + fourShift c₁ c₂ c₃ c₄ φ₂ ψ := by
  filter_upwards [(integrable_prod_fourShift c₁ c₂ c₃ c₄ hφ₁ hψ).prod_right_ae,
    (integrable_prod_fourShift c₁ c₂ c₃ c₄ hφ₂ hψ).prod_right_ae] with x hx1 hx2
  rw [Pi.add_apply]; dsimp only [fourShift]; rw [← integral_add hx1 hx2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only [Pi.add_apply]; ring)

private theorem fourShift_add_right_ae (c₁ c₂ c₃ c₄ : ℂ) {φ ψ₁ ψ₂ : ℝ → ℂ} (hφ : Integrable φ)
    (hψ₁ : Integrable ψ₁) (hψ₂ : Integrable ψ₂) :
    fourShift c₁ c₂ c₃ c₄ φ (ψ₁ + ψ₂) =ᵐ[volume]
      fourShift c₁ c₂ c₃ c₄ φ ψ₁ + fourShift c₁ c₂ c₃ c₄ φ ψ₂ := by
  filter_upwards [(integrable_prod_fourShift c₁ c₂ c₃ c₄ hφ hψ₁).prod_right_ae,
    (integrable_prod_fourShift c₁ c₂ c₃ c₄ hφ hψ₂).prod_right_ae] with x hx1 hx2
  rw [Pi.add_apply]; dsimp only [fourShift]; rw [← integral_add hx1 hx2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only [Pi.add_apply]; ring)

/-- Pointwise a.e.-congruence of `hartleyFourierConv`. -/
theorem hartleyFourierConv_congr_ae {f₁ f₂ g₁ g₂ : ℝ → ℂ} (hf : f₁ =ᵐ[volume] f₂)
    (hg : g₁ =ᵐ[volume] g₂) (x : ℝ) :
    hartleyFourierConv f₁ g₁ x = hartleyFourierConv f₂ g₂ x := by
  rw [hartleyFourierConv_eq_fourShift, hartleyFourierConv_eq_fourShift,
    fourShift_congr_ae _ _ _ _ hg hf x]

/-- Pointwise a.e.-congruence of `hartleyConv`. -/
theorem hartleyConv_congr_ae {f₁ f₂ g₁ g₂ : ℝ → ℂ} (hf : f₁ =ᵐ[volume] f₂)
    (hg : g₁ =ᵐ[volume] g₂) (x : ℝ) : hartleyConv f₁ g₁ x = hartleyConv f₂ g₂ x := by
  rw [hartleyConv_eq_fourShift, hartleyConv_eq_fourShift, fourShift_congr_ae _ _ _ _ hf hg x]

/-- Zero left input to `hartleyFourierConv`. -/
theorem hartleyFourierConv_zero_left (g : ℝ → ℂ) (x : ℝ) :
    hartleyFourierConv 0 g x = 0 := by simp [hartleyFourierConv_apply]
/-- Zero right input to `hartleyFourierConv`. -/
theorem hartleyFourierConv_zero_right (f : ℝ → ℂ) (x : ℝ) :
    hartleyFourierConv f 0 x = 0 := by simp [hartleyFourierConv_apply]
/-- Zero left input to `hartleyConv`. -/
theorem hartleyConv_zero_left (g : ℝ → ℂ) (x : ℝ) : hartleyConv 0 g x = 0 := by
  simp [hartleyConv_apply]
/-- Zero right input to `hartleyConv`. -/
theorem hartleyConv_zero_right (f : ℝ → ℂ) (x : ℝ) : hartleyConv f 0 x = 0 := by
  simp [hartleyConv_apply]

/-- Left scalar linearity of `hartleyFourierConv`. -/
theorem hartleyFourierConv_smul_left (c : ℂ) (f g : ℝ → ℂ) (x : ℝ) :
    hartleyFourierConv (c • f) g x = c * hartleyFourierConv f g x := by
  rw [hartleyFourierConv_eq_fourShift, hartleyFourierConv_eq_fourShift, fourShift_smul_right]
  ring
/-- Right scalar linearity of `hartleyFourierConv`. -/
theorem hartleyFourierConv_smul_right (c : ℂ) (f g : ℝ → ℂ) (x : ℝ) :
    hartleyFourierConv f (c • g) x = c * hartleyFourierConv f g x := by
  rw [hartleyFourierConv_eq_fourShift, hartleyFourierConv_eq_fourShift, fourShift_smul_left]
  ring
/-- Left scalar linearity of `hartleyConv`. -/
theorem hartleyConv_smul_left (c : ℂ) (f g : ℝ → ℂ) (x : ℝ) :
    hartleyConv (c • f) g x = c * hartleyConv f g x := by
  rw [hartleyConv_eq_fourShift, hartleyConv_eq_fourShift, fourShift_smul_left]; ring
/-- Right scalar linearity of `hartleyConv`. -/
theorem hartleyConv_smul_right (c : ℂ) (f g : ℝ → ℂ) (x : ℝ) :
    hartleyConv f (c • g) x = c * hartleyConv f g x := by
  rw [hartleyConv_eq_fourShift, hartleyConv_eq_fourShift, fourShift_smul_right]; ring

/-- Left additivity almost everywhere of `hartleyFourierConv` on $L^1(\mathbb{R})$. -/
theorem hartleyFourierConv_add_left_ae {f₁ f₂ g : ℝ → ℂ} (hf₁ : Integrable f₁)
    (hf₂ : Integrable f₂) (hg : Integrable g) : hartleyFourierConv (f₁ + f₂) g =ᵐ[volume]
      hartleyFourierConv f₁ g + hartleyFourierConv f₂ g := by
  filter_upwards [fourShift_add_right_ae 1 1 (-Complex.I) Complex.I hg hf₁ hf₂] with x hx
  rw [Pi.add_apply, hartleyFourierConv_eq_fourShift, hartleyFourierConv_eq_fourShift,
    hartleyFourierConv_eq_fourShift, hx, Pi.add_apply, mul_add]

/-- Right additivity almost everywhere of `hartleyFourierConv` on $L^1(\mathbb{R})$. -/
theorem hartleyFourierConv_add_right_ae {f g₁ g₂ : ℝ → ℂ} (hf : Integrable f)
    (hg₁ : Integrable g₁) (hg₂ : Integrable g₂) : hartleyFourierConv f (g₁ + g₂) =ᵐ[volume]
      hartleyFourierConv f g₁ + hartleyFourierConv f g₂ := by
  filter_upwards [fourShift_add_left_ae 1 1 (-Complex.I) Complex.I hg₁ hg₂ hf] with x hx
  rw [Pi.add_apply, hartleyFourierConv_eq_fourShift, hartleyFourierConv_eq_fourShift,
    hartleyFourierConv_eq_fourShift, hx, Pi.add_apply, mul_add]

/-- Left additivity almost everywhere of `hartleyConv` on $L^1(\mathbb{R})$. -/
theorem hartleyConv_add_left_ae {f₁ f₂ g : ℝ → ℂ} (hf₁ : Integrable f₁)
    (hf₂ : Integrable f₂) (hg : Integrable g) :
    hartleyConv (f₁ + f₂) g =ᵐ[volume] hartleyConv f₁ g + hartleyConv f₂ g := by
  filter_upwards [fourShift_add_left_ae 1 1 1 (-1) hf₁ hf₂ hg] with x hx
  rw [Pi.add_apply, hartleyConv_eq_fourShift, hartleyConv_eq_fourShift, hartleyConv_eq_fourShift,
    hx, Pi.add_apply, mul_add]

/-- Right additivity almost everywhere of `hartleyConv` on $L^1(\mathbb{R})$. -/
theorem hartleyConv_add_right_ae {f g₁ g₂ : ℝ → ℂ} (hf : Integrable f)
    (hg₁ : Integrable g₁) (hg₂ : Integrable g₂) :
    hartleyConv f (g₁ + g₂) =ᵐ[volume] hartleyConv f g₁ + hartleyConv f g₂ := by
  filter_upwards [fourShift_add_right_ae 1 1 1 (-1) hf hg₁ hg₂] with x hx
  rw [Pi.add_apply, hartleyConv_eq_fourShift, hartleyConv_eq_fourShift, hartleyConv_eq_fourShift,
    hx, Pi.add_apply, mul_add]

/-- For $f, g \in L^1(\mathbb{R})$, `hartleyFourierConv f g` belongs to $L^1(\mathbb{R})$. -/
theorem integrable_hartleyFourierConv {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (hartleyFourierConv f g) volume := by
  rw [hartleyFourierConv_eq_fourShift_scaled]; exact integrable_fourShift _ _ _ _ hg hf

/-- Spectral factorization $H_1(f \underset{H_1, F}{*} g)(y) = (H_1 f)(y)\,(F g)(y)$ on $L^1$. -/
theorem hartley1_hartleyFourierConv {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (y : ℝ) : hartleyTransform .H1 (hartleyFourierConv f g) y =
      hartleyTransform .H1 f y * fourierTransform g y := by
  rw [show hartleyFourierConv f g =
      (1 / (2 * √(2 * Real.pi)) : ℂ) • fourShift 1 1 (-Complex.I) Complex.I g f from
    funext (hartleyFourierConv_eq_fourShift f g),
    hartleyTransform_smul, hartleyTransform_apply, integral_fourShift_mul_cas .H1 _ _ _ _ hg hf y]
  have hstep : ∀ v : ℝ, (∫ u : ℝ, g v * f u *
      ((1 : ℂ) * (cas (HartleyKind.H1.sign * (u - v) * y) : ℂ) +
        1 * (cas (HartleyKind.H1.sign * (u + v) * y) : ℂ) +
        (-Complex.I) * (cas (HartleyKind.H1.sign * (v - u) * y) : ℂ) +
        Complex.I * (cas (HartleyKind.H1.sign * (-v - u) * y) : ℂ))) =
      (2 * (∫ u : ℝ, f u * (cas (u * y) : ℂ))) * (Complex.exp (-Complex.I * v * y) * g v) :=
    fun v ↦ by
      rw [← integral_const_mul, ← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only; simp only [HartleyKind.sign_H1, one_mul]
      have hfac := cas_hartleyFourier_factorization (u * y) (v * y)
      rw [show (u - v) * y = u * y - v * y by ring, show (u + v) * y = u * y + v * y by ring,
        show (v - u) * y = -(u * y) + v * y by ring, show (-v - u) * y = -(u * y) - v * y by ring,
        show -Complex.I * (v : ℂ) * (y : ℂ) = -Complex.I * ((v * y : ℝ) : ℂ) by push_cast; ring]
      linear_combination (g v * f u) * hfac
  simp_rw [hstep, integral_const_mul, hartleyTransform_apply, fourierTransform_apply,
    HartleyKind.sign_H1, one_mul]; ring

/-- For $f, g \in L^1(\mathbb{R})$, `hartleyConv f g` belongs to $L^1(\mathbb{R})$. -/
theorem integrable_hartleyConv {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (hartleyConv f g) volume := by
  rw [hartleyConv_eq_fourShift_scaled]; exact integrable_fourShift _ _ _ _ hf hg

/-- Spectral factorization $H_k(f \underset{H_k}{*} g)(y) = (H_k f)(y)\,(H_k g)(y)$ on $L^1$. -/
theorem hartleyTransform_hartleyConv (k : HartleyKind) {f g : ℝ → ℂ} (hf : Integrable f)
    (hg : Integrable g) (y : ℝ) :
    hartleyTransform k (hartleyConv f g) y = hartleyTransform k f y * hartleyTransform k g y := by
  rw [show hartleyConv f g = (1 / (2 * √(2 * Real.pi)) : ℂ) • fourShift 1 1 1 (-1) f g from
      funext (hartleyConv_eq_fourShift f g),
    hartleyTransform_smul, hartleyTransform_apply, integral_fourShift_mul_cas k _ _ _ _ hf hg y]
  have hstep : ∀ v : ℝ, (∫ u : ℝ, f v * g u *
      ((1 : ℂ) * (cas (k.sign * (u - v) * y) : ℂ) + 1 * (cas (k.sign * (u + v) * y) : ℂ) +
        1 * (cas (k.sign * (v - u) * y) : ℂ) + (-1) * (cas (k.sign * (-v - u) * y) : ℂ))) =
      (f v * (cas (k.sign * v * y) : ℂ)) * (2 * ∫ u : ℝ, g u * (cas (k.sign * u * y) : ℂ)) :=
    fun v ↦ by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_); dsimp only
      have hfac : ((cas (k.sign * (u * y - v * y)) : ℂ) + cas (k.sign * (u * y + v * y)) +
          cas (k.sign * (v * y - u * y)) - cas (k.sign * (-(v * y) - u * y))) =
          2 * (cas (k.sign * (u * y)) : ℂ) * cas (k.sign * (v * y)) := by
        exact_mod_cast cas_mul_factorization k.sign (u * y) (v * y)
      rw [show k.sign * (u - v) * y = k.sign * (u * y - v * y) by ring,
        show k.sign * (u + v) * y = k.sign * (u * y + v * y) by ring,
        show k.sign * (v - u) * y = k.sign * (v * y - u * y) by ring,
        show k.sign * (-v - u) * y = k.sign * (-(v * y) - u * y) by ring,
        show k.sign * u * y = k.sign * (u * y) by ring,
        show k.sign * v * y = k.sign * (v * y) by ring]
      linear_combination (f v * g u) * hfac
  simp_rw [hstep, integral_mul_const, hartleyTransform_apply]; ring

/-- Almost-everywhere commutativity of `hartleyConv` on $L^1(\mathbb{R})$. -/
theorem hartleyConv_comm_ae {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    hartleyConv f g =ᵐ[volume] hartleyConv g f := by
  have hfg := integrable_hartleyConv hf hg
  have hgf := integrable_hartleyConv hg hf
  have hzero : hartleyConv f g - hartleyConv g f =ᵐ[volume] 0 :=
    ae_eq_zero_of_hartleyTransform_eq_zero .H1 (hfg.sub hgf) fun y ↦ by
      rw [hartleyTransform_sub .H1 hfg hgf, hartleyTransform_hartleyConv .H1 hf hg,
        hartleyTransform_hartleyConv .H1 hg hf, mul_comm, sub_self]
  filter_upwards [hzero] with x hx using sub_eq_zero.mp hx

private theorem integrable_and_comm_affine {f g : ℝ → ℂ} (hf : Integrable f)
    (hg_meas : AEStronglyMeasurable g) {C : ℝ} (hg_bdd : ∀ z, ‖g z‖ ≤ C) {a : ℝ}
    (ha : a ^ 2 = 1) (b : ℝ) :
    Integrable (fun y : ℝ ↦ f y * g (a * y + b)) ∧
    Integrable (fun u : ℝ ↦ g u * f (a * (u - b))) ∧
    (∫ y : ℝ, f y * g (a * y + b)) = ∫ u : ℝ, g u * f (a * (u - b)) := by
  have hC : 0 ≤ C := (norm_nonneg (g 0)).trans (hg_bdd 0)
  refine ⟨?_, ?_, ?_⟩
  · have hgm : AEStronglyMeasurable (fun y : ℝ ↦ g (a * y + b)) := by
      rcases sq_eq_one_iff.mp ha with rfl | rfl
      · exact (hg_meas.comp_quasiMeasurePreserving
          (measurePreserving_add_left volume b).quasiMeasurePreserving).congr
          (Filter.Eventually.of_forall fun y ↦ congrArg g (by ring))
      · exact (hg_meas.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume b).quasiMeasurePreserving).congr
          (Filter.Eventually.of_forall fun y ↦ congrArg g (by ring))
    refine (hf.norm.mul_const C).mono (hf.aestronglyMeasurable.mul hgm)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hC)]
    exact mul_le_mul_of_nonneg_left (hg_bdd _) (norm_nonneg _)
  · have hfi : Integrable (fun u : ℝ ↦ f (a * (u - b))) := by
      rcases sq_eq_one_iff.mp ha with rfl | rfl
      · simpa only [one_mul] using hf.comp_sub_right b
      · exact (hf.comp_sub_left b).congr
          (Filter.Eventually.of_forall fun u ↦ congrArg f (by ring))
    refine (hfi.norm.const_mul C).mono (hg_meas.mul hfi.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hg_bdd _) (norm_nonneg _)
  · rcases sq_eq_one_iff.mp ha with rfl | rfl
    · rw [← integral_sub_right_eq_self (fun y : ℝ ↦ f y * g (1 * y + b)) b]
      exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
        dsimp only; rw [one_mul, sub_add_cancel, mul_comm])
    · rw [← integral_sub_left_eq_self (fun y : ℝ ↦ f y * g (-1 * y + b)) volume b]
      exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
        dsimp only; rw [show -1 * (b - u) + b = u by ring, show -1 * (u - b) = b - u by ring,
          mul_comm])

/-- Pointwise commutativity of `hartleyConv` when $f \in L^1(\mathbb{R})$ and $g$ is bounded and
a.e. strongly measurable. -/
theorem hartleyConv_comm_of_norm_le {f g : ℝ → ℂ} (hf : Integrable f)
    (hg_meas : AEStronglyMeasurable g) {C : ℝ} (hg_bdd : ∀ x, ‖g x‖ ≤ C) (x : ℝ) :
    hartleyConv f g x = hartleyConv g f x := by
  obtain ⟨hl1, hr1, he1⟩ := integrable_and_comm_affine hf hg_meas hg_bdd (one_pow 2) x
  obtain ⟨hl2, hr2, he2⟩ := integrable_and_comm_affine hf hg_meas hg_bdd
    (by norm_num : (-1 : ℝ) ^ 2 = 1) x
  obtain ⟨hl3, hr3, he3⟩ := integrable_and_comm_affine hf hg_meas hg_bdd (one_pow 2) (-x)
  obtain ⟨hl4, hr4, he4⟩ := integrable_and_comm_affine hf hg_meas hg_bdd
    (by norm_num : (-1 : ℝ) ^ 2 = 1) (-x)
  have hl4n : Integrable (fun y ↦ -(f y * g (-1 * y + -x))) := hl4.neg
  have hr4n : Integrable (fun u ↦ -(g u * f (-1 * (u - -x)))) := hr4.neg
  rw [hartleyConv_apply, hartleyConv_apply]; congr 1
  have hL : (∫ y : ℝ, f y * (g (x + y) + g (x - y) + g (-x + y) - g (-x - y))) =
      (∫ y, f y * g (1 * y + x)) + (∫ y, f y * g (-1 * y + x)) +
      (∫ y, f y * g (1 * y + -x)) + ∫ y, -(f y * g (-1 * y + -x)) := by
    rw [← integral_add4 hl1 hl2 hl3 hl4n]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
    rw [show (1 : ℝ) * y + x = x + y by ring, show (-1 : ℝ) * y + x = x - y by ring,
      show (1 : ℝ) * y + -x = -x + y by ring, show (-1 : ℝ) * y + -x = -x - y by ring]; ring
  have hR : (∫ u : ℝ, g u * (f (x + u) + f (x - u) + f (-x + u) - f (-x - u))) =
      (∫ u, g u * f (1 * (u - -x))) + (∫ u, g u * f (-1 * (u - x))) +
      (∫ u, g u * f (1 * (u - x))) + ∫ u, -(g u * f (-1 * (u - -x))) := by
    rw [← integral_add4 hr3 hr2 hr1 hr4n]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_); dsimp only
    rw [show (1 : ℝ) * (u - -x) = x + u by ring, show (-1 : ℝ) * (u - x) = x - u by ring,
      show (1 : ℝ) * (u - x) = -x + u by ring, show (-1 : ℝ) * (u - -x) = -x - u by ring]; ring
  rw [hL, hR, integral_neg, integral_neg, he1, he2, he3, he4]; ring

/-! ### 6. Second-Derivative Identities for Transforms and Convolutions -/

private theorem norm_le_of_integrable_deriv {u : ℝ → ℂ} (hu : Differentiable ℝ u)
    (hu' : Integrable (deriv u)) (x : ℝ) : ‖u x‖ ≤ ‖u 0‖ + ∫ t : ℝ, ‖deriv u t‖ := by
  have hftc : ∫ t in (0 : ℝ)..x, deriv u t = u x - u 0 :=
    intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ hu t) hu'.intervalIntegrable
  have hle : ‖∫ t in (0 : ℝ)..x, deriv u t‖ ≤ ∫ t : ℝ, ‖deriv u t‖ :=
    intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      (setIntegral_le_integral hu'.norm (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _))
  rw [show u x = u 0 + ∫ t in (0 : ℝ)..x, deriv u t by rw [hftc]; abel]
  exact (norm_add_le _ _).trans (by linarith)

private theorem tendsto_atTop_zero_of_integrable_deriv {u : ℝ → ℂ} (hu_diff : Differentiable ℝ u)
    (hu : Integrable u) (hu' : Integrable (deriv u)) : Tendsto u atTop (𝓝 0) := by
  let L : ℂ := u 0 + ∫ t in Ioi (0 : ℝ), deriv u t
  have hlim : Tendsto u atTop (𝓝 L) := by
    refine (tendsto_const_nhds.add
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hu'.integrableOn tendsto_id)).congr
      fun x ↦ ?_
    have hftc : ∫ t in (0 : ℝ)..x, deriv u t = u x - u 0 :=
      intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ hu_diff t) hu'.intervalIntegrable
    dsimp only [id_eq]; rw [hftc]; abel
  by_contra hne
  have hLne : L ≠ 0 := fun h0 ↦ hne (h0 ▸ hlim)
  have hpos : 0 < ‖L‖ / 2 := half_pos (norm_pos_iff.mpr hLne)
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
    ((tendsto_norm.comp hlim).eventually (Ici_mem_nhds (half_lt_self (norm_pos_iff.mpr hLne))))
  have hint_const : IntegrableOn (fun _ : ℝ ↦ ‖L‖ / 2) (Ici R) volume := by
    refine hu.norm.integrableOn.mono' aemeasurable_const.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    rw [Real.norm_of_nonneg hpos.le]; exact hR x hx
  exact absurd hint_const (by simp [hpos.ne'])

/-- Every differentiable $L^1(\mathbb{R})$ function with integrable derivative vanishes at
infinity. -/
theorem tendsto_cocompact_zero_of_integrable_deriv {u : ℝ → ℂ} (hu_diff : Differentiable ℝ u)
    (hu : Integrable u) (hu' : Integrable (deriv u)) : Tendsto u (cocompact ℝ) (𝓝 0) := by
  have hatTop := tendsto_atTop_zero_of_integrable_deriv hu_diff hu hu'
  let v : ℝ → ℂ := u ∘ Neg.neg
  have hv_deriv : deriv v = fun x ↦ -deriv u (-x) := by
    ext x; simpa only [neg_one_smul] using
      (((hu_diff (-x)).hasDerivAt).scomp x (hasDerivAt_neg x)).deriv
  have hv_lim := tendsto_atTop_zero_of_integrable_deriv (hu_diff.comp differentiable_neg)
    hu.comp_neg (by rw [hv_deriv]; exact hu'.comp_neg.neg)
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  exact ⟨(hv_lim.comp tendsto_neg_atBot_atTop).congr fun x ↦ congrArg u (neg_neg x), hatTop⟩

private theorem tendsto_mul_zero_of_norm_le {F B : ℝ → ℂ} {l : Filter ℝ}
    (hF : Tendsto F l (𝓝 0)) {C : ℝ} (hB : ∀ r, ‖B r‖ ≤ C) :
    Tendsto (fun r ↦ B r * F r) l (𝓝 0) := by
  refine squeeze_zero_norm (fun r ↦ ?_)
    (by simpa [mul_zero] using (tendsto_norm.comp hF).const_mul C)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB r) (norm_nonneg _)

/-- Integration-by-parts formula $H_k(g'')(y) = -y^2 (H_k g)(y)$ for $g \in C^2 \cap L^1$ with
$g'' \in L^1$ and $g, g' \to 0$ at infinity. -/
theorem hartleyTransform_deriv_deriv (k : HartleyKind) {g : ℝ → ℂ} (hg_smooth : ContDiff ℝ 2 g)
    (hg : Integrable g) (hg'' : Integrable (deriv (deriv g)))
    (hg_lim : Tendsto g (cocompact ℝ) (𝓝 0)) (hg'_lim : Tendsto (deriv g) (cocompact ℝ) (𝓝 0))
    (y : ℝ) :
    hartleyTransform k (deriv (deriv g)) y = -((y : ℂ) ^ 2) * hartleyTransform k g y := by
  obtain ⟨hg_diff, -, hg'_cd⟩ :=
    contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) g from hg_smooth)
  obtain ⟨hg'_diff, -, hg''_cd⟩ :=
    contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((0 : WithTop ℕ∞) + 1) (deriv g) from hg'_cd)
  have hg''_cont : Continuous (deriv (deriv g)) := contDiff_zero.mp hg''_cd
  let s := k.sign
  let u : ℝ → ℂ := fun x ↦ (cas (s * x * y) : ℂ)
  let w : ℝ → ℂ := fun x ↦ ((s * y : ℝ) : ℂ) * (cas (-(s * x * y)) : ℂ)
  let w' : ℝ → ℂ := fun x ↦ -((y : ℂ) ^ 2) * u x
  have hlin_pos : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ s * t * y) (s * y) x := fun x ↦ by
    simpa [mul_assoc, mul_comm, one_mul] using ((hasDerivAt_id x).const_mul s).mul_const y
  have hu_deriv : ∀ x : ℝ, HasDerivAt u (w x) x := fun x ↦ by
    simpa [u, w, mul_comm] using ((hasDerivAt_cas (s * x * y)).comp x (hlin_pos x)).ofReal_comp
  have hw_deriv : ∀ x : ℝ, HasDerivAt w (w' x) x := fun x ↦ by
    refine (((hasDerivAt_cas (-(s * x * y))).comp x (hlin_pos x).neg).ofReal_comp.const_mul
      ((s * y : ℝ) : ℂ)).congr_deriv ?_
    dsimp only [w', u]; rw [neg_neg]
    have hsq : ((s : ℂ) ^ 2) = 1 := by exact_mod_cast k.sign_sq
    push_cast; linear_combination -((y : ℂ) ^ 2 * (cas (s * x * y) : ℂ)) * hsq
  have hu_cont : Continuous u :=
    Complex.continuous_ofReal.comp (continuous_cas.comp (by fun_prop))
  have hw_cont : Continuous w :=
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_cas.comp (by fun_prop)))
  have hibp : ∀ R : ℝ, (∫ x in (-R)..R, deriv (deriv g) x * u x) =
      (u R * deriv g R - u (-R) * deriv g (-R)) - (w R * g R - w (-R) * g (-R)) -
        ((y : ℂ) ^ 2) * ∫ x in (-R)..R, g x * u x := fun R ↦ by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -R) (b := R)
      (fun x _ ↦ hu_deriv x) (fun x _ ↦ (hg'_diff x).hasDerivAt)
      (hw_cont.intervalIntegrable _ _) (hg''_cont.intervalIntegrable _ _)
    have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -R) (b := R)
      (fun x _ ↦ hw_deriv x) (fun x _ ↦ (hg_diff x).hasDerivAt)
      ((continuous_const.mul hu_cont).intervalIntegrable _ _)
      (hg'_diff.continuous.intervalIntegrable _ _)
    have hcomm1 : (∫ x in (-R)..R, deriv (deriv g) x * u x) =
        ∫ x in (-R)..R, u x * deriv (deriv g) x :=
      intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
    have hcomm2 : (∫ x in (-R)..R, w' x * g x) = -((y : ℂ) ^ 2) * ∫ x in (-R)..R, g x * u x := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by dsimp only [w']; ring
    rw [hcomm1, h1, h2, hcomm2]; ring
  have htop : Tendsto (id : ℝ → ℝ) atTop (cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop]; exact tendsto_id.mono_right le_sup_right
  have hbot : Tendsto (Neg.neg : ℝ → ℝ) atTop (cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop]; exact tendsto_neg_atTop_atBot.mono_right le_sup_left
  have hu_bdd : ∀ r : ℝ, ‖u r‖ ≤ √2 := fun _ ↦ norm_ofReal_cas_le_sqrt_two _
  have hw_bdd : ∀ r : ℝ, ‖w r‖ ≤ |s * y| * √2 := fun _ ↦ by
    dsimp only [w]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_ofReal_cas_le_sqrt_two _) (abs_nonneg _)
  have hb1 := tendsto_mul_zero_of_norm_le (hg'_lim.comp htop) hu_bdd
  have hb2 := tendsto_mul_zero_of_norm_le (hg'_lim.comp hbot) fun r ↦ hu_bdd (-r)
  have hb3 := tendsto_mul_zero_of_norm_le (hg_lim.comp htop) hw_bdd
  have hb4 := tendsto_mul_zero_of_norm_le (hg_lim.comp hbot) fun r ↦ hw_bdd (-r)
  have hLHS := MeasureTheory.intervalIntegral_tendsto_integral (integrable_mul_cas k hg'' y)
    tendsto_neg_atTop_atBot tendsto_id
  have hRHS_int := MeasureTheory.intervalIntegral_tendsto_integral (integrable_mul_cas k hg y)
    tendsto_neg_atTop_atBot tendsto_id
  have hRHS := ((hb1.sub hb2).sub (hb3.sub hb4)).sub (hRHS_int.const_mul ((y : ℂ) ^ 2))
  rw [sub_self, zero_sub] at hRHS
  have heq := tendsto_nhds_unique hLHS (hRHS.congr fun R ↦ (hibp R).symm)
  rw [hartleyTransform_apply, hartleyTransform_apply]
  change (1 / √(2 * Real.pi) : ℂ) * ∫ x : ℝ, deriv (deriv g) x * u x =
    -((y : ℂ) ^ 2) * ((1 / √(2 * Real.pi) : ℂ) * ∫ x : ℝ, g x * u x)
  rw [heq]; ring

private theorem norm_fourShift_lincomb_le (c₁ c₂ c₃ c₄ : ℂ) {ψ : ℝ → ℂ} {M : ℝ}
    (hM : ∀ z, ‖ψ z‖ ≤ M) (x y : ℝ) :
    ‖c₁ * ψ (x + y) + c₂ * ψ (x - y) + c₃ * ψ (-x + y) + c₄ * ψ (-x - y)‖ ≤
      (‖c₁‖ + ‖c₂‖ + ‖c₃‖ + ‖c₄‖) * M := by
  calc ‖c₁ * ψ (x + y) + c₂ * ψ (x - y) + c₃ * ψ (-x + y) + c₄ * ψ (-x - y)‖
    _ ≤ ‖c₁ * ψ (x + y) + c₂ * ψ (x - y) + c₃ * ψ (-x + y)‖ + ‖c₄ * ψ (-x - y)‖ := norm_add_le _ _
    _ ≤ ‖c₁ * ψ (x + y) + c₂ * ψ (x - y)‖ + ‖c₃ * ψ (-x + y)‖ + ‖c₄ * ψ (-x - y)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ‖c₁ * ψ (x + y)‖ + ‖c₂ * ψ (x - y)‖ + ‖c₃ * ψ (-x + y)‖ + ‖c₄ * ψ (-x - y)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ‖c₁‖ * M + ‖c₂‖ * M + ‖c₃‖ * M + ‖c₄‖ * M := by
        simp only [norm_mul]; gcongr <;> exact hM _
    _ = (‖c₁‖ + ‖c₂‖ + ‖c₃‖ + ‖c₄‖) * M := by ring

private theorem integrable_fourShift_slice_of_bdd (c₁ c₂ c₃ c₄ : ℂ) {φ ψ : ℝ → ℂ}
    (hφ : Integrable φ) (hψ_cont : Continuous ψ) {M : ℝ} (hM : ∀ z, ‖ψ z‖ ≤ M) (x : ℝ) :
    Integrable (fun y : ℝ ↦ φ y *
      (c₁ * ψ (x + y) + c₂ * ψ (x - y) + c₃ * ψ (-x + y) + c₄ * ψ (-x - y))) volume := by
  have hM0 : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hM 0)
  let C : ℝ := (‖c₁‖ + ‖c₂‖ + ‖c₃‖ + ‖c₄‖) * M
  refine (hφ.norm.mul_const C).mono ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
  · have hc : Continuous (fun y : ℝ ↦
        c₁ * ψ (x + y) + c₂ * ψ (x - y) + c₃ * ψ (-x + y) + c₄ * ψ (-x - y)) := by fun_prop
    exact hφ.aestronglyMeasurable.mul hc.aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity : 0 ≤ C))]
    exact mul_le_mul_of_nonneg_left (norm_fourShift_lincomb_le c₁ c₂ c₃ c₄ hM x y) (norm_nonneg _)

private theorem hasDerivAt_fourShift_integrand (c₁ c₂ c₃ c₄ : ℂ) {ψ ψ' : ℝ → ℂ}
    (hψ : ∀ z, HasDerivAt ψ (ψ' z) z) (w : ℂ) (x y : ℝ) :
    HasDerivAt (fun t ↦ w * (c₁ * ψ (t + y) + c₂ * ψ (t - y) + c₃ * ψ (-t + y) + c₄ * ψ (-t - y)))
      (w * (c₁ * ψ' (x + y) + c₂ * ψ' (x - y) +
        (-c₃) * ψ' (-x + y) + (-c₄) * ψ' (-x - y))) x := by
  have d1 : HasDerivAt (fun t : ℝ ↦ c₁ * ψ (t + y)) (c₁ * ψ' (x + y)) x :=
    (((hψ (x + y)).scomp x ((hasDerivAt_id x).add_const y)).const_mul c₁).congr_deriv (by simp)
  have d2 : HasDerivAt (fun t : ℝ ↦ c₂ * ψ (t - y)) (c₂ * ψ' (x - y)) x :=
    (((hψ (x - y)).scomp x ((hasDerivAt_id x).sub_const y)).const_mul c₂).congr_deriv (by simp)
  have d3 : HasDerivAt (fun t : ℝ ↦ c₃ * ψ (-t + y)) ((-c₃) * ψ' (-x + y)) x :=
    (((hψ (-x + y)).scomp x ((hasDerivAt_id x).neg.add_const y)).const_mul c₃).congr_deriv
      (by simp)
  have d4 : HasDerivAt (fun t : ℝ ↦ c₄ * ψ (-t - y)) ((-c₄) * ψ' (-x - y)) x :=
    (((hψ (-x - y)).scomp x ((hasDerivAt_id x).neg.sub_const y)).const_mul c₄).congr_deriv
      (by simp)
  exact (((d1.add d2).add d3).add d4).const_mul w

private theorem hasDerivAt_fourShift (c₁ c₂ c₃ c₄ : ℂ) {φ ψ : ℝ → ℂ} (hφ : Integrable φ)
    (hψ_smooth : ContDiff ℝ 2 ψ) (hψ' : Integrable (deriv ψ))
    (hψ'' : Integrable (deriv (deriv ψ))) (x₀ : ℝ) :
    HasDerivAt (fourShift c₁ c₂ c₃ c₄ φ ψ)
      (fourShift c₁ c₂ (-c₃) (-c₄) φ (deriv ψ) x₀) x₀ := by
  obtain ⟨hψ_diff, -, hψ'_cd⟩ :=
    contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) ψ from hψ_smooth)
  obtain ⟨hψ'_diff, -, _⟩ :=
    contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((0 : WithTop ℕ∞) + 1) (deriv ψ) from hψ'_cd)
  have hM₀ := norm_le_of_integrable_deriv hψ_diff hψ'
  let M₁ : ℝ := ‖deriv ψ 0‖ + ∫ t : ℝ, ‖deriv (deriv ψ) t‖
  have hM₁ : ∀ z, ‖deriv ψ z‖ ≤ M₁ := norm_le_of_integrable_deriv hψ'_diff hψ''
  let F : ℝ → ℝ → ℂ := fun x y ↦
    φ y * (c₁ * ψ (x + y) + c₂ * ψ (x - y) + c₃ * ψ (-x + y) + c₄ * ψ (-x - y))
  let F' : ℝ → ℝ → ℂ := fun x y ↦ φ y *
    (c₁ * deriv ψ (x + y) + c₂ * deriv ψ (x - y) + (-c₃) * deriv ψ (-x + y) +
      (-c₄) * deriv ψ (-x - y))
  let bnd : ℝ → ℝ := fun y ↦ ‖φ y‖ * ((‖c₁‖ + ‖c₂‖ + ‖(-c₃)‖ + ‖(-c₄)‖) * M₁)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := bnd)
    Filter.univ_mem ?_ ?_ ?_ ?_ (hφ.norm.mul_const _) ?_).2
  · exact Filter.Eventually.of_forall fun x ↦ (integrable_fourShift_slice_of_bdd c₁ c₂ c₃ c₄ hφ
      hψ_diff.continuous hM₀ x).aestronglyMeasurable
  · exact integrable_fourShift_slice_of_bdd c₁ c₂ c₃ c₄ hφ hψ_diff.continuous hM₀ x₀
  · exact (integrable_fourShift_slice_of_bdd c₁ c₂ (-c₃) (-c₄) hφ hψ'_diff.continuous hM₁
      x₀).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y x _ ↦ ?_
    dsimp only [F', bnd]; rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_fourShift_lincomb_le c₁ c₂ (-c₃) (-c₄) hM₁ x y)
      (norm_nonneg _)
  · exact Filter.Eventually.of_forall fun y x _ ↦
      hasDerivAt_fourShift_integrand c₁ c₂ c₃ c₄ (fun z ↦ (hψ_diff z).hasDerivAt) (φ y) x y

private theorem fourShift_deriv_deriv_ae (c₁ c₂ c₃ c₄ : ℂ) {φ ψ : ℝ → ℂ} (hφ : Integrable φ)
    (hψ_smooth : ContDiff ℝ 2 ψ) (hψ' : Integrable (deriv ψ))
    (hψ'' : Integrable (deriv (deriv ψ))) :
    deriv (deriv (fourShift c₁ c₂ c₃ c₄ φ ψ)) =ᵐ[volume]
      fourShift c₁ c₂ c₃ c₄ φ (deriv (deriv ψ)) := by
  obtain ⟨_, -, hψ'_cd⟩ :=
    contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) ψ from hψ_smooth)
  obtain ⟨hψ'_diff, -, hψ''_cd⟩ :=
    contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((0 : WithTop ℕ∞) + 1) (deriv ψ) from hψ'_cd)
  have hψ''_cont : Continuous (deriv (deriv ψ)) := contDiff_zero.mp hψ''_cd
  have hM₁ := norm_le_of_integrable_deriv hψ'_diff hψ''
  have hd1 : deriv (fourShift c₁ c₂ c₃ c₄ φ ψ) = fourShift c₁ c₂ (-c₃) (-c₄) φ (deriv ψ) := by
    ext x; exact (hasDerivAt_fourShift c₁ c₂ c₃ c₄ hφ hψ_smooth hψ' hψ'' x).deriv
  let H₁ := fourShift c₁ c₂ (-c₃) (-c₄) φ (deriv ψ)
  let H₂ := fourShift c₁ c₂ c₃ c₄ φ (deriv (deriv ψ))
  have hftc_le : ∀ {a b : ℝ}, a ≤ b → ∫ t in a..b, H₂ t = H₁ b - H₁ a := fun {a b} hab ↦ by
    rw [intervalIntegral.integral_of_le hab]
    have hprod := (integrable_prod_fourShift c₁ c₂ c₃ c₄ hφ hψ'').mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl (μ := volume.restrict (Ioc a b)))
    change (∫ t in Ioc a b, ∫ y : ℝ, φ y *
      (c₁ * deriv (deriv ψ) (t + y) + c₂ * deriv (deriv ψ) (t - y) +
        c₃ * deriv (deriv ψ) (-t + y) + c₄ * deriv (deriv ψ) (-t - y))) = H₁ b - H₁ a
    rw [integral_integral_swap hprod]
    have hinner : ∀ y : ℝ, (∫ t in Ioc a b, φ y *
        (c₁ * deriv (deriv ψ) (t + y) + c₂ * deriv (deriv ψ) (t - y) +
          c₃ * deriv (deriv ψ) (-t + y) + c₄ * deriv (deriv ψ) (-t - y))) =
        (φ y * (c₁ * deriv ψ (b + y) + c₂ * deriv ψ (b - y) +
          (-c₃) * deriv ψ (-b + y) + (-c₄) * deriv ψ (-b - y))) -
        (φ y * (c₁ * deriv ψ (a + y) + c₂ * deriv ψ (a - y) +
          (-c₃) * deriv ψ (-a + y) + (-c₄) * deriv ψ (-a - y))) := fun y ↦ by
      rw [← intervalIntegral.integral_of_le hab]
      have hcont : Continuous (fun t : ℝ ↦ φ y *
          (c₁ * deriv (deriv ψ) (t + y) + c₂ * deriv (deriv ψ) (t - y) +
            c₃ * deriv (deriv ψ) (-t + y) + c₄ * deriv (deriv ψ) (-t - y))) := by fun_prop
      have hda : ∀ t ∈ uIcc a b, HasDerivAt (fun t ↦ φ y * (c₁ * deriv ψ (t + y) +
            c₂ * deriv ψ (t - y) + (-c₃) * deriv ψ (-t + y) + (-c₄) * deriv ψ (-t - y)))
          (φ y * (c₁ * deriv (deriv ψ) (t + y) + c₂ * deriv (deriv ψ) (t - y) +
            c₃ * deriv (deriv ψ) (-t + y) + c₄ * deriv (deriv ψ) (-t - y))) t := fun t _ ↦ by
        simpa only [neg_neg] using hasDerivAt_fourShift_integrand c₁ c₂ (-c₃) (-c₄)
          (fun z ↦ (hψ'_diff z).hasDerivAt) (φ y) t y
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hda (hcont.intervalIntegrable a b)
    simp_rw [hinner]
    exact integral_sub
      (integrable_fourShift_slice_of_bdd c₁ c₂ (-c₃) (-c₄) hφ hψ'_diff.continuous hM₁ b)
      (integrable_fourShift_slice_of_bdd c₁ c₂ (-c₃) (-c₄) hφ hψ'_diff.continuous hM₁ a)
  have hH₁ : ∀ x : ℝ, H₁ x = H₁ 0 + ∫ t in (0 : ℝ)..x, H₂ t := fun x ↦ by
    rcases le_total 0 x with hx | hx
    · rw [hftc_le hx]; abel
    · rw [intervalIntegral.integral_symm x 0, hftc_le hx]; abel
  have hae := LocallyIntegrable.ae_hasDerivAt_integral
    (integrable_fourShift c₁ c₂ c₃ c₄ hφ hψ'').locallyIntegrable
  rw [hd1]
  filter_upwards [hae] with x hx
  have hd : HasDerivAt H₁ (H₂ x) x := by
    rw [show H₁ = fun t ↦ H₁ 0 + ∫ s in (0 : ℝ)..t, H₂ s from funext hH₁]
    exact ((hasDerivAt_const x (H₁ 0)).add (hx 0)).congr_deriv (zero_add (H₂ x))
  exact hd.deriv

/-- Differentiability of `hartleyFourierConv f g` when $f \in C^2(\mathbb{R})$ has
$f', f'' \in L^1(\mathbb{R})$ and $g \in L^1(\mathbb{R})$. -/
theorem differentiable_hartleyFourierConv {f g : ℝ → ℂ} (hf_smooth : ContDiff ℝ 2 f)
    (hf' : Integrable (deriv f)) (hf'' : Integrable (deriv (deriv f))) (hg : Integrable g) :
    Differentiable ℝ (hartleyFourierConv f g) := by
  rw [hartleyFourierConv_eq_fourShift_scaled]
  exact fun x ↦ (hasDerivAt_fourShift _ _ _ _ hg hf_smooth hf' hf'' x).differentiableAt

/-- Integrability of `deriv (hartleyFourierConv f g)` when $f \in C^2(\mathbb{R})$ has
$f', f'' \in L^1(\mathbb{R})$ and $g \in L^1(\mathbb{R})$. -/
theorem integrable_deriv_hartleyFourierConv {f g : ℝ → ℂ} (hf_smooth : ContDiff ℝ 2 f)
    (hf' : Integrable (deriv f)) (hf'' : Integrable (deriv (deriv f))) (hg : Integrable g) :
    Integrable (deriv (hartleyFourierConv f g)) volume := by
  rw [hartleyFourierConv_eq_fourShift_scaled]
  have hd : deriv (let c : ℂ := 1 / (2 * √(2 * Real.pi))
      fourShift c c (-c * Complex.I) (c * Complex.I) g f) =
      let c : ℂ := 1 / (2 * √(2 * Real.pi))
      fourShift c c (-(-c * Complex.I)) (-(c * Complex.I)) g (deriv f) := by
    ext x; exact (hasDerivAt_fourShift _ _ _ _ hg hf_smooth hf' hf'' x).deriv
  rw [hd]; exact integrable_fourShift _ _ _ _ hg hf'

/-- Almost-everywhere commutation of $\frac{d^2}{dx^2}$ with `hartleyConv` in the second
factor. -/
theorem deriv_deriv_hartleyConv_ae {f g : ℝ → ℂ} (hf : Integrable f)
    (hg_smooth : ContDiff ℝ 2 g) (hg' : Integrable (deriv g))
    (hg'' : Integrable (deriv (deriv g))) :
    deriv (deriv (hartleyConv f g)) =ᵐ[volume] hartleyConv f (deriv (deriv g)) := by
  rw [hartleyConv_eq_fourShift_scaled f g, hartleyConv_eq_fourShift_scaled f (deriv (deriv g))]
  exact fourShift_deriv_deriv_ae _ _ _ _ hf hg_smooth hg' hg''

/-- Differential factorization identity
$H_k\big((1 - \frac{d^2}{dx^2})(f \underset{H_k}{*} g)\big)(y) =
(1 + y^2) H_k(f \underset{H_k}{*} g)(y)$. -/
theorem hartleyTransform_one_sub_deriv_deriv_hartleyConv (k : HartleyKind) {f g : ℝ → ℂ}
    (hf : Integrable f) (hg_smooth : ContDiff ℝ 2 g) (hg : Integrable g)
    (hg' : Integrable (deriv g)) (hg'' : Integrable (deriv (deriv g)))
    (hg_lim : Tendsto g (cocompact ℝ) (𝓝 0)) (hg'_lim : Tendsto (deriv g) (cocompact ℝ) (𝓝 0))
    (y : ℝ) :
    hartleyTransform k (fun x ↦ hartleyConv f g x - deriv (deriv (hartleyConv f g)) x) y =
      (1 + (y : ℂ) ^ 2) * hartleyTransform k (hartleyConv f g) y := by
  have hae := deriv_deriv_hartleyConv_ae hf hg_smooth hg' hg''
  have hcongr : (fun x ↦ hartleyConv f g x - deriv (deriv (hartleyConv f g)) x) =ᵐ[volume]
      hartleyConv f g - hartleyConv f (deriv (deriv g)) := by
    filter_upwards [hae] with x hx; simp [Pi.sub_apply, hx]
  rw [hartleyTransform_congr_ae k hcongr,
    hartleyTransform_sub k (integrable_hartleyConv hf hg) (integrable_hartleyConv hf hg''),
    hartleyTransform_hartleyConv k hf hg'',
    hartleyTransform_deriv_deriv k hg_smooth hg hg'' hg_lim hg'_lim,
    hartleyTransform_hartleyConv k hf hg]; ring

/-- Almost-everywhere commutation of $\frac{d^2}{dx^2}$ with `hartleyFourierConv` in the first
factor. -/
theorem deriv_deriv_hartleyFourierConv_ae {f g : ℝ → ℂ} (hf_smooth : ContDiff ℝ 2 f)
    (hf' : Integrable (deriv f)) (hf'' : Integrable (deriv (deriv f))) (hg : Integrable g) :
    deriv (deriv (hartleyFourierConv f g)) =ᵐ[volume] hartleyFourierConv (deriv (deriv f)) g := by
  rw [hartleyFourierConv_eq_fourShift_scaled f g,
    hartleyFourierConv_eq_fourShift_scaled (deriv (deriv f)) g]
  exact fourShift_deriv_deriv_ae _ _ _ _ hg hf_smooth hf' hf''

/-- Differential factorization identity
$H_1\big((1 - \frac{d^2}{dx^2})(f \underset{H_1, F}{*} g)\big)(y) =
(1 + y^2) H_1(f \underset{H_1, F}{*} g)(y)$. -/
theorem hartley1_one_sub_deriv_deriv_hartleyFourierConv {f g : ℝ → ℂ}
    (hf_smooth : ContDiff ℝ 2 f) (hf : Integrable f) (hf' : Integrable (deriv f))
    (hf'' : Integrable (deriv (deriv f))) (hg : Integrable g) (y : ℝ) :
    hartleyTransform .H1
        (fun x ↦ hartleyFourierConv f g x - deriv (deriv (hartleyFourierConv f g)) x) y =
      (1 + (y : ℂ) ^ 2) * hartleyTransform .H1 (hartleyFourierConv f g) y := by
  obtain ⟨hf_diff, -, hf'_cd⟩ :=
    contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f from hf_smooth)
  obtain ⟨hf'_diff, -, _⟩ :=
    contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((0 : WithTop ℕ∞) + 1) (deriv f) from hf'_cd)
  have hf_lim := tendsto_cocompact_zero_of_integrable_deriv hf_diff hf hf'
  have hf'_lim := tendsto_cocompact_zero_of_integrable_deriv hf'_diff hf' hf''
  have hae := deriv_deriv_hartleyFourierConv_ae hf_smooth hf' hf'' hg
  have hcongr : (fun x ↦
      hartleyFourierConv f g x - deriv (deriv (hartleyFourierConv f g)) x) =ᵐ[volume]
      hartleyFourierConv f g - hartleyFourierConv (deriv (deriv f)) g := by
    filter_upwards [hae] with x hx; simp [Pi.sub_apply, hx]
  rw [hartleyTransform_congr_ae .H1 hcongr,
    hartleyTransform_sub .H1 (integrable_hartleyFourierConv hf hg)
      (integrable_hartleyFourierConv hf'' hg),
    hartley1_hartleyFourierConv hf'' hg,
    hartleyTransform_deriv_deriv .H1 hf_smooth hf hf'' hf_lim hf'_lim,
    hartley1_hartleyFourierConv hf hg]; ring

/-! ### 7. Weighted Lebesgue Spaces and Exponentially Weighted $L_1$ -/

/-- Weighted measure $w(x)\,dx$ on $\mathbb{R}$ associated with a real weight function $w$. -/
noncomputable def weightedMeasure (w : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (w x))
/-- Unfolding equation for `weightedMeasure`. -/
theorem weightedMeasure_def (w : ℝ → ℝ) :
    weightedMeasure w = volume.withDensity (fun x ↦ ENNReal.ofReal (w x)) := by rfl
/-- Unit weight recovers Lebesgue `volume`. -/
@[simp] theorem weightedMeasure_one : weightedMeasure (fun _ ↦ 1) = volume := by
  simp [weightedMeasure_def]

/-- Real-valued $L_p(\mathbb{R})$ norm $\|f\|_{L_p(\mathbb{R})}$. -/
noncomputable def lpNorm (p : ℝ) (f : ℝ → ℂ) : ℝ := (eLpNorm f (ENNReal.ofReal p) volume).toReal
/-- Unapplied unfolding equation for `lpNorm`. -/
theorem lpNorm_def (p : ℝ) :
    lpNorm p = fun f ↦ (eLpNorm f (ENNReal.ofReal p) volume).toReal := by rfl
/-- Pointwise evaluation of `lpNorm`. -/
@[simp, grind =] theorem lpNorm_apply (p : ℝ) (f : ℝ → ℂ) :
    lpNorm p f = (eLpNorm f (ENNReal.ofReal p) volume).toReal := by rfl
/-- `lpNorm` is always nonnegative. -/
theorem lpNorm_nonneg (p : ℝ) (f : ℝ → ℂ) : 0 ≤ lpNorm p f := ENNReal.toReal_nonneg
/-- Almost-everywhere congruence of `lpNorm`. -/
theorem lpNorm_congr_ae (p : ℝ) {f g : ℝ → ℂ} (h : f =ᵐ[volume] g) : lpNorm p f = lpNorm p g := by
  rw [lpNorm_apply, lpNorm_apply, eLpNorm_congr_ae h]

/-- For an integrable function, `lpNorm 1 f` equals the Bochner integral of `‖f ·‖`. -/
theorem lpNorm_one_eq_integral_norm {f : ℝ → ℂ} (hf : Integrable f volume) :
    lpNorm 1 f = ∫ x : ℝ, ‖f x‖ := by
  rw [lpNorm_apply, ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable]

/-- For $1 \le p < \infty$ and $f \in L_p(\mathbb{R})$, $\|f\|_{L_p}^p = \int \|f(x)\|^p\,dx$. -/
theorem lpNorm_rpow_eq_integral_norm_rpow {p : ℝ} (hp : 1 ≤ p) {f : ℝ → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) volume) : lpNorm p f ^ p = ∫ x : ℝ, ‖f x‖ ^ p := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [lpNorm_apply,
    hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
    ENNReal.toReal_ofReal hp_pos.le, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
    inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]

/-- Real-valued weighted $L_p(\mathbb{R}, w)$ norm $\|f\|_{L_p(\mathbb{R}, w)}$. -/
noncomputable def weightedLpNorm (p : ℝ) (w : ℝ → ℝ) (f : ℝ → ℂ) : ℝ :=
  (eLpNorm f (ENNReal.ofReal p) (weightedMeasure w)).toReal
/-- Unapplied unfolding equation for `weightedLpNorm`. -/
theorem weightedLpNorm_def (p : ℝ) (w : ℝ → ℝ) :
    weightedLpNorm p w = fun f ↦ (eLpNorm f (ENNReal.ofReal p) (weightedMeasure w)).toReal := by
  rfl
/-- Pointwise evaluation of `weightedLpNorm`. -/
@[simp, grind =] theorem weightedLpNorm_apply (p : ℝ) (w : ℝ → ℝ) (f : ℝ → ℂ) :
    weightedLpNorm p w f = (eLpNorm f (ENNReal.ofReal p) (weightedMeasure w)).toReal := by rfl
/-- `weightedLpNorm` is always nonnegative. -/
theorem weightedLpNorm_nonneg (p : ℝ) (w : ℝ → ℝ) (f : ℝ → ℂ) : 0 ≤ weightedLpNorm p w f :=
  ENNReal.toReal_nonneg
/-- Unit weight reduces `weightedLpNorm` to `lpNorm`. -/
theorem weightedLpNorm_one_weight (p : ℝ) (f : ℝ → ℂ) :
    weightedLpNorm p (fun _ ↦ 1) f = lpNorm p f := by simp [weightedLpNorm_apply, lpNorm_apply]

/-- Integral representation $\|f\|_{L_p(\mathbb{R}, w)}^p = \int \|f(x)\|^p w(x)\,dx$ for
$p \ge 1$ and nonnegative measurable weight $w$. -/
theorem weightedLpNorm_rpow_eq_integral {p : ℝ} (hp : 1 ≤ p) {w : ℝ → ℝ}
    (hw_meas : AEMeasurable w volume) (hw_pos : ∀ᵐ x ∂volume, 0 ≤ w x) {f : ℝ → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) (weightedMeasure w)) :
    weightedLpNorm p w f ^ p = ∫ x : ℝ, ‖f x‖ ^ p * w x := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [weightedLpNorm_apply,
    hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
    ENNReal.toReal_ofReal hp_pos.le, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
    inv_mul_cancel₀ hp_pos.ne', Real.rpow_one, weightedMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀ hw_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (hw_pos.mono fun x hx ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm])

/-- Membership predicate for the exponentially weighted space $L_1(\mathbb{R}, e^{|x|})$. -/
def MemExpWeightedL1 (f : ℝ → ℂ) : Prop :=
  Integrable (fun x : ℝ ↦ f x * (Real.exp |x| : ℂ)) volume
/-- Unapplied unfolding equation for `MemExpWeightedL1`. -/
theorem memExpWeightedL1_def :
    MemExpWeightedL1 = fun f ↦ Integrable (fun x : ℝ ↦ f x * (Real.exp |x| : ℂ)) volume := by rfl
/-- Characterization of `MemExpWeightedL1`. -/
@[simp, grind =] theorem memExpWeightedL1_iff (f : ℝ → ℂ) :
    MemExpWeightedL1 f ↔ Integrable (fun x : ℝ ↦ f x * (Real.exp |x| : ℂ)) volume := by rfl

/-- Every function in $L_1(\mathbb{R}, e^{|x|})$ belongs to $L_1(\mathbb{R})$. -/
theorem MemExpWeightedL1.integrable {f : ℝ → ℂ} (hf : MemExpWeightedL1 f) :
    Integrable f volume := by
  rw [memExpWeightedL1_iff] at hf
  refine hf.norm.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
  · have he : Continuous (fun x : ℝ ↦ ((Real.exp (-|x|) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (by fun_prop)
    refine (hf.aestronglyMeasurable.mul he.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    change (f x * (Real.exp |x| : ℂ)) * (Real.exp (-|x|) : ℂ) = f x
    rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one, mul_one]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (abs_nonneg x))

/-- Norm $\|f\|_{L_1(\mathbb{R}, e^{|x|})} = \int_{\mathbb{R}} \|f(x)\|\,e^{|x|}\,dx$. -/
noncomputable def expWeightedL1Norm (f : ℝ → ℂ) : ℝ := ∫ x : ℝ, ‖f x‖ * Real.exp |x|
/-- Unapplied unfolding equation for `expWeightedL1Norm`. -/
theorem expWeightedL1Norm_def :
    expWeightedL1Norm = fun f ↦ ∫ x : ℝ, ‖f x‖ * Real.exp |x| := by rfl
/-- Pointwise evaluation of `expWeightedL1Norm`. -/
@[simp, grind =] theorem expWeightedL1Norm_apply (f : ℝ → ℂ) :
    expWeightedL1Norm f = ∫ x : ℝ, ‖f x‖ * Real.exp |x| := by rfl
/-- `expWeightedL1Norm` is always nonnegative. -/
theorem expWeightedL1Norm_nonneg (f : ℝ → ℂ) : 0 ≤ expWeightedL1Norm f :=
  integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

end Papers.arxiv_2306_12378
