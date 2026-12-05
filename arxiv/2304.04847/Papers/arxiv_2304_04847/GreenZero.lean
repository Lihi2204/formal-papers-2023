module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Barker, "Existence of Traveling in
   a Nicholson Blowfies Model with Delayed Diffusion Term", arXiv:2304.04847,
   https://arxiv.org/abs/2304.04847v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04847.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Green's Kernel and the Undelayed Operator `G₀`

Formalizes the Fourier representation of Green's kernel `G(t, r₁)` from Eq. `(Green)` of
`arXiv:2304.04847`, proves exact Fourier inversion at `r₁ = 0` to identify `G(t, 0)` with the
explicit two-sided exponential kernel `G₀(t)`, computes `G₀'`, and establishes both the
forward convolution ODE `L₀(G₀ * h) = -h` and the weak second-derivative integration-by-parts
identity `G₀ * (-L₀ ψ) = ψ` under standard Lean axioms.

## Main declarations

- `greenDenom`, `greenIntegrand`, `greenKernel`: Fourier Green's kernel of Eq. `(Green)` for the
  linear operator `ψ''(t) - c ψ'(t + r₁) - d ψ(t + r₁)`.
- `greenIntegrand_conj`, `greenKernel_ofReal_eq`, `greenDenom_zero_ne_zero`,
  `integrable_greenIntegrand_zero`: conjugation symmetry, reality, and `r₁ = 0` integrability.
- `g0Lambda1`, `g0Lambda2`, `greenZeroKernel`: explicit undelayed kernel `G₀` and decay bounds.
- `fourier_greenZeroKernel`, `greenZeroKernel_eq_greenKernel_zero`: exact Fourier transform and
  Fourier inversion identifying `G₀(t) = G(t, 0)`.
- `greenZeroDeriv`, `greenZero_conv_deriv`, `greenZero_ode_of_continuous`: differentiability and
  ODE inversion `u'' - c u' - d u = -h` for `u = G₀ * h`.
- `integral_greenZeroKernel_mul_deriv`, `integral_greenZeroKernel_mul_secondDeriv`,
  `greenZero_ibp_identity`: integration-by-parts identities for `HasWeakSecondDeriv`.

## Source correspondence

- Eq. `(Green)` and exponential kernel representation:
  `main.tex`, Section 4, line 395.
-/

namespace Papers.arxiv_2304_04847

open Filter MeasureTheory Set
open scoped Topology FourierTransform RealInnerProductSpace

public section

/-! ### 1. Green's Kernel Formula (Eq. `(Green)`) -/

/-- Characteristic Fourier denominator `ζ² + (c i ζ + d) exp(i r₁ ζ)` of Eq. `(Green)`. -/
noncomputable def greenDenom (c d r₁ : ℝ) (ζ : ℂ) : ℂ :=
  ζ ^ 2 + ((c : ℂ) * Complex.I * ζ + (d : ℂ)) * Complex.exp (Complex.I * (r₁ : ℂ) * ζ)

theorem greenDenom_def (c d r₁ : ℝ) :
    greenDenom c d r₁ = fun ζ : ℂ ↦
      ζ ^ 2 + ((c : ℂ) * Complex.I * ζ + (d : ℂ)) * Complex.exp (Complex.I * (r₁ : ℂ) * ζ) := by
  unfold greenDenom
  rfl

@[simp]
theorem greenDenom_apply (c d r₁ : ℝ) (ζ : ℂ) :
    greenDenom c d r₁ ζ =
      ζ ^ 2 + ((c : ℂ) * Complex.I * ζ + (d : ℂ)) * Complex.exp (Complex.I * (r₁ : ℂ) * ζ) := by
  unfold greenDenom
  rfl

theorem continuous_greenDenom (c d r₁ : ℝ) : Continuous (greenDenom c d r₁) := by
  rw [greenDenom_def]
  fun_prop

/-- Complex integrand `exp(i ξ t) / greenDenom c d r₁ ξ` in Eq. `(Green)`. -/
noncomputable def greenIntegrand (c d r₁ t ξ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) / greenDenom c d r₁ (ξ : ℂ)

theorem greenIntegrand_def (c d r₁ t : ℝ) :
    greenIntegrand c d r₁ t = fun ξ : ℝ ↦
      Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) / greenDenom c d r₁ (ξ : ℂ) := by
  unfold greenIntegrand
  rfl

@[simp]
theorem greenIntegrand_apply (c d r₁ t ξ : ℝ) :
    greenIntegrand c d r₁ t ξ =
      Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) / greenDenom c d r₁ (ξ : ℂ) := by
  unfold greenIntegrand
  rfl

/-- Real-valued Green's kernel `G(t, r₁)` from Eq. `(Green)`. -/
noncomputable def greenKernel (c d r₁ t : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * (∫ ξ : ℝ, greenIntegrand c d r₁ t ξ).re

theorem greenKernel_def (c d r₁ : ℝ) :
    greenKernel c d r₁ = fun t : ℝ ↦
      (2 * Real.pi)⁻¹ * (∫ ξ : ℝ, greenIntegrand c d r₁ t ξ).re := by
  unfold greenKernel
  rfl

@[simp]
theorem greenKernel_apply (c d r₁ t : ℝ) :
    greenKernel c d r₁ t = (2 * Real.pi)⁻¹ * (∫ ξ : ℝ, greenIntegrand c d r₁ t ξ).re := by
  unfold greenKernel
  rfl

/-- Conjugation symmetry of `greenDenom` on the real frequency axis. -/
theorem greenDenom_conj (c d r₁ ξ : ℝ) :
    star (greenDenom c d r₁ (ξ : ℂ)) = greenDenom c d r₁ ((-ξ : ℝ) : ℂ) := by
  simp only [greenDenom_apply, Complex.star_def, map_add, map_pow, map_mul,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring_nf

/-- Conjugation symmetry of `greenIntegrand`: `conj (f ξ) = f (-ξ)`. -/
theorem greenIntegrand_conj (c d r₁ t ξ : ℝ) :
    star (greenIntegrand c d r₁ t ξ) = greenIntegrand c d r₁ t (-ξ) := by
  simp only [greenIntegrand_apply]
  rw [Complex.star_def, map_div₀, ← Complex.star_def, greenDenom_conj]
  congr 1
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring_nf

/-- The Fourier integral of `greenIntegrand c d r₁ t` over `ℝ` has zero imaginary part. -/
theorem integral_greenIntegrand_im_eq_zero (c d r₁ t : ℝ) :
    (∫ ξ : ℝ, greenIntegrand c d r₁ t ξ).im = 0 := by
  have hstar : star (∫ ξ : ℝ, greenIntegrand c d r₁ t ξ) =
      ∫ ξ : ℝ, greenIntegrand c d r₁ t ξ := by
    calc star (∫ ξ : ℝ, greenIntegrand c d r₁ t ξ)
        = ∫ ξ : ℝ, star (greenIntegrand c d r₁ t ξ) := by
            simpa [Complex.star_def] using
              (integral_conj (f := fun ξ : ℝ ↦ greenIntegrand c d r₁ t ξ)).symm
      _ = ∫ ξ : ℝ, greenIntegrand c d r₁ t (-ξ) := by
            refine integral_congr_ae (Eventually.of_forall fun ξ ↦ greenIntegrand_conj c d r₁ t ξ)
      _ = ∫ ξ : ℝ, greenIntegrand c d r₁ t ξ :=
            integral_neg_eq_self (fun ξ : ℝ ↦ greenIntegrand c d r₁ t ξ) volume
  have him : (star (∫ ξ : ℝ, greenIntegrand c d r₁ t ξ)).im =
      (∫ ξ : ℝ, greenIntegrand c d r₁ t ξ).im := congr_arg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- `(greenKernel c d r₁ t : ℂ)` equals `(2 * π)⁻¹ * ∫ ξ, greenIntegrand c d r₁ t ξ`. -/
theorem greenKernel_ofReal_eq (c d r₁ t : ℝ) :
    (greenKernel c d r₁ t : ℂ) = ((2 * Real.pi : ℂ)⁻¹) * ∫ ξ : ℝ, greenIntegrand c d r₁ t ξ := by
  have him := integral_greenIntegrand_im_eq_zero c d r₁ t
  have h2pi : ((2 * Real.pi : ℂ)⁻¹) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h2pi]
  apply Complex.ext
  · rw [greenKernel_apply, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  · rw [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      him, mul_zero, zero_mul, add_zero]

/-- Lower bound on `‖greenDenom c d 0 ξ‖` for `0 < d` and `ξ : ℝ`. -/
theorem norm_greenDenom_zero_ge (c d : ℝ) (hd : 0 < d) (ξ : ℝ) :
    ξ ^ 2 + d ≤ ‖greenDenom c d 0 (ξ : ℂ)‖ := by
  have hre : (greenDenom c d 0 (ξ : ℂ)).re = ξ ^ 2 + d := by
    rw [greenDenom_apply, ← Complex.ofReal_pow]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
    ring
  have hpos : 0 ≤ ξ ^ 2 + d := by positivity
  calc ξ ^ 2 + d = |(greenDenom c d 0 (ξ : ℂ)).re| := by rw [hre, abs_of_nonneg hpos]
    _ ≤ ‖greenDenom c d 0 (ξ : ℂ)‖ := Complex.abs_re_le_norm _

/-- For `0 < d`, `greenDenom c d 0` never vanishes on the real axis. -/
theorem greenDenom_zero_ne_zero (c d : ℝ) (hd : 0 < d) (ξ : ℝ) :
    greenDenom c d 0 (ξ : ℂ) ≠ 0 := by
  intro h0
  have hge := norm_greenDenom_zero_ge c d hd ξ
  rw [h0, norm_zero] at hge
  have hpos : 0 < ξ ^ 2 + d := by positivity
  linarith

private theorem integrable_inv_sq_add (d : ℝ) (hd : 0 < d) :
    Integrable (fun ξ : ℝ ↦ (ξ ^ 2 + d)⁻¹) volume := by
  have hb : (Real.sqrt d)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hd).ne'
  have h1 := (integrable_inv_one_add_mul_sq hb).const_mul d⁻¹
  refine h1.congr (Eventually.of_forall fun ξ ↦ ?_)
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
  have hd0 : d ≠ 0 := hd.ne'
  have hsum : ξ ^ 2 + d ≠ 0 := by positivity
  have h1pos : 1 + ((Real.sqrt d)⁻¹ * ξ) ^ 2 ≠ 0 := by positivity
  field_simp [hd0, h1pos, hsum]
  calc Real.sqrt d ^ 2 * (ξ ^ 2 + d) = d * (ξ ^ 2 + d) := by rw [hsq]
    _ = d * (Real.sqrt d ^ 2 + ξ ^ 2) := by rw [hsq]; ring

/-- For `0 < d` and any `t : ℝ`, `greenIntegrand c d 0 t` is integrable on `ℝ`. -/
theorem integrable_greenIntegrand_zero (c d : ℝ) (hd : 0 < d) (t : ℝ) :
    Integrable (fun ξ : ℝ ↦ greenIntegrand c d 0 t ξ) volume := by
  have hden : Continuous (fun ξ : ℝ ↦ greenDenom c d 0 (ξ : ℂ)) :=
    (continuous_greenDenom c d 0).comp Complex.continuous_ofReal
  have hcont : Continuous (fun ξ : ℝ ↦ greenIntegrand c d 0 t ξ) := by
    refine Continuous.div (by fun_prop) hden (fun ξ ↦ greenDenom_zero_ne_zero c d hd ξ)
  refine (integrable_inv_sq_add d hd).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ ?_)
  have hpos : 0 < ξ ^ 2 + d := by positivity
  have hnorm_exp : ‖Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))‖ = 1 := by
    rw [show Complex.I * (ξ : ℂ) * (t : ℂ) = ((ξ * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (ξ * t)
  simp only [greenIntegrand_apply, norm_div, hnorm_exp, one_div]
  exact inv_anti₀ hpos (norm_greenDenom_zero_ge c d hd ξ)

/-! ### 2. Explicit Undelayed Kernel `G₀` and Exact Fourier Inversion -/

/-- Negative characteristic root `λ₁ = (c - √(c² + 4d)) / 2` of `λ² - c λ - d = 0`. -/
noncomputable def g0Lambda1 (c d : ℝ) : ℝ := (c - Real.sqrt (c ^ 2 + 4 * d)) / 2

theorem g0Lambda1_def (c : ℝ) :
    g0Lambda1 c = fun d : ℝ ↦ (c - Real.sqrt (c ^ 2 + 4 * d)) / 2 := by
  unfold g0Lambda1
  rfl

@[simp]
theorem g0Lambda1_apply (c d : ℝ) :
    g0Lambda1 c d = (c - Real.sqrt (c ^ 2 + 4 * d)) / 2 := by
  unfold g0Lambda1
  rfl

/-- Positive characteristic root `λ₂ = (c + √(c² + 4d)) / 2` of `λ² - c λ - d = 0`. -/
noncomputable def g0Lambda2 (c d : ℝ) : ℝ := (c + Real.sqrt (c ^ 2 + 4 * d)) / 2

theorem g0Lambda2_def (c : ℝ) :
    g0Lambda2 c = fun d : ℝ ↦ (c + Real.sqrt (c ^ 2 + 4 * d)) / 2 := by
  unfold g0Lambda2
  rfl

@[simp]
theorem g0Lambda2_apply (c d : ℝ) :
    g0Lambda2 c d = (c + Real.sqrt (c ^ 2 + 4 * d)) / 2 := by
  unfold g0Lambda2
  rfl

theorem g0Lambda1_neg (c d : ℝ) (hd : 0 < d) : g0Lambda1 c d < 0 := by
  rw [g0Lambda1_apply]
  have hsq : c ^ 2 < c ^ 2 + 4 * d := by linarith
  have hsqrt : |c| < Real.sqrt (c ^ 2 + 4 * d) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg c) hsq
  linarith [le_abs_self c]

theorem g0Lambda2_pos (c d : ℝ) (hd : 0 < d) : 0 < g0Lambda2 c d := by
  rw [g0Lambda2_apply]
  have hsq : c ^ 2 < c ^ 2 + 4 * d := by linarith
  have hsqrt : |c| < Real.sqrt (c ^ 2 + 4 * d) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg c) hsq
  linarith [neg_le_abs c]

theorem g0Lambda2_sub_g0Lambda1_eq (c d : ℝ) :
    g0Lambda2 c d - g0Lambda1 c d = Real.sqrt (c ^ 2 + 4 * d) := by
  simp only [g0Lambda2_apply, g0Lambda1_apply]
  ring

theorem g0Lambda2_sub_g0Lambda1_pos (c d : ℝ) (hd : 0 < d) :
    0 < g0Lambda2 c d - g0Lambda1 c d := by
  linarith [g0Lambda1_neg c d hd, g0Lambda2_pos c d hd]

theorem g0Lambda1_add_g0Lambda2 (c d : ℝ) : g0Lambda1 c d + g0Lambda2 c d = c := by
  simp only [g0Lambda1_apply, g0Lambda2_apply]
  ring

theorem g0Lambda1_mul_g0Lambda2 (c d : ℝ) (hd : 0 ≤ d) :
    g0Lambda1 c d * g0Lambda2 c d = -d := by
  simp only [g0Lambda1_apply, g0Lambda2_apply]
  have hnonneg : 0 ≤ c ^ 2 + 4 * d := by positivity
  have hsq : Real.sqrt (c ^ 2 + 4 * d) ^ 2 = c ^ 2 + 4 * d := Real.sq_sqrt hnonneg
  nlinarith

theorem g0Lambda1_char (c d : ℝ) (hd : 0 ≤ d) :
    g0Lambda1 c d ^ 2 - c * g0Lambda1 c d - d = 0 := by
  have hsum := g0Lambda1_add_g0Lambda2 c d
  have hmul := g0Lambda1_mul_g0Lambda2 c d hd
  linear_combination (g0Lambda1 c d) * hsum - hmul

theorem g0Lambda2_char (c d : ℝ) (hd : 0 ≤ d) :
    g0Lambda2 c d ^ 2 - c * g0Lambda2 c d - d = 0 := by
  have hsum := g0Lambda1_add_g0Lambda2 c d
  have hmul := g0Lambda1_mul_g0Lambda2 c d hd
  linear_combination (g0Lambda2 c d) * hsum - hmul

/-- Explicit undelayed Green's kernel `G₀(t)`. -/
noncomputable def greenZeroKernel (c d t : ℝ) : ℝ :=
  (g0Lambda2 c d - g0Lambda1 c d)⁻¹ *
    if 0 ≤ t then Real.exp (g0Lambda1 c d * t) else Real.exp (g0Lambda2 c d * t)

theorem greenZeroKernel_def (c d : ℝ) :
    greenZeroKernel c d = fun t : ℝ ↦
      (g0Lambda2 c d - g0Lambda1 c d)⁻¹ *
        if 0 ≤ t then Real.exp (g0Lambda1 c d * t) else Real.exp (g0Lambda2 c d * t) := by
  unfold greenZeroKernel
  rfl

@[simp]
theorem greenZeroKernel_apply (c d t : ℝ) :
    greenZeroKernel c d t =
      (g0Lambda2 c d - g0Lambda1 c d)⁻¹ *
        if 0 ≤ t then Real.exp (g0Lambda1 c d * t) else Real.exp (g0Lambda2 c d * t) := by
  unfold greenZeroKernel
  rfl

theorem greenZeroKernel_nonneg (c d t : ℝ) : 0 ≤ greenZeroKernel c d t := by
  rw [greenZeroKernel_apply]
  refine mul_nonneg ?_ ?_
  · rw [g0Lambda2_sub_g0Lambda1_eq]
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  · split_ifs <;> exact (Real.exp_pos _).le

theorem greenZeroKernel_pos (c d : ℝ) (hd : 0 < d) (t : ℝ) : 0 < greenZeroKernel c d t := by
  rw [greenZeroKernel_apply]
  refine mul_pos (inv_pos.mpr (g0Lambda2_sub_g0Lambda1_pos c d hd)) ?_
  split_ifs <;> exact Real.exp_pos _

theorem greenZeroKernel_continuous (c d : ℝ) : Continuous (greenZeroKernel c d) := by
  rw [greenZeroKernel_def]
  have hpiece : Continuous (fun t : ℝ ↦
      if 0 ≤ t then Real.exp (g0Lambda1 c d * t) else Real.exp (g0Lambda2 c d * t)) := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_const continuous_id ?_
    intro t ht
    rw [← ht]
    simp
  exact continuous_const.mul hpiece

theorem greenZeroKernel_exp_bound (c d : ℝ) (hd : 0 < d) :
    ∃ σ > 0, ∀ t : ℝ,
      greenZeroKernel c d t ≤ (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * Real.exp (-σ * |t|) := by
  refine ⟨min (-g0Lambda1 c d) (g0Lambda2 c d),
    lt_min (neg_pos.mpr (g0Lambda1_neg c d hd)) (g0Lambda2_pos c d hd), fun t ↦ ?_⟩
  rw [greenZeroKernel_apply]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (g0Lambda2_sub_g0Lambda1_pos c d hd).le)
  split_ifs with ht
  · rw [abs_of_nonneg ht, Real.exp_le_exp]
    have h1 : g0Lambda1 c d ≤ -min (-g0Lambda1 c d) (g0Lambda2 c d) := by
      linarith [min_le_left (-g0Lambda1 c d) (g0Lambda2 c d)]
    nlinarith
  · have htlt : t < 0 := not_le.mp ht
    rw [abs_of_neg htlt, Real.exp_le_exp]
    have h2 : min (-g0Lambda1 c d) (g0Lambda2 c d) ≤ g0Lambda2 c d := min_le_right _ _
    nlinarith

theorem greenZeroKernel_integrable (c d : ℝ) (hd : 0 < d) :
    Integrable (greenZeroKernel c d) volume := by
  have hIic : IntegrableOn (greenZeroKernel c d) (Iic 0) := by
    have hbase : IntegrableOn (fun t : ℝ ↦
        (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * Real.exp (g0Lambda2 c d * t)) (Iic 0) :=
      (integrableOn_exp_mul_Iic (g0Lambda2_pos c d hd) 0).const_mul _
    refine hbase.congr_fun (fun t ht ↦ ?_) measurableSet_Iic
    rw [greenZeroKernel_apply]
    rcases (mem_Iic.mp ht).eq_or_lt with rfl | htlt
    · simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (htlt.not_ge h))]
  have hIoi : IntegrableOn (greenZeroKernel c d) (Ioi 0) := by
    have hbase : IntegrableOn (fun t : ℝ ↦
        (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * Real.exp (g0Lambda1 c d * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (g0Lambda1_neg c d hd) 0).const_mul _
    refine hbase.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    rw [greenZeroKernel_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (mem_Ioi.mp ht).le))]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- Exact Fourier transform of `greenZeroKernel c d`:
`𝓕 (G₀) w = (greenDenom c d 0 (2 π w))⁻¹`. -/
theorem fourier_greenZeroKernel (c d : ℝ) (hd : 0 < d) (w : ℝ) :
    𝓕 (fun t : ℝ ↦ (greenZeroKernel c d t : ℂ)) w =
      (greenDenom c d 0 ((2 * Real.pi * w : ℝ) : ℂ))⁻¹ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hint_all : Integrable (fun t : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * t * w) * Complex.I) • (greenZeroKernel c d t : ℂ))
      volume := by
    have hcexp : Continuous (fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * t * w) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)
    refine (greenZeroKernel_integrable c d hd).norm.mono'
      (Continuous.aestronglyMeasurable
        (hcexp.smul (Complex.continuous_ofReal.comp (greenZeroKernel_continuous c d))))
      (Eventually.of_forall fun t ↦ ?_)
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
    hint_all.integrableOn hint_all.integrableOn]
  set Δ : ℂ := ((g0Lambda2 c d - g0Lambda1 c d : ℝ) : ℂ)
  have hΔpos : 0 < g0Lambda2 c d - g0Lambda1 c d := g0Lambda2_sub_g0Lambda1_pos c d hd
  have hΔne : Δ ≠ 0 := Complex.ofReal_ne_zero.mpr hΔpos.ne'
  set a₁ : ℂ := (g0Lambda1 c d : ℂ) - ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I
  set a₂ : ℂ := (g0Lambda2 c d : ℂ) - ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I
  have ha₁_re : a₁.re < 0 := by simpa [a₁] using g0Lambda1_neg c d hd
  have ha₂_re : 0 < a₂.re := by simpa [a₂] using g0Lambda2_pos c d hd
  have hIic : ∫ t in Iic (0 : ℝ),
      Complex.exp (↑(-2 * Real.pi * t * w) * Complex.I) • (greenZeroKernel c d t : ℂ) =
      Δ⁻¹ * a₂⁻¹ := by
    have hcongr : Set.EqOn
        (fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * t * w) * Complex.I) •
          (greenZeroKernel c d t : ℂ))
        (fun t : ℝ ↦ Δ⁻¹ * Complex.exp (a₂ * (t : ℂ))) (Iic 0) := by
      intro t ht
      dsimp only
      have hker : greenZeroKernel c d t =
          (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * Real.exp (g0Lambda2 c d * t) := by
        rw [greenZeroKernel_apply]
        rcases (mem_Iic.mp ht).eq_or_lt with rfl | htlt
        · simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (htlt.not_ge h))]
      rw [smul_eq_mul, hker]
      push_cast [Δ, a₂]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      ring
    rw [setIntegral_congr_fun measurableSet_Iic hcongr, integral_const_mul,
      integral_exp_mul_complex_Iic ha₂_re 0]
    simp [div_eq_mul_inv]
  have hIoi : ∫ t in Ioi (0 : ℝ),
      Complex.exp (↑(-2 * Real.pi * t * w) * Complex.I) • (greenZeroKernel c d t : ℂ) =
      Δ⁻¹ * (-a₁)⁻¹ := by
    have hcongr : Set.EqOn
        (fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * t * w) * Complex.I) •
          (greenZeroKernel c d t : ℂ))
        (fun t : ℝ ↦ Δ⁻¹ * Complex.exp (a₁ * (t : ℂ))) (Ioi 0) := by
      intro t ht
      dsimp only
      have hker : greenZeroKernel c d t =
          (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * Real.exp (g0Lambda1 c d * t) := by
        rw [greenZeroKernel_apply,
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h (mem_Ioi.mp ht).le))]
      rw [smul_eq_mul, hker]
      push_cast [Δ, a₁]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_exp_mul_complex_Ioi ha₁_re 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_eq_mul_inv, neg_mul, one_mul]
    rw [neg_inv]
  rw [hIic, hIoi]
  have ha₁_ne : a₁ ≠ 0 := by intro h; rw [h] at ha₁_re; simp at ha₁_re
  have ha₂_ne : a₂ ≠ 0 := by intro h; rw [h] at ha₂_re; simp at ha₂_re
  have hden_ne : greenDenom c d 0 ((2 * Real.pi * w : ℝ) : ℂ) ≠ 0 :=
    greenDenom_zero_ne_zero c d hd (2 * Real.pi * w)
  have hsum : (g0Lambda1 c d : ℂ) + (g0Lambda2 c d : ℂ) = (c : ℂ) := by
    exact_mod_cast g0Lambda1_add_g0Lambda2 c d
  have hmul : (g0Lambda1 c d : ℂ) * (g0Lambda2 c d : ℂ) = -(d : ℂ) := by
    exact_mod_cast g0Lambda1_mul_g0Lambda2 c d hd.le
  have hpoly : a₂ * (-a₁) = greenDenom c d 0 ((2 * Real.pi * w : ℝ) : ℂ) := by
    simp only [a₁, a₂, greenDenom_apply, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, mul_one]
    calc ((g0Lambda2 c d : ℂ) - ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I) *
          (-((g0Lambda1 c d : ℂ) - ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I))
        = -((g0Lambda1 c d : ℂ) * (g0Lambda2 c d : ℂ)) +
            ((g0Lambda1 c d : ℂ) + (g0Lambda2 c d : ℂ)) * Complex.I *
              ((2 * Real.pi * w : ℝ) : ℂ) +
            ((2 * Real.pi * w : ℝ) : ℂ) ^ 2 := by
          linear_combination -1 * ((2 * Real.pi * w : ℝ) : ℂ) ^ 2 * Complex.I_sq
      _ = ((2 * Real.pi * w : ℝ) : ℂ) ^ 2 +
            ((c : ℂ) * Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) + (d : ℂ)) := by
          rw [hsum, hmul]
          ring
  have hdiff : (-a₁) + a₂ = Δ := by
    simp only [a₁, a₂, Δ, Complex.ofReal_sub]
    ring
  rw [← mul_add]
  have hne_neg_a1 : -a₁ ≠ 0 := neg_ne_zero.mpr ha₁_ne
  field_simp [hΔne, ha₂_ne, hne_neg_a1, hden_ne]
  rw [← hpoly, ← hdiff]
  ring

theorem integrable_fourier_greenZeroKernel (c d : ℝ) (hd : 0 < d) :
    Integrable (𝓕 (fun t : ℝ ↦ (greenZeroKernel c d t : ℂ))) volume := by
  have hfun : (𝓕 (fun t : ℝ ↦ (greenZeroKernel c d t : ℂ))) =
      fun w : ℝ ↦ (greenDenom c d 0 ((2 * Real.pi * w : ℝ) : ℂ))⁻¹ := by
    ext w
    exact fourier_greenZeroKernel c d hd w
  rw [hfun]
  have hden : Continuous (fun w : ℝ ↦ greenDenom c d 0 ((2 * Real.pi * w : ℝ) : ℂ)) :=
    (continuous_greenDenom c d 0).comp (Complex.continuous_ofReal.comp (by fun_prop))
  have hcont : Continuous (fun w : ℝ ↦ (greenDenom c d 0 ((2 * Real.pi * w : ℝ) : ℂ))⁻¹) :=
    Continuous.inv₀ hden fun w ↦ greenDenom_zero_ne_zero c d hd (2 * Real.pi * w)
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hbound : Integrable (fun w : ℝ ↦ ((2 * Real.pi * w) ^ 2 + d)⁻¹) volume :=
    (integrable_inv_sq_add d hd).comp_mul_left' hpi
  refine hbound.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun w ↦ ?_)
  have hpos : 0 < (2 * Real.pi * w) ^ 2 + d := by positivity
  rw [norm_inv]
  exact inv_anti₀ hpos (norm_greenDenom_zero_ge c d hd (2 * Real.pi * w))

/-- Exact Fourier inversion identification `G₀(t) = G(t, 0)` for `0 < d`. -/
theorem greenZeroKernel_eq_greenKernel_zero (c d : ℝ) (hd : 0 < d) (t : ℝ) :
    greenZeroKernel c d t = greenKernel c d 0 t := by
  have hcont : Continuous (fun s : ℝ ↦ (greenZeroKernel c d s : ℂ)) :=
    Complex.continuous_ofReal.comp (greenZeroKernel_continuous c d)
  have hinv := hcont.fourierInv_fourier_eq
    (greenZeroKernel_integrable c d hd).ofReal (integrable_fourier_greenZeroKernel c d hd)
  have ht := congr_arg Complex.re (congrFun hinv t)
  simp only [Complex.ofReal_re] at ht
  rw [← ht, Real.fourierInv_eq']
  have h_eq : (fun w : ℝ ↦
      Complex.exp ((↑(2 * Real.pi * ⟪w, t⟫) * Complex.I)) •
        𝓕 (fun s : ℝ ↦ (greenZeroKernel c d s : ℂ)) w) =
      fun w : ℝ ↦ greenIntegrand c d 0 t (2 * Real.pi * w) := by
    ext w
    rw [fourier_greenZeroKernel c d hd w, smul_eq_mul, greenIntegrand_apply, div_eq_mul_inv]
    rw [Real.inner_apply]
    congr 2
    push_cast
    ring
  rw [h_eq, Measure.integral_comp_mul_left (g := fun ξ : ℝ ↦ greenIntegrand c d 0 t ξ)
    (2 * Real.pi)]
  have hpi : 0 < (2 * Real.pi)⁻¹ := by positivity
  rw [abs_of_pos hpi, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, greenKernel_apply]

/-- Total integral `∫ t, G₀(t) = d⁻¹` for `0 < d`. -/
theorem integral_greenZeroKernel (c d : ℝ) (hd : 0 < d) :
    ∫ t : ℝ, greenZeroKernel c d t = d⁻¹ := by
  have h0 := fourier_greenZeroKernel c d hd 0
  rw [Real.fourier_real_eq_integral_exp_smul] at h0
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul,
    greenDenom_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    mul_one] at h0
  have hcomm : ∫ v : ℝ, (greenZeroKernel c d v : ℂ) =
      ((∫ v : ℝ, greenZeroKernel c d v : ℝ) : ℂ) := by
    simpa using (Complex.ofRealCLM.integral_comp_comm (greenZeroKernel_integrable c d hd))
  rw [hcomm] at h0
  have hre := congr_arg Complex.re h0
  simpa using hre

/-! ### 3. Explicit Derivative `greenZeroDeriv` and Convolution ODE `L₀(G₀ * h) = -h` -/

/-- Piecewise derivative `G₀'(t)` of `greenZeroKernel` away from `0`. -/
noncomputable def greenZeroDeriv (c d t : ℝ) : ℝ :=
  (g0Lambda2 c d - g0Lambda1 c d)⁻¹ *
    if 0 ≤ t then g0Lambda1 c d * Real.exp (g0Lambda1 c d * t)
    else g0Lambda2 c d * Real.exp (g0Lambda2 c d * t)

theorem greenZeroDeriv_def (c d : ℝ) :
    greenZeroDeriv c d = fun t : ℝ ↦
      (g0Lambda2 c d - g0Lambda1 c d)⁻¹ *
        if 0 ≤ t then g0Lambda1 c d * Real.exp (g0Lambda1 c d * t)
        else g0Lambda2 c d * Real.exp (g0Lambda2 c d * t) := by
  unfold greenZeroDeriv
  rfl

@[simp]
theorem greenZeroDeriv_apply (c d t : ℝ) :
    greenZeroDeriv c d t =
      (g0Lambda2 c d - g0Lambda1 c d)⁻¹ *
        if 0 ≤ t then g0Lambda1 c d * Real.exp (g0Lambda1 c d * t)
        else g0Lambda2 c d * Real.exp (g0Lambda2 c d * t) := by
  unfold greenZeroDeriv
  rfl

theorem greenZeroDeriv_continuousOn_Ici (c d : ℝ) :
    ContinuousOn (greenZeroDeriv c d) (Ici 0) := by
  have hc : Continuous (fun t : ℝ ↦
      (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * (g0Lambda1 c d * Real.exp (g0Lambda1 c d * t))) := by
    fun_prop
  refine hc.continuousOn.congr fun t ht ↦ ?_
  rw [greenZeroDeriv_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (mem_Ici.mp ht)))]

theorem greenZeroDeriv_continuousOn_Ioi (c d : ℝ) :
    ContinuousOn (greenZeroDeriv c d) (Ioi 0) :=
  (greenZeroDeriv_continuousOn_Ici c d).mono Ioi_subset_Ici_self

theorem greenZeroDeriv_continuousOn_Iio (c d : ℝ) :
    ContinuousOn (greenZeroDeriv c d) (Iio 0) := by
  have hc : Continuous (fun t : ℝ ↦
      (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * (g0Lambda2 c d * Real.exp (g0Lambda2 c d * t))) := by
    fun_prop
  refine hc.continuousOn.congr fun t ht ↦ ?_
  rw [greenZeroDeriv_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim ((mem_Iio.mp ht).not_ge h))]

theorem greenZeroDeriv_integrable (c d : ℝ) (hd : 0 < d) :
    Integrable (greenZeroDeriv c d) volume := by
  have hIio : IntegrableOn (greenZeroDeriv c d) (Iio 0) := by
    have hbase : IntegrableOn (fun t : ℝ ↦
        (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * (g0Lambda2 c d * Real.exp (g0Lambda2 c d * t)))
        (Iic 0) :=
      ((integrableOn_exp_mul_Iic (g0Lambda2_pos c d hd) 0).const_mul _).const_mul _
    refine (IntegrableOn.mono_set hbase Iio_subset_Iic_self).congr_fun
      (fun t ht ↦ ?_) measurableSet_Iio
    rw [greenZeroDeriv_apply,
      ite_eq_right_iff.mpr (fun h ↦ False.elim ((mem_Iio.mp ht).not_ge h))]
  have hIoi : IntegrableOn (greenZeroDeriv c d) (Ioi 0) := by
    have hbase : IntegrableOn (fun t : ℝ ↦
        (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * (g0Lambda1 c d * Real.exp (g0Lambda1 c d * t)))
        (Ioi 0) :=
      ((integrableOn_exp_mul_Ioi (g0Lambda1_neg c d hd) 0).const_mul _).const_mul _
    refine IntegrableOn.congr_fun hbase (fun t ht ↦ ?_) measurableSet_Ioi
    rw [greenZeroDeriv_apply,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (mem_Ioi.mp ht).le))]
  have hIci : IntegrableOn (greenZeroDeriv c d) (Ici 0) := by
    rw [show (Ici (0 : ℝ)) = {0} ∪ Ioi 0 by ext x; simp [le_iff_eq_or_lt, eq_comm]]
    refine IntegrableOn.union ?_ hIoi
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr (measure_singleton 0)]
    exact integrable_zero_measure
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ))]
  exact hIio.union hIci

theorem hasDerivAt_greenZeroKernel (c d : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (greenZeroKernel c d) (greenZeroDeriv c d t) t := by
  rcases lt_or_gt_of_ne ht with htlt | htgt
  · have hev : greenZeroKernel c d =ᶠ[𝓝 t]
        fun x : ℝ ↦ (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * Real.exp (g0Lambda2 c d * x) := by
      filter_upwards [Iio_mem_nhds htlt] with x hx
      rw [greenZeroKernel_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hx.not_ge h))]
    have hderiv : HasDerivAt
        (fun x : ℝ ↦ (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * Real.exp (g0Lambda2 c d * x))
        (greenZeroDeriv c d t) t := by
      rw [greenZeroDeriv_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (htlt.not_ge h))]
      have hmul : HasDerivAt (fun x : ℝ ↦ g0Lambda2 c d * x) (g0Lambda2 c d) t := by
        simpa using (hasDerivAt_id t).const_mul (g0Lambda2 c d)
      convert (hmul.exp).const_mul (g0Lambda2 c d - g0Lambda1 c d)⁻¹ using 1
      ring
    exact hderiv.congr_of_eventuallyEq hev
  · have hev : greenZeroKernel c d =ᶠ[𝓝 t]
        fun x : ℝ ↦ (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * Real.exp (g0Lambda1 c d * x) := by
      filter_upwards [Ioi_mem_nhds htgt] with x hx
      rw [greenZeroKernel_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx.le))]
    have hderiv : HasDerivAt
        (fun x : ℝ ↦ (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * Real.exp (g0Lambda1 c d * x))
        (greenZeroDeriv c d t) t := by
      rw [greenZeroDeriv_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h htgt.le))]
      have hmul : HasDerivAt (fun x : ℝ ↦ g0Lambda1 c d * x) (g0Lambda1 c d) t := by
        simpa using (hasDerivAt_id t).const_mul (g0Lambda1 c d)
      convert (hmul.exp).const_mul (g0Lambda2 c d - g0Lambda1 c d)⁻¹ using 1
      ring
    exact hderiv.congr_of_eventuallyEq hev

theorem hasDerivAt_greenZeroDeriv (c d : ℝ) (hd : 0 ≤ d) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (greenZeroDeriv c d)
      (c * greenZeroDeriv c d t + d * greenZeroKernel c d t) t := by
  rcases lt_or_gt_of_ne ht with htlt | htgt
  · have hev : greenZeroDeriv c d =ᶠ[𝓝 t]
        fun x : ℝ ↦
          (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * (g0Lambda2 c d * Real.exp (g0Lambda2 c d * x)) := by
      filter_upwards [Iio_mem_nhds htlt] with x hx
      rw [greenZeroDeriv_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hx.not_ge h))]
    have hderiv : HasDerivAt
        (fun x : ℝ ↦
          (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * (g0Lambda2 c d * Real.exp (g0Lambda2 c d * x)))
        (c * greenZeroDeriv c d t + d * greenZeroKernel c d t) t := by
      rw [greenZeroDeriv_apply, greenZeroKernel_apply,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (htlt.not_ge h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (htlt.not_ge h))]
      have hmul : HasDerivAt (fun x : ℝ ↦ g0Lambda2 c d * x) (g0Lambda2 c d) t := by
        simpa using (hasDerivAt_id t).const_mul (g0Lambda2 c d)
      have hraw := ((hmul.exp).const_mul (g0Lambda2 c d)).const_mul
        (g0Lambda2 c d - g0Lambda1 c d)⁻¹
      convert hraw using 1
      have hchar := g0Lambda2_char c d hd
      linear_combination
        -((g0Lambda2 c d - g0Lambda1 c d)⁻¹ * Real.exp (g0Lambda2 c d * t)) * hchar
    exact hderiv.congr_of_eventuallyEq hev
  · have hev : greenZeroDeriv c d =ᶠ[𝓝 t]
        fun x : ℝ ↦
          (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * (g0Lambda1 c d * Real.exp (g0Lambda1 c d * x)) := by
      filter_upwards [Ioi_mem_nhds htgt] with x hx
      rw [greenZeroDeriv_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx.le))]
    have hderiv : HasDerivAt
        (fun x : ℝ ↦
          (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * (g0Lambda1 c d * Real.exp (g0Lambda1 c d * x)))
        (c * greenZeroDeriv c d t + d * greenZeroKernel c d t) t := by
      rw [greenZeroDeriv_apply, greenZeroKernel_apply,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h htgt.le)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h htgt.le))]
      have hmul : HasDerivAt (fun x : ℝ ↦ g0Lambda1 c d * x) (g0Lambda1 c d) t := by
        simpa using (hasDerivAt_id t).const_mul (g0Lambda1 c d)
      have hraw := ((hmul.exp).const_mul (g0Lambda1 c d)).const_mul
        (g0Lambda2 c d - g0Lambda1 c d)⁻¹
      convert hraw using 1
      have hchar := g0Lambda1_char c d hd
      linear_combination
        -((g0Lambda2 c d - g0Lambda1 c d)⁻¹ * Real.exp (g0Lambda1 c d * t)) * hchar
    exact hderiv.congr_of_eventuallyEq hev

theorem integrable_greenZeroKernel_comp_sub_mul (c d : ℝ) (hd : 0 < d) {h : ℝ → ℝ}
    (hm : AEStronglyMeasurable h volume) {M : ℝ} (hM : ∀ᵐ s ∂volume, |h s| ≤ M) (t : ℝ) :
    Integrable (fun s : ℝ ↦ greenZeroKernel c d (t - s) * h s) volume := by
  have hshift : Integrable (fun s : ℝ ↦ greenZeroKernel c d (t - s)) volume := by
    simpa [sub_eq_add_neg] using ((greenZeroKernel_integrable c d hd).comp_add_left t).comp_neg
  have hae : AEStronglyMeasurable (fun s : ℝ ↦ greenZeroKernel c d (t - s) * h s) volume :=
    hshift.aestronglyMeasurable.mul hm
  refine (hshift.norm.const_mul M).mono' hae ?_
  filter_upwards [hM] with s hs
  rw [Real.norm_eq_abs, abs_mul, mul_comm M]
  exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)

theorem integrable_greenZeroDeriv_comp_sub_mul (c d : ℝ) (hd : 0 < d) {h : ℝ → ℝ}
    (hm : AEStronglyMeasurable h volume) {M : ℝ} (hM : ∀ᵐ s ∂volume, |h s| ≤ M) (t : ℝ) :
    Integrable (fun s : ℝ ↦ greenZeroDeriv c d (t - s) * h s) volume := by
  have hshift : Integrable (fun s : ℝ ↦ greenZeroDeriv c d (t - s)) volume := by
    simpa [sub_eq_add_neg] using ((greenZeroDeriv_integrable c d hd).comp_add_left t).comp_neg
  have hae : AEStronglyMeasurable (fun s : ℝ ↦ greenZeroDeriv c d (t - s) * h s) volume :=
    hshift.aestronglyMeasurable.mul hm
  refine (hshift.norm.const_mul M).mono' hae ?_
  filter_upwards [hM] with s hs
  rw [Real.norm_eq_abs, abs_mul, mul_comm M]
  exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)

private noncomputable def g0LeftInt (c d : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Iic t, Real.exp (-g0Lambda1 c d * s) * h s

private noncomputable def g0RightInt (c d : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioi t, Real.exp (-g0Lambda2 c d * s) * h s

private theorem integrableOn_exp_sub_mul_Iic {α : ℝ} (hα : α < 0) {h : ℝ → ℝ}
    (hm : AEStronglyMeasurable h volume) {M : ℝ} (hM : ∀ᵐ s ∂volume, |h s| ≤ M) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (α * (t - s)) * h s) (Iic t) := by
  have hexp : IntegrableOn (fun s : ℝ ↦ Real.exp (-α * s)) (Iic t) :=
    integrableOn_exp_mul_Iic (neg_pos.mpr hα) t
  have hexp' : IntegrableOn (fun s : ℝ ↦ Real.exp (α * (t - s))) (Iic t) := by
    refine IntegrableOn.congr_fun (hexp.const_mul (Real.exp (α * t))) (fun s _ ↦ ?_)
      measurableSet_Iic
    rw [← Real.exp_add]
    congr 1
    ring
  have hae : AEStronglyMeasurable (fun s : ℝ ↦ Real.exp (α * (t - s)) * h s)
      (volume.restrict (Iic t)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hm.restrict
  refine (hexp'.norm.const_mul M).mono' hae ?_
  filter_upwards [ae_restrict_of_ae hM] with s hs
  rw [Real.norm_eq_abs, abs_mul, mul_comm M]
  exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)

private theorem integrableOn_exp_sub_mul_Ioi {α : ℝ} (hα : 0 < α) {h : ℝ → ℝ}
    (hm : AEStronglyMeasurable h volume) {M : ℝ} (hM : ∀ᵐ s ∂volume, |h s| ≤ M) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (α * (t - s)) * h s) (Ioi t) := by
  have hexp : IntegrableOn (fun s : ℝ ↦ Real.exp (-α * s)) (Ioi t) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) t
  have hexp' : IntegrableOn (fun s : ℝ ↦ Real.exp (α * (t - s))) (Ioi t) := by
    refine IntegrableOn.congr_fun (hexp.const_mul (Real.exp (α * t))) (fun s _ ↦ ?_)
      measurableSet_Ioi
    rw [← Real.exp_add]
    congr 1
    ring
  have hae : AEStronglyMeasurable (fun s : ℝ ↦ Real.exp (α * (t - s)) * h s)
      (volume.restrict (Ioi t)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hm.restrict
  refine (hexp'.norm.const_mul M).mono' hae ?_
  filter_upwards [ae_restrict_of_ae hM] with s hs
  rw [Real.norm_eq_abs, abs_mul, mul_comm M]
  exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)

private theorem integrableOn_g0Left (c d : ℝ) (hd : 0 < d) {h : ℝ → ℝ}
    (hm : AEStronglyMeasurable h volume) {M : ℝ} (hM : ∀ᵐ s ∂volume, |h s| ≤ M) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-g0Lambda1 c d * s) * h s) (Iic t) := by
  have h1 := integrableOn_exp_sub_mul_Iic (g0Lambda1_neg c d hd) hm hM t
  refine IntegrableOn.congr_fun (h1.const_mul (Real.exp (-g0Lambda1 c d * t))) (fun s _ ↦ ?_)
    measurableSet_Iic
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem integrableOn_g0Right (c d : ℝ) (hd : 0 < d) {h : ℝ → ℝ}
    (hm : AEStronglyMeasurable h volume) {M : ℝ} (hM : ∀ᵐ s ∂volume, |h s| ≤ M) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-g0Lambda2 c d * s) * h s) (Ioi t) := by
  have h1 := integrableOn_exp_sub_mul_Ioi (g0Lambda2_pos c d hd) hm hM t
  refine IntegrableOn.congr_fun (h1.const_mul (Real.exp (-g0Lambda2 c d * t))) (fun s _ ↦ ?_)
    measurableSet_Ioi
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem integral_greenZeroKernel_mul_eq (c d : ℝ) (hd : 0 < d) {h : ℝ → ℝ}
    (hm : AEStronglyMeasurable h volume) {M : ℝ} (hM : ∀ᵐ s ∂volume, |h s| ≤ M) (t : ℝ) :
    ∫ s : ℝ, greenZeroKernel c d (t - s) * h s =
      (g0Lambda2 c d - g0Lambda1 c d)⁻¹ *
        (Real.exp (g0Lambda1 c d * t) * g0LeftInt c d h t +
          Real.exp (g0Lambda2 c d * t) * g0RightInt c d h t) := by
  have hint := integrable_greenZeroKernel_comp_sub_mul c d hd hm hM t
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := t) hint.integrableOn hint.integrableOn]
  have hIic : ∫ s in Iic t, greenZeroKernel c d (t - s) * h s =
      (g0Lambda2 c d - g0Lambda1 c d)⁻¹ *
        (Real.exp (g0Lambda1 c d * t) * g0LeftInt c d h t) := by
    rw [g0LeftInt, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
    rw [greenZeroKernel_apply,
      ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (sub_nonneg.mpr (mem_Iic.mp hs))))]
    rw [show g0Lambda1 c d * (t - s) = g0Lambda1 c d * t + -g0Lambda1 c d * s by ring,
      Real.exp_add]
    ring
  have hIoi : ∫ s in Ioi t, greenZeroKernel c d (t - s) * h s =
      (g0Lambda2 c d - g0Lambda1 c d)⁻¹ *
        (Real.exp (g0Lambda2 c d * t) * g0RightInt c d h t) := by
    rw [g0RightInt, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [greenZeroKernel_apply,
      ite_eq_right_iff.mpr (fun hle ↦ False.elim ((sub_neg.mpr (mem_Ioi.mp hs)).not_ge hle))]
    rw [show g0Lambda2 c d * (t - s) = g0Lambda2 c d * t + -g0Lambda2 c d * s by ring,
      Real.exp_add]
    ring
  rw [hIic, hIoi, mul_add]

private theorem integral_greenZeroDeriv_mul_eq (c d : ℝ) (hd : 0 < d) {h : ℝ → ℝ}
    (hm : AEStronglyMeasurable h volume) {M : ℝ} (hM : ∀ᵐ s ∂volume, |h s| ≤ M) (t : ℝ) :
    ∫ s : ℝ, greenZeroDeriv c d (t - s) * h s =
      (g0Lambda2 c d - g0Lambda1 c d)⁻¹ *
        (g0Lambda1 c d * Real.exp (g0Lambda1 c d * t) * g0LeftInt c d h t +
          g0Lambda2 c d * Real.exp (g0Lambda2 c d * t) * g0RightInt c d h t) := by
  have hint := integrable_greenZeroDeriv_comp_sub_mul c d hd hm hM t
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := t) hint.integrableOn hint.integrableOn]
  have hIic : ∫ s in Iic t, greenZeroDeriv c d (t - s) * h s =
      (g0Lambda2 c d - g0Lambda1 c d)⁻¹ *
        (g0Lambda1 c d * Real.exp (g0Lambda1 c d * t) * g0LeftInt c d h t) := by
    rw [g0LeftInt, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
    rw [greenZeroDeriv_apply,
      ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (sub_nonneg.mpr (mem_Iic.mp hs))))]
    rw [show g0Lambda1 c d * (t - s) = g0Lambda1 c d * t + -g0Lambda1 c d * s by ring,
      Real.exp_add]
    ring
  have hIoi : ∫ s in Ioi t, greenZeroDeriv c d (t - s) * h s =
      (g0Lambda2 c d - g0Lambda1 c d)⁻¹ *
        (g0Lambda2 c d * Real.exp (g0Lambda2 c d * t) * g0RightInt c d h t) := by
    rw [g0RightInt, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [greenZeroDeriv_apply,
      ite_eq_right_iff.mpr (fun hle ↦ False.elim ((sub_neg.mpr (mem_Ioi.mp hs)).not_ge hle))]
    rw [show g0Lambda2 c d * (t - s) = g0Lambda2 c d * t + -g0Lambda2 c d * s by ring,
      Real.exp_add]
    ring
  rw [hIic, hIoi, mul_add]

private theorem hasDerivAt_g0LeftInt (c d : ℝ) (hd : 0 < d) {h : ℝ → ℝ} (hc : Continuous h)
    {M : ℝ} (hM : ∀ t : ℝ, |h t| ≤ M) (t₀ : ℝ) :
    HasDerivAt (g0LeftInt c d h) (Real.exp (-g0Lambda1 c d * t₀) * h t₀) t₀ := by
  let a : ℝ := t₀ - 1
  let b : ℝ := t₀ + 1
  have hab : t₀ ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-g0Lambda1 c d * s) * h s) := by fun_prop
  have hftc : HasDerivAt
      (fun t : ℝ ↦
        (∫ s in Iic a, Real.exp (-g0Lambda1 c d * s) * h s) +
          ∫ s in a..t, Real.exp (-g0Lambda1 c d * s) * h s)
      (Real.exp (-g0Lambda1 c d * t₀) * h t₀) t₀ := by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable a t₀)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 t₀))
      hcont.continuousAt
    exact h1.const_add _
  refine hftc.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hab.1 hab.2] with t ht
  have hat : a ≤ t := ht.1.le
  have hint_a : IntegrableOn (fun s : ℝ ↦ Real.exp (-g0Lambda1 c d * s) * h s) (Iic a) :=
    integrableOn_g0Left c d hd hc.aestronglyMeasurable (Eventually.of_forall hM) a
  have hint_oc : IntegrableOn (fun s : ℝ ↦ Real.exp (-g0Lambda1 c d * s) * h s) (Ioc a t) :=
    (hcont.intervalIntegrable a t).1
  rw [g0LeftInt, ← Iic_union_Ioc_eq_Iic hat,
    setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hint_a hint_oc,
    intervalIntegral.integral_of_le hat]

private theorem hasDerivAt_g0RightInt (c d : ℝ) (hd : 0 < d) {h : ℝ → ℝ} (hc : Continuous h)
    {M : ℝ} (hM : ∀ t : ℝ, |h t| ≤ M) (t₀ : ℝ) :
    HasDerivAt (g0RightInt c d h) (-(Real.exp (-g0Lambda2 c d * t₀) * h t₀)) t₀ := by
  let a : ℝ := t₀ - 1
  let b : ℝ := t₀ + 1
  have hab : t₀ ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-g0Lambda2 c d * s) * h s) := by fun_prop
  have hftc : HasDerivAt
      (fun t : ℝ ↦
        (∫ s in t..b, Real.exp (-g0Lambda2 c d * s) * h s) +
          ∫ s in Ioi b, Real.exp (-g0Lambda2 c d * s) * h s)
      (-(Real.exp (-g0Lambda2 c d * t₀) * h t₀)) t₀ := by
    have h1 := intervalIntegral.integral_hasDerivAt_left
      (hcont.intervalIntegrable t₀ b)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 t₀))
      hcont.continuousAt
    exact h1.add_const _
  refine hftc.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hab.1 hab.2] with t ht
  have htb : t ≤ b := ht.2.le
  have hint_b : IntegrableOn (fun s : ℝ ↦ Real.exp (-g0Lambda2 c d * s) * h s) (Ioi b) :=
    integrableOn_g0Right c d hd hc.aestronglyMeasurable (Eventually.of_forall hM) b
  have hint_oc : IntegrableOn (fun s : ℝ ↦ Real.exp (-g0Lambda2 c d * s) * h s) (Ioc t b) :=
    (hcont.intervalIntegrable t b).1
  rw [g0RightInt, ← Ioc_union_Ioi_eq_Ioi htb,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_oc hint_b,
    intervalIntegral.integral_of_le htb]

theorem hasDerivAt_integral_greenZeroKernel (c d : ℝ) (hd : 0 < d) {h : ℝ → ℝ}
    (hc : Continuous h) {M : ℝ} (hM : ∀ t : ℝ, |h t| ≤ M) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∫ s : ℝ, greenZeroKernel c d (x - s) * h s)
      (∫ s : ℝ, greenZeroDeriv c d (t - s) * h s) t := by
  have heq : (fun x : ℝ ↦ ∫ s : ℝ, greenZeroKernel c d (x - s) * h s) =
      fun x : ℝ ↦ (g0Lambda2 c d - g0Lambda1 c d)⁻¹ *
        (Real.exp (g0Lambda1 c d * x) * g0LeftInt c d h x +
          Real.exp (g0Lambda2 c d * x) * g0RightInt c d h x) := by
    ext x
    exact integral_greenZeroKernel_mul_eq c d hd hc.aestronglyMeasurable
      (Eventually.of_forall hM) x
  rw [heq, integral_greenZeroDeriv_mul_eq c d hd hc.aestronglyMeasurable
    (Eventually.of_forall hM) t]
  have he₁ : HasDerivAt (fun x : ℝ ↦ Real.exp (g0Lambda1 c d * x))
      (g0Lambda1 c d * Real.exp (g0Lambda1 c d * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (g0Lambda1 c d)).exp
  have he₂ : HasDerivAt (fun x : ℝ ↦ Real.exp (g0Lambda2 c d * x))
      (g0Lambda2 c d * Real.exp (g0Lambda2 c d * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (g0Lambda2 c d)).exp
  have h1 := he₁.mul (hasDerivAt_g0LeftInt c d hd hc hM t)
  have h2 := he₂.mul (hasDerivAt_g0RightInt c d hd hc hM t)
  convert (h1.add h2).const_mul (g0Lambda2 c d - g0Lambda1 c d)⁻¹ using 1
  have hcancel1 : Real.exp (g0Lambda1 c d * t) * Real.exp (-g0Lambda1 c d * t) = 1 := by
    rw [← Real.exp_add, show g0Lambda1 c d * t + -g0Lambda1 c d * t = 0 by ring, Real.exp_zero]
  have hcancel2 : Real.exp (g0Lambda2 c d * t) * Real.exp (-g0Lambda2 c d * t) = 1 := by
    rw [← Real.exp_add, show g0Lambda2 c d * t + -g0Lambda2 c d * t = 0 by ring, Real.exp_zero]
  linear_combination -((g0Lambda2 c d - g0Lambda1 c d)⁻¹ * h t * hcancel1) +
    (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * h t * hcancel2

theorem hasDerivAt_integral_greenZeroDeriv (c d : ℝ) (hd : 0 < d) {h : ℝ → ℝ}
    (hc : Continuous h) {M : ℝ} (hM : ∀ t : ℝ, |h t| ≤ M) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∫ s : ℝ, greenZeroDeriv c d (x - s) * h s)
      (c * (∫ s : ℝ, greenZeroDeriv c d (t - s) * h s) +
        d * (∫ s : ℝ, greenZeroKernel c d (t - s) * h s) - h t) t := by
  have heq : (fun x : ℝ ↦ ∫ s : ℝ, greenZeroDeriv c d (x - s) * h s) =
      fun x : ℝ ↦ (g0Lambda2 c d - g0Lambda1 c d)⁻¹ *
        (g0Lambda1 c d * Real.exp (g0Lambda1 c d * x) * g0LeftInt c d h x +
          g0Lambda2 c d * Real.exp (g0Lambda2 c d * x) * g0RightInt c d h x) := by
    ext x
    exact integral_greenZeroDeriv_mul_eq c d hd hc.aestronglyMeasurable
      (Eventually.of_forall hM) x
  rw [heq,
    integral_greenZeroDeriv_mul_eq c d hd hc.aestronglyMeasurable (Eventually.of_forall hM) t,
    integral_greenZeroKernel_mul_eq c d hd hc.aestronglyMeasurable (Eventually.of_forall hM) t]
  have he₁ : HasDerivAt (fun x : ℝ ↦ g0Lambda1 c d * Real.exp (g0Lambda1 c d * x))
      (g0Lambda1 c d ^ 2 * Real.exp (g0Lambda1 c d * t)) t := by
    have hbase : HasDerivAt (fun x : ℝ ↦ Real.exp (g0Lambda1 c d * x))
        (g0Lambda1 c d * Real.exp (g0Lambda1 c d * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (g0Lambda1 c d)).exp
    convert hbase.const_mul (g0Lambda1 c d) using 1
    ring
  have he₂ : HasDerivAt (fun x : ℝ ↦ g0Lambda2 c d * Real.exp (g0Lambda2 c d * x))
      (g0Lambda2 c d ^ 2 * Real.exp (g0Lambda2 c d * t)) t := by
    have hbase : HasDerivAt (fun x : ℝ ↦ Real.exp (g0Lambda2 c d * x))
        (g0Lambda2 c d * Real.exp (g0Lambda2 c d * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (g0Lambda2 c d)).exp
    convert hbase.const_mul (g0Lambda2 c d) using 1
    ring
  have h1 := he₁.mul (hasDerivAt_g0LeftInt c d hd hc hM t)
  have h2 := he₂.mul (hasDerivAt_g0RightInt c d hd hc hM t)
  convert (h1.add h2).const_mul (g0Lambda2 c d - g0Lambda1 c d)⁻¹ using 1
  have hΔ : g0Lambda2 c d - g0Lambda1 c d ≠ 0 := (g0Lambda2_sub_g0Lambda1_pos c d hd).ne'
  have hchar1 := g0Lambda1_char c d hd.le
  have hchar2 := g0Lambda2_char c d hd.le
  have hcancel1 : Real.exp (g0Lambda1 c d * t) * Real.exp (-g0Lambda1 c d * t) = 1 := by
    rw [← Real.exp_add, show g0Lambda1 c d * t + -g0Lambda1 c d * t = 0 by ring, Real.exp_zero]
  have hcancel2 : Real.exp (g0Lambda2 c d * t) * Real.exp (-g0Lambda2 c d * t) = 1 := by
    rw [← Real.exp_add, show g0Lambda2 c d * t + -g0Lambda2 c d * t = 0 by ring, Real.exp_zero]
  have hinv : (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * (g0Lambda2 c d - g0Lambda1 c d) = 1 :=
    inv_mul_cancel₀ hΔ
  linear_combination
    -((g0Lambda2 c d - g0Lambda1 c d)⁻¹ * Real.exp (g0Lambda1 c d * t) * g0LeftInt c d h t *
      hchar1) -
    (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * Real.exp (g0Lambda2 c d * t) * g0RightInt c d h t *
      hchar2 -
    (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * g0Lambda1 c d * h t * hcancel1 +
    (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * g0Lambda2 c d * h t * hcancel2 +
    h t * hinv

/-- Regularity, global bounds, and derivative formula for `u = G₀ * h` when `h` is bounded
and continuous. -/
theorem greenZero_conv_deriv (c d : ℝ) (hd : 0 < d) {h : ℝ → ℝ} (hc : Continuous h)
    (hb : ∃ M : ℝ, ∀ t : ℝ, |h t| ≤ M) :
    ContDiff ℝ 2 (fun t : ℝ ↦ ∫ s : ℝ, greenZeroKernel c d (t - s) * h s) ∧
      (∃ C₀ : ℝ, ∀ t : ℝ, |∫ s : ℝ, greenZeroKernel c d (t - s) * h s| ≤ C₀) ∧
      (∃ C₁ : ℝ, ∀ t : ℝ,
        |deriv (fun x : ℝ ↦ ∫ s : ℝ, greenZeroKernel c d (x - s) * h s) t| ≤ C₁) ∧
      (∀ t : ℝ, deriv (fun x : ℝ ↦ ∫ s : ℝ, greenZeroKernel c d (x - s) * h s) t =
        ∫ s : ℝ, greenZeroDeriv c d (t - s) * h s) := by
  rcases hb with ⟨M, hM⟩
  let u : ℝ → ℝ := fun t ↦ ∫ s : ℝ, greenZeroKernel c d (t - s) * h s
  let u' : ℝ → ℝ := fun t ↦ ∫ s : ℝ, greenZeroDeriv c d (t - s) * h s
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (u' t) t :=
    fun t ↦ hasDerivAt_integral_greenZeroKernel c d hd hc hM t
  have hu'_deriv : ∀ t : ℝ, HasDerivAt u' (c * u' t + d * u t - h t) t :=
    fun t ↦ hasDerivAt_integral_greenZeroDeriv c d hd hc hM t
  have hderiv_eq : ∀ t : ℝ, deriv u t = u' t := fun t ↦ (hu_deriv t).deriv
  have hu_diff : Differentiable ℝ u := fun t ↦ (hu_deriv t).differentiableAt
  have hu'_diff : Differentiable ℝ u' := fun t ↦ (hu'_deriv t).differentiableAt
  have hu''_cont : Continuous (fun t : ℝ ↦ c * u' t + d * u t - h t) :=
    ((continuous_const.mul hu'_diff.continuous).add (continuous_const.mul hu_diff.continuous)).sub
      hc
  have hderiv_u'_eq : deriv u' = fun t : ℝ ↦ c * u' t + d * u t - h t := by
    ext t
    exact (hu'_deriv t).deriv
  have hu'_c1 : ContDiff ℝ 1 u' :=
    contDiff_one_iff_deriv.mpr ⟨hu'_diff, by simpa [hderiv_u'_eq] using hu''_cont⟩
  have hdu_c1 : ContDiff ℝ 1 (deriv u) := by
    simpa [funext hderiv_eq] using hu'_c1
  have hu_c2 : ContDiff ℝ 2 u := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨hu_diff, fun hω ↦ by simp at hω, hdu_c1⟩
  have hbound0 : ∀ t : ℝ, |u t| ≤ M * ∫ s : ℝ, ‖greenZeroKernel c d s‖ := by
    intro t
    have hshift : Integrable (fun s : ℝ ↦ greenZeroKernel c d (t - s)) volume := by
      simpa [sub_eq_add_neg] using ((greenZeroKernel_integrable c d hd).comp_add_left t).comp_neg
    calc |u t| = ‖∫ s : ℝ, greenZeroKernel c d (t - s) * h s‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ s : ℝ, ‖greenZeroKernel c d (t - s) * h s‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s : ℝ, M * ‖greenZeroKernel c d (t - s)‖ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hshift.norm.const_mul M) (Eventually.of_forall fun s ↦ ?_)
          dsimp only
          rw [norm_mul, Real.norm_eq_abs, mul_comm M]
          exact mul_le_mul_of_nonneg_left (hM s) (abs_nonneg _)
      _ = M * ∫ s : ℝ, ‖greenZeroKernel c d s‖ := by
          rw [integral_const_mul]
          congr 1
          exact integral_sub_left_eq_self (fun s : ℝ ↦ ‖greenZeroKernel c d s‖) volume t
  have hbound1 : ∀ t : ℝ, |deriv u t| ≤ M * ∫ s : ℝ, ‖greenZeroDeriv c d s‖ := by
    intro t
    rw [hderiv_eq t]
    have hshift : Integrable (fun s : ℝ ↦ greenZeroDeriv c d (t - s)) volume := by
      simpa [sub_eq_add_neg] using ((greenZeroDeriv_integrable c d hd).comp_add_left t).comp_neg
    calc |u' t| = ‖∫ s : ℝ, greenZeroDeriv c d (t - s) * h s‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ s : ℝ, ‖greenZeroDeriv c d (t - s) * h s‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s : ℝ, M * ‖greenZeroDeriv c d (t - s)‖ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hshift.norm.const_mul M) (Eventually.of_forall fun s ↦ ?_)
          dsimp only
          rw [norm_mul, Real.norm_eq_abs, mul_comm M]
          exact mul_le_mul_of_nonneg_left (hM s) (abs_nonneg _)
      _ = M * ∫ s : ℝ, ‖greenZeroDeriv c d s‖ := by
          rw [integral_const_mul]
          congr 1
          exact integral_sub_left_eq_self (fun s : ℝ ↦ ‖greenZeroDeriv c d s‖) volume t
  exact ⟨hu_c2, ⟨_, hbound0⟩, ⟨_, hbound1⟩, hderiv_eq⟩

/-- Forward ODE inversion for `G₀`: `u'' - c u' - d u = -h` for bounded continuous `h`. -/
theorem greenZero_ode_of_continuous (c d : ℝ) (hd : 0 < d) {h : ℝ → ℝ} (hc : Continuous h)
    (hb : ∃ M : ℝ, ∀ t : ℝ, |h t| ≤ M) (t : ℝ) :
    deriv (deriv (fun x : ℝ ↦ ∫ s : ℝ, greenZeroKernel c d (x - s) * h s)) t -
      c * deriv (fun x : ℝ ↦ ∫ s : ℝ, greenZeroKernel c d (x - s) * h s) t -
      d * (∫ s : ℝ, greenZeroKernel c d (t - s) * h s) = -h t := by
  rcases hb with ⟨M, hM⟩
  have h1 := (greenZero_conv_deriv c d hd hc ⟨M, hM⟩).2.2.2
  have hderiv_fun : deriv (fun x : ℝ ↦ ∫ s : ℝ, greenZeroKernel c d (x - s) * h s) =
      fun x : ℝ ↦ ∫ s : ℝ, greenZeroDeriv c d (x - s) * h s := funext h1
  rw [hderiv_fun, (hasDerivAt_integral_greenZeroDeriv c d hd hc hM t).deriv]
  ring

/-! ### 4. Half-Line and Full-Line Integration by Parts for `HasWeakSecondDeriv` -/

private theorem tendsto_exp_sub_mul_atBot {α : ℝ} (hα : α < 0) (t : ℝ) {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ s : ℝ, |f s| ≤ C) :
    Tendsto (fun a : ℝ ↦ Real.exp (α * (t - a)) * f a) atBot (𝓝 0) := by
  have hneg : 0 < -α := neg_pos.mpr hα
  have hexp_lim : Tendsto (fun a : ℝ ↦ Real.exp (α * (t - a))) atBot (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hlin : Tendsto (fun a : ℝ ↦ (-α) * a + α * t) atBot atBot :=
      ((tendsto_const_mul_atBot_of_pos hneg).mpr tendsto_id).atBot_add tendsto_const_nhds
    refine hlin.congr (fun a ↦ by ring)
  refine squeeze_zero_norm (fun a ↦ ?_) (by simpa using hexp_lim.mul_const (max C 0))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (le_trans (hf a) (le_max_left C 0)) (Real.exp_pos _).le

private theorem tendsto_exp_sub_mul_atTop {α : ℝ} (hα : 0 < α) (t : ℝ) {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ s : ℝ, |f s| ≤ C) :
    Tendsto (fun b : ℝ ↦ Real.exp (α * (t - b)) * f b) atTop (𝓝 0) := by
  have hneg : -α < 0 := neg_lt_zero.mpr hα
  have hexp_lim : Tendsto (fun b : ℝ ↦ Real.exp (α * (t - b))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hlin : Tendsto (fun b : ℝ ↦ (-α) * b + α * t) atTop atBot :=
      ((tendsto_const_mul_atBot_of_neg hneg).mpr tendsto_id).atBot_add tendsto_const_nhds
    refine hlin.congr (fun b ↦ by ring)
  refine squeeze_zero_norm (fun b ↦ ?_) (by simpa using hexp_lim.mul_const (max C 0))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (le_trans (hf b) (le_max_left C 0)) (Real.exp_pos _).le

private theorem integral_Iic_exp_sub_mul_deriv {α : ℝ} (hα : α < 0) {ψ : ℝ → ℝ}
    (hc1 : ContDiff ℝ 1 ψ) {C₀ C₁ : ℝ} (hC₀ : ∀ s : ℝ, |ψ s| ≤ C₀)
    (hC₁ : ∀ s : ℝ, |deriv ψ s| ≤ C₁) (t : ℝ) :
    ∫ s in Iic t, Real.exp (α * (t - s)) * deriv ψ s =
      ψ t + α * ∫ s in Iic t, Real.exp (α * (t - s)) * ψ s := by
  let u : ℝ → ℝ := fun s ↦ Real.exp (α * (t - s))
  let u' : ℝ → ℝ := fun s ↦ -α * Real.exp (α * (t - s))
  have hu : ∀ s ∈ Iio t, HasDerivAt u (u' s) s := fun s _ ↦ by
    have hmul : HasDerivAt (fun x : ℝ ↦ α * (t - x)) (-α) s := by
      simpa using ((hasDerivAt_id s).const_sub t).const_mul α
    convert hmul.exp using 1
    ring
  have hψ : ∀ s ∈ Iio t, HasDerivAt ψ (deriv ψ s) s :=
    fun s _ ↦ (hc1.differentiable one_ne_zero s).hasDerivAt
  have huv' : IntegrableOn (u * deriv ψ) (Iic t) :=
    integrableOn_exp_sub_mul_Iic hα (hc1.continuous_deriv le_rfl).aestronglyMeasurable
      (Eventually.of_forall hC₁) t
  have hu'v : IntegrableOn (u' * ψ) (Iic t) :=
    IntegrableOn.congr_fun
      ((integrableOn_exp_sub_mul_Iic hα hc1.continuous.aestronglyMeasurable
        (Eventually.of_forall hC₀) t).const_mul (-α))
      (fun s _ ↦ by dsimp [u']; ring) measurableSet_Iic
  have hzero : Tendsto (u * ψ) (𝓝[<] t) (𝓝 (ψ t)) := by
    have hcont : Continuous (u * ψ) := (by fun_prop : Continuous u).mul hc1.continuous
    have hval : (u * ψ) t = ψ t := by simp [u]
    exact hval ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hbot : Tendsto (u * ψ) atBot (𝓝 0) :=
    tendsto_exp_sub_mul_atBot hα t hC₀
  have hibp := integral_Iic_mul_deriv_eq_deriv_mul hu hψ huv' hu'v hzero hbot
  have hneg : -∫ s in Iic t, u' s * ψ s = α * ∫ s in Iic t, Real.exp (α * (t - s)) * ψ s := by
    rw [← integral_const_mul, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
    dsimp [u']
    ring
  rw [hibp, sub_zero, sub_eq_add_neg, hneg]

private theorem integral_Ioi_exp_sub_mul_deriv {α : ℝ} (hα : 0 < α) {ψ : ℝ → ℝ}
    (hc1 : ContDiff ℝ 1 ψ) {C₀ C₁ : ℝ} (hC₀ : ∀ s : ℝ, |ψ s| ≤ C₀)
    (hC₁ : ∀ s : ℝ, |deriv ψ s| ≤ C₁) (t : ℝ) :
    ∫ s in Ioi t, Real.exp (α * (t - s)) * deriv ψ s =
      -ψ t + α * ∫ s in Ioi t, Real.exp (α * (t - s)) * ψ s := by
  let u : ℝ → ℝ := fun s ↦ Real.exp (α * (t - s))
  let u' : ℝ → ℝ := fun s ↦ -α * Real.exp (α * (t - s))
  have hu : ∀ s ∈ Ioi t, HasDerivAt u (u' s) s := fun s _ ↦ by
    have hmul : HasDerivAt (fun x : ℝ ↦ α * (t - x)) (-α) s := by
      simpa using ((hasDerivAt_id s).const_sub t).const_mul α
    convert hmul.exp using 1
    ring
  have hψ : ∀ s ∈ Ioi t, HasDerivAt ψ (deriv ψ s) s :=
    fun s _ ↦ (hc1.differentiable one_ne_zero s).hasDerivAt
  have huv' : IntegrableOn (u * deriv ψ) (Ioi t) :=
    integrableOn_exp_sub_mul_Ioi hα (hc1.continuous_deriv le_rfl).aestronglyMeasurable
      (Eventually.of_forall hC₁) t
  have hu'v : IntegrableOn (u' * ψ) (Ioi t) :=
    IntegrableOn.congr_fun
      ((integrableOn_exp_sub_mul_Ioi hα hc1.continuous.aestronglyMeasurable
        (Eventually.of_forall hC₀) t).const_mul (-α))
      (fun s _ ↦ by dsimp [u']; ring) measurableSet_Ioi
  have hzero : Tendsto (u * ψ) (𝓝[>] t) (𝓝 (ψ t)) := by
    have hcont : Continuous (u * ψ) := (by fun_prop : Continuous u).mul hc1.continuous
    have hval : (u * ψ) t = ψ t := by simp [u]
    exact hval ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htop : Tendsto (u * ψ) atTop (𝓝 0) :=
    tendsto_exp_sub_mul_atTop hα t hC₀
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hψ huv' hu'v hzero htop
  have hneg : -∫ s in Ioi t, u' s * ψ s = α * ∫ s in Ioi t, Real.exp (α * (t - s)) * ψ s := by
    rw [← integral_const_mul, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    dsimp [u']
    ring
  rw [hibp, zero_sub, sub_eq_add_neg, hneg]

private theorem intervalIntegral_mul_weakSecondDeriv_eq {ψ ψ'' u : ℝ → ℝ}
    (hw : HasWeakSecondDeriv ψ ψ'') (hu : ContDiff ℝ 1 u) {a b : ℝ} (hab : a ≤ b) :
    ∫ s in a..b, u s * ψ'' s =
      u b * deriv ψ b - u a * deriv ψ a - ∫ s in a..b, deriv u s * deriv ψ s := by
  rcases hw with ⟨_, _, _, hloc, _, hftc⟩
  have hint_iv : IntervalIntegrable ψ'' volume a b :=
    intervalIntegrable_iff.mpr <| (hloc.integrableOn_isCompact isCompact_uIcc).mono_set
      uIoc_subset_uIcc
  let g : ℝ → ℝ := fun x ↦ deriv ψ a + ∫ s in a..x, ψ'' s
  have hg_eq : Set.EqOn g (deriv ψ) (uIcc a b) := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    dsimp [g]
    linarith [hftc a x hx.1]
  have hg_ac : AbsolutelyContinuousOnInterval g a b :=
    (contDiffOn_const.absolutelyContinuousOnInterval).add
      (hint_iv.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hdψ_ac : AbsolutelyContinuousOnInterval (deriv ψ) a b := hg_ac.congr hg_eq
  have hu_ac : AbsolutelyContinuousOnInterval u a b :=
    hu.contDiffOn.absolutelyContinuousOnInterval
  have hibp := hu_ac.integral_mul_deriv_eq_deriv_mul hdψ_ac
  have hcongr : ∫ s in a..b, u s * ψ'' s = ∫ s in a..b, u s * deriv (deriv ψ) s := by
    refine intervalIntegral.integral_congr_ae ?_
    have hna : ∀ᵐ s ∂volume, s ≠ a := by simp [ae_iff, measure_singleton]
    have hnb : ∀ᵐ s ∂volume, s ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc, hna, hnb] with s hs _ hsb
    intro hs_mem
    rw [uIoc_of_le hab] at hs_mem
    have hs_oo : s ∈ Ioo a b := ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hsb⟩
    have hg_der : HasDerivAt g (ψ'' s) s := (hs a).const_add (deriv ψ a)
    have hder_eq : deriv g s = deriv (deriv ψ) s := by
      have hev : g =ᶠ[𝓝 s] deriv ψ := by
        filter_upwards [Ioo_mem_nhds hs_oo.1 hs_oo.2] with y hy
        exact hg_eq (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hy)
      exact hev.deriv_eq
    rw [← hder_eq, hg_der.deriv]
  rw [hcongr, hibp]

private theorem integral_Iic_exp_sub_mul_secondDeriv {α : ℝ} (hα : α < 0) {ψ ψ'' : ℝ → ℝ}
    (hw : HasWeakSecondDeriv ψ ψ'') (t : ℝ) :
    ∫ s in Iic t, Real.exp (α * (t - s)) * ψ'' s =
      deriv ψ t + α * ψ t + α ^ 2 * ∫ s in Iic t, Real.exp (α * (t - s)) * ψ s := by
  have hw0 := hw
  rcases hw with ⟨hc1, ⟨C₀, hC₀⟩, ⟨C₁, hC₁⟩, hloc, ⟨M, hM⟩, _⟩
  let u : ℝ → ℝ := fun s ↦ Real.exp (α * (t - s))
  have hu_c1 : ContDiff ℝ 1 u := by
    change ContDiff ℝ 1 (fun s : ℝ ↦ Real.exp (α * (t - s)))
    fun_prop
  have hu_deriv : ∀ s : ℝ, deriv u s = -α * Real.exp (α * (t - s)) := fun s ↦ by
    have hmul : HasDerivAt (fun x : ℝ ↦ α * (t - x)) (-α) s := by
      simpa using ((hasDerivAt_id s).const_sub t).const_mul α
    simpa [u, mul_comm] using hmul.exp.deriv
  have hint_l : IntegrableOn (fun s : ℝ ↦ Real.exp (α * (t - s)) * ψ'' s) (Iic t) :=
    integrableOn_exp_sub_mul_Iic hα hloc.aestronglyMeasurable hM t
  have hint_r : IntegrableOn (fun s : ℝ ↦ Real.exp (α * (t - s)) * deriv ψ s) (Iic t) :=
    integrableOn_exp_sub_mul_Iic hα (hc1.continuous_deriv le_rfl).aestronglyMeasurable
      (Eventually.of_forall hC₁) t
  have hlim_l : Tendsto (fun a : ℝ ↦ ∫ s in a..t, Real.exp (α * (t - s)) * ψ'' s)
      atBot (𝓝 (∫ s in Iic t, Real.exp (α * (t - s)) * ψ'' s)) :=
    intervalIntegral_tendsto_integral_Iic t hint_l tendsto_id
  have hlim_int : Tendsto (fun a : ℝ ↦ ∫ s in a..t, Real.exp (α * (t - s)) * deriv ψ s)
      atBot (𝓝 (∫ s in Iic t, Real.exp (α * (t - s)) * deriv ψ s)) :=
    intervalIntegral_tendsto_integral_Iic t hint_r tendsto_id
  have hlim_bd := tendsto_exp_sub_mul_atBot hα t hC₁
  have hlim_r : Tendsto (fun a : ℝ ↦
        deriv ψ t - Real.exp (α * (t - a)) * deriv ψ a +
          α * ∫ s in a..t, Real.exp (α * (t - s)) * deriv ψ s)
      atBot (𝓝 (deriv ψ t - 0 + α * ∫ s in Iic t, Real.exp (α * (t - s)) * deriv ψ s)) :=
    (tendsto_const_nhds.sub hlim_bd).add (tendsto_const_nhds.mul hlim_int)
  have hev : ∀ᶠ a in atBot,
      ∫ s in a..t, Real.exp (α * (t - s)) * ψ'' s =
        deriv ψ t - Real.exp (α * (t - a)) * deriv ψ a +
          α * ∫ s in a..t, Real.exp (α * (t - s)) * deriv ψ s := by
    refine Filter.eventually_atBot.mpr ⟨t, fun a hat ↦ ?_⟩
    have hibp := intervalIntegral_mul_weakSecondDeriv_eq hw0 hu_c1 hat
    have hut : u t = 1 := by simp [u]
    have hsplit : ∫ s in a..t, deriv u s * deriv ψ s =
        -α * ∫ s in a..t, Real.exp (α * (t - s)) * deriv ψ s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hu_deriv s]
      ring
    rw [hibp, hut, one_mul, hsplit]
    dsimp [u]
    ring
  have heq := tendsto_nhds_unique_of_eventuallyEq hlim_l hlim_r hev
  rw [heq, sub_zero, integral_Iic_exp_sub_mul_deriv hα hc1 hC₀ hC₁ t]
  ring

private theorem integral_Ioi_exp_sub_mul_secondDeriv {α : ℝ} (hα : 0 < α) {ψ ψ'' : ℝ → ℝ}
    (hw : HasWeakSecondDeriv ψ ψ'') (t : ℝ) :
    ∫ s in Ioi t, Real.exp (α * (t - s)) * ψ'' s =
      -deriv ψ t - α * ψ t + α ^ 2 * ∫ s in Ioi t, Real.exp (α * (t - s)) * ψ s := by
  have hw0 := hw
  rcases hw with ⟨hc1, ⟨C₀, hC₀⟩, ⟨C₁, hC₁⟩, hloc, ⟨M, hM⟩, _⟩
  let u : ℝ → ℝ := fun s ↦ Real.exp (α * (t - s))
  have hu_c1 : ContDiff ℝ 1 u := by
    change ContDiff ℝ 1 (fun s : ℝ ↦ Real.exp (α * (t - s)))
    fun_prop
  have hu_deriv : ∀ s : ℝ, deriv u s = -α * Real.exp (α * (t - s)) := fun s ↦ by
    have hmul : HasDerivAt (fun x : ℝ ↦ α * (t - x)) (-α) s := by
      simpa using ((hasDerivAt_id s).const_sub t).const_mul α
    simpa [u, mul_comm] using hmul.exp.deriv
  have hint_l : IntegrableOn (fun s : ℝ ↦ Real.exp (α * (t - s)) * ψ'' s) (Ioi t) :=
    integrableOn_exp_sub_mul_Ioi hα hloc.aestronglyMeasurable hM t
  have hint_r : IntegrableOn (fun s : ℝ ↦ Real.exp (α * (t - s)) * deriv ψ s) (Ioi t) :=
    integrableOn_exp_sub_mul_Ioi hα (hc1.continuous_deriv le_rfl).aestronglyMeasurable
      (Eventually.of_forall hC₁) t
  have hlim_l : Tendsto (fun b : ℝ ↦ ∫ s in t..b, Real.exp (α * (t - s)) * ψ'' s)
      atTop (𝓝 (∫ s in Ioi t, Real.exp (α * (t - s)) * ψ'' s)) :=
    intervalIntegral_tendsto_integral_Ioi t hint_l tendsto_id
  have hlim_int : Tendsto (fun b : ℝ ↦ ∫ s in t..b, Real.exp (α * (t - s)) * deriv ψ s)
      atTop (𝓝 (∫ s in Ioi t, Real.exp (α * (t - s)) * deriv ψ s)) :=
    intervalIntegral_tendsto_integral_Ioi t hint_r tendsto_id
  have hlim_bd := tendsto_exp_sub_mul_atTop hα t hC₁
  have hlim_r : Tendsto (fun b : ℝ ↦
        Real.exp (α * (t - b)) * deriv ψ b - deriv ψ t +
          α * ∫ s in t..b, Real.exp (α * (t - s)) * deriv ψ s)
      atTop (𝓝 (0 - deriv ψ t + α * ∫ s in Ioi t, Real.exp (α * (t - s)) * deriv ψ s)) :=
    (hlim_bd.sub tendsto_const_nhds).add (tendsto_const_nhds.mul hlim_int)
  have hev : ∀ᶠ b in atTop,
      ∫ s in t..b, Real.exp (α * (t - s)) * ψ'' s =
        Real.exp (α * (t - b)) * deriv ψ b - deriv ψ t +
          α * ∫ s in t..b, Real.exp (α * (t - s)) * deriv ψ s := by
    refine Filter.eventually_atTop.mpr ⟨t, fun b htb ↦ ?_⟩
    have hibp := intervalIntegral_mul_weakSecondDeriv_eq hw0 hu_c1 htb
    have hut : u t = 1 := by simp [u]
    have hsplit : ∫ s in t..b, deriv u s * deriv ψ s =
        -α * ∫ s in t..b, Real.exp (α * (t - s)) * deriv ψ s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hu_deriv s]
      ring
    rw [hibp, hut, one_mul, hsplit]
    dsimp [u]
    ring
  have heq := tendsto_nhds_unique_of_eventuallyEq hlim_l hlim_r hev
  rw [heq, zero_sub, integral_Ioi_exp_sub_mul_deriv hα hc1 hC₀ hC₁ t]
  ring

private theorem setIntegral_Iic_greenZeroKernel_eq (c d : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    ∫ s in Iic t, greenZeroKernel c d (t - s) * f s =
      (g0Lambda2 c d - g0Lambda1 c d)⁻¹ *
        ∫ s in Iic t, Real.exp (g0Lambda1 c d * (t - s)) * f s := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
  rw [greenZeroKernel_apply,
    ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (sub_nonneg.mpr (mem_Iic.mp hs))))]
  ring

private theorem setIntegral_Ioi_greenZeroKernel_eq (c d : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    ∫ s in Ioi t, greenZeroKernel c d (t - s) * f s =
      (g0Lambda2 c d - g0Lambda1 c d)⁻¹ *
        ∫ s in Ioi t, Real.exp (g0Lambda2 c d * (t - s)) * f s := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  rw [greenZeroKernel_apply,
    ite_eq_right_iff.mpr (fun hle ↦ False.elim ((sub_neg.mpr (mem_Ioi.mp hs)).not_ge hle))]
  ring

private theorem setIntegral_Iic_greenZeroDeriv_eq (c d : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    ∫ s in Iic t, greenZeroDeriv c d (t - s) * f s =
      (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * g0Lambda1 c d *
        ∫ s in Iic t, Real.exp (g0Lambda1 c d * (t - s)) * f s := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
  rw [greenZeroDeriv_apply,
    ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (sub_nonneg.mpr (mem_Iic.mp hs))))]
  ring

private theorem setIntegral_Ioi_greenZeroDeriv_eq (c d : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    ∫ s in Ioi t, greenZeroDeriv c d (t - s) * f s =
      (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * g0Lambda2 c d *
        ∫ s in Ioi t, Real.exp (g0Lambda2 c d * (t - s)) * f s := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  rw [greenZeroDeriv_apply,
    ite_eq_right_iff.mpr (fun hle ↦ False.elim ((sub_neg.mpr (mem_Ioi.mp hs)).not_ge hle))]
  ring

theorem integral_Iic_greenZeroKernel_mul_deriv (c d : ℝ) (hd : 0 < d) {ψ : ℝ → ℝ}
    (hc1 : ContDiff ℝ 1 ψ) (hb0 : ∃ C₀ : ℝ, ∀ s : ℝ, |ψ s| ≤ C₀)
    (hb1 : ∃ C₁ : ℝ, ∀ s : ℝ, |deriv ψ s| ≤ C₁) (t : ℝ) :
    ∫ s in Iic t, greenZeroKernel c d (t - s) * deriv ψ s =
      (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * ψ t +
        ∫ s in Iic t, greenZeroDeriv c d (t - s) * ψ s := by
  rcases hb0 with ⟨C₀, hC₀⟩
  rcases hb1 with ⟨C₁, hC₁⟩
  rw [setIntegral_Iic_greenZeroKernel_eq, setIntegral_Iic_greenZeroDeriv_eq,
    integral_Iic_exp_sub_mul_deriv (g0Lambda1_neg c d hd) hc1 hC₀ hC₁ t]
  ring

theorem integral_Ioi_greenZeroKernel_mul_deriv (c d : ℝ) (hd : 0 < d) {ψ : ℝ → ℝ}
    (hc1 : ContDiff ℝ 1 ψ) (hb0 : ∃ C₀ : ℝ, ∀ s : ℝ, |ψ s| ≤ C₀)
    (hb1 : ∃ C₁ : ℝ, ∀ s : ℝ, |deriv ψ s| ≤ C₁) (t : ℝ) :
    ∫ s in Ioi t, greenZeroKernel c d (t - s) * deriv ψ s =
      -((g0Lambda2 c d - g0Lambda1 c d)⁻¹ * ψ t) +
        ∫ s in Ioi t, greenZeroDeriv c d (t - s) * ψ s := by
  rcases hb0 with ⟨C₀, hC₀⟩
  rcases hb1 with ⟨C₁, hC₁⟩
  rw [setIntegral_Ioi_greenZeroKernel_eq, setIntegral_Ioi_greenZeroDeriv_eq,
    integral_Ioi_exp_sub_mul_deriv (g0Lambda2_pos c d hd) hc1 hC₀ hC₁ t]
  ring

theorem integral_greenZeroKernel_mul_deriv (c d : ℝ) (hd : 0 < d) {ψ : ℝ → ℝ}
    (hc1 : ContDiff ℝ 1 ψ) (hb0 : ∃ C₀ : ℝ, ∀ s : ℝ, |ψ s| ≤ C₀)
    (hb1 : ∃ C₁ : ℝ, ∀ s : ℝ, |deriv ψ s| ≤ C₁) (t : ℝ) :
    ∫ s : ℝ, greenZeroKernel c d (t - s) * deriv ψ s =
      ∫ s : ℝ, greenZeroDeriv c d (t - s) * ψ s := by
  rcases hb0 with ⟨C₀, hC₀⟩
  rcases hb1 with ⟨C₁, hC₁⟩
  have hint_l := integrable_greenZeroKernel_comp_sub_mul c d hd
    (hc1.continuous_deriv le_rfl).aestronglyMeasurable (Eventually.of_forall hC₁) t
  have hint_r := integrable_greenZeroDeriv_comp_sub_mul c d hd
    hc1.continuous.aestronglyMeasurable (Eventually.of_forall hC₀) t
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := t) hint_l.integrableOn hint_l.integrableOn,
    ← intervalIntegral.integral_Iic_add_Ioi (b := t) hint_r.integrableOn hint_r.integrableOn,
    integral_Iic_greenZeroKernel_mul_deriv c d hd hc1 ⟨C₀, hC₀⟩ ⟨C₁, hC₁⟩ t,
    integral_Ioi_greenZeroKernel_mul_deriv c d hd hc1 ⟨C₀, hC₀⟩ ⟨C₁, hC₁⟩ t]
  ring

theorem integral_Iic_greenZeroKernel_mul_secondDeriv (c d : ℝ) (hd : 0 < d) {ψ ψ'' : ℝ → ℝ}
    (hw : HasWeakSecondDeriv ψ ψ'') (t : ℝ) :
    ∫ s in Iic t, greenZeroKernel c d (t - s) * ψ'' s =
      (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * deriv ψ t +
        (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * g0Lambda1 c d * ψ t +
        c * (∫ s in Iic t, greenZeroDeriv c d (t - s) * ψ s) +
        d * (∫ s in Iic t, greenZeroKernel c d (t - s) * ψ s) := by
  rw [setIntegral_Iic_greenZeroKernel_eq, setIntegral_Iic_greenZeroDeriv_eq,
    setIntegral_Iic_greenZeroKernel_eq,
    integral_Iic_exp_sub_mul_secondDeriv (g0Lambda1_neg c d hd) hw t]
  have hchar := g0Lambda1_char c d hd.le
  linear_combination
    (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * (∫ s in Iic t, Real.exp (g0Lambda1 c d * (t - s)) * ψ s) *
      hchar

theorem integral_Ioi_greenZeroKernel_mul_secondDeriv (c d : ℝ) (hd : 0 < d) {ψ ψ'' : ℝ → ℝ}
    (hw : HasWeakSecondDeriv ψ ψ'') (t : ℝ) :
    ∫ s in Ioi t, greenZeroKernel c d (t - s) * ψ'' s =
      -((g0Lambda2 c d - g0Lambda1 c d)⁻¹ * deriv ψ t) -
        (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * g0Lambda2 c d * ψ t +
        c * (∫ s in Ioi t, greenZeroDeriv c d (t - s) * ψ s) +
        d * (∫ s in Ioi t, greenZeroKernel c d (t - s) * ψ s) := by
  rw [setIntegral_Ioi_greenZeroKernel_eq, setIntegral_Ioi_greenZeroDeriv_eq,
    setIntegral_Ioi_greenZeroKernel_eq,
    integral_Ioi_exp_sub_mul_secondDeriv (g0Lambda2_pos c d hd) hw t]
  have hchar := g0Lambda2_char c d hd.le
  linear_combination
    (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * (∫ s in Ioi t, Real.exp (g0Lambda2 c d * (t - s)) * ψ s) *
      hchar

theorem integral_greenZeroKernel_mul_secondDeriv (c d : ℝ) (hd : 0 < d) {ψ ψ'' : ℝ → ℝ}
    (hw : HasWeakSecondDeriv ψ ψ'') (t : ℝ) :
    ∫ s : ℝ, greenZeroKernel c d (t - s) * ψ'' s =
      -ψ t + c * (∫ s : ℝ, greenZeroKernel c d (t - s) * deriv ψ s) +
        d * (∫ s : ℝ, greenZeroKernel c d (t - s) * ψ s) := by
  have hw0 := hw
  rcases hw with ⟨hc1, ⟨C₀, hC₀⟩, ⟨C₁, hC₁⟩, hloc, ⟨M, hM⟩, _⟩
  have hint_gψ'' : Integrable (fun s : ℝ ↦ greenZeroKernel c d (t - s) * ψ'' s) volume :=
    integrable_greenZeroKernel_comp_sub_mul c d hd hloc.aestronglyMeasurable hM t
  have hint_g'ψ : Integrable (fun s : ℝ ↦ greenZeroDeriv c d (t - s) * ψ s) volume :=
    integrable_greenZeroDeriv_comp_sub_mul c d hd hc1.continuous.aestronglyMeasurable
      (Eventually.of_forall hC₀) t
  have hint_gψ : Integrable (fun s : ℝ ↦ greenZeroKernel c d (t - s) * ψ s) volume :=
    integrable_greenZeroKernel_comp_sub_mul c d hd hc1.continuous.aestronglyMeasurable
      (Eventually.of_forall hC₀) t
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := t) hint_gψ''.integrableOn
      hint_gψ''.integrableOn,
    integral_Iic_greenZeroKernel_mul_secondDeriv c d hd hw0 t,
    integral_Ioi_greenZeroKernel_mul_secondDeriv c d hd hw0 t]
  have hadd1 : (∫ s in Iic t, greenZeroDeriv c d (t - s) * ψ s) +
      (∫ s in Ioi t, greenZeroDeriv c d (t - s) * ψ s) =
      ∫ s : ℝ, greenZeroDeriv c d (t - s) * ψ s :=
    intervalIntegral.integral_Iic_add_Ioi hint_g'ψ.integrableOn hint_g'ψ.integrableOn
  have hadd2 : (∫ s in Iic t, greenZeroKernel c d (t - s) * ψ s) +
      (∫ s in Ioi t, greenZeroKernel c d (t - s) * ψ s) =
      ∫ s : ℝ, greenZeroKernel c d (t - s) * ψ s :=
    intervalIntegral.integral_Iic_add_Ioi hint_gψ.integrableOn hint_gψ.integrableOn
  have hderiv_id := integral_greenZeroKernel_mul_deriv c d hd hc1 ⟨C₀, hC₀⟩ ⟨C₁, hC₁⟩ t
  have hΔ : g0Lambda2 c d - g0Lambda1 c d ≠ 0 := (g0Lambda2_sub_g0Lambda1_pos c d hd).ne'
  have hinv : (g0Lambda2 c d - g0Lambda1 c d)⁻¹ * (g0Lambda2 c d - g0Lambda1 c d) = 1 :=
    inv_mul_cancel₀ hΔ
  rw [hderiv_id, ← hadd1, ← hadd2]
  linear_combination -(ψ t) * hinv

/-- Integration-by-parts identity `G₀ * (-L₀ ψ) = ψ` for functions with weak second derivative.
-/
theorem greenZero_ibp_identity (c d : ℝ) (hd : 0 < d) {ψ ψ'' : ℝ → ℝ}
    (hw : HasWeakSecondDeriv ψ ψ'') (t : ℝ) :
    ∫ s : ℝ, greenZeroKernel c d (t - s) * (-ψ'' s + c * deriv ψ s + d * ψ s) = ψ t := by
  have hw0 := hw
  rcases hw with ⟨hc1, ⟨C₀, hC₀⟩, ⟨C₁, hC₁⟩, hloc, ⟨M, hM⟩, _⟩
  have h1 : Integrable (fun s : ℝ ↦ -(greenZeroKernel c d (t - s) * ψ'' s)) volume :=
    (integrable_greenZeroKernel_comp_sub_mul c d hd hloc.aestronglyMeasurable hM t).neg
  have h2 : Integrable (fun s : ℝ ↦ c * (greenZeroKernel c d (t - s) * deriv ψ s)) volume :=
    (integrable_greenZeroKernel_comp_sub_mul c d hd
      (hc1.continuous_deriv le_rfl).aestronglyMeasurable (Eventually.of_forall hC₁) t).const_mul c
  have h3 : Integrable (fun s : ℝ ↦ d * (greenZeroKernel c d (t - s) * ψ s)) volume :=
    (integrable_greenZeroKernel_comp_sub_mul c d hd hc1.continuous.aestronglyMeasurable
      (Eventually.of_forall hC₀) t).const_mul d
  have h12 : Integrable (fun s : ℝ ↦
      -(greenZeroKernel c d (t - s) * ψ'' s) +
        c * (greenZeroKernel c d (t - s) * deriv ψ s)) volume := h1.add h2
  have hsplit : (fun s : ℝ ↦ greenZeroKernel c d (t - s) * (-ψ'' s + c * deriv ψ s + d * ψ s)) =
      fun s : ℝ ↦
        (-(greenZeroKernel c d (t - s) * ψ'' s) +
          c * (greenZeroKernel c d (t - s) * deriv ψ s)) +
          d * (greenZeroKernel c d (t - s) * ψ s) := by
    ext s
    ring
  rw [hsplit]
  rw [integral_add h12 h3, integral_add h1 h2, integral_neg, integral_const_mul,
    integral_const_mul, integral_greenZeroKernel_mul_secondDeriv c d hd hw0 t]
  ring

end

end Papers.arxiv_2304_04847
