module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Haine, "On a generalization of Jacobi's
   elegantissima", arXiv:2305.06717, https://arxiv.org/abs/2305.06717, DOI:
   https://doi.org/10.1016/j.physd.2023.133894. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.ImaginaryTransform
public import Papers.arxiv_2305_06717.PendulumMotions

import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.ThetaProducts
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.QPochhammer

/-!
# Imaginary-Time Pendulum Motions and Complex Jacobi Shift Identities

Lean formalization (under standard Lean axioms) of the imaginary-time complementary motion identity
from Section 2 (`line 125`) and the combined quarter-period / Jacobi imaginary-transformation
formulas from Sections 3 and 4 of Luc Haine,
*"On a generalization of Jacobi's elegantissima"* (`arXiv:2305.06717`).

* **Quarter-period `+ K` shifts on the horizontal strip**: `complexJacobiSn_add_legendreK`,
  `complexJacobiCn_add_legendreK`, and `complexJacobiDn_add_legendreK`.
* **Combined quarter-period and imaginary transformations**:
  `complexJacobiSn_sub_legendreK_eq_imaginary`,
  `complexJacobiDn_sub_legendreK_eq_imaginary`, and
  `complexJacobiCn_sub_legendreK_eq_imaginary`.
* **Complex arcsine and complex oscillatory pendulum motion**: `complexArcsin` with real-axis
  restriction, sine/cosine formulas, and slit-plane derivative; `oscillatoryMotionC`, its complex
  second-order pendulum ODE on the analytic domain containing both `ℝ` and
  `K √R + i (-K' √R, K' √R)`, and the imaginary-time complementary motion identity
  `φ(i t + K √R) - π = ϕ(t)` for `|t| ≤ K'(k) √R`.

## Main declarations

* Strip `+ K` shifts: `Pendulum.complexJacobiSn_add_legendreK`,
  `Pendulum.complexJacobiCn_add_legendreK`, `Pendulum.complexJacobiDn_add_legendreK`.
* Shifted imaginary-time identities: `Pendulum.complexJacobiSn_sub_legendreK_eq_imaginary`,
  `Pendulum.complexJacobiDn_sub_legendreK_eq_imaginary`,
  `Pendulum.complexJacobiCn_sub_legendreK_eq_imaginary`.
* Complex arcsine: `Pendulum.complexArcsin`, `Pendulum.complexArcsin_def`,
  `Pendulum.complexArcsin_ofReal`, `Pendulum.sin_complexArcsin`, `Pendulum.cos_complexArcsin`,
  `Pendulum.hasDerivAt_complexArcsin`.
* Complex oscillatory motion and imaginary-time complementary motion:
  `Pendulum.oscillatoryMotionC`, `Pendulum.oscillatoryMotionC_def`,
  `Pendulum.oscillatoryMotionC_ofReal`, `Pendulum.hasDerivAt_oscillatoryMotionC`,
  `Pendulum.hasDerivAt_deriv_oscillatoryMotionC`,
  `Pendulum.oscillatoryMotionC_imag_sub_pi_eq_complementaryMotion`.

## Source correspondence

Coverage of `main.tex`:
* Section 2, imaginary-time complementary motion (`line 125`):
  `Pendulum.oscillatoryMotionC`, `Pendulum.oscillatoryMotionC_ofReal`,
  `Pendulum.hasDerivAt_oscillatoryMotionC`, `Pendulum.hasDerivAt_deriv_oscillatoryMotionC`,
  `Pendulum.oscillatoryMotionC_imag_sub_pi_eq_complementaryMotion`.
* Section 3, `\label{pisn}` and `\label{pidn}` (`lines 176–191`):
  `Pendulum.complexJacobiSn_sub_legendreK_eq_imaginary`,
  `Pendulum.complexJacobiDn_sub_legendreK_eq_imaginary`.
* Section 4, `\label{picn}` (`lines 236–243`):
  `Pendulum.complexJacobiCn_sub_legendreK_eq_imaginary`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_06717

namespace Pendulum

open Complex Filter JacobiElliptic Set Topology TauCeti TauCeti.Real
open scoped Real

/-! ### 1. Quarter-period `+ K` shifts and combined imaginary-time formulas -/

/-- Quarter-period shift `sn(z + K, k) = cn(z, k) / dn(z, k)` on the horizontal strip
`{z : ℂ | |z.im| < legendreK (complementaryModulus k)}` for `0 < k < 1`. -/
theorem complexJacobiSn_add_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz : |z.im| < legendreK (complementaryModulus k)) :
    complexJacobiSn k (z + (legendreK k : ℂ)) =
      complexJacobiCn k z / complexJacobiDn k z := by
  have hrew : z + (legendreK k : ℂ) = (z - (legendreK k : ℂ)) + 2 * (legendreK k : ℂ) := by ring
  rw [hrew, complexJacobiSn_add_two_mul_legendreK, complexJacobiSn_sub_legendreK hk0 hk1 hz]
  ring

/-- Quarter-period shift `cn(z + K, k) = -k' sn(z, k) / dn(z, k)` on the horizontal strip
`{z : ℂ | |z.im| < legendreK (complementaryModulus k)}` for `0 < k < 1`. -/
theorem complexJacobiCn_add_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz : |z.im| < legendreK (complementaryModulus k)) :
    complexJacobiCn k (z + (legendreK k : ℂ)) =
      -(complementaryModulus k : ℂ) * complexJacobiSn k z / complexJacobiDn k z := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hrew : z + (legendreK k : ℂ) = (z - (legendreK k : ℂ)) + 2 * (legendreK k : ℂ) := by ring
  rw [hrew, complexJacobiCn_add_two_mul_legendreK hk, complexJacobiCn_sub_legendreK hk0 hk1 hz]
  ring

/-- Quarter-period shift `dn(z + K, k) = k' / dn(z, k)` on the horizontal strip
`{z : ℂ | |z.im| < legendreK (complementaryModulus k)}` for `0 < k < 1`. -/
theorem complexJacobiDn_add_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz : |z.im| < legendreK (complementaryModulus k)) :
    complexJacobiDn k (z + (legendreK k : ℂ)) =
      (complementaryModulus k : ℂ) / complexJacobiDn k z := by
  have hrew : z + (legendreK k : ℂ) = (z - (legendreK k : ℂ)) + 2 * (legendreK k : ℂ) := by ring
  rw [hrew, complexJacobiDn_add_two_mul_legendreK, complexJacobiDn_sub_legendreK hk0 hk1 hz]

/-- Combined quarter-period and Jacobi imaginary transformation:
`sn(z - K, k) = -(1 / k) dn(i z + K', k')` on `{z : ℂ | |z.im| < K'(k) ∧ |z.re| < K(k)}` for
`0 < k < 1`. -/
theorem complexJacobiSn_sub_legendreK_eq_imaginary {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz_im : |z.im| < legendreK (complementaryModulus k))
    (hz_re : |z.re| < legendreK k) :
    complexJacobiSn k (z - (legendreK k : ℂ)) =
      -(1 / (k : ℂ)) * complexJacobiDn (complementaryModulus k)
        (Complex.I * z + (legendreK (complementaryModulus k) : ℂ)) := by
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk0.ne'
  rw [complexJacobiSn_sub_legendreK hk0 hk1 hz_im,
    complexJacobiDn_I_mul_add_legendreK_compl hk0 hk1 hz_im hz_re]
  field_simp [hk_ne]

/-- Combined quarter-period and Jacobi imaginary transformation:
`dn(z - K, k) = k' sn(i z + K', k')` on `{z : ℂ | |z.im| < K'(k) ∧ |z.re| < K(k)}` for
`0 < k < 1`. -/
theorem complexJacobiDn_sub_legendreK_eq_imaginary {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz_im : |z.im| < legendreK (complementaryModulus k))
    (hz_re : |z.re| < legendreK k) :
    complexJacobiDn k (z - (legendreK k : ℂ)) =
      (complementaryModulus k : ℂ) * complexJacobiSn (complementaryModulus k)
        (Complex.I * z + (legendreK (complementaryModulus k) : ℂ)) := by
  rw [complexJacobiDn_sub_legendreK hk0 hk1 hz_im,
    complexJacobiSn_I_mul_add_legendreK_compl hk0 hk1 hz_im hz_re]
  ring

/-- Combined quarter-period and Jacobi imaginary transformation:
`cn(z - K, k) = i (k' / k) cn(i z + K', k')` on `{z : ℂ | |z.im| < K'(k) ∧ |z.re| < K(k)}` for
`0 < k < 1`. -/
theorem complexJacobiCn_sub_legendreK_eq_imaginary {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz_im : |z.im| < legendreK (complementaryModulus k))
    (hz_re : |z.re| < legendreK k) :
    complexJacobiCn k (z - (legendreK k : ℂ)) =
      Complex.I * ((complementaryModulus k : ℂ) / (k : ℂ)) *
        complexJacobiCn (complementaryModulus k)
          (Complex.I * z + (legendreK (complementaryModulus k) : ℂ)) := by
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk0.ne'
  rw [complexJacobiCn_sub_legendreK hk0 hk1 hz_im,
    complexJacobiCn_I_mul_add_legendreK_compl hk0 hk1 hz_im hz_re]
  have hI2 : Complex.I * ((complementaryModulus k : ℂ) / (k : ℂ)) *
      (-Complex.I * (k : ℂ) * complexJacobiSn k z / complexJacobiDn k z) =
      -(Complex.I ^ 2) * (complementaryModulus k : ℂ) * ((k : ℂ) / (k : ℂ)) *
        complexJacobiSn k z / complexJacobiDn k z := by ring
  rw [hI2, Complex.I_sq, div_self hk_ne]
  ring

/-! ### 2. Complex arcsine on `ℂ` -/

/-- Principal branch of complex arcsine `-i log(i w + (1 - w²)^{1/2})` on `ℂ`. -/
def complexArcsin (w : ℂ) : ℂ :=
  -Complex.I * Complex.log (Complex.I * w + (1 - w ^ 2) ^ (1 / 2 : ℂ))

theorem complexArcsin_def (w : ℂ) :
    complexArcsin w = -Complex.I * Complex.log (Complex.I * w + (1 - w ^ 2) ^ (1 / 2 : ℂ)) := by
  rw [complexArcsin]

private lemma cpow_half_sq (u : ℂ) : (u ^ (1 / 2 : ℂ)) ^ 2 = u := by
  by_cases hu : u = 0
  · subst hu
    rw [Complex.zero_cpow (by norm_num), sq, mul_zero]
  · rw [Complex.cpow_def_of_ne_zero hu, ← Complex.exp_nat_mul]
    have hmul : (2 : ℕ) * (Complex.log u * (1 / 2 : ℂ)) = Complex.log u := by
      push_cast; ring
    rw [hmul, Complex.exp_log hu]

private lemma complexArcsin_arg_ne_zero (w : ℂ) :
    Complex.I * w + (1 - w ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := by
  intro h0
  set s := (1 - w ^ 2) ^ (1 / 2 : ℂ)
  have hs : s = -Complex.I * w := by linear_combination h0
  have hsq : s ^ 2 = 1 - w ^ 2 := cpow_half_sq (1 - w ^ 2)
  rw [hs, mul_pow, neg_sq, Complex.I_sq] at hsq
  exact zero_ne_one (by linear_combination hsq : (0 : ℂ) = 1)

private lemma complexArcsin_arg_inv (w : ℂ) :
    (Complex.I * w + (1 - w ^ 2) ^ (1 / 2 : ℂ))⁻¹ =
      (1 - w ^ 2) ^ (1 / 2 : ℂ) - Complex.I * w := by
  set s := (1 - w ^ 2) ^ (1 / 2 : ℂ)
  have hprod : (Complex.I * w + s) * (s - Complex.I * w) = 1 := by
    have h1 : (Complex.I * w + s) * (s - Complex.I * w) = s ^ 2 - Complex.I ^ 2 * w ^ 2 := by
      ring
    rw [h1, Complex.I_sq, cpow_half_sq]
    ring
  exact inv_eq_of_mul_eq_one_right hprod

private lemma cpow_half_re_pos_of_mem_slitPlane {u : ℂ} (hu : u ∈ Complex.slitPlane) :
    0 < (u ^ (1 / 2 : ℂ)).re := by
  have hu0 : u ≠ 0 := Complex.slitPlane_ne_zero hu
  rw [Complex.cpow_def_of_ne_zero hu0, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have harg1 : -Real.pi < u.arg := Complex.neg_pi_lt_arg u
  have harg2 : u.arg < Real.pi := Complex.arg_lt_pi_iff.2 (hu.imp le_of_lt id)
  have him : (Complex.log u * (1 / 2 : ℂ)).im = u.arg / 2 := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hhalf, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.log_im]
    ring
  rw [him]
  exact ⟨by linarith, by linarith⟩

private lemma complexArcsin_arg_mem_slitPlane {w : ℂ} (hw : 1 - w ^ 2 ∈ Complex.slitPlane) :
    Complex.I * w + (1 - w ^ 2) ^ (1 / 2 : ℂ) ∈ Complex.slitPlane := by
  set s := (1 - w ^ 2) ^ (1 / 2 : ℂ)
  set ζ := Complex.I * w + s
  have hs_pos : 0 < s.re := cpow_half_re_pos_of_mem_slitPlane hw
  have hζ0 : ζ ≠ 0 := complexArcsin_arg_ne_zero w
  have hs_eq : 2 * s = ζ + ζ⁻¹ := by
    dsimp only [ζ]
    rw [complexArcsin_arg_inv w]
    ring
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  obtain ⟨hre, him⟩ := hnot
  have hre_neg : ζ.re < 0 := lt_of_le_of_ne hre fun h0 ↦
    hζ0 (Complex.ext h0 him)
  have hζ_eq : ζ = (ζ.re : ℂ) := Complex.ext rfl him
  have hinv_eq : ζ⁻¹ = ((ζ.re⁻¹ : ℝ) : ℂ) := by
    conv_lhs => rw [hζ_eq]
    rw [Complex.ofReal_inv]
  have hs_real : 2 * s = ((ζ.re + ζ.re⁻¹ : ℝ) : ℂ) := by
    rw [hs_eq, hinv_eq]; conv_lhs => arg 1; rw [hζ_eq]
    rw [← Complex.ofReal_add]
  have hs_re : 2 * s.re = ζ.re + ζ.re⁻¹ := by
    have h := congr_arg Complex.re hs_real
    simpa only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      Complex.ofReal_re] using h
  have hinv_neg : ζ.re⁻¹ < 0 := inv_lt_zero.2 hre_neg
  linarith

@[simp, grind =]
theorem complexArcsin_zero : complexArcsin 0 = 0 := by
  simp [complexArcsin_def]

/-- `Complex.sin (complexArcsin w) = w` for every `w : ℂ`. -/
theorem sin_complexArcsin (w : ℂ) : Complex.sin (complexArcsin w) = w := by
  set ζ := Complex.I * w + (1 - w ^ 2) ^ (1 / 2 : ℂ)
  have hζ0 : ζ ≠ 0 := complexArcsin_arg_ne_zero w
  have hexp_pos : Complex.exp (complexArcsin w * Complex.I) = ζ := by
    have hmul : complexArcsin w * Complex.I = Complex.log ζ := by
      rw [complexArcsin_def]; calc -Complex.I * Complex.log ζ * Complex.I
          = -(Complex.I ^ 2) * Complex.log ζ := by ring
        _ = Complex.log ζ := by rw [Complex.I_sq]; ring
    rw [hmul, Complex.exp_log hζ0]
  have hexp_neg : Complex.exp (-complexArcsin w * Complex.I) = ζ⁻¹ := by
    rw [neg_mul, Complex.exp_neg, hexp_pos]
  rw [Complex.sin, hexp_pos, hexp_neg, complexArcsin_arg_inv w]
  have hnum : (1 - w ^ 2) ^ (1 / 2 : ℂ) - Complex.I * w - ζ = -2 * Complex.I * w := by
    dsimp only [ζ]; ring
  rw [hnum]
  field_simp [Complex.I_ne_zero]
  rw [Complex.I_sq]; ring

/-- `Complex.cos (complexArcsin w) = (1 - w ^ 2) ^ (1 / 2 : ℂ)` for every `w : ℂ`. -/
theorem cos_complexArcsin (w : ℂ) :
    Complex.cos (complexArcsin w) = (1 - w ^ 2) ^ (1 / 2 : ℂ) := by
  set s := (1 - w ^ 2) ^ (1 / 2 : ℂ)
  set ζ := Complex.I * w + s
  have hζ0 : ζ ≠ 0 := complexArcsin_arg_ne_zero w
  have hexp_pos : Complex.exp (complexArcsin w * Complex.I) = ζ := by
    have hmul : complexArcsin w * Complex.I = Complex.log ζ := by
      rw [complexArcsin_def]; calc -Complex.I * Complex.log ζ * Complex.I
          = -(Complex.I ^ 2) * Complex.log ζ := by ring
        _ = Complex.log ζ := by rw [Complex.I_sq]; ring
    rw [hmul, Complex.exp_log hζ0]
  have hexp_neg : Complex.exp (-complexArcsin w * Complex.I) = ζ⁻¹ := by
    rw [neg_mul, Complex.exp_neg, hexp_pos]
  rw [Complex.cos, hexp_pos, hexp_neg, complexArcsin_arg_inv w]
  dsimp only [ζ, s]; ring

/-- Along the real interval `[-1, 1]`, `complexArcsin (x : ℂ)` agrees with `(Real.arcsin x : ℂ)`. -/
theorem complexArcsin_ofReal {x : ℝ} (hx : |x| ≤ 1) :
    complexArcsin (x : ℂ) = (Real.arcsin x : ℂ) := by
  have hx1 : -1 ≤ x := (abs_le.1 hx).1
  have hx2 : x ≤ 1 := (abs_le.1 hx).2
  have hnonneg : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hsqrt_c : (1 - (x : ℂ) ^ 2) ^ (1 / 2 : ℂ) = (√(1 - x ^ 2) : ℂ) := by
    have h1 : (1 - (x : ℂ) ^ 2) = ((1 - x ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [h1, hhalf, ← Complex.ofReal_cpow hnonneg (1 / 2), Real.sqrt_eq_rpow]
  have hexp : Complex.I * (x : ℂ) + (1 - (x : ℂ) ^ 2) ^ (1 / 2 : ℂ) =
      Complex.exp (Complex.I * (Real.arcsin x : ℂ)) := by
    rw [hsqrt_c, mul_comm Complex.I (Real.arcsin x : ℂ), Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_arcsin, Real.sin_arcsin hx1 hx2]
    ring
  have him : (Complex.I * (Real.arcsin x : ℂ)).im = Real.arcsin x := by simp
  have hlog : Complex.log (Complex.exp (Complex.I * (Real.arcsin x : ℂ))) =
      Complex.I * (Real.arcsin x : ℂ) := by
    refine Complex.log_exp ?_ ?_
    · rw [him]; linarith [Real.neg_pi_div_two_le_arcsin x, Real.pi_pos]
    · rw [him]; linarith [Real.arcsin_le_pi_div_two x, Real.pi_pos]
  rw [complexArcsin_def, hexp, hlog]
  calc -Complex.I * (Complex.I * (Real.arcsin x : ℂ))
      = -(Complex.I ^ 2) * (Real.arcsin x : ℂ) := by ring
    _ = (Real.arcsin x : ℂ) := by rw [Complex.I_sq]; ring

@[simp, grind =]
theorem complexArcsin_one : complexArcsin 1 = (Real.pi : ℂ) / 2 := by
  simpa using complexArcsin_ofReal (x := 1) (by norm_num)

@[simp, grind =]
theorem complexArcsin_neg_one : complexArcsin (-1) = -(Real.pi : ℂ) / 2 := by
  have h := complexArcsin_ofReal (x := -1) (by norm_num)
  rw [Real.arcsin_neg, Real.arcsin_one] at h
  simpa [neg_div] using h

/-- Derivative `d/dw complexArcsin w = ((1 - w ^ 2) ^ (1 / 2 : ℂ))⁻¹` on
`{w | 1 - w² ∈ slitPlane}`. -/
theorem hasDerivAt_complexArcsin {w : ℂ} (hw : 1 - w ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt complexArcsin ((1 - w ^ 2) ^ (1 / 2 : ℂ))⁻¹ w := by
  set s := (1 - w ^ 2) ^ (1 / 2 : ℂ)
  set ζ := Complex.I * w + s
  have hs0 : s ≠ 0 := by
    have hs_pos : 0 < s.re := cpow_half_re_pos_of_mem_slitPlane hw
    intro h; rw [h, Complex.zero_re] at hs_pos; exact lt_irrefl 0 hs_pos
  have hζ0 : ζ ≠ 0 := complexArcsin_arg_ne_zero w
  have hu : HasDerivAt (fun u : ℂ ↦ 1 - u ^ 2) (-2 * w) w := by
    refine ((hasDerivAt_const w (1 : ℂ)).fun_sub ((hasDerivAt_id w).pow 2)).congr_deriv ?_
    dsimp only [id_eq]; ring
  have hs_deriv : HasDerivAt (fun u : ℂ ↦ (1 - u ^ 2) ^ (1 / 2 : ℂ)) (-w * s⁻¹) w := by
    have hcp := hu.cpow_const (c := (1 / 2 : ℂ)) hw
    refine hcp.congr_deriv ?_
    have hexp : (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) := by norm_num
    rw [hexp, Complex.cpow_neg]
    change (1 / 2 : ℂ) * s⁻¹ * (-2 * w) = -w * s⁻¹
    ring
  have hζ_deriv : HasDerivAt (fun u : ℂ ↦ Complex.I * u + (1 - u ^ 2) ^ (1 / 2 : ℂ))
      (Complex.I - w * s⁻¹) w := by
    refine (((hasDerivAt_id w).const_mul Complex.I).fun_add hs_deriv).congr_deriv ?_
    ring
  have hlog := hζ_deriv.clog (complexArcsin_arg_mem_slitPlane hw)
  have hfin := hlog.const_mul (-Complex.I)
  refine hfin.congr_deriv ?_
  have hrew : Complex.I - w * s⁻¹ = Complex.I * ζ * s⁻¹ := by
    dsimp only [ζ]
    field_simp [hs0]
    rw [mul_add, ← mul_assoc Complex.I Complex.I w, Complex.I_mul_I]; ring
  rw [hrew]
  calc -Complex.I * (Complex.I * ζ * s⁻¹ / ζ)
      = -(Complex.I ^ 2) * (ζ / ζ) * s⁻¹ := by ring
    _ = s⁻¹ := by rw [Complex.I_sq, div_self hζ0]; ring

/-! ### 3. Complex oscillatory pendulum motion and imaginary-time complementary motion -/

/-- Analytic continuation `φ(z) = 2 complexArcsin(k sn(z / √R, k))` of the oscillatory pendulum
motion to complex time `z : ℂ`. -/
def oscillatoryMotionC (R k : ℝ) (z : ℂ) : ℂ :=
  2 * complexArcsin ((k : ℂ) * complexJacobiSn k (z / (√R : ℂ)))

theorem oscillatoryMotionC_def (R k : ℝ) (z : ℂ) :
    oscillatoryMotionC R k z =
      2 * complexArcsin ((k : ℂ) * complexJacobiSn k (z / (√R : ℂ))) := by
  rw [oscillatoryMotionC]

/-- On real time `t : ℝ`, `oscillatoryMotionC R k (t : ℂ)` agrees with
`(oscillatoryMotion R k t : ℂ)` for `k ^ 2 < 1`. -/
theorem oscillatoryMotionC_ofReal {R k : ℝ} (hk : k ^ 2 < 1) (t : ℝ) :
    oscillatoryMotionC R k (t : ℂ) = (oscillatoryMotion R k t : ℂ) := by
  have hk_abs : |k| ≤ 1 := ((sq_lt_one_iff_abs_lt_one k).1 hk).le
  have hsn_abs : |k * jacobiSn k (t / √R)| ≤ 1 := by
    rw [abs_mul, jacobiSn_def]
    exact (mul_le_mul hk_abs (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  rw [oscillatoryMotionC_def, oscillatoryMotion_def, ← Complex.ofReal_div,
    complexJacobiSn_ofReal hk, ← Complex.ofReal_mul, complexArcsin_ofReal hsn_abs]
  push_cast; rfl

private lemma sq_mem_slitPlane_and_sqrt_of_re_pos {u : ℂ} (hu : 0 < u.re) :
    u ^ 2 ∈ Complex.slitPlane ∧ (u ^ 2) ^ (1 / 2 : ℂ) = u := by
  have hu0 : u ≠ 0 := fun h ↦ lt_irrefl 0 (by simp [h] at hu)
  have hslit : u ^ 2 ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases him : u.im = 0
    · left
      rw [sq, Complex.mul_re, him, mul_zero, sub_zero]
      exact mul_pos hu hu
    · right
      rw [sq, Complex.mul_im]
      intro h0
      exact mul_ne_zero hu.ne' him (by linarith)
  have harg_abs : |u.arg| < Real.pi / 2 := by
    rw [Complex.arg_of_re_nonneg hu.le]
    have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.2 hu0
    have hdiv_lt : |u.im / ‖u‖| < 1 := by
      rw [abs_div, abs_of_pos hnorm_pos, div_lt_one hnorm_pos]
      have hsq := Complex.normSq_apply u
      rw [Complex.normSq_eq_norm_sq] at hsq
      have him2 : u.im ^ 2 < ‖u‖ ^ 2 := by nlinarith [sq_pos_of_pos hu]
      nlinarith [sq_abs u.im, abs_nonneg u.im, norm_nonneg u]
    obtain ⟨h1, h2⟩ := abs_lt.1 hdiv_lt
    exact abs_lt.2 ⟨Real.neg_pi_div_two_lt_arcsin.2 h1, Real.arcsin_lt_pi_div_two.2 h2⟩
  have h2im1 : -Real.pi < (2 * Complex.log u).im := by
    have him : (2 * Complex.log u).im = 2 * u.arg := by
      simp [Complex.log_im]
    rw [him]; linarith [(abs_lt.1 harg_abs).1]
  have h2im2 : (2 * Complex.log u).im ≤ Real.pi := by
    have him : (2 * Complex.log u).im = 2 * u.arg := by
      simp [Complex.log_im]
    rw [him]; linarith [(abs_lt.1 harg_abs).2]
  have hu2_exp : u ^ 2 = Complex.exp (2 * Complex.log u) := by
    rw [show (2 : ℂ) * Complex.log u = ((2 : ℕ) : ℂ) * Complex.log u by norm_num,
      Complex.exp_nat_mul, Complex.exp_log hu0]
  have hlog_sq : Complex.log (u ^ 2) = 2 * Complex.log u := by
    rw [hu2_exp]; exact Complex.log_exp h2im1 h2im2
  have hu2_ne : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
  have hcp : (u ^ 2) ^ (1 / 2 : ℂ) = u := by
    rw [Complex.cpow_def_of_ne_zero hu2_ne, hlog_sq,
      show 2 * Complex.log u * (1 / 2 : ℂ) = Complex.log u by ring, Complex.exp_log hu0]
  exact ⟨hslit, hcp⟩

private lemma one_sub_sq_mul_sn_sq_eq {k : ℝ} (hk : k ^ 2 < 1) {w : ℂ}
    (hw : |w.im| < legendreK (complementaryModulus k)) :
    1 - ((k : ℂ) * complexJacobiSn k w) ^ 2 = complexJacobiDn k w ^ 2 := by
  have hdn := complexJacobiDn_sq_add_sq_mul_complexJacobiSn_sq hk hw
  rw [mul_pow]
  linear_combination -hdn

/-- On the open domain
`{z : ℂ | |(z / √R).im| < K'(k) ∧ 0 < (complexJacobiDn k (z / √R)).re}` (`0 < R`, `k ^ 2 < 1`),
`oscillatoryMotionC R k` has complex derivative `2 k cn(z / √R, k) / √R`. -/
theorem hasDerivAt_oscillatoryMotionC {R k : ℝ} (hR : 0 < R) (hk : k ^ 2 < 1) {z : ℂ}
    (hz_im : |(z / (√R : ℂ)).im| < legendreK (complementaryModulus k))
    (hdn_re : 0 < (complexJacobiDn k (z / (√R : ℂ))).re) :
    HasDerivAt (oscillatoryMotionC R k)
      (2 * (k : ℂ) * complexJacobiCn k (z / (√R : ℂ)) / (√R : ℂ)) z := by
  have hR0 : (√R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hR).ne'
  have hu : HasDerivAt (fun w : ℂ ↦ w / (√R : ℂ)) (1 / (√R : ℂ)) z := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id z).div_const (√R : ℂ)
  have hsn : HasDerivAt (fun w : ℂ ↦ (k : ℂ) * complexJacobiSn k (w / (√R : ℂ)))
      ((k : ℂ) * (complexJacobiCn k (z / (√R : ℂ)) *
        complexJacobiDn k (z / (√R : ℂ)) * (1 / (√R : ℂ)))) z :=
    ((hasDerivAt_complexJacobiSn hk hz_im).comp z hu).const_mul (k : ℂ)
  have hdn_ne : complexJacobiDn k (z / (√R : ℂ)) ≠ 0 :=
    complexJacobiDn_ne_zero_of_abs_im_lt hk hz_im
  obtain ⟨hslit_dn, hcp_dn⟩ := sq_mem_slitPlane_and_sqrt_of_re_pos hdn_re
  have heq_sq := one_sub_sq_mul_sn_sq_eq hk hz_im
  rw [← heq_sq] at hslit_dn hcp_dn
  have harc := ((hasDerivAt_complexArcsin hslit_dn).comp z hsn).const_mul 2
  refine (harc.congr_of_eventuallyEq (.of_forall fun w ↦
    (oscillatoryMotionC_def R k w).symm)).congr_deriv ?_
  rw [hcp_dn]
  field_simp [hR0, hdn_ne]

/-- The open analytic domain `{z : ℂ | |(z / √R).im| < K'(k) ∧ 0 < (complexJacobiDn k (z / √R)).re}`
contains both `ℝ` and the imaginary-time segment `K √R + i (-K' √R, K' √R)`. -/
theorem isOpen_oscillatoryAnalyticDomain (R k : ℝ) (hk : k ^ 2 < 1) :
    IsOpen {z : ℂ | |(z / (√R : ℂ)).im| < legendreK (complementaryModulus k) ∧
      0 < (complexJacobiDn k (z / (√R : ℂ))).re} := by
  have hc_div : Continuous (fun z : ℂ ↦ z / (√R : ℂ)) := continuous_id.div_const _
  have h1 : IsOpen {z : ℂ | |(z / (√R : ℂ)).im| < legendreK (complementaryModulus k)} :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp hc_div)) continuous_const
  have hdn_cont : ContinuousOn (fun z : ℂ ↦ (complexJacobiDn k (z / (√R : ℂ))).re)
      {z : ℂ | |(z / (√R : ℂ)).im| < legendreK (complementaryModulus k)} := by
    have hd_on : DifferentiableOn ℂ (complexJacobiDn k)
        {w : ℂ | |w.im| < legendreK (complementaryModulus k)} :=
      differentiableOn_complexJacobiDn_strip hk
    exact Complex.continuous_re.comp_continuousOn
      (hd_on.continuousOn.comp hc_div.continuousOn fun _ hz ↦ hz)
  exact hdn_cont.isOpen_inter_preimage h1 isOpen_Ioi

/-- Every real time `t : ℝ` lies in the analytic domain of `oscillatoryMotionC R k` (`k ≠ 0`,
`k ^ 2 < 1`). -/
theorem ofReal_mem_oscillatoryAnalyticDomain {R k : ℝ} (hk0 : k ≠ 0) (hk : k ^ 2 < 1) (t : ℝ) :
    |(↑t / (√R : ℂ)).im| < legendreK (complementaryModulus k) ∧
      0 < (complexJacobiDn k (↑t / (√R : ℂ))).re := by
  have hK' : 0 < legendreK (complementaryModulus k) :=
    legendreK_pos (complementaryModulus_sq_lt_one hk0)
  rw [← Complex.ofReal_div, Complex.ofReal_im, abs_zero, complexJacobiDn_ofReal hk,
    Complex.ofReal_re]
  exact ⟨hK', jacobiDn_pos hk (t / √R)⟩

/-- Second-order complex pendulum equation `(oscillatoryMotionC R k)''(z) = -sin (φ(z)) / R` on
the open analytic domain (`0 < R`, `k ^ 2 < 1`). -/
theorem hasDerivAt_deriv_oscillatoryMotionC {R k : ℝ} (hR : 0 < R) (hk : k ^ 2 < 1) {z : ℂ}
    (hz_im : |(z / (√R : ℂ)).im| < legendreK (complementaryModulus k))
    (hdn_re : 0 < (complexJacobiDn k (z / (√R : ℂ))).re) :
    HasDerivAt (deriv (oscillatoryMotionC R k))
      (-Complex.sin (oscillatoryMotionC R k z) / (R : ℂ)) z := by
  let U : Set ℂ := {w : ℂ | |(w / (√R : ℂ)).im| < legendreK (complementaryModulus k) ∧
    0 < (complexJacobiDn k (w / (√R : ℂ))).re}
  have hU : U ∈ 𝓝 z := (isOpen_oscillatoryAnalyticDomain R k hk).mem_nhds ⟨hz_im, hdn_re⟩
  have hderiv_eq : ∀ w ∈ U, deriv (oscillatoryMotionC R k) w =
      2 * (k : ℂ) * complexJacobiCn k (w / (√R : ℂ)) / (√R : ℂ) :=
    fun w hw ↦ (hasDerivAt_oscillatoryMotionC hR hk hw.1 hw.2).deriv
  have hcn_deriv : HasDerivAt
      (fun w : ℂ ↦ 2 * (k : ℂ) * complexJacobiCn k (w / (√R : ℂ)) / (√R : ℂ))
      (2 * (k : ℂ) * (-complexJacobiSn k (z / (√R : ℂ)) *
        complexJacobiDn k (z / (√R : ℂ)) * (1 / (√R : ℂ))) / (√R : ℂ)) z := by
    have hu : HasDerivAt (fun w : ℂ ↦ w / (√R : ℂ)) (1 / (√R : ℂ)) z := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id z).div_const (√R : ℂ)
    exact (((hasDerivAt_complexJacobiCn hk hz_im).comp z hu).const_mul (2 * (k : ℂ))).div_const
      (√R : ℂ)
  refine (hcn_deriv.congr_of_eventuallyEq
    (Eventually.mono hU fun w hw ↦ hderiv_eq w hw)).congr_deriv ?_
  have hsin2 : Complex.sin (oscillatoryMotionC R k z) =
      2 * ((k : ℂ) * complexJacobiSn k (z / (√R : ℂ))) *
        complexJacobiDn k (z / (√R : ℂ)) := by
    rw [oscillatoryMotionC_def, Complex.sin_two_mul, sin_complexArcsin, cos_complexArcsin,
      one_sub_sq_mul_sn_sq_eq hk hz_im, (sq_mem_slitPlane_and_sqrt_of_re_pos hdn_re).2]
  have hR_sqrt : (√R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hR).ne'
  have hR_sq : (√R : ℂ) ^ 2 = (R : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hR.le]
  rw [hsin2]
  field_simp [hR.ne', hR_sqrt]
  rw [hR_sq]
  ring

private lemma jacobiCn_pos_of_abs_lt {k u : ℝ} (hk : k ^ 2 < 1) (hu : |u| < legendreK k) :
    0 < jacobiCn k u := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hu
  have ham1 : -(Real.pi / 2) < jacobiAm k u := by
    have hlt := strictMono_jacobiAm k h1
    rwa [jacobiAm_neg, jacobiAm_legendreK hk] at hlt
  have ham2 : jacobiAm k u < Real.pi / 2 := by
    rw [← jacobiAm_legendreK hk]
    exact strictMono_jacobiAm k h2
  rw [jacobiCn_def]
  exact Real.cos_pos_of_mem_Ioo ⟨ham1, ham2⟩

private lemma jacobiCn_nonneg_of_abs_le {k u : ℝ} (hk : k ^ 2 < 1) (hu : |u| ≤ legendreK k) :
    0 ≤ jacobiCn k u := by
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  have ham1 : -(Real.pi / 2) ≤ jacobiAm k u := by
    have hle := (strictMono_jacobiAm k).monotone h1
    rwa [jacobiAm_neg, jacobiAm_legendreK hk] at hle
  have ham2 : jacobiAm k u ≤ Real.pi / 2 := by
    rw [← jacobiAm_legendreK hk]
    exact (strictMono_jacobiAm k).monotone h2
  rw [jacobiCn_def]
  exact Real.cos_nonneg_of_mem_Icc ⟨ham1, ham2⟩

private lemma complexJacobiSn_add_legendreK_I_mul {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {u : ℝ}
    (hu : |u| < legendreK (complementaryModulus k)) :
    complexJacobiSn k (Complex.I * (u : ℂ) + (legendreK k : ℂ)) =
      ((1 / jacobiDn (complementaryModulus k) u : ℝ) : ℂ) := by
  have hk : k ^ 2 < 1 := by nlinarith
  let k' := complementaryModulus k
  have hk'0 : 0 < k' := complementaryModulus_pos hk
  have hk'1 : k' < 1 := complementaryModulus_lt_one hk0.ne'
  have hk'_sq : k' ^ 2 < 1 := complementaryModulus_sq_lt_one hk0.ne'
  have hk'' : complementaryModulus k' = k := complementaryModulus_complementaryModulus hk0.le hk1.le
  have him : |(Complex.I * (u : ℂ)).im| < legendreK (complementaryModulus k) := by
    simpa [k'] using hu
  have hu_im : |(u : ℂ).im| < legendreK (complementaryModulus k') := by
    rw [hk'', Complex.ofReal_im, abs_zero]; exact legendreK_pos hk
  have hu_re : |(u : ℂ).re| < legendreK k' := by
    simpa [k'] using hu
  rw [complexJacobiSn_add_legendreK hk0 hk1 him,
    show complexJacobiCn k (Complex.I * (u : ℂ)) =
      complexJacobiCn (complementaryModulus k') (Complex.I * (u : ℂ)) by rw [hk''],
    show complexJacobiDn k (Complex.I * (u : ℂ)) =
      complexJacobiDn (complementaryModulus k') (Complex.I * (u : ℂ)) by rw [hk''],
    complexJacobiCn_I_mul hk'0 hk'1 hu_im hu_re,
    complexJacobiDn_I_mul hk'0 hk'1 hu_im hu_re,
    complexJacobiCn_ofReal hk'_sq, complexJacobiDn_ofReal hk'_sq]
  have hcn_ne : (jacobiCn k' u : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (jacobiCn_pos_of_abs_lt hk'_sq hu).ne'
  have hdn_ne : (jacobiDn k' u : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (jacobiDn_pos hk'_sq u).ne'
  dsimp only [k'] at hcn_ne hdn_ne ⊢
  push_cast
  field_simp [hcn_ne, hdn_ne]

private lemma complexJacobiDn_add_legendreK_I_mul {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {u : ℝ}
    (hu : |u| < legendreK (complementaryModulus k)) :
    complexJacobiDn k (Complex.I * (u : ℂ) + (legendreK k : ℂ)) =
      ((complementaryModulus k * jacobiCn (complementaryModulus k) u /
        jacobiDn (complementaryModulus k) u : ℝ) : ℂ) := by
  have hk : k ^ 2 < 1 := by nlinarith
  let k' := complementaryModulus k
  have hk'0 : 0 < k' := complementaryModulus_pos hk
  have hk'1 : k' < 1 := complementaryModulus_lt_one hk0.ne'
  have hk'_sq : k' ^ 2 < 1 := complementaryModulus_sq_lt_one hk0.ne'
  have hk'' : complementaryModulus k' = k := complementaryModulus_complementaryModulus hk0.le hk1.le
  have him : |(Complex.I * (u : ℂ)).im| < legendreK (complementaryModulus k) := by
    simpa [k'] using hu
  have hu_im : |(u : ℂ).im| < legendreK (complementaryModulus k') := by
    rw [hk'', Complex.ofReal_im, abs_zero]; exact legendreK_pos hk
  have hu_re : |(u : ℂ).re| < legendreK k' := by
    simpa [k'] using hu
  rw [complexJacobiDn_add_legendreK hk0 hk1 him,
    show complexJacobiDn k (Complex.I * (u : ℂ)) =
      complexJacobiDn (complementaryModulus k') (Complex.I * (u : ℂ)) by rw [hk''],
    complexJacobiDn_I_mul hk'0 hk'1 hu_im hu_re,
    complexJacobiDn_ofReal hk'_sq, complexJacobiCn_ofReal hk'_sq]
  have hcn_ne : (jacobiCn k' u : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (jacobiCn_pos_of_abs_lt hk'_sq hu).ne'
  have hdn_ne : (jacobiDn k' u : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (jacobiDn_pos hk'_sq u).ne'
  dsimp only [k'] at hcn_ne hdn_ne ⊢
  push_cast
  field_simp [hcn_ne, hdn_ne]

private lemma complexJacobiSn_legendreK_add_I_mul_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    complexJacobiSn k ((legendreK k : ℂ) + Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      1 / (k : ℂ) := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hK : (legendreK k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (legendreK_pos hk).ne'
  have hq0 : 0 < ellipticNome k := ellipticNome_pos k
  have hsqrt_ne : (√(ellipticNome k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hq0).ne'
  have hq_norm : ‖(ellipticNome k : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    exact pow_lt_one₀ hq0.le (ellipticNome_lt_one hk0 hk1) two_ne_zero
  have hq_ne : (ellipticNome k : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hq0.ne')
  have hu : (Real.pi : ℂ) * ((legendreK k : ℂ) +
      Complex.I * (legendreK (complementaryModulus k) : ℂ)) / (2 * (legendreK k : ℂ)) =
      (Real.pi : ℂ) / 2 + Complex.I * (Real.pi : ℂ) *
        (legendreK (complementaryModulus k) : ℂ) / (2 * (legendreK k : ℂ)) := by
    field_simp [hK]
  have hsqrt_exp : Complex.exp ((Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) /
      (2 * (legendreK k : ℂ))) = (√(ellipticNome k) : ℂ)⁻¹ := by
    rw [ellipticNome_def, ← Real.exp_half, Complex.ofReal_exp, ← Complex.exp_neg]
    congr 1; push_cast; ring
  have hexp_pre : Complex.exp (-Complex.I * ((Real.pi : ℂ) / 2 + Complex.I * (Real.pi : ℂ) *
      (legendreK (complementaryModulus k) : ℂ) / (2 * (legendreK k : ℂ)))) =
      -Complex.I * (√(ellipticNome k) : ℂ)⁻¹ := by
    have hsplit : -Complex.I * ((Real.pi : ℂ) / 2 + Complex.I * (Real.pi : ℂ) *
        (legendreK (complementaryModulus k) : ℂ) / (2 * (legendreK k : ℂ))) =
        -((Real.pi : ℂ) / 2 * Complex.I) + (Real.pi : ℂ) *
          (legendreK (complementaryModulus k) : ℂ) / (2 * (legendreK k : ℂ)) := by
      calc -Complex.I * ((Real.pi : ℂ) / 2 + Complex.I * (Real.pi : ℂ) *
            (legendreK (complementaryModulus k) : ℂ) / (2 * (legendreK k : ℂ)))
          = -((Real.pi : ℂ) / 2 * Complex.I) - Complex.I ^ 2 * (Real.pi : ℂ) *
              (legendreK (complementaryModulus k) : ℂ) / (2 * (legendreK k : ℂ)) := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    rw [hsplit, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, hsqrt_exp]
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]; ring
  have hexp_w : Complex.exp (2 * Complex.I * ((Real.pi : ℂ) / 2 + Complex.I * (Real.pi : ℂ) *
      (legendreK (complementaryModulus k) : ℂ) / (2 * (legendreK k : ℂ)))) =
      -(ellipticNome k : ℂ) := by
    have hsplit : 2 * Complex.I * ((Real.pi : ℂ) / 2 + Complex.I * (Real.pi : ℂ) *
        (legendreK (complementaryModulus k) : ℂ) / (2 * (legendreK k : ℂ))) =
        Real.pi * Complex.I + -(Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) /
          (legendreK k : ℂ) := by
      calc 2 * Complex.I * ((Real.pi : ℂ) / 2 + Complex.I * (Real.pi : ℂ) *
            (legendreK (complementaryModulus k) : ℂ) / (2 * (legendreK k : ℂ)))
          = Real.pi * Complex.I + Complex.I ^ 2 * (Real.pi : ℂ) *
              (legendreK (complementaryModulus k) : ℂ) / (legendreK k : ℂ) := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I, ellipticNome_def, Complex.ofReal_exp]
    push_cast; ring
  have hq4 : jacobiQTheta4 k
      ((legendreK k : ℂ) + Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      jacobiQTheta2 k 0 := by
    rw [jacobiQTheta4_def, jacobiQTheta2_def]; dsimp only
    rw [hu, hexp_w, mul_neg, show (ellipticNome k : ℂ) * (ellipticNome k : ℂ) =
        (ellipticNome k : ℂ) ^ 2 by ring,
      ← mul_neg_one ((ellipticNome k : ℂ) ^ 2),
      qTheta_mul_left hq_norm hq_ne (by norm_num : (-1 : ℂ) ≠ 0)]
    simp [inv_neg]
  have hq1 : jacobiQTheta1 k
      ((legendreK k : ℂ) + Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      (√(ellipticNome k) : ℂ)⁻¹ * jacobiQTheta3 k 0 := by
    rw [jacobiQTheta1_def, jacobiQTheta3_def]; dsimp only
    rw [hu, hexp_pre, hexp_w]
    simp only [mul_zero, zero_div, Complex.exp_zero, mul_one]
    have hI2 : Complex.I * (-Complex.I * (√(ellipticNome k) : ℂ)⁻¹) =
        -(Complex.I ^ 2) * (√(ellipticNome k) : ℂ)⁻¹ := by ring
    rw [hI2, Complex.I_sq]; ring
  rw [complexJacobiSn_eq_jacobiQTheta hk0 hk1, hq1, hq4,
    ellipticModulus_eq_sqrt_nome_mul_qTheta_sq hk0 hk1]
  field_simp [jacobiQTheta2_zero_ne_zero hk0 hk1, jacobiQTheta3_zero_ne_zero hk0 hk1, hsqrt_ne]

/-- Every point `K √R + I * t` with `|t| < K'(k) √R` lies in the analytic domain of
`oscillatoryMotionC R k` (`0 < R`, `0 < k < 1`). -/
theorem imagShift_mem_oscillatoryAnalyticDomain {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1)
    {t : ℝ} (ht : |t| < legendreK (complementaryModulus k) * √R) :
    |((Complex.I * (t : ℂ) + ((legendreK k * √R : ℝ) : ℂ)) / (√R : ℂ)).im| <
        legendreK (complementaryModulus k) ∧
      0 < (complexJacobiDn k
        ((Complex.I * (t : ℂ) + ((legendreK k * √R : ℝ) : ℂ)) / (√R : ℂ))).re := by
  have hR_pos : 0 < √R := Real.sqrt_pos.2 hR
  have hk : k ^ 2 < 1 := by nlinarith
  have hk'0 : 0 < complementaryModulus k := complementaryModulus_pos hk
  have hk'_sq : complementaryModulus k ^ 2 < 1 := complementaryModulus_sq_lt_one hk0.ne'
  have harg : (Complex.I * (t : ℂ) + ((legendreK k * √R : ℝ) : ℂ)) / (√R : ℂ) =
      Complex.I * ((t / √R : ℝ) : ℂ) + (legendreK k : ℂ) := by
    push_cast; field_simp [Complex.ofReal_ne_zero.2 hR_pos.ne']
  have hu : |t / √R| < legendreK (complementaryModulus k) := by
    rw [abs_div, abs_of_pos hR_pos, div_lt_iff₀ hR_pos]; exact ht
  rw [harg, complexJacobiDn_add_legendreK_I_mul hk0 hk1 hu, Complex.ofReal_re]
  refine ⟨by simpa using hu, ?_⟩
  exact div_pos (mul_pos hk'0 (jacobiCn_pos_of_abs_lt hk'_sq hu)) (jacobiDn_pos hk'_sq _)

/-- Imaginary-time complementary motion identity:
`φ(i t + K √R) - π = ϕ(t)` for `0 < R`, `0 < k < 1`, and `|t| ≤ K'(k) √R`. -/
theorem oscillatoryMotionC_imag_sub_pi_eq_complementaryMotion {R k : ℝ} (hR : 0 < R)
    (hk0 : 0 < k) (hk1 : k < 1) {t : ℝ}
    (ht : |t| ≤ legendreK (complementaryModulus k) * √R) :
    oscillatoryMotionC R k (Complex.I * (t : ℂ) + ((legendreK k * √R : ℝ) : ℂ)) -
        (Real.pi : ℂ) =
      (complementaryMotion R k t : ℂ) := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hR_pos : 0 < √R := Real.sqrt_pos.2 hR
  let k' := complementaryModulus k
  have hk'0 : 0 < k' := complementaryModulus_pos hk
  have hk'_sq : k' ^ 2 < 1 := complementaryModulus_sq_lt_one hk0.ne'
  have hk'' : complementaryModulus k' = k := complementaryModulus_complementaryModulus hk0.le hk1.le
  have hu : |t / √R| ≤ legendreK k' := by
    rw [abs_div, abs_of_pos hR_pos, div_le_iff₀ hR_pos]; exact ht
  have harg : (Complex.I * (t : ℂ) + ((legendreK k * √R : ℝ) : ℂ)) / (√R : ℂ) =
      Complex.I * ((t / √R : ℝ) : ℂ) + (legendreK k : ℂ) := by
    push_cast; field_simp [Complex.ofReal_ne_zero.2 hR_pos.ne']
  have hdn_pos : 0 < jacobiDn k' (t / √R) := jacobiDn_pos hk'_sq (t / √R)
  have hsn_real : complexJacobiSn k (Complex.I * ((t / √R : ℝ) : ℂ) + (legendreK k : ℂ)) =
      ((1 / jacobiDn k' (t / √R) : ℝ) : ℂ) := by
    rcases lt_or_eq_of_le hu with hu_lt | hu_eq
    · exact complexJacobiSn_add_legendreK_I_mul hk0 hk1 hu_lt
    · have hpm := abs_eq (legendreK_pos hk'_sq).le |>.1 hu_eq
      have hdn_eq : jacobiDn k' (t / √R) = k := by
        rcases hpm with h | h <;>
          simp [h, jacobiDn_legendreK hk'_sq, ← complementaryModulus_def, hk'']
      rw [hdn_eq]
      rcases hpm with h | h
      · rw [h, add_comm, complexJacobiSn_legendreK_add_I_mul_compl hk0 hk1]; push_cast; rfl
      · have hsn_odd : complexJacobiSn k (Complex.I * (-(legendreK k' : ℂ)) + (legendreK k : ℂ)) =
            complexJacobiSn k ((legendreK k : ℂ) + Complex.I * (legendreK k' : ℂ)) := by
          have hshift : Complex.I * (-(legendreK k' : ℂ)) + (legendreK k : ℂ) =
              -(((legendreK k : ℂ) + Complex.I * (legendreK k' : ℂ)) - 2 * (legendreK k : ℂ)) := by
            ring
          rw [hshift, complexJacobiSn_neg,
            show ((legendreK k : ℂ) + Complex.I * (legendreK k' : ℂ)) - 2 * (legendreK k : ℂ) =
              ((legendreK k : ℂ) + Complex.I * (legendreK k' : ℂ)) +
                -(2 * (legendreK k : ℂ)) by ring]
          have hper := complexJacobiSn_add_two_mul_legendreK k
            (((legendreK k : ℂ) + Complex.I * (legendreK k' : ℂ)) - 2 * (legendreK k : ℂ))
          rw [sub_add_cancel] at hper
          linear_combination -hper
        rw [h]; push_cast; rw [hsn_odd, complexJacobiSn_legendreK_add_I_mul_compl hk0 hk1]
  have hdn_sq : k ^ 2 ≤ jacobiDn k' (t / √R) ^ 2 := by
    have hpy := jacobiDn_sq_add_sq_mul_jacobiSn_sq hk'_sq.le (t / √R)
    have hsn1 : jacobiSn k' (t / √R) ^ 2 ≤ 1 := by
      rw [jacobiSn_def]; exact Real.sin_sq_le_one _
    have hk'2 : k' ^ 2 = 1 - k ^ 2 := complementaryModulus_sq hk.le
    nlinarith [sq_nonneg k']
  have hk_le_dn : k ≤ jacobiDn k' (t / √R) := by
    nlinarith [sq_nonneg (jacobiDn k' (t / √R) - k)]
  have hratio_abs : |k * (1 / jacobiDn k' (t / √R))| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    calc k * (1 / jacobiDn k' (t / √R)) = k / jacobiDn k' (t / √R) := by ring
      _ ≤ 1 := (div_le_one hdn_pos).2 hk_le_dn
  have hreal_eq : 2 * Real.arcsin (k * (1 / jacobiDn k' (t / √R))) - Real.pi =
      complementaryMotion R k t := by
    rw [complementaryMotion_eq_neg_two_mul_arcsin, ← complementaryModulus_def]
    change 2 * Real.arcsin (k * (1 / jacobiDn k' (t / √R))) - Real.pi =
      -2 * Real.arcsin (k' * jacobiSn k' (t / √R + legendreK k'))
    rw [jacobiSn_add_legendreK hk'_sq]
    set θ₁ := Real.arcsin (k / jacobiDn k' (t / √R)) - Real.pi / 2
    set θ₂ := -Real.arcsin (k' * (jacobiCn k' (t / √R) / jacobiDn k' (t / √R)))
    have hk_div_ge : 0 ≤ k / jacobiDn k' (t / √R) := by positivity
    have hθ₁_mem : θ₁ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have ha1 := Real.arcsin_nonneg.2 hk_div_ge
      have ha2 := Real.arcsin_le_pi_div_two (k / jacobiDn k' (t / √R))
      dsimp only [θ₁]
      exact ⟨by linarith, by linarith⟩
    have harg2_abs : |k' * (jacobiCn k' (t / √R) / jacobiDn k' (t / √R))| ≤ 1 := by
      have h1 : |k' * (jacobiCn k' (t / √R) / jacobiDn k' (t / √R))| ^ 2 ≤ 1 := by
        rw [sq_abs, mul_pow, div_pow, ← mul_div_assoc, div_le_one (sq_pos_of_pos hdn_pos)]
        have hdn_py := jacobiDn_sq_add_sq_mul_jacobiSn_sq hk'_sq.le (t / √R)
        have hsc := jacobiSn_sq_add_jacobiCn_sq k' (t / √R)
        have hk'2 : k' ^ 2 = 1 - k ^ 2 := complementaryModulus_sq hk.le
        rw [hk'2] at hdn_py
        have hcn_sq : k' ^ 2 * jacobiCn k' (t / √R) ^ 2 = jacobiDn k' (t / √R) ^ 2 - k ^ 2 := by
          rw [hk'2]; linear_combination (1 - k ^ 2) * hsc - hdn_py
        rw [hcn_sq]
        nlinarith [sq_nonneg k]
      nlinarith [sq_abs (k' * (jacobiCn k' (t / √R) / jacobiDn k' (t / √R)))]
    have hθ₂_mem : θ₂ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have h1 := Real.neg_pi_div_two_le_arcsin (k' * (jacobiCn k' (t / √R) / jacobiDn k' (t / √R)))
      have h2 := Real.arcsin_le_pi_div_two (k' * (jacobiCn k' (t / √R) / jacobiDn k' (t / √R)))
      dsimp only [θ₂]
      exact ⟨by linarith, by linarith⟩
    have hsin_eq : Real.sin θ₁ = Real.sin θ₂ := by
      dsimp only [θ₁, θ₂]
      rw [Real.sin_sub_pi_div_two, Real.cos_arcsin, Real.sin_neg,
        Real.sin_arcsin (abs_le.1 harg2_abs).1 (abs_le.1 harg2_abs).2]
      have hdn_py := jacobiDn_sq_add_sq_mul_jacobiSn_sq hk'_sq.le (t / √R)
      have hsc := jacobiSn_sq_add_jacobiCn_sq k' (t / √R)
      have hk'2 : k' ^ 2 = 1 - k ^ 2 := complementaryModulus_sq hk.le
      have hrad : 1 - (k / jacobiDn k' (t / √R)) ^ 2 =
          (k' * (jacobiCn k' (t / √R) / jacobiDn k' (t / √R))) ^ 2 := by
        field_simp [hdn_pos.ne']
        rw [hk'2] at hdn_py ⊢
        linear_combination hdn_py - (1 - k ^ 2) * hsc
      have hnn : 0 ≤ k' * (jacobiCn k' (t / √R) / jacobiDn k' (t / √R)) :=
        mul_nonneg hk'0.le (div_nonneg (jacobiCn_nonneg_of_abs_le hk'_sq hu) hdn_pos.le)
      rw [hrad, Real.sqrt_sq hnn]
    have hθ_eq : θ₁ = θ₂ := Real.injOn_sin hθ₁_mem hθ₂_mem hsin_eq
    have h1' : 2 * Real.arcsin (k * (1 / jacobiDn k' (t / √R))) - Real.pi = 2 * θ₁ := by
      dsimp only [θ₁]; ring_nf
    have h2' : -2 * Real.arcsin (k' * (jacobiCn k' (t / √R) / jacobiDn k' (t / √R))) = 2 * θ₂ := by
      dsimp only [θ₂]; ring
    rw [h1', h2', hθ_eq]
  rw [oscillatoryMotionC_def, harg, hsn_real, ← Complex.ofReal_mul, complexArcsin_ofReal hratio_abs]
  have hc : (2 : ℂ) * (Real.arcsin (k * (1 / jacobiDn k' (t / √R))) : ℂ) - (Real.pi : ℂ) =
      ((2 * Real.arcsin (k * (1 / jacobiDn k' (t / √R))) - Real.pi : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hc, hreal_eq]

end Pendulum

end Papers.arxiv_2305_06717

end
