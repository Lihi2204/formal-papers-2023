module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitish Deshpande, Miguel R. Castellanos,
   Saeed R. Khosravirad, Jinfeng Du, Harish Viswanathan, Robert W. Heath, "A generalization of
   the achievable rate of a MISO system using Bode-Fano wideband matching theory",
   arXiv:2310.09723 (v1), https://arxiv.org/abs/2310.09723v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2310_09723.BodeFanoKernels
public import Papers.arxiv_2310_09723.BoxCar
public import Papers.arxiv_2310_09723.NetworkModel
public import Papers.arxiv_2310_09723.OptimizationDefs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Chu Antenna Models, Bode-Fano Constraints, and Analog Beamforming Arrays

Formalization of the single-element Chu electric antenna circuit model, its rational scattering
parameter, passivity and Bode-Fano root analysis, the two fourth-order Bode-Fano integral
constraints and frequency-flat box-car transmission coefficient, and the two-element Chu antenna
array with mutual coupling and even/odd analog beamforming modes.

## Main declarations

* `chuCapacitance`, `chuInductance`, `chuImpedance`, `chuImpedance_eq_circuit`, `chuScattering`,
  `rationalLoadScattering_chuImpedance`, `chuImpedance_re_jw`, `chuImpedance_re_jw_pos`,
  `chuScattering_norm_sq_jw`, `chuScattering_norm_le_one`, `chuScattering_norm_lt_one`,
  `chuScattering_root_eq`, `isBodeFanoRoot_chuScattering_iff`:
  single Chu antenna circuit model, Cayley scattering derivation, passivity, and Bode-Fano root
  characterization.
* `chuXi1`, `chuB1`, `chuXi2`, `chuB2`, `chuXi1_eq_table1ImagAxisXi`, `chuXi1_nonneg`,
  `chuXi2_nonneg`, `chuXi1_pos`, `chuXi2_pos`, `continuousOn_chuXi1`, `continuousOn_chuXi2`,
  `integrableOn_chuXi1`, `integrableOn_chuXi2`, `integral_chuXi1`, `integral_chuXi2`,
  `integral_chuXi1_pos`, `integral_chuXi2_pos`, `chuSingleChannel`, `chuSingleR1`, `chuSingleR2`,
  `chuSingleBoxCar`, `chuSingleBoxCar_eq_boxCarCoeff`:
  single-Chu Bode-Fano kernels, closed-form passband integrals, wireless channel, and box-car
  matching level.
* `chuMutualImpedance`, `chuArrayImpedance`, `chuArrayScattering`, `chuEvenBeamformer`,
  `chuOddBeamformer`, `chuEvenBeamformer_normSq`, `chuOddBeamformer_normSq`,
  `isPassiveScattering_beamformer_of_normSq_le_one`, `isPassiveScattering_chuEvenBeamformer`,
  `isPassiveScattering_chuOddBeamformer`, `equivalentLoadScattering_chuBeamformer`,
  `equivalentLoadScattering_chuEvenBeamformer`, `equivalentLoadScattering_chuOddBeamformer`,
  `chuArrayChannel`, `chuArrayBoxCarR`, `chuArrayBoxCarR_eq_rhpBoxCarRatio`,
  `chuArrayBoxCarR_eq_exp_neg_bound`:
  two-element Chu array mutual impedance and scattering matrix, passivity and equivalent load
  scattering of even/odd analog beamformers, array channel, and RHP box-car reflection ratio.

## Source correspondence

Read against `main_Nitish_TWC_preprint.tex` (`arXiv:2310.09723v1`):

* Section 4.2 (`\label{subsec: single dipole}`, L1416–1557, Eqs. `\label{eqn: bf chu antenna1}`
  `(22a)`–`\label{eqn: bf chu antenna2}` `(22b)`): single Chu antenna circuit, scattering,
  Bode-Fano bounds, wireless channel, and frequency-flat box-car transmission (L1515–1524).
* Section 4.3 (`\label{subsec: two dipoles}`, L1560–1698, Eqs. `(23)` at L1567, `\label{eqn sRT}`
  `(24)` at L1622, and `(25)` at L1689): two-element Chu array mutual impedance, scattering matrix,
  even/odd beamforming modes, wireless channel, and RHP box-car reflection ratio.
-/

public section
noncomputable section

namespace Papers.arxiv_2310_09723

open MeasureTheory Set
open scoped Matrix

/-! ### Section 1: Single Chu Antenna Model -/

/-- Equivalent series capacitance `C = a / (c * R)` of a Chu electric antenna enclosed in a
sphere of radius `a` with speed of light `c` and radiation resistance `R`. -/
def chuCapacitance (a c R : ℝ) : ℝ :=
  a / (c * R)

/-- Defining formula for `chuCapacitance`. -/
theorem chuCapacitance_def : chuCapacitance = fun a c R ↦ a / (c * R) := by rfl

/-- Pointwise evaluation of `chuCapacitance`. -/
theorem chuCapacitance_apply (a c R : ℝ) : chuCapacitance a c R = a / (c * R) := by rfl

/-- Equivalent parallel inductance `L = a * R / c` of a Chu electric antenna enclosed in a
sphere of radius `a` with speed of light `c` and radiation resistance `R`. -/
def chuInductance (a c R : ℝ) : ℝ :=
  a * R / c

/-- Defining formula for `chuInductance`. -/
theorem chuInductance_def : chuInductance = fun a c R ↦ a * R / c := by rfl

/-- Pointwise evaluation of `chuInductance`. -/
theorem chuInductance_apply (a c R : ℝ) : chuInductance a c R = a * R / c := by rfl

/-- Complex input impedance `Z_T(s) = R / (s * (a / c)) + R / (1 + (s * (a / c))⁻¹)` of a
single Chu electric antenna at complex frequency `s`. -/
def chuImpedance (a c R : ℝ) (s : ℂ) : ℂ :=
  (R : ℂ) / (s * ((a : ℂ) / (c : ℂ))) + (R : ℂ) / (1 + (s * ((a : ℂ) / (c : ℂ)))⁻¹)

/-- Defining formula for `chuImpedance`. -/
theorem chuImpedance_def :
    chuImpedance = fun (a c R : ℝ) (s : ℂ) ↦
      (R : ℂ) / (s * ((a : ℂ) / (c : ℂ))) + (R : ℂ) / (1 + (s * ((a : ℂ) / (c : ℂ)))⁻¹) := by
  rfl

/-- Pointwise evaluation of `chuImpedance`. -/
theorem chuImpedance_apply (a c R : ℝ) (s : ℂ) :
    chuImpedance a c R s =
      (R : ℂ) / (s * ((a : ℂ) / (c : ℂ))) + (R : ℂ) / (1 + (s * ((a : ℂ) / (c : ℂ)))⁻¹) := by
  rfl

/-- Circuit realization of `chuImpedance`: series capacitance `C = a / (c * R)` connected to the
parallel combination of resistance `R` and inductance `L = a * R / c`. -/
theorem chuImpedance_eq_circuit {a c R : ℝ} {s : ℂ} (ha : a ≠ 0) (hc : c ≠ 0) (hR : R ≠ 0)
    (hs : s ≠ 0) :
    chuImpedance a c R s =
      1 / (s * (chuCapacitance a c R : ℂ)) +
        (1 / (R : ℂ) + 1 / (s * (chuInductance a c R : ℂ)))⁻¹ := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  simp only [chuImpedance_apply, chuCapacitance_apply, chuInductance_apply,
    Complex.ofReal_div, Complex.ofReal_mul]
  have h1 : (R : ℂ) / (s * ((a : ℂ) / (c : ℂ))) = 1 / (s * ((a : ℂ) / ((c : ℂ) * (R : ℂ)))) := by
    field_simp
  have h2 : (1 / (R : ℂ) + 1 / (s * ((a : ℂ) * (R : ℂ) / (c : ℂ)))) =
      (1 + (s * ((a : ℂ) / (c : ℂ)))⁻¹) / (R : ℂ) := by
    field_simp
  rw [h1, h2, inv_div]

/-- Rational scattering parameter `S_T(s) = (2 * s^2 * (a / c)^2 + 2 * s * (a / c) + 1)⁻¹` of a
single Chu electric antenna. -/
def chuScattering (a c : ℝ) (s : ℂ) : ℂ :=
  (2 * s ^ 2 * ((a : ℂ) / (c : ℂ)) ^ 2 + 2 * s * ((a : ℂ) / (c : ℂ)) + 1)⁻¹

/-- Defining formula for `chuScattering`. -/
theorem chuScattering_def :
    chuScattering = fun (a c : ℝ) (s : ℂ) ↦
      (2 * s ^ 2 * ((a : ℂ) / (c : ℂ)) ^ 2 + 2 * s * ((a : ℂ) / (c : ℂ)) + 1)⁻¹ := by
  rfl

/-- Pointwise evaluation of `chuScattering`. -/
theorem chuScattering_apply (a c : ℝ) (s : ℂ) :
    chuScattering a c s =
      (2 * s ^ 2 * ((a : ℂ) / (c : ℂ)) ^ 2 + 2 * s * ((a : ℂ) / (c : ℂ)) + 1)⁻¹ := by
  rfl

/-- Cayley impedance-to-scattering derivation for a single Chu antenna: the rational load
scattering parameter of `chuImpedance a c R s` with respect to reference resistance `R` equals
`chuScattering a c s`. -/
theorem rationalLoadScattering_chuImpedance {a c R : ℝ} {s : ℂ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hR : R ≠ 0) (hs : s ≠ 0) (h1 : 1 + (s * ((a : ℂ) / (c : ℂ)))⁻¹ ≠ 0)
    (h2 : 2 * s ^ 2 * ((a : ℂ) / (c : ℂ)) ^ 2 + 2 * s * ((a : ℂ) / (c : ℂ)) + 1 ≠ 0) :
    rationalLoadScattering (chuImpedance a c R s) (R : ℂ) = chuScattering a c s := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  set u : ℂ := s * ((a : ℂ) / (c : ℂ))
  have hu : u ≠ 0 := mul_ne_zero hs (div_ne_zero haC hcC)
  have hu1 : u + 1 ≠ 0 := by
    intro h
    apply h1
    have hinv : u⁻¹ = -1 := by
      have : u = -1 := eq_neg_of_add_eq_zero_left h
      simp [this]
    rw [hinv]
    ring
  have hpoly : 2 * u ^ 2 + 2 * u + 1 ≠ 0 := by
    convert h2 using 1
    simp only [u]
    ring
  have hZ : chuImpedance a c R s = (R : ℂ) * (u ^ 2 + u + 1) / (u * (u + 1)) := by
    rw [chuImpedance_apply]
    change (R : ℂ) / u + (R : ℂ) / (1 + u⁻¹) = (R : ℂ) * (u ^ 2 + u + 1) / (u * (u + 1))
    field_simp
    ring
  have hsub : chuImpedance a c R s - (R : ℂ) = (R : ℂ) / (u * (u + 1)) := by
    rw [hZ]
    field_simp
    ring
  have hadd : chuImpedance a c R s + (R : ℂ) =
      (R : ℂ) * (2 * u ^ 2 + 2 * u + 1) / (u * (u + 1)) := by
    rw [hZ]
    field_simp
    ring
  rw [rationalLoadScattering_apply, hsub, hadd, chuScattering_apply]
  have hpoly_eq :
      2 * s ^ 2 * ((a : ℂ) / (c : ℂ)) ^ 2 + 2 * s * ((a : ℂ) / (c : ℂ)) + 1 =
        2 * u ^ 2 + 2 * u + 1 := by
    simp only [u]; ring
  rw [hpoly_eq]
  field_simp

/-- Closed-form real part of the Chu antenna input impedance on the imaginary axis
`s = j * 2π * f`: `Re(Z_T(j 2π f)) = R * (2π f a / c)^2 / (1 + (2π f a / c)^2)`. -/
theorem chuImpedance_re_jw {a c R f : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (hf : f ≠ 0) :
    (chuImpedance a c R (Complex.I * (2 * Real.pi * f))).re =
      R * (2 * Real.pi * f * a / c) ^ 2 / (1 + (2 * Real.pi * f * a / c) ^ 2) := by
  set x : ℝ := 2 * Real.pi * f * a / c
  have hx : x ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hf) ha) hc
  have hu : Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ)) * ((a : ℂ) / (c : ℂ)) =
      Complex.I * (x : ℂ) := by
    simp only [x, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [chuImpedance_apply, hu, Complex.add_re]
  have hterm1 : ((R : ℂ) / (Complex.I * (x : ℂ))).re = 0 := by
    have hEq : (R : ℂ) / (Complex.I * (x : ℂ)) = Complex.I * ((-(R / x) : ℝ) : ℂ) := by
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
      simp only [Complex.ofReal_neg, Complex.ofReal_div]
      field_simp [Complex.I_ne_zero, hxC]
      rw [Complex.I_sq]
      ring
    rw [hEq]
    simp
  have hterm2 : ((R : ℂ) / (1 + (Complex.I * (x : ℂ))⁻¹)).re = R * x ^ 2 / (1 + x ^ 2) := by
    have hdenom : 1 + (Complex.I * (x : ℂ))⁻¹ = (1 : ℂ) + Complex.I * (-(x⁻¹ : ℝ) : ℂ) := by
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
      simp only [Complex.ofReal_inv]
      field_simp [Complex.I_ne_zero, hxC]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hdenom, div_eq_mul_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.inv_re, Complex.normSq_apply]
    have hre1 : ((1 : ℂ) + Complex.I * (-(x⁻¹ : ℝ) : ℂ)).re = 1 := by simp
    have him1 : ((1 : ℂ) + Complex.I * (-(x⁻¹ : ℝ) : ℂ)).im = -x⁻¹ := by simp
    rw [hre1, him1]
    have h1x : 1 + x ^ 2 ≠ 0 := by positivity
    field_simp [hx, h1x]
    ring
  rw [hterm1, hterm2, zero_add]

/-- Strict passivity of the Chu antenna input impedance on the imaginary axis: for `a, c, R > 0`
and `f ≠ 0`, `Re(Z_T(j 2π f)) > 0`. -/
theorem chuImpedance_re_jw_pos {a c R f : ℝ} (ha : 0 < a) (hc : 0 < c) (hR : 0 < R)
    (hf : f ≠ 0) :
    0 < (chuImpedance a c R (Complex.I * (2 * Real.pi * f))).re := by
  rw [chuImpedance_re_jw ha.ne' hc.ne' hf]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx : (2 * Real.pi * f * a / c) ^ 2 > 0 := by
    refine sq_pos_of_ne_zero ?_
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi.ne') hf) ha.ne') hc.ne'
  positivity

/-- Exact squared magnitude of the single Chu antenna scattering parameter on the imaginary axis
`s = j * 2π * f`: `|S_T(j 2π f)|^2 = (1 + 4 * (2π f a / c)^4)⁻¹`. -/
theorem chuScattering_norm_sq_jw (a c f : ℝ) :
    ‖chuScattering a c (Complex.I * (2 * Real.pi * f))‖ ^ 2 =
      (1 + 4 * (2 * Real.pi * f * a / c) ^ 4)⁻¹ := by
  set x : ℝ := 2 * Real.pi * f * a / c
  have hpoly :
      2 * (Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ))) ^ 2 * ((a : ℂ) / (c : ℂ)) ^ 2 +
        2 * (Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ))) * ((a : ℂ) / (c : ℂ)) + 1 =
        ((1 - 2 * x ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * x : ℝ) : ℂ) := by
    simp only [x, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.ofReal_div]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [chuScattering_apply, norm_inv, inv_pow, hpoly, Complex.sq_norm, Complex.normSq_apply]
  have hre : (((1 - 2 * x ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * x : ℝ) : ℂ)).re = 1 - 2 * x ^ 2 := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
    ring
  have him : (((1 - 2 * x ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * x : ℝ) : ℂ)).im = 2 * x := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]
    ring
  rw [hre, him]
  congr 1
  ring

/-- Passivity of the single Chu antenna scattering parameter at every real frequency `f`. -/
theorem chuScattering_norm_le_one (a c f : ℝ) :
    ‖chuScattering a c (Complex.I * (2 * Real.pi * f))‖ ≤ 1 := by
  have hsq : ‖chuScattering a c (Complex.I * (2 * Real.pi * f))‖ ^ 2 ≤ 1 := by
    rw [chuScattering_norm_sq_jw]
    exact inv_le_one_of_one_le₀ (by linarith [pow_nonneg (sq_nonneg (2 * Real.pi * f * a / c)) 2])
  nlinarith [norm_nonneg (chuScattering a c (Complex.I * (2 * Real.pi * f)))]

/-- Strict passivity of the single Chu antenna scattering parameter at every nonzero frequency
`f ≠ 0` when `a > 0` and `c > 0`. -/
theorem chuScattering_norm_lt_one {a c f : ℝ} (ha : 0 < a) (hc : 0 < c) (hf : f ≠ 0) :
    ‖chuScattering a c (Complex.I * (2 * Real.pi * f))‖ < 1 := by
  have hx : 2 * Real.pi * f * a / c ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hf) ha.ne')
      hc.ne'
  have hx4 : 0 < (2 * Real.pi * f * a / c) ^ 4 := by
    have : 0 < (2 * Real.pi * f * a / c) ^ 2 := sq_pos_of_ne_zero hx
    nlinarith
  have hsq : ‖chuScattering a c (Complex.I * (2 * Real.pi * f))‖ ^ 2 < 1 := by
    rw [chuScattering_norm_sq_jw]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  nlinarith [norm_nonneg (chuScattering a c (Complex.I * (2 * Real.pi * f)))]

/-- Algebraic identity underlying the fourth-order Bode-Fano transmission-zero equation for a
single Chu antenna: multiplying the denominator polynomials at `-s` and `s` cancels all
intermediate terms and yields `4 * (s * (a / c))^4 + 1`. -/
theorem chuScattering_root_eq (a c : ℝ) (s : ℂ) :
    (2 * (-s) ^ 2 * ((a : ℂ) / (c : ℂ)) ^ 2 + 2 * (-s) * ((a : ℂ) / (c : ℂ)) + 1) *
      (2 * s ^ 2 * ((a : ℂ) / (c : ℂ)) ^ 2 + 2 * s * ((a : ℂ) / (c : ℂ)) + 1) =
      4 * (s * ((a : ℂ) / (c : ℂ))) ^ 4 + 1 := by
  ring

/-- Complete Bode-Fano root characterization for a single Chu antenna (`a ≠ 0`, `c ≠ 0`): the
only root of `S_T(-s) * S_T(s) - 1 = 0` is the fourth-order root `s = 0`. -/
theorem isBodeFanoRoot_chuScattering_iff {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (s : ℂ) :
    IsBodeFanoRoot (chuScattering a c) s ↔ s = 0 := by
  rw [isBodeFanoRoot_iff, chuScattering_apply, chuScattering_apply, ← mul_inv,
    chuScattering_root_eq]
  have hac : (a : ℂ) / (c : ℂ) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr ha) (Complex.ofReal_ne_zero.mpr hc)
  constructor
  · intro h
    have h1 : 4 * (s * ((a : ℂ) / (c : ℂ))) ^ 4 + 1 = 1 := inv_eq_one.mp h
    have h4 : (4 : ℂ) * (s * ((a : ℂ) / (c : ℂ))) ^ 4 = 0 := by linear_combination h1
    have hpow : (s * ((a : ℂ) / (c : ℂ))) ^ 4 = 0 :=
      (mul_eq_zero.mp h4).resolve_left (by norm_num)
    have hmul : s * ((a : ℂ) / (c : ℂ)) = 0 := eq_zero_of_pow_eq_zero hpow
    exact (mul_eq_zero.mp hmul).resolve_right hac
  · intro hs
    subst hs
    simp

/-! ### Section 2: Single-Chu Bode-Fano Bounds, Channel, and Box-Car Level -/

/-- First Bode-Fano frequency kernel `ξ₁(f) = 1 / (2π^2 f^2)` for a single Chu antenna
(Eq. `(22a)`). -/
def chuXi1 (f : ℝ) : ℝ :=
  1 / (2 * Real.pi ^ 2 * f ^ 2)

/-- Defining formula for `chuXi1`. -/
theorem chuXi1_def : chuXi1 = fun f ↦ 1 / (2 * Real.pi ^ 2 * f ^ 2) := by rfl

/-- Pointwise evaluation of `chuXi1`. -/
theorem chuXi1_apply (f : ℝ) : chuXi1 f = 1 / (2 * Real.pi ^ 2 * f ^ 2) := by rfl

/-- First Bode-Fano upper bound `B₁ = 2a / c` for a single Chu antenna (Eq. `(22a)`). -/
def chuB1 (a c : ℝ) : ℝ :=
  2 * a / c

/-- Defining formula for `chuB1`. -/
theorem chuB1_def : chuB1 = fun a c ↦ 2 * a / c := by rfl

/-- Pointwise evaluation of `chuB1`. -/
theorem chuB1_apply (a c : ℝ) : chuB1 a c = 2 * a / c := by rfl

/-- Second Bode-Fano frequency kernel `ξ₂(f) = 1 / (8π^4 f^4)` for a single Chu antenna
(Eq. `(22b)`). -/
def chuXi2 (f : ℝ) : ℝ :=
  1 / (8 * Real.pi ^ 4 * f ^ 4)

/-- Defining formula for `chuXi2`. -/
theorem chuXi2_def : chuXi2 = fun f ↦ 1 / (8 * Real.pi ^ 4 * f ^ 4) := by rfl

/-- Pointwise evaluation of `chuXi2`. -/
theorem chuXi2_apply (f : ℝ) : chuXi2 f = 1 / (8 * Real.pi ^ 4 * f ^ 4) := by rfl

/-- Second Bode-Fano upper bound `B₂ = 4a^3 / (3c^3)` for a single Chu antenna
(Eq. `(22b)`). -/
def chuB2 (a c : ℝ) : ℝ :=
  4 * a ^ 3 / (3 * c ^ 3)

/-- Defining formula for `chuB2`. -/
theorem chuB2_def : chuB2 = fun a c ↦ 4 * a ^ 3 / (3 * c ^ 3) := by rfl

/-- Pointwise evaluation of `chuB2`. -/
theorem chuB2_apply (a c : ℝ) : chuB2 a c = 4 * a ^ 3 / (3 * c ^ 3) := by rfl

/-- The first single-Chu Bode-Fano kernel coincides with the imaginary-axis table kernel at the
origin `f_i = 0`. -/
theorem chuXi1_eq_table1ImagAxisXi (f : ℝ) : chuXi1 f = table1ImagAxisXi 0 f :=
  (table1ImagAxisXi_zero f).symm

/-- `chuXi1` is everywhere nonnegative. -/
theorem chuXi1_nonneg (f : ℝ) : 0 ≤ chuXi1 f := by
  rw [chuXi1_apply]; positivity

/-- `chuXi2` is everywhere nonnegative. -/
theorem chuXi2_nonneg (f : ℝ) : 0 ≤ chuXi2 f := by
  rw [chuXi2_apply]; positivity

/-- `chuXi1` is strictly positive at every nonzero frequency. -/
theorem chuXi1_pos {f : ℝ} (hf : f ≠ 0) : 0 < chuXi1 f := by
  rw [chuXi1_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hf2 : 0 < f ^ 2 := sq_pos_of_ne_zero hf
  positivity

/-- `chuXi2` is strictly positive at every nonzero frequency. -/
theorem chuXi2_pos {f : ℝ} (hf : f ≠ 0) : 0 < chuXi2 f := by
  rw [chuXi2_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hf2 : 0 < f ^ 2 := sq_pos_of_ne_zero hf
  have hf4 : 0 < f ^ 4 := by nlinarith
  positivity

/-- `chuXi1` is continuous on every positive passband `[fMin, fMax]` (`0 < fMin`). -/
theorem continuousOn_chuXi1 {fMin fMax : ℝ} (hfMin : 0 < fMin) :
    ContinuousOn chuXi1 (Set.Icc fMin fMax) := by
  rw [chuXi1_def]
  refine continuousOn_const.div (continuousOn_const.mul (continuousOn_pow 2)) fun f hf ↦ ?_
  have hpos : 0 < f := lt_of_lt_of_le hfMin hf.1
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- `chuXi2` is continuous on every positive passband `[fMin, fMax]` (`0 < fMin`). -/
theorem continuousOn_chuXi2 {fMin fMax : ℝ} (hfMin : 0 < fMin) :
    ContinuousOn chuXi2 (Set.Icc fMin fMax) := by
  rw [chuXi2_def]
  refine continuousOn_const.div (continuousOn_const.mul (continuousOn_pow 4)) fun f hf ↦ ?_
  have hpos : 0 < f := lt_of_lt_of_le hfMin hf.1
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- `chuXi1` is integrable on every positive passband `[fMin, fMax]` (`0 < fMin`). -/
theorem integrableOn_chuXi1 {fMin fMax : ℝ} (hfMin : 0 < fMin) :
    IntegrableOn chuXi1 (Set.Icc fMin fMax) :=
  (continuousOn_chuXi1 hfMin).integrableOn_Icc

/-- `chuXi2` is integrable on every positive passband `[fMin, fMax]` (`0 < fMin`). -/
theorem integrableOn_chuXi2 {fMin fMax : ℝ} (hfMin : 0 < fMin) :
    IntegrableOn chuXi2 (Set.Icc fMin fMax) :=
  (continuousOn_chuXi2 hfMin).integrableOn_Icc

/-- Closed-form passband integral of `chuXi1` over `[fMin, fMax]` (`0 < fMin ≤ fMax`). -/
theorem integral_chuXi1 {fMin fMax : ℝ} (hfMin : 0 < fMin) (hle : fMin ≤ fMax) :
    ∫ f in Set.Icc fMin fMax, chuXi1 f = (1 / (2 * Real.pi ^ 2)) * (1 / fMin - 1 / fMax) := by
  have heq : chuXi1 = table1ImagAxisXi 0 := funext chuXi1_eq_table1ImagAxisXi
  rw [heq]
  exact integral_table1ImagAxisXi_zero hfMin hle

/-- Closed-form passband integral of `chuXi2` over `[fMin, fMax]` (`0 < fMin ≤ fMax`). -/
theorem integral_chuXi2 {fMin fMax : ℝ} (hfMin : 0 < fMin) (hle : fMin ≤ fMax) :
    ∫ f in Set.Icc fMin fMax, chuXi2 f =
      (1 / fMin ^ 3 - 1 / fMax ^ 3) / (24 * Real.pi ^ 4) := by
  have hcongr : EqOn chuXi2 (fun f ↦ (1 / (8 * Real.pi ^ 4)) * (f ^ 4)⁻¹) (Set.Icc fMin fMax) :=
    fun f _ ↦ by rw [chuXi2_apply]; ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hcongr,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_const_mul]
  have hderiv : ∀ f ∈ Set.uIcc fMin fMax,
      HasDerivAt (fun x : ℝ ↦ -(3 * x ^ 3)⁻¹) ((f ^ 4)⁻¹) f := by
    intro f hf
    rw [Set.uIcc_of_le hle] at hf
    have hf0 : f ≠ 0 := (lt_of_lt_of_le hfMin hf.1).ne'
    have hpow : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 3) (9 * f ^ 2) f := by
      have h3 := (hasDerivAt_pow 3 f).const_mul (3 : ℝ)
      convert h3 using 1
      ring
    have hinv := (hpow.inv (by positivity : 3 * f ^ 3 ≠ 0)).fun_neg
    convert hinv using 1
    field_simp [hf0]
    ring
  have hint : IntervalIntegrable (fun f : ℝ ↦ (f ^ 4)⁻¹) volume fMin fMax := by
    refine ContinuousOn.intervalIntegrable fun f hf ↦ ?_
    rw [Set.uIcc_of_le hle] at hf
    exact ((continuousAt_id.pow 4).inv₀
      (pow_ne_zero 4 (lt_of_lt_of_le hfMin hf.1).ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hfMin0 : fMin ≠ 0 := hfMin.ne'
  have hfMax0 : fMax ≠ 0 := (lt_of_lt_of_le hfMin hle).ne'
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hfMin0, hfMax0, hpi0]
  ring

/-- The passband integral of `chuXi1` is strictly positive whenever `0 < fMin < fMax`. -/
theorem integral_chuXi1_pos {fMin fMax : ℝ} (hfMin : 0 < fMin) (hlt : fMin < fMax) :
    0 < ∫ f in Set.Icc fMin fMax, chuXi1 f := by
  rw [integral_chuXi1 hfMin hlt.le]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsub : 0 < 1 / fMin - 1 / fMax := sub_pos.mpr (one_div_lt_one_div_of_lt hfMin hlt)
  positivity

/-- The passband integral of `chuXi2` is strictly positive whenever `0 < fMin < fMax`. -/
theorem integral_chuXi2_pos {fMin fMax : ℝ} (hfMin : 0 < fMin) (hlt : fMin < fMax) :
    0 < ∫ f in Set.Icc fMin fMax, chuXi2 f := by
  rw [integral_chuXi2 hfMin hlt.le]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpow : fMin ^ 3 < fMax ^ 3 := pow_lt_pow_left₀ hlt hfMin.le (by norm_num)
  have hsub : 0 < 1 / fMin ^ 3 - 1 / fMax ^ 3 :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (pow_pos hfMin 3) hpow)
  positivity

/-- Wireless line-of-sight channel transfer function `S_RT(f)` for a single Chu transmit antenna
at distance `dTxRx` with antenna gain `G`, characteristic impedance `Z₀`, and receive antenna
impedance `Z_R`. -/
def chuSingleChannel (a c R : ℝ) (Z₀ Z_R : ℂ → ℂ) (dTxRx G : ℝ) (f : ℝ) : ℂ :=
  ((1 - chuScattering a c (Complex.I * (2 * Real.pi * f))) /
    (Z₀ (Complex.I * (2 * Real.pi * f)) + Z_R (Complex.I * (2 * Real.pi * f)))) *
    ((c : ℂ) / (2 * Real.pi * f * dTxRx)) * (G : ℂ) *
    ((chuImpedance a c R (Complex.I * (2 * Real.pi * f))).re : ℂ)

/-- Defining formula for `chuSingleChannel`. -/
theorem chuSingleChannel_def :
    chuSingleChannel = fun (a c R : ℝ) (Z₀ Z_R : ℂ → ℂ) (dTxRx G : ℝ) (f : ℝ) ↦
      ((1 - chuScattering a c (Complex.I * (2 * Real.pi * f))) /
        (Z₀ (Complex.I * (2 * Real.pi * f)) + Z_R (Complex.I * (2 * Real.pi * f)))) *
        ((c : ℂ) / (2 * Real.pi * f * dTxRx)) * (G : ℂ) *
        ((chuImpedance a c R (Complex.I * (2 * Real.pi * f))).re : ℂ) := by
  rfl

/-- Pointwise evaluation of `chuSingleChannel`. -/
theorem chuSingleChannel_apply (a c R : ℝ) (Z₀ Z_R : ℂ → ℂ) (dTxRx G : ℝ) (f : ℝ) :
    chuSingleChannel a c R Z₀ Z_R dTxRx G f =
      ((1 - chuScattering a c (Complex.I * (2 * Real.pi * f))) /
        (Z₀ (Complex.I * (2 * Real.pi * f)) + Z_R (Complex.I * (2 * Real.pi * f)))) *
        ((c : ℂ) / (2 * Real.pi * f * dTxRx)) * (G : ℂ) *
        ((chuImpedance a c R (Complex.I * (2 * Real.pi * f))).re : ℂ) := by
  rfl

/-- First frequency-flat box-car reflection ratio `r₁` for a single Chu antenna. -/
def chuSingleR1 (a c fMin fMax : ℝ) : ℝ :=
  Real.exp (-chuB1 a c / ∫ f in Set.Icc fMin fMax, chuXi1 f)

/-- Defining formula for `chuSingleR1`. -/
theorem chuSingleR1_def :
    chuSingleR1 = fun a c fMin fMax ↦
      Real.exp (-chuB1 a c / ∫ f in Set.Icc fMin fMax, chuXi1 f) := by
  rfl

/-- Pointwise evaluation of `chuSingleR1`. -/
theorem chuSingleR1_apply (a c fMin fMax : ℝ) :
    chuSingleR1 a c fMin fMax =
      Real.exp (-chuB1 a c / ∫ f in Set.Icc fMin fMax, chuXi1 f) := by
  rfl

/-- Second frequency-flat box-car reflection ratio `r₂` for a single Chu antenna. -/
def chuSingleR2 (a c fMin fMax : ℝ) : ℝ :=
  Real.exp (-chuB2 a c / ∫ f in Set.Icc fMin fMax, chuXi2 f)

/-- Defining formula for `chuSingleR2`. -/
theorem chuSingleR2_def :
    chuSingleR2 = fun a c fMin fMax ↦
      Real.exp (-chuB2 a c / ∫ f in Set.Icc fMin fMax, chuXi2 f) := by
  rfl

/-- Pointwise evaluation of `chuSingleR2`. -/
theorem chuSingleR2_apply (a c fMin fMax : ℝ) :
    chuSingleR2 a c fMin fMax =
      Real.exp (-chuB2 a c / ∫ f in Set.Icc fMin fMax, chuXi2 f) := by
  rfl

/-- Frequency-flat box-car transmission coefficient `T_ff = 1 - max(r₁, r₂)` for a single Chu
antenna satisfying both fourth-order Bode-Fano constraints. -/
def chuSingleBoxCar (a c fMin fMax : ℝ) : ℝ :=
  1 - max (chuSingleR1 a c fMin fMax) (chuSingleR2 a c fMin fMax)

/-- Defining formula for `chuSingleBoxCar`. -/
theorem chuSingleBoxCar_def :
    chuSingleBoxCar = fun a c fMin fMax ↦
      1 - max (chuSingleR1 a c fMin fMax) (chuSingleR2 a c fMin fMax) := by
  rfl

/-- Pointwise evaluation of `chuSingleBoxCar`. -/
theorem chuSingleBoxCar_apply (a c fMin fMax : ℝ) :
    chuSingleBoxCar a c fMin fMax =
      1 - max (chuSingleR1 a c fMin fMax) (chuSingleR2 a c fMin fMax) := by
  rfl

/-- The single-Chu frequency-flat box-car transmission coefficient equals the general
`BodeFanoProblem.boxCarCoeff` specialized to the two single-Chu Bode-Fano constraints. -/
theorem chuSingleBoxCar_eq_boxCarCoeff (a c fMin fMax : ℝ) (snrIdeal : ℝ → ℝ) :
    let P : BodeFanoProblem 2 :=
      { fMin := fMin, fMax := fMax, snrIdeal := snrIdeal,
        xiBF := ![chuXi1, chuXi2], bBF := ![chuB1 a c, chuB2 a c] }
    chuSingleBoxCar a c fMin fMax = P.boxCarCoeff := by
  intro P
  rw [chuSingleBoxCar_apply, chuSingleR1_apply, chuSingleR2_apply,
    BodeFanoProblem.boxCarCoeff_def]
  congr 1

/-! ### Section 3: Two-Element Chu Array and Analog Beamformer -/

/-- Mutual impedance `Z_T12(f) = Z_T21(f)` between two parallel Chu antennas of spherical
radius `a` separated by distance `d`. -/
def chuMutualImpedance (a c R d : ℝ) (f : ℝ) : ℂ :=
  -(3 / 2 : ℂ) *
    (Real.sqrt
      ((chuImpedance a c R (Complex.I * (2 * Real.pi * f))).re *
        (chuImpedance a c R (Complex.I * (2 * Real.pi * f))).re) : ℂ) *
    (1 / (Complex.I * (2 * Real.pi * f * ((d : ℂ) / (c : ℂ)))) -
      1 / (2 * Real.pi * f * ((d : ℂ) / (c : ℂ))) ^ 2 +
      Complex.I / (2 * Real.pi * f * ((d : ℂ) / (c : ℂ))) ^ 3) *
    Complex.exp (-Complex.I * (2 * Real.pi * f * ((d : ℂ) / (c : ℂ))))

/-- Defining formula for `chuMutualImpedance`. -/
theorem chuMutualImpedance_def :
    chuMutualImpedance = fun (a c R d : ℝ) (f : ℝ) ↦
      -(3 / 2 : ℂ) *
        (Real.sqrt
          ((chuImpedance a c R (Complex.I * (2 * Real.pi * f))).re *
            (chuImpedance a c R (Complex.I * (2 * Real.pi * f))).re) : ℂ) *
        (1 / (Complex.I * (2 * Real.pi * f * ((d : ℂ) / (c : ℂ)))) -
          1 / (2 * Real.pi * f * ((d : ℂ) / (c : ℂ))) ^ 2 +
          Complex.I / (2 * Real.pi * f * ((d : ℂ) / (c : ℂ))) ^ 3) *
        Complex.exp (-Complex.I * (2 * Real.pi * f * ((d : ℂ) / (c : ℂ)))) := by
  rfl

/-- Pointwise evaluation of `chuMutualImpedance`. -/
theorem chuMutualImpedance_apply (a c R d : ℝ) (f : ℝ) :
    chuMutualImpedance a c R d f =
      -(3 / 2 : ℂ) *
        (Real.sqrt
          ((chuImpedance a c R (Complex.I * (2 * Real.pi * f))).re *
            (chuImpedance a c R (Complex.I * (2 * Real.pi * f))).re) : ℂ) *
        (1 / (Complex.I * (2 * Real.pi * f * ((d : ℂ) / (c : ℂ)))) -
          1 / (2 * Real.pi * f * ((d : ℂ) / (c : ℂ))) ^ 2 +
          Complex.I / (2 * Real.pi * f * ((d : ℂ) / (c : ℂ))) ^ 3) *
        Complex.exp (-Complex.I * (2 * Real.pi * f * ((d : ℂ) / (c : ℂ)))) := by
  rfl

/-- `2 × 2` impedance matrix `Z_T(f)` of a two-element array of parallel Chu antennas separated
by distance `d`. -/
def chuArrayImpedance (a c R d : ℝ) (f : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![chuImpedance a c R (Complex.I * (2 * Real.pi * f)), chuMutualImpedance a c R d f;
     chuMutualImpedance a c R d f, chuImpedance a c R (Complex.I * (2 * Real.pi * f))]

/-- Defining formula for `chuArrayImpedance`. -/
theorem chuArrayImpedance_def :
    chuArrayImpedance = fun (a c R d : ℝ) (f : ℝ) ↦
      !![chuImpedance a c R (Complex.I * (2 * Real.pi * f)), chuMutualImpedance a c R d f;
         chuMutualImpedance a c R d f, chuImpedance a c R (Complex.I * (2 * Real.pi * f))] := by
  rfl

/-- Pointwise evaluation of `chuArrayImpedance`. -/
theorem chuArrayImpedance_apply (a c R d : ℝ) (f : ℝ) :
    chuArrayImpedance a c R d f =
      !![chuImpedance a c R (Complex.I * (2 * Real.pi * f)), chuMutualImpedance a c R d f;
         chuMutualImpedance a c R d f, chuImpedance a c R (Complex.I * (2 * Real.pi * f))] := by
  rfl

/-- The two-element Chu array impedance matrix is symmetric. -/
theorem chuArrayImpedance_transpose (a c R d f : ℝ) :
    (chuArrayImpedance a c R d f)ᵀ = chuArrayImpedance a c R d f := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chuArrayImpedance_apply]

/-- `2 × 2` scattering matrix `S_T(f) = (Z_T(f) + R_ref I₂)⁻¹ (Z_T(f) - R_ref I₂)` of a
two-element Chu antenna array with reference resistance `R_ref`. -/
def chuArrayScattering (a c R R_ref d : ℝ) (f : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (chuArrayImpedance a c R d f + (R_ref : ℂ) • 1)⁻¹ *
    (chuArrayImpedance a c R d f - (R_ref : ℂ) • 1)

/-- Defining formula for `chuArrayScattering`. -/
theorem chuArrayScattering_def :
    chuArrayScattering = fun (a c R R_ref d : ℝ) (f : ℝ) ↦
      (chuArrayImpedance a c R d f + (R_ref : ℂ) • 1)⁻¹ *
        (chuArrayImpedance a c R d f - (R_ref : ℂ) • 1) := by
  rfl

/-- Pointwise evaluation of `chuArrayScattering`. -/
theorem chuArrayScattering_apply (a c R R_ref d : ℝ) (f : ℝ) :
    chuArrayScattering a c R R_ref d f =
      (chuArrayImpedance a c R d f + (R_ref : ℂ) • 1)⁻¹ *
        (chuArrayImpedance a c R d f - (R_ref : ℂ) • 1) := by
  rfl

/-- Even-mode analog beamforming vector `s_{F,21} = (-j / √2) [1, 1]^T` for the two-element Chu
array. -/
def chuEvenBeamformer : Fin 2 → ℂ :=
  ![-(Complex.I / (Real.sqrt 2 : ℂ)), -(Complex.I / (Real.sqrt 2 : ℂ))]

/-- Defining formula for `chuEvenBeamformer`. -/
theorem chuEvenBeamformer_def :
    chuEvenBeamformer =
      ![-(Complex.I / (Real.sqrt 2 : ℂ)), -(Complex.I / (Real.sqrt 2 : ℂ))] := by
  rfl

/-- Component evaluation of `chuEvenBeamformer` at port `0`. -/
@[simp]
theorem chuEvenBeamformer_zero : chuEvenBeamformer 0 = -(Complex.I / (Real.sqrt 2 : ℂ)) := by rfl

/-- Component evaluation of `chuEvenBeamformer` at port `1`. -/
@[simp]
theorem chuEvenBeamformer_one : chuEvenBeamformer 1 = -(Complex.I / (Real.sqrt 2 : ℂ)) := by rfl

/-- Odd-mode analog beamforming vector `s_{F,21} = (-j / √2) [1, -1]^T` for the two-element Chu
array. -/
def chuOddBeamformer : Fin 2 → ℂ :=
  ![-(Complex.I / (Real.sqrt 2 : ℂ)), Complex.I / (Real.sqrt 2 : ℂ)]

/-- Defining formula for `chuOddBeamformer`. -/
theorem chuOddBeamformer_def :
    chuOddBeamformer = ![-(Complex.I / (Real.sqrt 2 : ℂ)), Complex.I / (Real.sqrt 2 : ℂ)] := by
  rfl

/-- Component evaluation of `chuOddBeamformer` at port `0`. -/
@[simp]
theorem chuOddBeamformer_zero : chuOddBeamformer 0 = -(Complex.I / (Real.sqrt 2 : ℂ)) := by rfl

/-- Component evaluation of `chuOddBeamformer` at port `1`. -/
@[simp]
theorem chuOddBeamformer_one : chuOddBeamformer 1 = Complex.I / (Real.sqrt 2 : ℂ) := by rfl

private theorem norm_I_div_sqrt_two_sq : ‖Complex.I / (Real.sqrt 2 : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
  rw [norm_div, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, one_pow, Real.sq_sqrt (by norm_num)]

/-- The even-mode analog beamforming vector has unit Euclidean norm squared. -/
theorem chuEvenBeamformer_normSq : ∑ i : Fin 2, ‖chuEvenBeamformer i‖ ^ 2 = 1 := by
  rw [Fin.sum_univ_two, chuEvenBeamformer_zero, chuEvenBeamformer_one, norm_neg,
    norm_I_div_sqrt_two_sq]
  norm_num

/-- The odd-mode analog beamforming vector has unit Euclidean norm squared. -/
theorem chuOddBeamformer_normSq : ∑ i : Fin 2, ‖chuOddBeamformer i‖ ^ 2 = 1 := by
  rw [Fin.sum_univ_two, chuOddBeamformer_zero, chuOddBeamformer_one, norm_neg,
    norm_I_div_sqrt_two_sq]
  norm_num

/-- A reciprocal matched-port analog beamformer (`S_{F,11} = 0`, `S_{F,22} = 0`,
`s_{F,12} = s_{F,21} = v`) is passive whenever `∑ i, ‖v i‖ ^ 2 ≤ 1`. -/
theorem isPassiveScattering_beamformer_of_normSq_le_one {N : ℕ} (v : Fin N → ℂ)
    (hv : ∑ i, ‖v i‖ ^ 2 ≤ 1) :
    IsPassiveScattering (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (beamformerMatrix 0 v v 0)) := by
  rw [isPassiveScattering_iff]
  intro x
  let e : Fin 1 ⊕ Fin N ≃ Fin (1 + N) := finSumFinEquiv
  let a_F : ℂ := x (e (Sum.inl 0))
  let b_A : Fin N → ℂ := fun i ↦ x (e (Sum.inr i))
  have hx_eq : ∀ u : Fin 1 ⊕ Fin N, x (e u) = Sum.elim (fun _ ↦ a_F) b_A u := by
    rintro (⟨i, hi⟩ | i)
    · have hi0 : (⟨i, hi⟩ : Fin 1) = 0 := Subsingleton.elim _ _
      simp [hi0, a_F]
    · simp [b_A]
  have hmul : ∀ u : Fin 1 ⊕ Fin N,
      (Matrix.reindex e e (beamformerMatrix 0 v v 0) *ᵥ x) (e u) =
        (beamformerMatrix 0 v v 0 *ᵥ Sum.elim (fun _ ↦ a_F) b_A) u := by
    intro u
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      e.symm_apply_apply]
    refine (Equiv.sum_comp e fun k ↦
      beamformerMatrix 0 v v 0 u (e.symm k) * x k).symm.trans ?_
    refine Fintype.sum_congr _ _ fun w ↦ ?_
    rw [e.symm_apply_apply, hx_eq w]
  have hsum_out :
      ∑ k, ‖(Matrix.reindex e e (beamformerMatrix 0 v v 0) *ᵥ x) k‖ ^ 2 =
        ‖v ⬝ᵥ b_A‖ ^ 2 + ∑ i, ‖a_F * v i‖ ^ 2 := by
    calc ∑ k, ‖(Matrix.reindex e e (beamformerMatrix 0 v v 0) *ᵥ x) k‖ ^ 2
        = ∑ u : Fin 1 ⊕ Fin N,
            ‖(Matrix.reindex e e (beamformerMatrix 0 v v 0) *ᵥ x) (e u)‖ ^ 2 :=
            (Equiv.sum_comp e _).symm
      _ = ∑ u : Fin 1 ⊕ Fin N,
            ‖(beamformerMatrix 0 v v 0 *ᵥ Sum.elim (fun _ ↦ a_F) b_A) u‖ ^ 2 :=
            Fintype.sum_congr _ _ fun u ↦ by rw [hmul u]
      _ = ‖v ⬝ᵥ b_A‖ ^ 2 + ∑ i, ‖a_F * v i‖ ^ 2 := by
            rw [beamformerMatrix_mulVec, Fintype.sum_sum_type]
            simp
  have hsum_in : ∑ k, ‖x k‖ ^ 2 = ‖a_F‖ ^ 2 + ∑ i, ‖b_A i‖ ^ 2 := by
    calc ∑ k, ‖x k‖ ^ 2
        = ∑ u : Fin 1 ⊕ Fin N, ‖x (e u)‖ ^ 2 := (Equiv.sum_comp e _).symm
      _ = ∑ u : Fin 1 ⊕ Fin N, ‖Sum.elim (fun _ ↦ a_F) b_A u‖ ^ 2 :=
            Fintype.sum_congr _ _ fun u ↦ by rw [hx_eq u]
      _ = ‖a_F‖ ^ 2 + ∑ i, ‖b_A i‖ ^ 2 := by
            rw [Fintype.sum_sum_type]; simp
  have hdot : ‖v ⬝ᵥ b_A‖ ^ 2 ≤ ∑ i, ‖b_A i‖ ^ 2 := by
    have htri : ‖v ⬝ᵥ b_A‖ ≤ ∑ i, ‖v i‖ * ‖b_A i‖ := by
      calc ‖v ⬝ᵥ b_A‖ = ‖∑ i, v i * b_A i‖ := rfl
        _ ≤ ∑ i, ‖v i * b_A i‖ := norm_sum_le _ _
        _ = ∑ i, ‖v i‖ * ‖b_A i‖ := by simp
    have hsq1 : ‖v ⬝ᵥ b_A‖ ^ 2 ≤ (∑ i, ‖v i‖ * ‖b_A i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs : (∑ i, ‖v i‖ * ‖b_A i‖) ^ 2 ≤ (∑ i, ‖v i‖ ^ 2) * ∑ i, ‖b_A i‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖v i‖) (fun i ↦ ‖b_A i‖)
    have hnn : 0 ≤ ∑ i, ‖b_A i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc ‖v ⬝ᵥ b_A‖ ^ 2 ≤ (∑ i, ‖v i‖ ^ 2) * ∑ i, ‖b_A i‖ ^ 2 := hsq1.trans hcs
      _ ≤ 1 * ∑ i, ‖b_A i‖ ^ 2 := mul_le_mul_of_nonneg_right hv hnn
      _ = ∑ i, ‖b_A i‖ ^ 2 := one_mul _
  have hfwd : ∑ i, ‖a_F * v i‖ ^ 2 ≤ ‖a_F‖ ^ 2 := by
    calc ∑ i, ‖a_F * v i‖ ^ 2 = ∑ i, ‖a_F‖ ^ 2 * ‖v i‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_mul, mul_pow]
      _ = ‖a_F‖ ^ 2 * ∑ i, ‖v i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖a_F‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hv (sq_nonneg _)
      _ = ‖a_F‖ ^ 2 := mul_one _
  rw [hsum_out, hsum_in]
  linarith

/-- The even-mode analog beamforming network is passive. -/
theorem isPassiveScattering_chuEvenBeamformer :
    IsPassiveScattering (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (beamformerMatrix 0 chuEvenBeamformer chuEvenBeamformer 0)) :=
  isPassiveScattering_beamformer_of_normSq_le_one chuEvenBeamformer chuEvenBeamformer_normSq.le

/-- The odd-mode analog beamforming network is passive. -/
theorem isPassiveScattering_chuOddBeamformer :
    IsPassiveScattering (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (beamformerMatrix 0 chuOddBeamformer chuOddBeamformer 0)) :=
  isPassiveScattering_beamformer_of_normSq_le_one chuOddBeamformer chuOddBeamformer_normSq.le

/-- Equivalent load scattering parameter seen through a matched reciprocal analog beamformer
(`S_{F,11} = 0`, `S_{F,22} = 0`, `s_{F,12} = s_{F,21} = v`): `S_eq = v ⬝ᵥ (S_T *ᵥ v)`. -/
theorem equivalentLoadScattering_chuBeamformer {N : ℕ} (S_T : Matrix (Fin N) (Fin N) ℂ)
    (v : Fin N → ℂ) :
    equivalentLoadScattering S_T 0 v v 0 = v ⬝ᵥ (S_T *ᵥ v) := by
  simp [equivalentLoadScattering_apply]

/-- Closed-form equivalent load scattering parameter for the two-element array under even-mode
analog beamforming. -/
theorem equivalentLoadScattering_chuEvenBeamformer (S_T : Matrix (Fin 2) (Fin 2) ℂ) :
    equivalentLoadScattering S_T 0 chuEvenBeamformer chuEvenBeamformer 0 =
      -(1 / 2 : ℂ) * (S_T 0 0 + S_T 0 1 + S_T 1 0 + S_T 1 1) := by
  rw [equivalentLoadScattering_chuBeamformer]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, chuEvenBeamformer_zero,
    chuEvenBeamformer_one]
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = (2 : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hcoeff :
      (-(Complex.I / (Real.sqrt 2 : ℂ))) * (-(Complex.I / (Real.sqrt 2 : ℂ))) = -(1 / 2 : ℂ) := by
    rw [neg_mul_neg, div_mul_div_comm, Complex.I_mul_I, ← sq, hsq]
    ring
  calc
      (-(Complex.I / (Real.sqrt 2 : ℂ))) *
          (S_T 0 0 * -(Complex.I / (Real.sqrt 2 : ℂ)) +
            S_T 0 1 * -(Complex.I / (Real.sqrt 2 : ℂ))) +
        (-(Complex.I / (Real.sqrt 2 : ℂ))) *
          (S_T 1 0 * -(Complex.I / (Real.sqrt 2 : ℂ)) +
            S_T 1 1 * -(Complex.I / (Real.sqrt 2 : ℂ)))
      = ((-(Complex.I / (Real.sqrt 2 : ℂ))) * (-(Complex.I / (Real.sqrt 2 : ℂ)))) *
          (S_T 0 0 + S_T 0 1 + S_T 1 0 + S_T 1 1) := by ring
    _ = -(1 / 2 : ℂ) * (S_T 0 0 + S_T 0 1 + S_T 1 0 + S_T 1 1) := by rw [hcoeff]

/-- Closed-form equivalent load scattering parameter for the two-element array under odd-mode
analog beamforming. -/
theorem equivalentLoadScattering_chuOddBeamformer (S_T : Matrix (Fin 2) (Fin 2) ℂ) :
    equivalentLoadScattering S_T 0 chuOddBeamformer chuOddBeamformer 0 =
      -(1 / 2 : ℂ) * (S_T 0 0 - S_T 0 1 - S_T 1 0 + S_T 1 1) := by
  rw [equivalentLoadScattering_chuBeamformer]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, chuOddBeamformer_zero,
    chuOddBeamformer_one]
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = (2 : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hcoeff :
      (-(Complex.I / (Real.sqrt 2 : ℂ))) * (-(Complex.I / (Real.sqrt 2 : ℂ))) = -(1 / 2 : ℂ) := by
    rw [neg_mul_neg, div_mul_div_comm, Complex.I_mul_I, ← sq, hsq]
    ring
  calc
      (-(Complex.I / (Real.sqrt 2 : ℂ))) *
          (S_T 0 0 * -(Complex.I / (Real.sqrt 2 : ℂ)) +
            S_T 0 1 * (Complex.I / (Real.sqrt 2 : ℂ))) +
        (Complex.I / (Real.sqrt 2 : ℂ)) *
          (S_T 1 0 * -(Complex.I / (Real.sqrt 2 : ℂ)) +
            S_T 1 1 * (Complex.I / (Real.sqrt 2 : ℂ)))
      = ((-(Complex.I / (Real.sqrt 2 : ℂ))) * (-(Complex.I / (Real.sqrt 2 : ℂ)))) *
          (S_T 0 0 - S_T 0 1 - S_T 1 0 + S_T 1 1) := by ring
    _ = -(1 / 2 : ℂ) * (S_T 0 0 - S_T 0 1 - S_T 1 0 + S_T 1 1) := by rw [hcoeff]

/-- Two-element Chu array wireless channel vector `s_RT(f)` at broadside angle `θ` (Eq. `(24)`),
capturing mutual coupling through `I₂ - S_T(f)`. -/
def chuArrayChannel (a c R : ℝ) (Z₀ Z_R : ℂ → ℂ) (d dTxRx G θ : ℝ) (f : ℝ) : Fin 2 → ℂ :=
  (((c : ℂ) * (G : ℂ) * ((chuImpedance a c R (Complex.I * (2 * Real.pi * f))).re : ℂ)) /
    (2 * Real.pi * f * dTxRx *
      (Z₀ (Complex.I * (2 * Real.pi * f)) + Z_R (Complex.I * (2 * Real.pi * f))))) •
    ((1 - chuArrayScattering a c R R d f) *ᵥ
      ![(1 : ℂ),
        Complex.exp (Complex.I * (2 * Real.pi * f * ((d : ℂ) / (c : ℂ)) * (Real.sin θ : ℂ)))])

/-- Defining formula for `chuArrayChannel`. -/
theorem chuArrayChannel_def :
    chuArrayChannel = fun (a c R : ℝ) (Z₀ Z_R : ℂ → ℂ) (d dTxRx G θ : ℝ) (f : ℝ) ↦
      (((c : ℂ) * (G : ℂ) * ((chuImpedance a c R (Complex.I * (2 * Real.pi * f))).re : ℂ)) /
        (2 * Real.pi * f * dTxRx *
          (Z₀ (Complex.I * (2 * Real.pi * f)) + Z_R (Complex.I * (2 * Real.pi * f))))) •
        ((1 - chuArrayScattering a c R R d f) *ᵥ
          ![(1 : ℂ),
            Complex.exp
              (Complex.I * (2 * Real.pi * f * ((d : ℂ) / (c : ℂ)) * (Real.sin θ : ℂ)))]) := by
  rfl

/-- Pointwise evaluation of `chuArrayChannel`. -/
theorem chuArrayChannel_apply (a c R : ℝ) (Z₀ Z_R : ℂ → ℂ) (d dTxRx G θ : ℝ) (f : ℝ) :
    chuArrayChannel a c R Z₀ Z_R d dTxRx G θ f =
      (((c : ℂ) * (G : ℂ) * ((chuImpedance a c R (Complex.I * (2 * Real.pi * f))).re : ℂ)) /
        (2 * Real.pi * f * dTxRx *
          (Z₀ (Complex.I * (2 * Real.pi * f)) + Z_R (Complex.I * (2 * Real.pi * f))))) •
        ((1 - chuArrayScattering a c R R d f) *ᵥ
          ![(1 : ℂ),
            Complex.exp
              (Complex.I * (2 * Real.pi * f * ((d : ℂ) / (c : ℂ)) * (Real.sin θ : ℂ)))]) := by
  rfl

/-- Frequency-flat box-car reflection ratio `r_i` for an open right half-plane root `s_i` of
the two-element Chu array equivalent scattering parameter `S_eq` (Eq. `(25)`). -/
def chuArrayBoxCarR (S_eq : ℂ → ℂ) {Nz : ℕ} (z_eq : Fin Nz → ℂ) (s_i : ℂ)
    (fMin fMax : ℝ) : ℝ :=
  Real.exp
    (Real.log ‖S_eq s_i * ((∏ ℓ, (s_i + z_eq ℓ)) / (∏ ℓ, (s_i - z_eq ℓ)))‖ /
      ∫ f in Set.Icc fMin fMax,
        ((s_i - Complex.I * (2 * Real.pi * f))⁻¹ +
          (s_i + Complex.I * (2 * Real.pi * f))⁻¹).re)

/-- Defining formula for `chuArrayBoxCarR`. -/
theorem chuArrayBoxCarR_def {Nz : ℕ} :
    chuArrayBoxCarR (Nz := Nz) = fun (S_eq : ℂ → ℂ) (z_eq : Fin Nz → ℂ) (s_i : ℂ)
        (fMin fMax : ℝ) ↦
      Real.exp
        (Real.log ‖S_eq s_i * ((∏ ℓ, (s_i + z_eq ℓ)) / (∏ ℓ, (s_i - z_eq ℓ)))‖ /
          ∫ f in Set.Icc fMin fMax,
            ((s_i - Complex.I * (2 * Real.pi * f))⁻¹ +
              (s_i + Complex.I * (2 * Real.pi * f))⁻¹).re) := by
  rfl

/-- Pointwise evaluation of `chuArrayBoxCarR`. -/
theorem chuArrayBoxCarR_apply (S_eq : ℂ → ℂ) {Nz : ℕ} (z_eq : Fin Nz → ℂ) (s_i : ℂ)
    (fMin fMax : ℝ) :
    chuArrayBoxCarR S_eq z_eq s_i fMin fMax =
      Real.exp
        (Real.log ‖S_eq s_i * ((∏ ℓ, (s_i + z_eq ℓ)) / (∏ ℓ, (s_i - z_eq ℓ)))‖ /
          ∫ f in Set.Icc fMin fMax,
            ((s_i - Complex.I * (2 * Real.pi * f))⁻¹ +
              (s_i + Complex.I * (2 * Real.pi * f))⁻¹).re) := by
  rfl

/-- Eq. `(25)` for the two-element Chu array coincides identically with the general open right
half-plane reflection ratio `rhpBoxCarRatio`. -/
theorem chuArrayBoxCarR_eq_rhpBoxCarRatio (S_eq : ℂ → ℂ) {Nz : ℕ} (z_eq : Fin Nz → ℂ) (s_i : ℂ)
    (fMin fMax : ℝ) :
    chuArrayBoxCarR S_eq z_eq s_i fMin fMax = rhpBoxCarRatio S_eq z_eq s_i fMin fMax := by
  rw [chuArrayBoxCarR_apply, rhpBoxCarRatio_eq, mul_div_assoc]
  congr 2
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun f _ ↦ ?_
  simp only [rhpRootXi_apply, one_div]

/-- Explicit exponential-bound form of Eq. `(25)` in terms of `table1RHPBound` and `rhpRootXi`. -/
theorem chuArrayBoxCarR_eq_exp_neg_bound (S_eq : ℂ → ℂ) {Nz : ℕ} (z_eq : Fin Nz → ℂ) (s_i : ℂ)
    (fMin fMax : ℝ) :
    chuArrayBoxCarR S_eq z_eq s_i fMin fMax =
      Real.exp (-table1RHPBound S_eq z_eq s_i / ∫ f in Set.Icc fMin fMax, rhpRootXi s_i f) := by
  rw [chuArrayBoxCarR_eq_rhpBoxCarRatio, rhpBoxCarRatio_apply]

end Papers.arxiv_2310_09723
