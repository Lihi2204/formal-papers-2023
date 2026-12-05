/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinbing Chen, Dmitry E. Pelinovsky, "Bright
   and dark breathers of the Benjamin-Ono equation on the traveling periodic background",
   arXiv:2312.10268 (v1), https://arxiv.org/abs/2312.10268v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10268.HirotaBridge
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Traveling Periodic Waves and Rational Solitary Waves of the Benjamin–Ono Equation

This module formalizes the traveling periodic wave (Eqs. (2), (11)), the rational solitary wave
(Eq. (3)), their exact Hirota bilinear representations, and the solitary-wave degeneration limit
$\phi \to 0^+$ from Jinbing Chen and Dmitry E. Pelinovsky, *Bright and dark breathers of the
Benjamin–Ono equation on the traveling periodic background* (`arXiv:2312.10268v1`).

## Main declarations

- `Papers.arxiv_2312_10268.twCoord` and `Papers.arxiv_2312_10268.twCoordC`: real and
  complexified traveling-wave coordinates $\xi = x - c_0 t - \xi_0$.
- `Papers.arxiv_2312_10268.c0`: phase speed $c_0 = k \coth \phi > k$ for $k, \phi > 0$ (Eq. (2)).
- `Papers.arxiv_2312_10268.periodicWave`: traveling periodic wave
  $u(x, t) = \frac{k \sinh \phi}{\cos(k \xi) + \cosh \phi}$ (Eq. (2)), with spatial period
  $L = 2\pi / k$, strict positivity, upper bound, Hirota representation `(periodicF, periodicF')`
  (Eq. (11)), and full proof of `IsBOSolution (periodicWave k φ ξ₀)`.
- `Papers.arxiv_2312_10268.solitaryWave`: rational solitary wave
  $u(x, t) = \frac{2 c_0}{1 + c_0^2 \xi^2}$ (Eq. (3)), proved to be a classical BO solution
  (`solitaryWave_isBOSolution`) and the $\phi \to 0^+$ limit of `periodicWave` after phase shift
  $\xi \mapsto \xi + \pi / k$ (`periodicWave_tendsto_solitaryWave`).

## Source correspondence

- `BObreathersRev.tex`, lines 112–121 (Eqs. (2)–(3)),
  lines 252–259 (Eq. (11)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_10268

open Filter Set Topology Complex Real
open scoped ComplexConjugate

/-- Traveling-wave coordinate `ξ = x - c₀ t - ξ₀`. -/
@[expose] def twCoord (c₀ ξ₀ x t : ℝ) : ℝ :=
  x - c₀ * t - ξ₀

theorem twCoord_def (c₀ ξ₀ x t : ℝ) :
    twCoord c₀ ξ₀ x t = x - c₀ * t - ξ₀ :=
  rfl

/-- Complexified traveling-wave coordinate `ξ(z, t) = z - c₀ t - ξ₀` for `z ∈ ℂ`. -/
@[expose] def twCoordC (c₀ ξ₀ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  z - (c₀ : ℂ) * (t : ℂ) - (ξ₀ : ℂ)

theorem twCoordC_def (c₀ ξ₀ : ℝ) (z : ℂ) (t : ℝ) :
    twCoordC c₀ ξ₀ z t = z - (c₀ : ℂ) * (t : ℂ) - (ξ₀ : ℂ) :=
  rfl

@[simp]
theorem twCoordC_ofReal (c₀ ξ₀ x t : ℝ) :
    twCoordC c₀ ξ₀ (x : ℂ) t = (twCoord c₀ ξ₀ x t : ℂ) := by
  simp [twCoordC_def, twCoord_def]

@[simp]
theorem twCoordC_im (c₀ ξ₀ : ℝ) (z : ℂ) (t : ℝ) :
    (twCoordC c₀ ξ₀ z t).im = z.im := by
  simp [twCoordC_def]

theorem hasDerivAt_twCoordC_z (c₀ ξ₀ : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun w : ℂ ↦ twCoordC c₀ ξ₀ w t) 1 z := by
  rw [funext fun w ↦ twCoordC_def c₀ ξ₀ w t]
  simpa using ((hasDerivAt_id z).sub_const ((c₀ : ℂ) * (t : ℂ))).sub_const (ξ₀ : ℂ)

theorem hasDerivAt_twCoordC_x (c₀ ξ₀ x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ twCoordC c₀ ξ₀ (y : ℂ) t) 1 x := by
  have hfun : (fun y : ℝ ↦ twCoordC c₀ ξ₀ (y : ℂ) t) =
      fun y : ℝ ↦ (y : ℂ) - (c₀ : ℂ) * (t : ℂ) - (ξ₀ : ℂ) :=
    funext fun y ↦ twCoordC_def c₀ ξ₀ (y : ℂ) t
  rw [hfun]
  simpa using (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_id x))).sub_const ((c₀ : ℂ) * (t : ℂ))).sub_const (ξ₀ : ℂ)

theorem hasDerivAt_twCoordC_t (c₀ ξ₀ : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ twCoordC c₀ ξ₀ z τ) (-(c₀ : ℂ)) t := by
  rw [funext fun τ ↦ twCoordC_def c₀ ξ₀ z τ]
  have h1 : HasDerivAt (fun τ : ℝ ↦ (c₀ : ℂ) * (τ : ℂ)) (c₀ : ℂ) t := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_id t)).const_mul (c₀ : ℂ)
  simpa using (h1.const_sub z).sub_const (ξ₀ : ℂ)

/-- Phase speed `c₀ = k coth φ = k cosh φ / sinh φ` of the periodic traveling wave. -/
@[expose] noncomputable def c0 (k φ : ℝ) : ℝ :=
  k * Real.cosh φ / Real.sinh φ

theorem c0_def (k φ : ℝ) :
    c0 k φ = k * Real.cosh φ / Real.sinh φ :=
  rfl

theorem c0_pos {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ) : 0 < c0 k φ := by
  rw [c0_def]
  have hsh : 0 < Real.sinh φ := Real.sinh_pos_iff.mpr hφ
  have hch : 0 < Real.cosh φ := Real.cosh_pos φ
  positivity

theorem c0_gt {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ) : k < c0 k φ := by
  rw [c0_def]
  have hsh : 0 < Real.sinh φ := Real.sinh_pos_iff.mpr hφ
  rw [lt_div_iff₀ hsh]
  have hlt : Real.sinh φ < Real.cosh φ := Real.sinh_lt_cosh φ
  nlinarith

theorem c0_mul_sinh {k φ : ℝ} (hφ : 0 < φ) :
    c0 k φ * Real.sinh φ = k * Real.cosh φ := by
  rw [c0_def]
  have hsh : Real.sinh φ ≠ 0 := (Real.sinh_pos_iff.mpr hφ).ne'
  field_simp [hsh]

theorem c0_tanh_eq {c₀ φ : ℝ} (hφ : 0 < φ) :
    c0 (c₀ * Real.tanh φ) φ = c₀ := by
  rw [c0_def, Real.tanh_eq_sinh_div_cosh]
  have hsh : Real.sinh φ ≠ 0 := (Real.sinh_pos_iff.mpr hφ).ne'
  have hch : Real.cosh φ ≠ 0 := (Real.cosh_pos φ).ne'
  field_simp [hsh, hch]

/-- Traveling periodic wave `u(x, t) = (k sinh φ) / (cos(k ξ) + cosh φ)`. -/
@[expose] noncomputable def periodicWave (k φ ξ₀ x t : ℝ) : ℝ :=
  k * Real.sinh φ / (Real.cos (k * twCoord (c0 k φ) ξ₀ x t) + Real.cosh φ)

theorem periodicWave_def (k φ ξ₀ x t : ℝ) :
    periodicWave k φ ξ₀ x t =
      k * Real.sinh φ / (Real.cos (k * twCoord (c0 k φ) ξ₀ x t) + Real.cosh φ) :=
  rfl

theorem cos_add_cosh_pos {φ : ℝ} (hφ : 0 < φ) (θ : ℝ) :
    0 < Real.cos θ + Real.cosh φ := by
  have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hch : 1 < Real.cosh φ := Real.one_lt_cosh.mpr hφ.ne'
  linarith

private theorem cosh_sub_one_pos {φ : ℝ} (hφ : 0 < φ) : 0 < Real.cosh φ - 1 := by
  linarith [Real.one_lt_cosh.mpr hφ.ne']

theorem periodicWave_pos {k φ ξ₀ : ℝ} (hk : 0 < k) (hφ : 0 < φ) (x t : ℝ) :
    0 < periodicWave k φ ξ₀ x t := by
  rw [periodicWave_def]
  exact div_pos (mul_pos hk (Real.sinh_pos_iff.mpr hφ)) (cos_add_cosh_pos hφ _)

theorem periodicWave_le {k φ ξ₀ : ℝ} (hk : 0 < k) (hφ : 0 < φ) (x t : ℝ) :
    periodicWave k φ ξ₀ x t ≤ k * Real.sinh φ / (Real.cosh φ - 1) := by
  rw [periodicWave_def]
  refine div_le_div_of_nonneg_left (mul_pos hk (Real.sinh_pos_iff.mpr hφ)).le
    (cosh_sub_one_pos hφ) ?_
  linarith [Real.neg_one_le_cos (k * twCoord (c0 k φ) ξ₀ x t)]

/-- Spatial periodicity of `periodicWave` with period `L = 2 π / k`. -/
theorem periodicWave_periodic {k φ ξ₀ : ℝ} (hk : 0 < k) (x t : ℝ) :
    periodicWave k φ ξ₀ (x + 2 * Real.pi / k) t = periodicWave k φ ξ₀ x t := by
  rw [periodicWave_def, periodicWave_def]
  have harg : k * twCoord (c0 k φ) ξ₀ (x + 2 * Real.pi / k) t =
      k * twCoord (c0 k φ) ξ₀ x t + 2 * Real.pi := by
    rw [twCoord_def, twCoord_def]
    have hmul : k * (2 * Real.pi / k) = 2 * Real.pi := mul_div_cancel₀ _ hk.ne'
    calc k * (x + 2 * Real.pi / k - c0 k φ * t - ξ₀)
        = k * (x - c0 k φ * t - ξ₀) + k * (2 * Real.pi / k) := by ring
      _ = k * (x - c0 k φ * t - ξ₀) + 2 * Real.pi := by rw [hmul]
  rw [harg, Real.cos_add_two_pi]

/-- Hirota `f(z, t) = 1 + exp(i k ξ + φ)` for the 1-periodic traveling wave. -/
@[expose] noncomputable def periodicFC (k φ ξ₀ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ))

theorem periodicFC_def (k φ ξ₀ : ℝ) (z : ℂ) (t : ℝ) :
    periodicFC k φ ξ₀ z t =
      1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ)) :=
  rfl

/-- Hirota `f(x, t)` for the 1-periodic traveling wave. -/
@[expose] noncomputable def periodicF (k φ ξ₀ x t : ℝ) : ℂ :=
  periodicFC k φ ξ₀ (x : ℂ) t

theorem periodicF_def (k φ ξ₀ x t : ℝ) :
    periodicF k φ ξ₀ x t = periodicFC k φ ξ₀ (x : ℂ) t :=
  rfl

/-- Hirota `f'(z, t) = 1 + exp(i k ξ - φ)` for the 1-periodic traveling wave. -/
@[expose] noncomputable def periodicF'C (k φ ξ₀ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ))

theorem periodicF'C_def (k φ ξ₀ : ℝ) (z : ℂ) (t : ℝ) :
    periodicF'C k φ ξ₀ z t =
      1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ)) :=
  rfl

/-- Hirota `f'(x, t)` for the 1-periodic traveling wave. -/
@[expose] noncomputable def periodicF' (k φ ξ₀ x t : ℝ) : ℂ :=
  periodicF'C k φ ξ₀ (x : ℂ) t

theorem periodicF'_def (k φ ξ₀ x t : ℝ) :
    periodicF' k φ ξ₀ x t = periodicF'C k φ ξ₀ (x : ℂ) t :=
  rfl

theorem periodicFC_ne_zero_of_im_le {k φ ξ₀ : ℝ} (hk : 0 < k) (hφ : 0 < φ)
    {z : ℂ} (hz : z.im ≤ 0) (t : ℝ) :
    periodicFC k φ ξ₀ z t ≠ 0 := by
  rw [periodicFC_def]
  intro h0
  have h1 : Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ)) = -1 :=
    eq_neg_of_add_eq_zero_right h0
  have hnorm := congrArg norm h1
  rw [Complex.norm_exp, norm_neg, norm_one] at hnorm
  have hre : (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ)).re = φ - k * z.im := by
    simp [twCoordC_def, mul_re, sub_re]
    ring
  rw [hre] at hnorm
  have hpos : 0 < φ - k * z.im := by nlinarith
  have hgt : 1 < Real.exp (φ - k * z.im) := Real.one_lt_exp_iff.mpr hpos
  linarith

theorem periodicF'C_ne_zero_of_im_ge {k φ ξ₀ : ℝ} (hk : 0 < k) (hφ : 0 < φ)
    {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    periodicF'C k φ ξ₀ z t ≠ 0 := by
  rw [periodicF'C_def]
  intro h0
  have h1 : Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ)) = -1 :=
    eq_neg_of_add_eq_zero_right h0
  have hnorm := congrArg norm h1
  rw [Complex.norm_exp, norm_neg, norm_one] at hnorm
  have hre : (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ)).re = -(φ + k * z.im) := by
    simp [twCoordC_def, mul_re, sub_re]
    ring
  rw [hre] at hnorm
  have hneg : -(φ + k * z.im) < 0 := by nlinarith
  have hlt : Real.exp (-(φ + k * z.im)) < 1 := Real.exp_lt_one_iff.mpr hneg
  linarith

theorem periodicF_ne_zero {k φ ξ₀ : ℝ} (hk : 0 < k) (hφ : 0 < φ) (x t : ℝ) :
    periodicF k φ ξ₀ x t ≠ 0 :=
  periodicFC_ne_zero_of_im_le hk hφ (by simp) t

theorem periodicF'_ne_zero {k φ ξ₀ : ℝ} (hk : 0 < k) (hφ : 0 < φ) (x t : ℝ) :
    periodicF' k φ ξ₀ x t ≠ 0 :=
  periodicF'C_ne_zero_of_im_ge hk hφ (by simp) t

theorem periodicF'_eq_conj {k φ ξ₀ : ℝ} (x t : ℝ) :
    periodicF' k φ ξ₀ x t =
      Complex.exp (-(φ : ℂ) - I * (k : ℂ) * ((c0 k φ * t + ξ₀ : ℝ) : ℂ)) *
        Complex.exp (I * (k : ℂ) * (x : ℂ)) * conj (periodicF k φ ξ₀ x t) := by
  rw [periodicF_def, periodicF'_def, periodicFC_def, periodicF'C_def]
  simp only [twCoordC_ofReal]
  have hconj : conj (Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) + (φ : ℂ))) =
      Complex.exp (-I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) + (φ : ℂ)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [map_add, map_one, hconj, mul_add, mul_one]
  have hA : Complex.exp (-(φ : ℂ) - I * (k : ℂ) * ((c0 k φ * t + ξ₀ : ℝ) : ℂ)) *
      Complex.exp (I * (k : ℂ) * (x : ℂ)) =
      Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) - (φ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    rw [twCoord_def]; push_cast; ring
  have hB : Complex.exp (-(φ : ℂ) - I * (k : ℂ) * ((c0 k φ * t + ξ₀ : ℝ) : ℂ)) *
      Complex.exp (I * (k : ℂ) * (x : ℂ)) *
      Complex.exp (-I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) + (φ : ℂ)) = 1 := by
    rw [hA, ← Complex.exp_add]
    have h0 : I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) - (φ : ℂ) +
        (-I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) + (φ : ℂ)) = 0 := by ring
    rw [h0, Complex.exp_zero]
  rw [hB, hA, add_comm]

theorem hasDerivAt_periodicF_x {k φ ξ₀ : ℝ} (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ periodicF k φ ξ₀ y t)
      (I * (k : ℂ) * Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) + (φ : ℂ))) x := by
  have hfun : (fun y : ℝ ↦ periodicF k φ ξ₀ y t) =
      fun y : ℝ ↦ 1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (y : ℂ) t + (φ : ℂ)) :=
    funext fun y ↦ by rw [periodicF_def, periodicFC_def]
  rw [hfun]
  have h1 := ((hasDerivAt_twCoordC_x (c0 k φ) ξ₀ x t).const_mul (I * (k : ℂ))).add_const (φ : ℂ)
  refine (h1.cexp.const_add 1).congr_deriv ?_
  simp only [twCoordC_ofReal, mul_one, mul_comm]

theorem hasDerivAt_periodicF'_x {k φ ξ₀ : ℝ} (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ periodicF' k φ ξ₀ y t)
      (I * (k : ℂ) * Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) - (φ : ℂ))) x := by
  have hfun : (fun y : ℝ ↦ periodicF' k φ ξ₀ y t) =
      fun y : ℝ ↦ 1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (y : ℂ) t - (φ : ℂ)) :=
    funext fun y ↦ by rw [periodicF'_def, periodicF'C_def]
  rw [hfun]
  have h1 := ((hasDerivAt_twCoordC_x (c0 k φ) ξ₀ x t).const_mul (I * (k : ℂ))).sub_const (φ : ℂ)
  refine (h1.cexp.const_add 1).congr_deriv ?_
  simp only [twCoordC_ofReal, mul_one, mul_comm]

theorem periodicWave_eq_hirotaWave {k φ ξ₀ : ℝ} (hk : 0 < k) (hφ : 0 < φ) (x t : ℝ) :
    hirotaWaveC (periodicF k φ ξ₀) (periodicF' k φ ξ₀) x t =
      (periodicWave k φ ξ₀ x t : ℂ) := by
  let θ : ℝ := k * twCoord (c0 k φ) ξ₀ x t
  rw [hirotaWaveC_def, (hasDerivAt_periodicF'_x x t).deriv, (hasDerivAt_periodicF_x x t).deriv]
  have hf0 := periodicF_ne_zero (k := k) (φ := φ) (ξ₀ := ξ₀) hk hφ x t
  have hf'0 := periodicF'_ne_zero (k := k) (φ := φ) (ξ₀ := ξ₀) hk hφ x t
  simp only [periodicF_def, periodicF'_def, periodicFC_def, periodicF'C_def,
    twCoordC_ofReal] at hf0 hf'0 ⊢
  let w₁ : ℂ := Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) + (φ : ℂ))
  let w₂ : ℂ := Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) - (φ : ℂ))
  have hw₁_ne : 1 + w₁ ≠ 0 := hf0
  have hw₂_ne : 1 + w₂ ≠ 0 := hf'0
  have hDiff : I * (I * (k : ℂ) * w₂ / (1 + w₂) - I * (k : ℂ) * w₁ / (1 + w₁)) =
      (k : ℂ) * (w₁ - w₂) / ((1 + w₁) * (1 + w₂)) := by
    have hI : (I : ℂ) ^ 2 = -1 := I_sq
    field_simp [hw₁_ne, hw₂_ne]
    linear_combination (k : ℂ) * (w₂ - w₁) * hI
  rw [hDiff]
  have hNum : w₁ - w₂ =
      Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ)) *
        (2 * (Real.sinh φ : ℂ)) := by
    dsimp only [w₁, w₂]
    have hsh : (Real.sinh φ : ℂ) = (Complex.exp (φ : ℂ) - Complex.exp (-(φ : ℂ))) / 2 := by
      rw [Complex.ofReal_sinh]; rfl
    rw [hsh, Complex.exp_add, Complex.exp_sub, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero (φ : ℂ)]
  have hDen : (1 + w₁) * (1 + w₂) =
      Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ)) *
        (2 * ((Real.cos θ + Real.cosh φ : ℝ) : ℂ)) := by
    dsimp only [w₁, w₂, θ]
    rw [Complex.exp_add, Complex.exp_sub]
    have hcos : (Real.cos (k * twCoord (c0 k φ) ξ₀ x t) : ℂ) =
        (Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ)) +
          Complex.exp (-(I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ)))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
      have h1 : ((k * twCoord (c0 k φ) ξ₀ x t : ℝ) : ℂ) * I =
          I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) := by push_cast; ring
      have h2 : -((k * twCoord (c0 k φ) ξ₀ x t : ℝ) : ℂ) * I =
          -(I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ)) := by push_cast; ring
      rw [h1, h2]
    have hch : (Real.cosh φ : ℂ) = (Complex.exp (φ : ℂ) + Complex.exp (-(φ : ℂ))) / 2 := by
      rw [Complex.ofReal_cosh]; rfl
    rw [Complex.ofReal_add, hcos, hch, Complex.exp_neg, Complex.exp_neg]
    have hexp1 : Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ)) ≠ 0 :=
      Complex.exp_ne_zero _
    have hexp2 : Complex.exp (φ : ℂ) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hexp1, hexp2]
    ring
  rw [hNum, hDen]
  have hexp_ne : Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  have hden_pos : Real.cos θ + Real.cosh φ ≠ 0 := (cos_add_cosh_pos hφ θ).ne'
  rw [periodicWave_def]
  dsimp only [θ]
  push_cast
  field_simp [hexp_ne, hden_pos]

theorem periodicWave_eq_hirotaWave_real {k φ ξ₀ : ℝ} (hk : 0 < k) (hφ : 0 < φ) (x t : ℝ) :
    hirotaWave (periodicF k φ ξ₀) (periodicF' k φ ξ₀) x t = periodicWave k φ ξ₀ x t := by
  rw [hirotaWave_def, periodicWave_eq_hirotaWave hk hφ x t, ofReal_re]

theorem periodicF_isHirotaBilinear {k φ ξ₀ : ℝ} (hφ : 0 < φ) :
    IsHirotaBilinear (periodicF k φ ξ₀) (periodicF' k φ ξ₀) := by
  have hc₀ : (c0 k φ : ℂ) * (Real.sinh φ : ℂ) = (k : ℂ) * (Real.cosh φ : ℂ) := by
    exact_mod_cast c0_mul_sinh (k := k) hφ
  have hF_t : ∀ x t : ℝ, HasDerivAt (fun τ ↦ periodicF k φ ξ₀ x τ)
      (-I * (k : ℂ) * (c0 k φ : ℂ) *
        Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) + (φ : ℂ))) t := by
    intro x t
    have hfun : (fun τ ↦ periodicF k φ ξ₀ x τ) =
        fun τ ↦ 1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (x : ℂ) τ + (φ : ℂ)) :=
      funext fun τ ↦ by rw [periodicF_def, periodicFC_def]
    rw [hfun]
    have h1 := ((hasDerivAt_twCoordC_t (c0 k φ) ξ₀ (x : ℂ) t).const_mul (I * (k : ℂ))).add_const
      (φ : ℂ)
    refine (h1.cexp.const_add 1).congr_deriv ?_
    simp only [twCoordC_ofReal]
    ring
  have hF'_t : ∀ x t : ℝ, HasDerivAt (fun τ ↦ periodicF' k φ ξ₀ x τ)
      (-I * (k : ℂ) * (c0 k φ : ℂ) *
        Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) - (φ : ℂ))) t := by
    intro x t
    have hfun : (fun τ ↦ periodicF' k φ ξ₀ x τ) =
        fun τ ↦ 1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (x : ℂ) τ - (φ : ℂ)) :=
      funext fun τ ↦ by rw [periodicF'_def, periodicF'C_def]
    rw [hfun]
    have h1 := ((hasDerivAt_twCoordC_t (c0 k φ) ξ₀ (x : ℂ) t).const_mul (I * (k : ℂ))).sub_const
      (φ : ℂ)
    refine (h1.cexp.const_add 1).congr_deriv ?_
    simp only [twCoordC_ofReal]
    ring
  have hF_xx : ∀ x t : ℝ, HasDerivAt (deriv (fun y ↦ periodicF k φ ξ₀ y t))
      (-((k : ℂ) ^ 2) * Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) + (φ : ℂ))) x := by
    intro x t
    have hfun : deriv (fun y ↦ periodicF k φ ξ₀ y t) =
        fun y ↦ I * (k : ℂ) * Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ y t : ℂ) + (φ : ℂ)) :=
      funext fun y ↦ (hasDerivAt_periodicF_x y t).deriv
    rw [hfun]
    have hfun2 : (fun y : ℝ ↦ I * (k : ℂ) *
        Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ y t : ℂ) + (φ : ℂ))) =
        fun y : ℝ ↦ I * (k : ℂ) *
          Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (y : ℂ) t + (φ : ℂ)) := by
      ext y; simp only [twCoordC_ofReal]
    rw [hfun2]
    have h1 := ((hasDerivAt_twCoordC_x (c0 k φ) ξ₀ x t).const_mul (I * (k : ℂ))).add_const (φ : ℂ)
    refine (h1.cexp.const_mul (I * (k : ℂ))).congr_deriv ?_
    have hI : (I : ℂ) ^ 2 = -1 := I_sq
    simp only [twCoordC_ofReal, mul_one]
    linear_combination (k : ℂ) ^ 2 * Complex.exp (I * (k : ℂ) *
      (twCoord (c0 k φ) ξ₀ x t : ℂ) + (φ : ℂ)) * hI
  have hF'_xx : ∀ x t : ℝ, HasDerivAt (deriv (fun y ↦ periodicF' k φ ξ₀ y t))
      (-((k : ℂ) ^ 2) * Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) - (φ : ℂ))) x := by
    intro x t
    have hfun : deriv (fun y ↦ periodicF' k φ ξ₀ y t) =
        fun y ↦ I * (k : ℂ) * Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ y t : ℂ) - (φ : ℂ)) :=
      funext fun y ↦ (hasDerivAt_periodicF'_x y t).deriv
    rw [hfun]
    have hfun2 : (fun y : ℝ ↦ I * (k : ℂ) *
        Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ y t : ℂ) - (φ : ℂ))) =
        fun y : ℝ ↦ I * (k : ℂ) *
          Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (y : ℂ) t - (φ : ℂ)) := by
      ext y; simp only [twCoordC_ofReal]
    rw [hfun2]
    have h1 := ((hasDerivAt_twCoordC_x (c0 k φ) ξ₀ x t).const_mul (I * (k : ℂ))).sub_const (φ : ℂ)
    refine (h1.cexp.const_mul (I * (k : ℂ))).congr_deriv ?_
    have hI : (I : ℂ) ^ 2 = -1 := I_sq
    simp only [twCoordC_ofReal, mul_one]
    linear_combination (k : ℂ) ^ 2 * Complex.exp (I * (k : ℂ) *
      (twCoord (c0 k φ) ξ₀ x t : ℂ) - (φ : ℂ)) * hI
  rw [isHirotaBilinear_def]
  refine ⟨fun x t ↦ (hF_t x t).differentiableAt,
    fun x t ↦ (hF'_t x t).differentiableAt,
    fun x t ↦ (hasDerivAt_periodicF_x x t).differentiableAt,
    fun x t ↦ (hasDerivAt_periodicF'_x x t).differentiableAt,
    fun x t ↦ (hF_xx x t).differentiableAt,
    fun x t ↦ (hF'_xx x t).differentiableAt, ?_⟩
  intro x t
  rw [(hF'_t x t).deriv, (hF_t x t).deriv, (hF'_xx x t).deriv,
    (hasDerivAt_periodicF'_x x t).deriv, (hasDerivAt_periodicF_x x t).deriv, (hF_xx x t).deriv]
  simp only [periodicF_def, periodicF'_def, periodicFC_def, periodicF'C_def, twCoordC_ofReal]
  let E := Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ))
  have h1 : Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) + (φ : ℂ)) =
      E * Complex.exp (φ : ℂ) := Complex.exp_add _ _
  have h2 : Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) - (φ : ℂ)) =
      E * Complex.exp (-(φ : ℂ)) := by
    rw [sub_eq_add_neg, Complex.exp_add]
  rw [h1, h2]
  have hcoth : (c0 k φ : ℂ) * (Complex.exp (-(φ : ℂ)) - Complex.exp (φ : ℂ)) =
      -(k : ℂ) * (Complex.exp (φ : ℂ) + Complex.exp (-(φ : ℂ))) := by
    have hsh : (Real.sinh φ : ℂ) = (Complex.exp (φ : ℂ) - Complex.exp (-(φ : ℂ))) / 2 := by
      rw [Complex.ofReal_sinh]; rfl
    have hch : (Real.cosh φ : ℂ) = (Complex.exp (φ : ℂ) + Complex.exp (-(φ : ℂ))) / 2 := by
      rw [Complex.ofReal_cosh]; rfl
    calc (c0 k φ : ℂ) * (Complex.exp (-(φ : ℂ)) - Complex.exp (φ : ℂ))
        = -2 * ((c0 k φ : ℂ) * ((Complex.exp (φ : ℂ) - Complex.exp (-(φ : ℂ))) / 2)) := by ring
      _ = -2 * ((c0 k φ : ℂ) * (Real.sinh φ : ℂ)) := by rw [← hsh]
      _ = -2 * ((k : ℂ) * (Real.cosh φ : ℂ)) := by rw [hc₀]
      _ = -2 * ((k : ℂ) * ((Complex.exp (φ : ℂ) + Complex.exp (-(φ : ℂ))) / 2)) := by rw [hch]
      _ = -(k : ℂ) * (Complex.exp (φ : ℂ) + Complex.exp (-(φ : ℂ))) := by ring
  have hI : I * I = (-1 : ℂ) := I_mul_I
  have hE_neg : Complex.exp (φ : ℂ) * Complex.exp (-(φ : ℂ)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  calc I * (-I * ↑k * ↑(c0 k φ) * (E * cexp (-↑φ)) * (1 + E * cexp ↑φ) -
        (1 + E * cexp (-↑φ)) * (-I * ↑k * ↑(c0 k φ) * (E * cexp ↑φ)))
      = (I * I) * (-↑k * E) * (↑(c0 k φ) * (cexp (-↑φ) - cexp ↑φ)) := by ring
    _ = (-1) * (-↑k * E) * (-↑k * (cexp ↑φ + cexp (-↑φ))) := by rw [hI, hcoth]
    _ = -↑k ^ 2 * E * (cexp ↑φ + cexp (-↑φ)) := by ring
    _ = -↑k ^ 2 * (E * cexp (-↑φ)) * (1 + E * cexp ↑φ) -
          2 * (I * ↑k * (E * cexp (-↑φ))) * (I * ↑k * (E * cexp ↑φ)) +
          (1 + E * cexp (-↑φ)) * (-↑k ^ 2 * (E * cexp ↑φ)) := by
        have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
        have hdiff : -↑k ^ 2 * E * (cexp ↑φ + cexp (-↑φ)) -
            (-↑k ^ 2 * (E * cexp (-↑φ)) * (1 + E * cexp ↑φ) -
              2 * (I * ↑k * (E * cexp (-↑φ))) * (I * ↑k * (E * cexp ↑φ)) +
              (1 + E * cexp (-↑φ)) * (-↑k ^ 2 * (E * cexp ↑φ))) =
            2 * ↑k ^ 2 * E ^ 2 * (cexp ↑φ * cexp (-↑φ) * (1 + I ^ 2)) := by
          ring
        have hzero : cexp ↑φ * cexp (-↑φ) * (1 + I ^ 2) = 0 := by
          rw [hI2]; ring
        rw [hzero, mul_zero] at hdiff
        exact sub_eq_zero.mp hdiff

/-- Every traveling periodic wave `periodicWave k φ ξ₀` (`k, φ > 0`) is a classical solution of the
Benjamin–Ono equation (Eq. (1)) via `isBOSolution_of_hirotaBilinear`. -/
theorem periodicWave_isBOSolution {k φ ξ₀ : ℝ} (hk : 0 < k) (hφ : 0 < φ) :
    IsBOSolution (periodicWave k φ ξ₀) := by
  have hFun : periodicWave k φ ξ₀ = hirotaWave (periodicF k φ ξ₀) (periodicF' k φ ξ₀) := by
    ext x t
    exact (periodicWave_eq_hirotaWave_real hk hφ x t).symm
  rw [hFun]
  let wF' : ℝ → ℂ → ℂ := fun t z ↦
    Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ))
  let wF : ℝ → ℂ → ℂ := fun t z ↦
    Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ))
  let gC : ℝ → ℂ → ℂ := fun t z ↦ I * (k : ℂ) * wF' t z / (1 + wF' t z)
  let hC : ℝ → ℂ → ℂ := fun t z ↦ I * (k : ℂ) * wF t z / (1 + wF t z)
  let G₂ : ℝ → ℂ → ℂ := fun t z ↦
    -I * (k : ℂ) ^ 3 * (wF' t z * (1 - wF' t z)) / (1 + wF' t z) ^ 3
  let H₂ : ℝ → ℂ → ℂ := fun t z ↦
    -I * (k : ℂ) ^ 3 * (wF t z * (1 - wF t z)) / (1 + wF t z) ^ 3
  have hwF'_holo : ∀ t z, HasDerivAt (wF' t) (I * (k : ℂ) * wF' t z) z := by
    intro t z
    have h1 := ((hasDerivAt_twCoordC_z (c0 k φ) ξ₀ z t).const_mul (I * (k : ℂ))).sub_const (φ : ℂ)
    simpa [wF', mul_one, mul_comm] using h1.cexp
  have hwF_holo : ∀ t z, HasDerivAt (wF t) (I * (k : ℂ) * wF t z) z := by
    intro t z
    have h1 := ((hasDerivAt_twCoordC_z (c0 k φ) ξ₀ z t).const_mul (I * (k : ℂ))).add_const (φ : ℂ)
    simpa [wF, mul_one, mul_comm] using h1.cexp
  have hgC_holo : ∀ t z, 0 ≤ z.im →
      HasDerivAt (gC t) (-((k : ℂ) ^ 2) * wF' t z / (1 + wF' t z) ^ 2) z := by
    intro t z hz
    have hne : 1 + wF' t z ≠ 0 := by
      simpa only [periodicF'C_def] using periodicF'C_ne_zero_of_im_ge hk hφ hz t
    have hnum : HasDerivAt (fun w ↦ I * (k : ℂ) * wF' t w)
        (I * (k : ℂ) * (I * (k : ℂ) * wF' t z)) z :=
      (hwF'_holo t z).const_mul (I * (k : ℂ))
    have hden : HasDerivAt (fun w ↦ 1 + wF' t w) (I * (k : ℂ) * wF' t z) z :=
      (hwF'_holo t z).const_add 1
    convert hnum.div hden hne using 1
    have hI : I * I = (-1 : ℂ) := I_mul_I
    field_simp [hne]
    linear_combination -↑k ^ 2 * wF' t z * hI
  have hhC_holo : ∀ t z, z.im ≤ 0 →
      HasDerivAt (hC t) (-((k : ℂ) ^ 2) * wF t z / (1 + wF t z) ^ 2) z := by
    intro t z hz
    have hne : 1 + wF t z ≠ 0 := by
      simpa only [periodicFC_def] using periodicFC_ne_zero_of_im_le hk hφ hz t
    have hnum : HasDerivAt (fun w ↦ I * (k : ℂ) * wF t w)
        (I * (k : ℂ) * (I * (k : ℂ) * wF t z)) z :=
      (hwF_holo t z).const_mul (I * (k : ℂ))
    have hden : HasDerivAt (fun w ↦ 1 + wF t w) (I * (k : ℂ) * wF t z) z :=
      (hwF_holo t z).const_add 1
    convert hnum.div hden hne using 1
    have hI : I * I = (-1 : ℂ) := I_mul_I
    field_simp [hne]
    linear_combination -↑k ^ 2 * wF t z * hI
  have hG₁_holo : ∀ t z, 0 ≤ z.im →
      HasDerivAt (fun w ↦ -((k : ℂ) ^ 2) * wF' t w / (1 + wF' t w) ^ 2) (G₂ t z) z := by
    intro t z hz
    have hne : 1 + wF' t z ≠ 0 := by
      simpa only [periodicF'C_def] using periodicF'C_ne_zero_of_im_ge hk hφ hz t
    have hnum : HasDerivAt (fun w ↦ -((k : ℂ) ^ 2) * wF' t w)
        (-((k : ℂ) ^ 2) * (I * (k : ℂ) * wF' t z)) z :=
      (hwF'_holo t z).const_mul (-((k : ℂ) ^ 2))
    have hden : HasDerivAt (fun w ↦ (1 + wF' t w) ^ 2)
        (((2 : ℕ) : ℂ) * (1 + wF' t z) ^ (2 - 1) * (I * (k : ℂ) * wF' t z)) z :=
      ((hwF'_holo t z).const_add 1).pow 2
    convert hnum.div hden (pow_ne_zero 2 hne) using 1
    dsimp only [G₂]
    field_simp [hne]
    ring
  have hH₁_holo : ∀ t z, z.im ≤ 0 →
      HasDerivAt (fun w ↦ -((k : ℂ) ^ 2) * wF t w / (1 + wF t w) ^ 2) (H₂ t z) z := by
    intro t z hz
    have hne : 1 + wF t z ≠ 0 := by
      simpa only [periodicFC_def] using periodicFC_ne_zero_of_im_le hk hφ hz t
    have hnum : HasDerivAt (fun w ↦ -((k : ℂ) ^ 2) * wF t w)
        (-((k : ℂ) ^ 2) * (I * (k : ℂ) * wF t z)) z :=
      (hwF_holo t z).const_mul (-((k : ℂ) ^ 2))
    have hden : HasDerivAt (fun w ↦ (1 + wF t w) ^ 2)
        (((2 : ℕ) : ℂ) * (1 + wF t z) ^ (2 - 1) * (I * (k : ℂ) * wF t z)) z :=
      ((hwF_holo t z).const_add 1).pow 2
    convert hnum.div hden (pow_ne_zero 2 hne) using 1
    dsimp only [H₂]
    field_simp [hne]
    ring
  have hG₂_holo : ∀ t z, 0 ≤ z.im → DifferentiableAt ℂ (G₂ t) z := by
    intro t z hz
    have hne : 1 + wF' t z ≠ 0 := by
      simpa only [periodicF'C_def] using periodicF'C_ne_zero_of_im_ge hk hφ hz t
    refine (((hwF'_holo t z).differentiableAt.mul
      ((hwF'_holo t z).differentiableAt.const_sub 1)).const_mul _).div
      (((hwF'_holo t z).differentiableAt.const_add 1).pow 3) (pow_ne_zero 3 hne)
  have hH₂_holo : ∀ t z, z.im ≤ 0 → DifferentiableAt ℂ (H₂ t) z := by
    intro t z hz
    have hne : 1 + wF t z ≠ 0 := by
      simpa only [periodicFC_def] using periodicFC_ne_zero_of_im_le hk hφ hz t
    refine (((hwF_holo t z).differentiableAt.mul
      ((hwF_holo t z).differentiableAt.const_sub 1)).const_mul _).div
      (((hwF_holo t z).differentiableAt.const_add 1).pow 3) (pow_ne_zero 3 hne)
  have hg_fun : ∀ t : ℝ, (fun y : ℝ ↦ deriv (fun z ↦ periodicF' k φ ξ₀ z t) y /
      periodicF' k φ ξ₀ y t) = fun y : ℝ ↦ gC t (y : ℂ) := by
    intro t; ext y
    rw [(hasDerivAt_periodicF'_x y t).deriv]
    simp [gC, wF', periodicF'_def, periodicF'C_def, twCoordC_ofReal]
  have hh_fun : ∀ t : ℝ, (fun y : ℝ ↦ deriv (fun z ↦ periodicF k φ ξ₀ z t) y /
      periodicF k φ ξ₀ y t) = fun y : ℝ ↦ hC t (y : ℂ) := by
    intro t; ext y
    rw [(hasDerivAt_periodicF_x y t).deriv]
    simp [hC, wF, periodicF_def, periodicFC_def, twCoordC_ofReal]
  have hcomp_real : ∀ (F : ℂ → ℂ) (F' : ℂ) (x : ℝ),
      HasDerivAt F F' (x : ℂ) → HasDerivAt (fun y : ℝ ↦ F (y : ℂ)) F' x :=
    fun _ _ _ hF ↦ hF.comp_ofReal
  have hg1_deriv : ∀ x t : ℝ, HasDerivAt (fun y : ℝ ↦ gC t (y : ℂ))
      (-((k : ℂ) ^ 2) * wF' t (x : ℂ) / (1 + wF' t (x : ℂ)) ^ 2) x :=
    fun x t ↦ hcomp_real _ _ x (hgC_holo t (x : ℂ) le_rfl)
  have hh1_deriv : ∀ x t : ℝ, HasDerivAt (fun y : ℝ ↦ hC t (y : ℂ))
      (-((k : ℂ) ^ 2) * wF t (x : ℂ) / (1 + wF t (x : ℂ)) ^ 2) x :=
    fun x t ↦ hcomp_real _ _ x (hhC_holo t (x : ℂ) le_rfl)
  have hg2_deriv : ∀ x t : ℝ, HasDerivAt (deriv (fun y : ℝ ↦ gC t (y : ℂ)))
      (G₂ t (x : ℂ)) x := by
    intro x t
    have hfun : deriv (fun y : ℝ ↦ gC t (y : ℂ)) =
        fun y : ℝ ↦ -((k : ℂ) ^ 2) * wF' t (y : ℂ) / (1 + wF' t (y : ℂ)) ^ 2 :=
      funext fun y ↦ (hg1_deriv y t).deriv
    rw [hfun]
    exact hcomp_real _ _ x (hG₁_holo t (x : ℂ) le_rfl)
  have hh2_deriv : ∀ x t : ℝ, HasDerivAt (deriv (fun y : ℝ ↦ hC t (y : ℂ)))
      (H₂ t (x : ℂ)) x := by
    intro x t
    have hfun : deriv (fun y : ℝ ↦ hC t (y : ℂ)) =
        fun y : ℝ ↦ -((k : ℂ) ^ 2) * wF t (y : ℂ) / (1 + wF t (y : ℂ)) ^ 2 :=
      funext fun y ↦ (hh1_deriv y t).deriv
    rw [hfun]
    exact hcomp_real _ _ x (hH₁_holo t (x : ℂ) le_rfl)
  let C : ℝ := k ^ 3 * (2 * Real.exp (-φ)) / (1 - Real.exp (-φ)) ^ 3
  have hexp_lt : Real.exp (-φ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hφ)
  have h1sub_pos : 0 < 1 - Real.exp (-φ) := sub_pos.mpr hexp_lt
  have hC_nonneg : 0 ≤ C := by positivity
  have hG₂_decay : ∀ t u y : ℝ, 0 ≤ y →
      ‖G₂ t ((u : ℂ) + (y : ℂ) * I)‖ ≤ C * Real.exp (-k * y) := by
    intro t u y hy
    let z : ℂ := (u : ℂ) + (y : ℂ) * I
    have hre : (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ)).re = -(φ + k * y) := by
      simp [z, twCoordC_def, mul_re, sub_re]; ring
    have hnorm_w : ‖wF' t z‖ = Real.exp (-(φ + k * y)) := by
      dsimp only [wF']
      rw [Complex.norm_exp, hre]
    have hle_exp : ‖wF' t z‖ ≤ Real.exp (-φ) := by
      rw [hnorm_w, Real.exp_le_exp]
      nlinarith
    have h1sub : 1 - Real.exp (-φ) ≤ ‖1 + wF' t z‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-wF' t z)
      rw [norm_one, norm_neg, sub_neg_eq_add] at htri
      linarith
    have h1sub_w : 1 + ‖wF' t z‖ ≤ 2 := by
      linarith [hexp_lt]
    have hnum_le : ‖-I * (k : ℂ) ^ 3 * (wF' t z * (1 - wF' t z))‖ ≤
        k ^ 3 * (2 * Real.exp (-φ)) * Real.exp (-k * y) := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hk.le, norm_mul, hnorm_w]
      have h1mw : ‖1 - wF' t z‖ ≤ 2 := by
        calc ‖1 - wF' t z‖ ≤ ‖(1 : ℂ)‖ + ‖wF' t z‖ := norm_sub_le _ _
          _ = 1 + ‖wF' t z‖ := by rw [norm_one]
          _ ≤ 2 := h1sub_w
      have hexp_split : Real.exp (-(φ + k * y)) = Real.exp (-φ) * Real.exp (-k * y) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp_split]
      calc k ^ 3 * (Real.exp (-φ) * Real.exp (-k * y) * ‖1 - wF' t z‖)
          ≤ k ^ 3 * (Real.exp (-φ) * Real.exp (-k * y) * 2) := by
            gcongr
        _ = k ^ 3 * (2 * Real.exp (-φ)) * Real.exp (-k * y) := by ring
    dsimp only [G₂, C]
    rw [norm_div, norm_pow]
    have hden_le : (1 - Real.exp (-φ)) ^ 3 ≤ ‖1 + wF' t z‖ ^ 3 :=
      pow_le_pow_left₀ h1sub_pos.le h1sub 3
    calc ‖-I * (k : ℂ) ^ 3 * (wF' t z * (1 - wF' t z))‖ / ‖1 + wF' t z‖ ^ 3
        ≤ (k ^ 3 * (2 * Real.exp (-φ)) * Real.exp (-k * y)) / (1 - Real.exp (-φ)) ^ 3 :=
          div_le_div₀ (by positivity) hnum_le (pow_pos h1sub_pos 3) hden_le
      _ = k ^ 3 * (2 * Real.exp (-φ)) / (1 - Real.exp (-φ)) ^ 3 * Real.exp (-k * y) := by ring
  have hH₂_decay : ∀ t u y : ℝ, 0 ≤ y →
      ‖H₂ t ((u : ℂ) - (y : ℂ) * I)‖ ≤ C * Real.exp (-k * y) := by
    intro t u y hy
    let z : ℂ := (u : ℂ) - (y : ℂ) * I
    have hre : (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ)).re = φ + k * y := by
      simp [z, twCoordC_def, mul_re, sub_re]; ring
    have hnorm_w : ‖wF t z‖ = Real.exp (φ + k * y) := by
      dsimp only [wF]
      rw [Complex.norm_exp, hre]
    have hw_inv : ‖wF t z‖⁻¹ = Real.exp (-φ) * Real.exp (-k * y) := by
      rw [hnorm_w, ← Real.exp_neg, ← Real.exp_add]; ring_nf
    have hw_ne : wF t z ≠ 0 := Complex.exp_ne_zero _
    have h_rewrite : H₂ t z =
        -I * (k : ℂ) ^ 3 * ((wF t z)⁻¹ * ((wF t z)⁻¹ - 1)) / ((wF t z)⁻¹ + 1) ^ 3 := by
      dsimp only [H₂]
      field_simp [hw_ne]
    have hle_exp : ‖(wF t z)⁻¹‖ ≤ Real.exp (-φ) := by
      rw [norm_inv, hw_inv]
      have : Real.exp (-k * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith [Real.exp_pos (-φ)]
    have h1sub : 1 - Real.exp (-φ) ≤ ‖(wF t z)⁻¹ + 1‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-(wF t z)⁻¹)
      rw [norm_one, norm_neg] at htri
      have heq : (1 : ℂ) - (-(wF t z)⁻¹) = (wF t z)⁻¹ + 1 := by ring
      rw [heq] at htri
      linarith
    have hnum_le : ‖-I * (k : ℂ) ^ 3 * ((wF t z)⁻¹ * ((wF t z)⁻¹ - 1))‖ ≤
        k ^ 3 * (2 * Real.exp (-φ)) * Real.exp (-k * y) := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hk.le, norm_mul, norm_inv, hw_inv]
      have h1mw : ‖(wF t z)⁻¹ - 1‖ ≤ 2 := by
        calc ‖(wF t z)⁻¹ - 1‖ ≤ ‖(wF t z)⁻¹‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = ‖(wF t z)⁻¹‖ + 1 := by rw [norm_one]
          _ ≤ 2 := by linarith
      calc k ^ 3 * (Real.exp (-φ) * Real.exp (-k * y) * ‖(wF t z)⁻¹ - 1‖)
          ≤ k ^ 3 * (Real.exp (-φ) * Real.exp (-k * y) * 2) := by
            gcongr
        _ = k ^ 3 * (2 * Real.exp (-φ)) * Real.exp (-k * y) := by ring
    rw [h_rewrite, norm_div, norm_pow]
    have hden_le : (1 - Real.exp (-φ)) ^ 3 ≤ ‖(wF t z)⁻¹ + 1‖ ^ 3 :=
      pow_le_pow_left₀ h1sub_pos.le h1sub 3
    dsimp only [C]
    calc ‖-I * (k : ℂ) ^ 3 * ((wF t z)⁻¹ * ((wF t z)⁻¹ - 1))‖ / ‖(wF t z)⁻¹ + 1‖ ^ 3
        ≤ (k ^ 3 * (2 * Real.exp (-φ)) * Real.exp (-k * y)) / (1 - Real.exp (-φ)) ^ 3 :=
          div_le_div₀ (by positivity) hnum_le (pow_pos h1sub_pos 3) hden_le
      _ = k ^ 3 * (2 * Real.exp (-φ)) / (1 - Real.exp (-φ)) ^ 3 * Real.exp (-k * y) := by ring
  let M : ℝ := max 1 k⁻¹
  let C' : ℝ := C * M
  have hM_pos : 0 < M := lt_max_of_lt_left zero_lt_one
  have hC'_nonneg : 0 ≤ C' := mul_nonneg hC_nonneg hM_pos.le
  have hexp_to_rat : ∀ y : ℝ, 0 ≤ y → C * Real.exp (-k * y) ≤ C' / (1 + y) := by
    intro y hy
    have h_exp : 1 + k * y ≤ Real.exp (k * y) := by linarith [Real.add_one_le_exp (k * y)]
    have h_inv : Real.exp (-k * y) ≤ (1 + k * y)⁻¹ := by
      rw [neg_mul, Real.exp_neg]
      exact inv_anti₀ (by positivity) h_exp
    have h_ky : 1 + y ≤ M * (1 + k * y) := by
      have h1 : 1 ≤ M := le_max_left 1 k⁻¹
      have h2 : 1 ≤ M * k := by
        calc 1 = k⁻¹ * k := (inv_mul_cancel₀ hk.ne').symm
          _ ≤ M * k := mul_le_mul_of_nonneg_right (le_max_right 1 k⁻¹) hk.le
      nlinarith
    calc C * Real.exp (-k * y)
        ≤ C * (1 + k * y)⁻¹ := mul_le_mul_of_nonneg_left h_inv hC_nonneg
      _ ≤ C * (M / (1 + y)) := by
          refine mul_le_mul_of_nonneg_left ?_ hC_nonneg
          rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
      _ = C' / (1 + y) := by dsimp only [C']; ring
  have hF_t_val : ∀ x t : ℝ, deriv (fun τ ↦ periodicF k φ ξ₀ x τ) t =
      -c0 k φ * deriv (fun y ↦ periodicF k φ ξ₀ y t) x := by
    intro x t
    have h1 : HasDerivAt (fun τ ↦ periodicF k φ ξ₀ x τ)
        (-I * (k : ℂ) * (c0 k φ : ℂ) * wF t (x : ℂ)) t := by
      have hfun : (fun τ ↦ periodicF k φ ξ₀ x τ) =
          fun τ ↦ 1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (x : ℂ) τ + (φ : ℂ)) :=
        funext fun τ ↦ by rw [periodicF_def, periodicFC_def]
      rw [hfun]
      have ht := ((hasDerivAt_twCoordC_t (c0 k φ) ξ₀ (x : ℂ) t).const_mul (I * (k : ℂ))).add_const
        (φ : ℂ)
      refine (ht.cexp.const_add 1).congr_deriv ?_
      dsimp only [wF]
      simp only [twCoordC_ofReal]
      ring
    rw [h1.deriv, (hasDerivAt_periodicF_x x t).deriv]
    dsimp only [wF]; simp only [twCoordC_ofReal]; ring
  have hF'_t_val : ∀ x t : ℝ, deriv (fun τ ↦ periodicF' k φ ξ₀ x τ) t =
      -c0 k φ * deriv (fun y ↦ periodicF' k φ ξ₀ y t) x := by
    intro x t
    have h1 : HasDerivAt (fun τ ↦ periodicF' k φ ξ₀ x τ)
        (-I * (k : ℂ) * (c0 k φ : ℂ) * wF' t (x : ℂ)) t := by
      have hfun : (fun τ ↦ periodicF' k φ ξ₀ x τ) =
          fun τ ↦ 1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (x : ℂ) τ - (φ : ℂ)) :=
        funext fun τ ↦ by rw [periodicF'_def, periodicF'C_def]
      rw [hfun]
      have ht := ((hasDerivAt_twCoordC_t (c0 k φ) ξ₀ (x : ℂ) t).const_mul (I * (k : ℂ))).sub_const
        (φ : ℂ)
      refine (ht.cexp.const_add 1).congr_deriv ?_
      dsimp only [wF']
      simp only [twCoordC_ofReal]
      ring
    rw [h1.deriv, (hasDerivAt_periodicF'_x x t).deriv]
    dsimp only [wF']; simp only [twCoordC_ofReal]; ring
  have hu_dt : ∀ x t : ℝ, HasDerivAt (fun τ ↦ hirotaWaveC (periodicF k φ ξ₀)
        (periodicF' k φ ξ₀) x τ)
      (I * deriv (fun y ↦ deriv (fun τ ↦ periodicF' k φ ξ₀ y τ) t / periodicF' k φ ξ₀ y t -
        deriv (fun τ ↦ periodicF k φ ξ₀ y τ) t / periodicF k φ ξ₀ y t) x) t := by
    intro x t
    have hEq_x : (fun y : ℝ ↦ deriv (fun τ ↦ periodicF' k φ ξ₀ y τ) t / periodicF' k φ ξ₀ y t -
        deriv (fun τ ↦ periodicF k φ ξ₀ y τ) t / periodicF k φ ξ₀ y t) =
        fun y : ℝ ↦ (-c0 k φ : ℂ) * (gC t (y : ℂ) - hC t (y : ℂ)) := by
      ext y
      rw [hF'_t_val y t, hF_t_val y t]
      have hg0 : deriv (fun z ↦ periodicF' k φ ξ₀ z t) y / periodicF' k φ ξ₀ y t =
          gC t (y : ℂ) := congrFun (hg_fun t) y
      have hh0 : deriv (fun z ↦ periodicF k φ ξ₀ z t) y / periodicF k φ ξ₀ y t =
          hC t (y : ℂ) := congrFun (hh_fun t) y
      rw [← hg0, ← hh0]
      ring
    have hwF'_t : HasDerivAt (fun τ : ℝ ↦ wF' τ (x : ℂ))
        (-I * (k : ℂ) * (c0 k φ : ℂ) * wF' t (x : ℂ)) t := by
      have ht := ((hasDerivAt_twCoordC_t (c0 k φ) ξ₀ (x : ℂ) t).const_mul (I * (k : ℂ))).sub_const
        (φ : ℂ)
      convert ht.cexp using 1
      ring
    have hwF_t : HasDerivAt (fun τ : ℝ ↦ wF τ (x : ℂ))
        (-I * (k : ℂ) * (c0 k φ : ℂ) * wF t (x : ℂ)) t := by
      have ht := ((hasDerivAt_twCoordC_t (c0 k φ) ξ₀ (x : ℂ) t).const_mul (I * (k : ℂ))).add_const
        (φ : ℂ)
      convert ht.cexp using 1
      ring
    have hg_t : HasDerivAt (fun τ : ℝ ↦ gC τ (x : ℂ))
        ((c0 k φ : ℂ) * ((k : ℂ) ^ 2 * wF' t (x : ℂ) / (1 + wF' t (x : ℂ)) ^ 2)) t := by
      have hne : 1 + wF' t (x : ℂ) ≠ 0 := by
        simpa only [periodicF'C_def] using periodicF'C_ne_zero_of_im_ge hk hφ le_rfl t
      have h1 := ((hwF'_t.const_mul (I * (k : ℂ))).div (hwF'_t.const_add 1) hne)
      convert h1 using 1
      have hI : I * I = (-1 : ℂ) := I_mul_I
      field_simp [hne]
      linear_combination ↑(c0 k φ) * ↑k ^ 2 * wF' t ↑x * hI
    have hh_t : HasDerivAt (fun τ : ℝ ↦ hC τ (x : ℂ))
        ((c0 k φ : ℂ) * ((k : ℂ) ^ 2 * wF t (x : ℂ) / (1 + wF t (x : ℂ)) ^ 2)) t := by
      have hne : 1 + wF t (x : ℂ) ≠ 0 := by
        simpa only [periodicFC_def] using periodicFC_ne_zero_of_im_le hk hφ le_rfl t
      have h1 := ((hwF_t.const_mul (I * (k : ℂ))).div (hwF_t.const_add 1) hne)
      convert h1 using 1
      have hI : I * I = (-1 : ℂ) := I_mul_I
      field_simp [hne]
      linear_combination ↑(c0 k φ) * ↑k ^ 2 * wF t ↑x * hI
    have hu_tau : HasDerivAt (fun τ : ℝ ↦ hirotaWaveC (periodicF k φ ξ₀)
          (periodicF' k φ ξ₀) x τ)
        (I * ((c0 k φ : ℂ) * ((k : ℂ) ^ 2 * wF' t (x : ℂ) / (1 + wF' t (x : ℂ)) ^ 2 -
          (k : ℂ) ^ 2 * wF t (x : ℂ) / (1 + wF t (x : ℂ)) ^ 2))) t := by
      have hfun : (fun τ : ℝ ↦ hirotaWaveC (periodicF k φ ξ₀) (periodicF' k φ ξ₀) x τ) =
          fun τ : ℝ ↦ I * (gC τ (x : ℂ) - hC τ (x : ℂ)) := by
        ext τ; rw [hirotaWaveC_def, ← congrFun (hg_fun τ) x, ← congrFun (hh_fun τ) x]
      rw [hfun]
      convert (hg_t.sub hh_t).const_mul I using 1
      ring
    rw [hEq_x]
    have hdx_sub : HasDerivAt (fun y : ℝ ↦ (-c0 k φ : ℂ) * (gC t (y : ℂ) - hC t (y : ℂ)))
        ((-c0 k φ : ℂ) * (-((k : ℂ) ^ 2) * wF' t (x : ℂ) / (1 + wF' t (x : ℂ)) ^ 2 -
          (-((k : ℂ) ^ 2) * wF t (x : ℂ) / (1 + wF t (x : ℂ)) ^ 2))) x :=
      ((hg1_deriv x t).sub (hh1_deriv x t)).const_mul (-c0 k φ : ℂ)
    rw [hdx_sub.deriv]
    convert hu_tau using 1
    ring
  refine isBOSolution_of_hirotaBilinear (periodicF_isHirotaBilinear hφ)
    (periodicF_ne_zero hk hφ) (periodicF'_ne_zero hk hφ)
    (fun x t ↦ by rw [hg_fun t]; exact (hg1_deriv x t).differentiableAt)
    (fun x t ↦ by rw [hh_fun t]; exact (hh1_deriv x t).differentiableAt)
    (fun x t ↦ by rw [hg_fun t]; exact (hg2_deriv x t).differentiableAt)
    (fun x t ↦ by rw [hh_fun t]; exact (hh2_deriv x t).differentiableAt)
    (fun x t ↦ ?_) (fun x t ↦ ?_) hu_dt G₂ H₂ (fun _ ↦ C')
    (fun x t ↦ ?_) (fun x t ↦ ?_)
    hG₂_holo hH₂_holo (fun _ ↦ hC'_nonneg)
    (fun t u y hy ↦ (hG₂_decay t u y hy).trans (hexp_to_rat y hy))
    (fun t u y hy ↦ (hH₂_decay t u y hy).trans (hexp_to_rat y hy))
    (fun x t ↦ by rw [periodicWave_eq_hirotaWave hk hφ x t, ofReal_im])
  · rw [hg_fun t]
    have hfun : deriv (deriv (fun y : ℝ ↦ gC t (y : ℂ))) = fun y : ℝ ↦ G₂ t (y : ℂ) :=
      funext fun y ↦ (hg2_deriv y t).deriv
    rw [hfun]
    exact (hcomp_real _ _ x (hG₂_holo t (x : ℂ) le_rfl).hasDerivAt).differentiableAt
  · rw [hh_fun t]
    have hfun : deriv (deriv (fun y : ℝ ↦ hC t (y : ℂ))) = fun y : ℝ ↦ H₂ t (y : ℂ) :=
      funext fun y ↦ (hh2_deriv y t).deriv
    rw [hfun]
    exact (hcomp_real _ _ x (hH₂_holo t (x : ℂ) le_rfl).hasDerivAt).differentiableAt
  · rw [hg_fun t, (hg2_deriv x t).deriv]
  · rw [hh_fun t, (hh2_deriv x t).deriv]

/-! ### Rational Solitary Wave (Eq. (3)) and Degeneration Limit -/

/-- The rational solitary wave `u(x, t) = 2 c₀ / (1 + c₀^2 ξ^2)`. -/
@[expose] noncomputable def solitaryWave (c₀ ξ₀ x t : ℝ) : ℝ :=
  2 * c₀ / (1 + c₀ ^ 2 * twCoord c₀ ξ₀ x t ^ 2)

theorem solitaryWave_def (c₀ ξ₀ x t : ℝ) :
    solitaryWave c₀ ξ₀ x t = 2 * c₀ / (1 + c₀ ^ 2 * twCoord c₀ ξ₀ x t ^ 2) :=
  rfl

theorem solitaryWave_pos {c₀ ξ₀ : ℝ} (hc₀ : 0 < c₀) (x t : ℝ) :
    0 < solitaryWave c₀ ξ₀ x t := by
  rw [solitaryWave_def]
  positivity

theorem solitaryWave_le {c₀ ξ₀ : ℝ} (hc₀ : 0 < c₀) (x t : ℝ) :
    solitaryWave c₀ ξ₀ x t ≤ 2 * c₀ := by
  rw [solitaryWave_def]
  exact div_le_self (by positivity) (by nlinarith [sq_nonneg (c₀ * twCoord c₀ ξ₀ x t)])

/-- Hirota `f(z, t) = 1 + i c₀ ξ(z, t)` for the rational solitary wave. -/
@[expose] def solitaryFC (c₀ ξ₀ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  1 + I * (c₀ : ℂ) * twCoordC c₀ ξ₀ z t

theorem solitaryFC_def (c₀ ξ₀ : ℝ) (z : ℂ) (t : ℝ) :
    solitaryFC c₀ ξ₀ z t = 1 + I * (c₀ : ℂ) * twCoordC c₀ ξ₀ z t :=
  rfl

/-- Hirota `f(x, t) = 1 + i c₀ ξ` for the rational solitary wave. -/
@[expose] def solitaryF (c₀ ξ₀ x t : ℝ) : ℂ :=
  solitaryFC c₀ ξ₀ (x : ℂ) t

theorem solitaryF_def (c₀ ξ₀ x t : ℝ) :
    solitaryF c₀ ξ₀ x t = solitaryFC c₀ ξ₀ (x : ℂ) t :=
  rfl

/-- Hirota `f'(z, t) = 1 - i c₀ ξ(z, t)` for the rational solitary wave. -/
@[expose] def solitaryF'C (c₀ ξ₀ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  1 - I * (c₀ : ℂ) * twCoordC c₀ ξ₀ z t

theorem solitaryF'C_def (c₀ ξ₀ : ℝ) (z : ℂ) (t : ℝ) :
    solitaryF'C c₀ ξ₀ z t = 1 - I * (c₀ : ℂ) * twCoordC c₀ ξ₀ z t :=
  rfl

/-- Hirota `f'(x, t) = 1 - i c₀ ξ` for the rational solitary wave. -/
@[expose] def solitaryF' (c₀ ξ₀ x t : ℝ) : ℂ :=
  solitaryF'C c₀ ξ₀ (x : ℂ) t

theorem solitaryF'_def (c₀ ξ₀ x t : ℝ) :
    solitaryF' c₀ ξ₀ x t = solitaryF'C c₀ ξ₀ (x : ℂ) t :=
  rfl

theorem solitaryFC_ne_zero_of_im_le {c₀ ξ₀ : ℝ} (hc₀ : 0 < c₀) {z : ℂ} (hz : z.im ≤ 0) (t : ℝ) :
    solitaryFC c₀ ξ₀ z t ≠ 0 := by
  rw [solitaryFC_def]
  intro h0
  have hre : (1 + I * (c₀ : ℂ) * twCoordC c₀ ξ₀ z t).re = 0 := by rw [h0, zero_re]
  simp [twCoordC_def, mul_re] at hre
  nlinarith

theorem solitaryF'C_ne_zero_of_im_ge {c₀ ξ₀ : ℝ} (hc₀ : 0 < c₀) {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    solitaryF'C c₀ ξ₀ z t ≠ 0 := by
  rw [solitaryF'C_def]
  intro h0
  have hre : (1 - I * (c₀ : ℂ) * twCoordC c₀ ξ₀ z t).re = 0 := by rw [h0, zero_re]
  simp [twCoordC_def, mul_re, sub_re] at hre
  nlinarith

theorem solitaryF_ne_zero {c₀ ξ₀ : ℝ} (hc₀ : 0 < c₀) (x t : ℝ) :
    solitaryF c₀ ξ₀ x t ≠ 0 :=
  solitaryFC_ne_zero_of_im_le hc₀ le_rfl t

theorem solitaryF'_ne_zero {c₀ ξ₀ : ℝ} (hc₀ : 0 < c₀) (x t : ℝ) :
    solitaryF' c₀ ξ₀ x t ≠ 0 :=
  solitaryF'C_ne_zero_of_im_ge hc₀ le_rfl t

theorem solitaryWave_eq_hirotaWave {c₀ ξ₀ : ℝ} (hc₀ : 0 < c₀) (x t : ℝ) :
    hirotaWaveC (solitaryF c₀ ξ₀) (solitaryF' c₀ ξ₀) x t =
      (solitaryWave c₀ ξ₀ x t : ℂ) := by
  have hfx : HasDerivAt (fun y : ℝ ↦ solitaryF c₀ ξ₀ y t) (I * (c₀ : ℂ)) x := by
    have hfun : (fun y : ℝ ↦ solitaryF c₀ ξ₀ y t) =
        fun y : ℝ ↦ 1 + I * (c₀ : ℂ) * twCoordC c₀ ξ₀ (y : ℂ) t :=
      funext fun y ↦ by rw [solitaryF_def, solitaryFC_def]
    rw [hfun]
    simpa using ((hasDerivAt_twCoordC_x c₀ ξ₀ x t).const_mul (I * (c₀ : ℂ))).const_add 1
  have hf'x : HasDerivAt (fun y : ℝ ↦ solitaryF' c₀ ξ₀ y t) (-(I * (c₀ : ℂ))) x := by
    have hfun : (fun y : ℝ ↦ solitaryF' c₀ ξ₀ y t) =
        fun y : ℝ ↦ 1 - I * (c₀ : ℂ) * twCoordC c₀ ξ₀ (y : ℂ) t :=
      funext fun y ↦ by rw [solitaryF'_def, solitaryF'C_def]
    rw [hfun]
    simpa using ((hasDerivAt_twCoordC_x c₀ ξ₀ x t).const_mul (I * (c₀ : ℂ))).const_sub 1
  rw [hirotaWaveC_def, hf'x.deriv, hfx.deriv, solitaryWave_def]
  simp only [solitaryF_def, solitaryF'_def, solitaryFC_def, solitaryF'C_def, twCoordC_ofReal]
  let ξ : ℂ := (twCoord c₀ ξ₀ x t : ℂ)
  have h1 : 1 + I * (c₀ : ℂ) * ξ ≠ 0 := by
    simpa only [solitaryF_def, solitaryFC_def, twCoordC_ofReal] using solitaryF_ne_zero hc₀ x t
  have h2 : 1 - I * (c₀ : ℂ) * ξ ≠ 0 := by
    simpa only [solitaryF'_def, solitaryF'C_def, twCoordC_ofReal] using solitaryF'_ne_zero hc₀ x t
  have hden_ne : (1 + c₀ ^ 2 * twCoord c₀ ξ₀ x t ^ 2 : ℝ) ≠ 0 := by positivity
  have hden_neC : (1 + (c₀ : ℂ) ^ 2 * (twCoord c₀ ξ₀ x t : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast hden_ne
  dsimp only [ξ] at h1 h2
  push_cast
  field_simp [h1, h2, hden_neC]
  ring_nf
  rw [I_sq]
  ring

/-- The rational solitary wave `solitaryWave c₀ ξ₀` (`c₀ > 0`) is a classical solution of the
Benjamin–Ono equation (Eq. (3)). -/
theorem solitaryWave_isBOSolution {c₀ ξ₀ : ℝ} (hc₀ : 0 < c₀) :
    IsBOSolution (solitaryWave c₀ ξ₀) := by
  have hFun : solitaryWave c₀ ξ₀ = hirotaWave (solitaryF c₀ ξ₀) (solitaryF' c₀ ξ₀) := by
    ext x t
    rw [hirotaWave_def, solitaryWave_eq_hirotaWave hc₀ x t, ofReal_re]
  rw [hFun]
  have hfx : ∀ x t, HasDerivAt (fun y : ℝ ↦ solitaryF c₀ ξ₀ y t) (I * (c₀ : ℂ)) x := by
    intro x t
    have hfun : (fun y : ℝ ↦ solitaryF c₀ ξ₀ y t) =
        fun y : ℝ ↦ 1 + I * (c₀ : ℂ) * twCoordC c₀ ξ₀ (y : ℂ) t :=
      funext fun y ↦ by rw [solitaryF_def, solitaryFC_def]
    rw [hfun]
    simpa using ((hasDerivAt_twCoordC_x c₀ ξ₀ x t).const_mul (I * (c₀ : ℂ))).const_add 1
  have hf'x : ∀ x t, HasDerivAt (fun y : ℝ ↦ solitaryF' c₀ ξ₀ y t) (-(I * (c₀ : ℂ))) x := by
    intro x t
    have hfun : (fun y : ℝ ↦ solitaryF' c₀ ξ₀ y t) =
        fun y : ℝ ↦ 1 - I * (c₀ : ℂ) * twCoordC c₀ ξ₀ (y : ℂ) t :=
      funext fun y ↦ by rw [solitaryF'_def, solitaryF'C_def]
    rw [hfun]
    simpa using ((hasDerivAt_twCoordC_x c₀ ξ₀ x t).const_mul (I * (c₀ : ℂ))).const_sub 1
  have hft : ∀ x t, HasDerivAt (fun τ ↦ solitaryF c₀ ξ₀ x τ) (-I * (c₀ : ℂ) ^ 2) t := by
    intro x t
    have hfun : (fun τ ↦ solitaryF c₀ ξ₀ x τ) =
        fun τ ↦ 1 + I * (c₀ : ℂ) * twCoordC c₀ ξ₀ (x : ℂ) τ :=
      funext fun τ ↦ by rw [solitaryF_def, solitaryFC_def]
    rw [hfun]
    refine (((hasDerivAt_twCoordC_t c₀ ξ₀ (x : ℂ) t).const_mul (I * (c₀ : ℂ))).const_add
      1).congr_deriv ?_
    ring
  have hf't : ∀ x t, HasDerivAt (fun τ ↦ solitaryF' c₀ ξ₀ x τ) (I * (c₀ : ℂ) ^ 2) t := by
    intro x t
    have hfun : (fun τ ↦ solitaryF' c₀ ξ₀ x τ) =
        fun τ ↦ 1 - I * (c₀ : ℂ) * twCoordC c₀ ξ₀ (x : ℂ) τ :=
      funext fun τ ↦ by rw [solitaryF'_def, solitaryF'C_def]
    rw [hfun]
    refine (((hasDerivAt_twCoordC_t c₀ ξ₀ (x : ℂ) t).const_mul (I * (c₀ : ℂ))).const_sub
      1).congr_deriv ?_
    ring
  have hfxx : ∀ x t, HasDerivAt (deriv (fun y ↦ solitaryF c₀ ξ₀ y t)) 0 x := by
    intro x t
    have hfun : deriv (fun y ↦ solitaryF c₀ ξ₀ y t) = fun _ ↦ I * (c₀ : ℂ) :=
      funext fun y ↦ (hfx y t).deriv
    rw [hfun]; exact hasDerivAt_const x _
  have hf'xx : ∀ x t, HasDerivAt (deriv (fun y ↦ solitaryF' c₀ ξ₀ y t)) 0 x := by
    intro x t
    have hfun : deriv (fun y ↦ solitaryF' c₀ ξ₀ y t) = fun _ ↦ -(I * (c₀ : ℂ)) :=
      funext fun y ↦ (hf'x y t).deriv
    rw [hfun]; exact hasDerivAt_const x _
  have hBil : IsHirotaBilinear (solitaryF c₀ ξ₀) (solitaryF' c₀ ξ₀) := by
    rw [isHirotaBilinear_def]
    refine ⟨fun x t ↦ (hft x t).differentiableAt, fun x t ↦ (hf't x t).differentiableAt,
      fun x t ↦ (hfx x t).differentiableAt, fun x t ↦ (hf'x x t).differentiableAt,
      fun x t ↦ (hfxx x t).differentiableAt, fun x t ↦ (hf'xx x t).differentiableAt, ?_⟩
    intro x t
    rw [(hf't x t).deriv, (hft x t).deriv, (hf'xx x t).deriv,
      (hf'x x t).deriv, (hfx x t).deriv, (hfxx x t).deriv]
    simp only [solitaryF_def, solitaryF'_def, solitaryFC_def, solitaryF'C_def, twCoordC_ofReal]
    ring_nf
  let gC : ℝ → ℂ → ℂ := fun t z ↦ -(I * (c₀ : ℂ)) / solitaryF'C c₀ ξ₀ z t
  let hC : ℝ → ℂ → ℂ := fun t z ↦ (I * (c₀ : ℂ)) / solitaryFC c₀ ξ₀ z t
  let G₂ : ℝ → ℂ → ℂ := fun t z ↦ 2 * I * (c₀ : ℂ) ^ 3 / (solitaryF'C c₀ ξ₀ z t) ^ 3
  let H₂ : ℝ → ℂ → ℂ := fun t z ↦ -2 * I * (c₀ : ℂ) ^ 3 / (solitaryFC c₀ ξ₀ z t) ^ 3
  have hf'_z : ∀ t z, HasDerivAt (fun w ↦ solitaryF'C c₀ ξ₀ w t) (-(I * (c₀ : ℂ))) z := by
    intro t z
    rw [funext fun w ↦ solitaryF'C_def c₀ ξ₀ w t]
    simpa using ((hasDerivAt_twCoordC_z c₀ ξ₀ z t).const_mul (I * (c₀ : ℂ))).const_sub 1
  have hf_z : ∀ t z, HasDerivAt (fun w ↦ solitaryFC c₀ ξ₀ w t) (I * (c₀ : ℂ)) z := by
    intro t z
    rw [funext fun w ↦ solitaryFC_def c₀ ξ₀ w t]
    simpa using ((hasDerivAt_twCoordC_z c₀ ξ₀ z t).const_mul (I * (c₀ : ℂ))).const_add 1
  have hgC_holo : ∀ t z, 0 ≤ z.im →
      HasDerivAt (gC t) ((c₀ : ℂ) ^ 2 / (solitaryF'C c₀ ξ₀ z t) ^ 2) z := by
    intro t z hz
    have hne := solitaryF'C_ne_zero_of_im_ge (ξ₀ := ξ₀) hc₀ hz t
    convert (hasDerivAt_const z (-(I * (c₀ : ℂ)))).div (hf'_z t z) hne using 1
    have hI : (I : ℂ) ^ 2 = -1 := I_sq
    field_simp [hne]
    rw [hI]
    ring
  have hhC_holo : ∀ t z, z.im ≤ 0 →
      HasDerivAt (hC t) ((c₀ : ℂ) ^ 2 / (solitaryFC c₀ ξ₀ z t) ^ 2) z := by
    intro t z hz
    have hne := solitaryFC_ne_zero_of_im_le (ξ₀ := ξ₀) hc₀ hz t
    convert (hasDerivAt_const z (I * (c₀ : ℂ))).div (hf_z t z) hne using 1
    have hI : (I : ℂ) ^ 2 = -1 := I_sq
    field_simp [hne]
    rw [hI]
    ring
  have hG₁_holo : ∀ t z, 0 ≤ z.im →
      HasDerivAt (fun w ↦ (c₀ : ℂ) ^ 2 / (solitaryF'C c₀ ξ₀ w t) ^ 2) (G₂ t z) z := by
    intro t z hz
    have hne := solitaryF'C_ne_zero_of_im_ge (ξ₀ := ξ₀) hc₀ hz t
    convert (hasDerivAt_const z ((c₀ : ℂ) ^ 2)).div ((hf'_z t z).pow 2)
      (pow_ne_zero 2 hne) using 1
    dsimp only [G₂, Pi.pow_apply]; field_simp [hne]
    simp only [mul_zero, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, sub_neg_eq_add, zero_add,
      mul_eq_mul_right_iff]
    exact Or.inl (by ring)
  have hH₁_holo : ∀ t z, z.im ≤ 0 →
      HasDerivAt (fun w ↦ (c₀ : ℂ) ^ 2 / (solitaryFC c₀ ξ₀ w t) ^ 2) (H₂ t z) z := by
    intro t z hz
    have hne := solitaryFC_ne_zero_of_im_le (ξ₀ := ξ₀) hc₀ hz t
    convert (hasDerivAt_const z ((c₀ : ℂ) ^ 2)).div ((hf_z t z).pow 2)
      (pow_ne_zero 2 hne) using 1
    dsimp only [H₂, Pi.pow_apply]; field_simp [hne]
    simp only [mul_zero, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_sub, neg_inj,
      mul_eq_mul_right_iff]
    exact Or.inl (by ring)
  have hG₂_holo : ∀ t z, 0 ≤ z.im → DifferentiableAt ℂ (G₂ t) z := by
    intro t z hz
    have hne := solitaryF'C_ne_zero_of_im_ge (ξ₀ := ξ₀) hc₀ hz t
    exact (differentiableAt_const _).div (((hf'_z t z).differentiableAt).pow 3)
      (pow_ne_zero 3 hne)
  have hH₂_holo : ∀ t z, z.im ≤ 0 → DifferentiableAt ℂ (H₂ t) z := by
    intro t z hz
    have hne := solitaryFC_ne_zero_of_im_le (ξ₀ := ξ₀) hc₀ hz t
    exact (differentiableAt_const _).div (((hf_z t z).differentiableAt).pow 3)
      (pow_ne_zero 3 hne)
  have hg_fun : ∀ t : ℝ, (fun y : ℝ ↦ deriv (fun z ↦ solitaryF' c₀ ξ₀ z t) y /
      solitaryF' c₀ ξ₀ y t) = fun y : ℝ ↦ gC t (y : ℂ) := by
    intro t; ext y
    rw [(hf'x y t).deriv]; simp [gC, solitaryF'_def]
  have hh_fun : ∀ t : ℝ, (fun y : ℝ ↦ deriv (fun z ↦ solitaryF c₀ ξ₀ z t) y /
      solitaryF c₀ ξ₀ y t) = fun y : ℝ ↦ hC t (y : ℂ) := by
    intro t; ext y
    rw [(hfx y t).deriv]; simp [hC, solitaryF_def]
  have hg1_deriv : ∀ x t : ℝ, HasDerivAt (fun y : ℝ ↦ gC t (y : ℂ))
      ((c₀ : ℂ) ^ 2 / (solitaryF'C c₀ ξ₀ (x : ℂ) t) ^ 2) x :=
    fun x t ↦ (hgC_holo t (x : ℂ) (by simp)).comp_ofReal
  have hh1_deriv : ∀ x t : ℝ, HasDerivAt (fun y : ℝ ↦ hC t (y : ℂ))
      ((c₀ : ℂ) ^ 2 / (solitaryFC c₀ ξ₀ (x : ℂ) t) ^ 2) x :=
    fun x t ↦ (hhC_holo t (x : ℂ) (by simp)).comp_ofReal
  have hg2_deriv : ∀ x t : ℝ, HasDerivAt (deriv (fun y : ℝ ↦ gC t (y : ℂ)))
      (G₂ t (x : ℂ)) x := by
    intro x t
    have hfun : deriv (fun y : ℝ ↦ gC t (y : ℂ)) =
        fun y : ℝ ↦ (c₀ : ℂ) ^ 2 / (solitaryF'C c₀ ξ₀ (y : ℂ) t) ^ 2 :=
      funext fun y ↦ (hg1_deriv y t).deriv
    rw [hfun]; exact (hG₁_holo t (x : ℂ) (by simp)).comp_ofReal
  have hh2_deriv : ∀ x t : ℝ, HasDerivAt (deriv (fun y : ℝ ↦ hC t (y : ℂ)))
      (H₂ t (x : ℂ)) x := by
    intro x t
    have hfun : deriv (fun y : ℝ ↦ hC t (y : ℂ)) =
        fun y : ℝ ↦ (c₀ : ℂ) ^ 2 / (solitaryFC c₀ ξ₀ (y : ℂ) t) ^ 2 :=
      funext fun y ↦ (hh1_deriv y t).deriv
    rw [hfun]; exact (hH₁_holo t (x : ℂ) (by simp)).comp_ofReal
  let M : ℝ := max 1 c₀⁻¹
  let C : ℝ := 2 * c₀ ^ 3 * M ^ 3
  have hM_pos : 0 < M := lt_max_of_lt_left zero_lt_one
  have hC_nonneg : 0 ≤ C := by positivity
  have h_lin_bound : ∀ y : ℝ, 0 ≤ y → 1 + y ≤ M * (1 + c₀ * y) := by
    intro y hy
    have h1 : 1 ≤ M := le_max_left 1 c₀⁻¹
    have h2 : 1 ≤ M * c₀ := by
      calc 1 = c₀⁻¹ * c₀ := (inv_mul_cancel₀ hc₀.ne').symm
        _ ≤ M * c₀ := mul_le_mul_of_nonneg_right (le_max_right 1 c₀⁻¹) hc₀.le
    nlinarith
  have hG₂_decay : ∀ t u y : ℝ, 0 ≤ y →
      ‖G₂ t ((u : ℂ) + (y : ℂ) * I)‖ ≤ C / (1 + y) := by
    intro t u y hy
    let z : ℂ := (u : ℂ) + (y : ℂ) * I
    have hre : 1 + c₀ * y ≤ ‖solitaryF'C c₀ ξ₀ z t‖ := by
      have h1 := Complex.abs_re_le_norm (solitaryF'C c₀ ξ₀ z t)
      have h2 : (solitaryF'C c₀ ξ₀ z t).re = 1 + c₀ * y := by
        simp [z, solitaryF'C_def, twCoordC_def, mul_re, sub_re]
      rw [h2, abs_of_pos (by positivity)] at h1
      exact h1
    dsimp only [G₂, C]
    rw [norm_div, norm_pow]
    have hnum : ‖2 * I * (c₀ : ℂ) ^ 3‖ = 2 * c₀ ^ 3 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg hc₀.le]
    rw [hnum]
    have hden_ge : ((1 + y) / M) ^ 3 ≤ ‖solitaryF'C c₀ ξ₀ z t‖ ^ 3 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      rw [div_le_iff₀ hM_pos]
      calc 1 + y ≤ M * (1 + c₀ * y) := h_lin_bound y hy
        _ ≤ M * ‖solitaryF'C c₀ ξ₀ z t‖ := mul_le_mul_of_nonneg_left hre hM_pos.le
        _ = ‖solitaryF'C c₀ ξ₀ z t‖ * M := mul_comm _ _
    have h1y_ge : 1 ≤ (1 + y) ^ 2 := by nlinarith
    calc 2 * c₀ ^ 3 / ‖solitaryF'C c₀ ξ₀ z t‖ ^ 3
        ≤ 2 * c₀ ^ 3 / ((1 + y) / M) ^ 3 :=
          div_le_div₀ (by positivity) le_rfl (by positivity) hden_ge
      _ = 2 * c₀ ^ 3 * M ^ 3 / ((1 + y) ^ 2 * (1 + y)) := by field_simp
      _ ≤ 2 * c₀ ^ 3 * M ^ 3 / (1 * (1 + y)) :=
          div_le_div₀ (by positivity) le_rfl (by positivity)
            (mul_le_mul_of_nonneg_right h1y_ge (by positivity))
      _ = 2 * c₀ ^ 3 * M ^ 3 / (1 + y) := by ring
  have hH₂_decay : ∀ t u y : ℝ, 0 ≤ y →
      ‖H₂ t ((u : ℂ) - (y : ℂ) * I)‖ ≤ C / (1 + y) := by
    intro t u y hy
    let z : ℂ := (u : ℂ) - (y : ℂ) * I
    have hre : 1 + c₀ * y ≤ ‖solitaryFC c₀ ξ₀ z t‖ := by
      have h1 := Complex.abs_re_le_norm (solitaryFC c₀ ξ₀ z t)
      have h2 : (solitaryFC c₀ ξ₀ z t).re = 1 + c₀ * y := by
        simp [z, solitaryFC_def, twCoordC_def, mul_re, sub_re]
      rw [h2, abs_of_pos (by positivity)] at h1
      exact h1
    dsimp only [H₂, C]
    rw [norm_div, norm_pow]
    have hnum : ‖-2 * I * (c₀ : ℂ) ^ 3‖ = 2 * c₀ ^ 3 := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg hc₀.le]
    rw [hnum]
    have hden_ge : ((1 + y) / M) ^ 3 ≤ ‖solitaryFC c₀ ξ₀ z t‖ ^ 3 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      rw [div_le_iff₀ hM_pos]
      calc 1 + y ≤ M * (1 + c₀ * y) := h_lin_bound y hy
        _ ≤ M * ‖solitaryFC c₀ ξ₀ z t‖ := mul_le_mul_of_nonneg_left hre hM_pos.le
        _ = ‖solitaryFC c₀ ξ₀ z t‖ * M := mul_comm _ _
    have h1y_ge : 1 ≤ (1 + y) ^ 2 := by nlinarith
    calc 2 * c₀ ^ 3 / ‖solitaryFC c₀ ξ₀ z t‖ ^ 3
        ≤ 2 * c₀ ^ 3 / ((1 + y) / M) ^ 3 :=
          div_le_div₀ (by positivity) le_rfl (by positivity) hden_ge
      _ = 2 * c₀ ^ 3 * M ^ 3 / ((1 + y) ^ 2 * (1 + y)) := by field_simp
      _ ≤ 2 * c₀ ^ 3 * M ^ 3 / (1 * (1 + y)) :=
          div_le_div₀ (by positivity) le_rfl (by positivity)
            (mul_le_mul_of_nonneg_right h1y_ge (by positivity))
      _ = 2 * c₀ ^ 3 * M ^ 3 / (1 + y) := by ring
  have hu_dt : ∀ x t : ℝ, HasDerivAt (fun τ ↦ hirotaWaveC (solitaryF c₀ ξ₀)
        (solitaryF' c₀ ξ₀) x τ)
      (I * deriv (fun y ↦ deriv (fun τ ↦ solitaryF' c₀ ξ₀ y τ) t / solitaryF' c₀ ξ₀ y t -
        deriv (fun τ ↦ solitaryF c₀ ξ₀ y τ) t / solitaryF c₀ ξ₀ y t) x) t := by
    intro x t
    have hEq_x : (fun y : ℝ ↦ deriv (fun τ ↦ solitaryF' c₀ ξ₀ y τ) t / solitaryF' c₀ ξ₀ y t -
        deriv (fun τ ↦ solitaryF c₀ ξ₀ y τ) t / solitaryF c₀ ξ₀ y t) =
        fun y : ℝ ↦ (-c₀ : ℂ) * (gC t (y : ℂ) - hC t (y : ℂ)) := by
      ext y
      rw [(hf't y t).deriv, (hft y t).deriv]
      dsimp only [gC, hC]
      simp only [solitaryF'_def, solitaryF_def]
      ring
    have hg_t : HasDerivAt (fun τ : ℝ ↦ gC τ (x : ℂ))
        (-((c₀ : ℂ) ^ 3) / (solitaryF'C c₀ ξ₀ (x : ℂ) t) ^ 2) t := by
      have hne : solitaryF'C c₀ ξ₀ (x : ℂ) t ≠ 0 :=
        solitaryF'C_ne_zero_of_im_ge (ξ₀ := ξ₀) hc₀ (by rw [ofReal_im]) t
      have hf'_τ : HasDerivAt (fun τ ↦ solitaryF'C c₀ ξ₀ (x : ℂ) τ) (I * (c₀ : ℂ) ^ 2) t := by
        simpa only [solitaryF'_def] using hf't x t
      convert (hasDerivAt_const t (-(I * (c₀ : ℂ)))).div hf'_τ hne using 1
      have hI : (I : ℂ) ^ 2 = -1 := I_sq
      field_simp [hne]
      rw [hI]
      ring
    have hh_t : HasDerivAt (fun τ : ℝ ↦ hC τ (x : ℂ))
        (-((c₀ : ℂ) ^ 3) / (solitaryFC c₀ ξ₀ (x : ℂ) t) ^ 2) t := by
      have hne : solitaryFC c₀ ξ₀ (x : ℂ) t ≠ 0 :=
        solitaryFC_ne_zero_of_im_le (ξ₀ := ξ₀) hc₀ (by rw [ofReal_im]) t
      have hf_τ : HasDerivAt (fun τ ↦ solitaryFC c₀ ξ₀ (x : ℂ) τ) (-I * (c₀ : ℂ) ^ 2) t := by
        simpa only [solitaryF_def] using hft x t
      convert (hasDerivAt_const t (I * (c₀ : ℂ))).div hf_τ hne using 1
      have hI : (I : ℂ) ^ 2 = -1 := I_sq
      field_simp [hne]
      rw [hI]
      ring
    have hu_tau : HasDerivAt (fun τ : ℝ ↦ hirotaWaveC (solitaryF c₀ ξ₀)
          (solitaryF' c₀ ξ₀) x τ)
        (I * (-((c₀ : ℂ) ^ 3) / (solitaryF'C c₀ ξ₀ (x : ℂ) t) ^ 2 -
          (-((c₀ : ℂ) ^ 3) / (solitaryFC c₀ ξ₀ (x : ℂ) t) ^ 2))) t := by
      have hfun : (fun τ : ℝ ↦ hirotaWaveC (solitaryF c₀ ξ₀) (solitaryF' c₀ ξ₀) x τ) =
          fun τ : ℝ ↦ I * (gC τ (x : ℂ) - hC τ (x : ℂ)) := by
        ext τ; rw [hirotaWaveC_def, ← congrFun (hg_fun τ) x, ← congrFun (hh_fun τ) x]
      rw [hfun]
      convert (hg_t.sub hh_t).const_mul I using 1
    rw [hEq_x]
    have hdx_sub : HasDerivAt (fun y : ℝ ↦ (-c₀ : ℂ) * (gC t (y : ℂ) - hC t (y : ℂ)))
        ((-c₀ : ℂ) * ((c₀ : ℂ) ^ 2 / (solitaryF'C c₀ ξ₀ (x : ℂ) t) ^ 2 -
          (c₀ : ℂ) ^ 2 / (solitaryFC c₀ ξ₀ (x : ℂ) t) ^ 2)) x :=
      ((hg1_deriv x t).sub (hh1_deriv x t)).const_mul (-c₀ : ℂ)
    rw [hdx_sub.deriv]
    convert hu_tau using 1
    ring
  refine isBOSolution_of_hirotaBilinear hBil
    (solitaryF_ne_zero hc₀) (solitaryF'_ne_zero hc₀)
    (fun x t ↦ by rw [hg_fun t]; exact (hg1_deriv x t).differentiableAt)
    (fun x t ↦ by rw [hh_fun t]; exact (hh1_deriv x t).differentiableAt)
    (fun x t ↦ by rw [hg_fun t]; exact (hg2_deriv x t).differentiableAt)
    (fun x t ↦ by rw [hh_fun t]; exact (hh2_deriv x t).differentiableAt)
    (fun x t ↦ ?_) (fun x t ↦ ?_) hu_dt G₂ H₂ (fun _ ↦ C)
    (fun x t ↦ ?_) (fun x t ↦ ?_)
    hG₂_holo hH₂_holo (fun _ ↦ hC_nonneg) hG₂_decay hH₂_decay
    (fun x t ↦ by rw [solitaryWave_eq_hirotaWave hc₀ x t, ofReal_im])
  · rw [hg_fun t]
    have hfun : deriv (deriv (fun y : ℝ ↦ gC t (y : ℂ))) = fun y : ℝ ↦ G₂ t (y : ℂ) :=
      funext fun y ↦ (hg2_deriv y t).deriv
    rw [hfun]
    exact (hG₂_holo t (x : ℂ) (by simp)).hasDerivAt.comp_ofReal.differentiableAt
  · rw [hh_fun t]
    have hfun : deriv (deriv (fun y : ℝ ↦ hC t (y : ℂ))) = fun y : ℝ ↦ H₂ t (y : ℂ) :=
      funext fun y ↦ (hh2_deriv y t).deriv
    rw [hfun]
    exact (hH₂_holo t (x : ℂ) (by simp)).hasDerivAt.comp_ofReal.differentiableAt
  · rw [hg_fun t, (hg2_deriv x t).deriv]
  · rw [hh_fun t, (hh2_deriv x t).deriv]

/-- **Solitary-Wave Degeneration Limit**:
For fixed $c_0 > 0$, setting $k(\phi) = c_0 \tanh \phi$ and shifting the traveling-wave phase
$\xi \mapsto \xi + \pi k(\phi)^{-1}$, the traveling periodic wave converges pointwise
to the rational solitary wave $\frac{2 c_0}{1 + c_0^2 \xi^2}$ as $\phi \to 0^+$. -/
theorem periodicWave_tendsto_solitaryWave {c₀ ξ₀ : ℝ} (hc₀ : 0 < c₀) (x t : ℝ) :
    Tendsto
      (fun φ : ℝ ↦
        periodicWave (c₀ * Real.tanh φ) φ (ξ₀ - Real.pi / (c₀ * Real.tanh φ)) x t)
      (𝓝[>] 0) (𝓝 (solitaryWave c₀ ξ₀ x t)) := by
  let ξ : ℝ := twCoord c₀ ξ₀ x t
  have h_eq : ∀ᶠ φ : ℝ in 𝓝[>] 0,
      periodicWave (c₀ * Real.tanh φ) φ (ξ₀ - Real.pi / (c₀ * Real.tanh φ)) x t =
        (c₀ * ((Real.sinh φ / φ) ^ 2 / Real.cosh φ)) /
          ((Real.cosh φ - 1) / φ ^ 2 + (1 - Real.cos (c₀ * ξ * Real.tanh φ)) / φ ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
    have hth_pos : 0 < Real.tanh φ := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr hφ) (Real.cosh_pos φ)
    have hk_pos : 0 < c₀ * Real.tanh φ := mul_pos hc₀ hth_pos
    have hc0_eq : c0 (c₀ * Real.tanh φ) φ = c₀ := c0_tanh_eq hφ
    rw [periodicWave_def, hc0_eq]
    have hcoord : (c₀ * Real.tanh φ) *
        twCoord c₀ (ξ₀ - Real.pi / (c₀ * Real.tanh φ)) x t =
        c₀ * ξ * Real.tanh φ + Real.pi := by
      dsimp only [ξ]
      rw [twCoord_def, twCoord_def]
      have hmul : (c₀ * Real.tanh φ) * (Real.pi / (c₀ * Real.tanh φ)) = Real.pi :=
        mul_div_cancel₀ _ hk_pos.ne'
      calc (c₀ * Real.tanh φ) * (x - c₀ * t - (ξ₀ - Real.pi / (c₀ * Real.tanh φ)))
          = c₀ * (x - c₀ * t - ξ₀) * Real.tanh φ +
              (c₀ * Real.tanh φ) * (Real.pi / (c₀ * Real.tanh φ)) := by ring
        _ = c₀ * (x - c₀ * t - ξ₀) * Real.tanh φ + Real.pi := by rw [hmul]
    rw [hcoord, Real.cos_add_pi, Real.tanh_eq_sinh_div_cosh]
    have hφ_ne : φ ≠ 0 := hφ.ne'
    have hch_ne : Real.cosh φ ≠ 0 := (Real.cosh_pos φ).ne'
    have hden_ne : -Real.cos (c₀ * ξ * (Real.sinh φ / Real.cosh φ)) + Real.cosh φ ≠ 0 := by
      have h1 := cos_add_cosh_pos hφ (c₀ * ξ * (Real.sinh φ / Real.cosh φ) + Real.pi)
      rw [Real.cos_add_pi] at h1
      exact h1.ne'
    field_simp [hφ_ne, hch_ne, hden_ne]
    ring
  rw [tendsto_congr' h_eq]
  have hsinh_lim : Tendsto (fun φ : ℝ ↦ Real.sinh φ / φ) (𝓝[>] 0) (𝓝 1) := by
    have hd : HasDerivAt Real.sinh (Real.cosh 0) 0 := Real.hasDerivAt_sinh 0
    rw [Real.cosh_zero] at hd
    have hlim : Tendsto (fun φ : ℝ ↦ Real.sinh φ / φ) (𝓝[≠] 0) (𝓝 1) := by
      simpa [slope_def_field, div_eq_inv_mul] using hd.tendsto_slope_zero
    exact hlim.mono_left (nhdsWithin_mono 0 fun y (hy : 0 < y) ↦ hy.ne')
  have hcosh_lim : Tendsto Real.cosh (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto Real.cosh (𝓝 0) (𝓝 (Real.cosh 0)) :=
      Real.continuous_cosh.continuousAt.tendsto
    rw [Real.cosh_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hcosh_sub_lim : Tendsto (fun φ : ℝ ↦ (Real.cosh φ - 1) / φ ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hrew : (fun φ : ℝ ↦ (Real.cosh φ - 1) / φ ^ 2) =
        fun φ : ℝ ↦ (1 / 2 : ℝ) * (Real.sinh (φ / 2) / (φ / 2)) ^ 2 := by
      ext φ
      have hch : Real.cosh φ = 2 * Real.sinh (φ / 2) ^ 2 + 1 := by
        have h1 := Real.cosh_two_mul (φ / 2)
        have h2 : 2 * (φ / 2) = φ := by ring
        rw [h2] at h1
        have h3 := Real.cosh_sq_sub_sinh_sq (φ / 2)
        linarith
      rw [hch]
      field_simp
      ring
    rw [hrew]
    have hhalf : Tendsto (fun φ : ℝ ↦ φ / 2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Tendsto (fun φ : ℝ ↦ φ / 2) (𝓝 0) (𝓝 (0 / 2)) :=
          tendsto_id.div_const 2
        simpa using h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
        exact half_pos hφ
    have h1 := (hsinh_lim.comp hhalf).pow 2
    simpa using tendsto_const_nhds.mul h1
  have htanh_lim : Tendsto (fun φ : ℝ ↦ Real.tanh φ / φ) (𝓝[>] 0) (𝓝 1) := by
    have hrew : (fun φ : ℝ ↦ Real.tanh φ / φ) =
        fun φ : ℝ ↦ (Real.sinh φ / φ) / Real.cosh φ := by
      ext φ; rw [Real.tanh_eq_sinh_div_cosh]; ring
    rw [hrew]
    have hdiv := hsinh_lim.div hcosh_lim one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  have hcos_sub_lim :
      Tendsto (fun φ : ℝ ↦ (1 - Real.cos (c₀ * ξ * Real.tanh φ)) / φ ^ 2)
        (𝓝[>] 0) (𝓝 (1 / 2 * c₀ ^ 2 * ξ ^ 2)) := by
    rcases eq_or_ne ξ 0 with hξ | hξ
    · simp [hξ]
    · have hsin_slope : Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[≠] 0) (𝓝 1) := by
        have hd : HasDerivAt Real.sin (Real.cos 0) 0 := Real.hasDerivAt_sin 0
        rw [Real.cos_zero] at hd
        simpa [slope_def_field, div_eq_inv_mul] using hd.tendsto_slope_zero
      have harg_zero : Tendsto (fun φ : ℝ ↦ c₀ * ξ * Real.tanh φ / 2) (𝓝[>] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hcont : Continuous (fun φ : ℝ ↦ c₀ * ξ * Real.tanh φ / 2) := by
            simp only [Real.tanh_eq_sinh_div_cosh]
            exact ((continuous_const.mul (Real.continuous_sinh.div Real.continuous_cosh
              fun y ↦ (Real.cosh_pos y).ne')).div_const 2)
          have h0 := (hcont.continuousAt (x := 0)).tendsto.mono_left
            (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
          simpa using h0
        · filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
          have hth_ne : Real.tanh φ ≠ 0 := by
            rw [Real.tanh_eq_sinh_div_cosh]
            exact div_ne_zero (Real.sinh_pos_iff.mpr hφ).ne' (Real.cosh_pos φ).ne'
          simp [hc₀.ne', hξ, hth_ne]
      have hsin_comp : Tendsto (fun φ : ℝ ↦ Real.sin (c₀ * ξ * Real.tanh φ / 2) /
          (c₀ * ξ * Real.tanh φ / 2)) (𝓝[>] 0) (𝓝 1) :=
        hsin_slope.comp harg_zero
      have hrew : (fun φ : ℝ ↦ (1 - Real.cos (c₀ * ξ * Real.tanh φ)) / φ ^ 2) =
          fun φ : ℝ ↦ (1 / 2 * c₀ ^ 2 * ξ ^ 2) *
            (Real.sin (c₀ * ξ * Real.tanh φ / 2) / (c₀ * ξ * Real.tanh φ / 2)) ^ 2 *
            (Real.tanh φ / φ) ^ 2 := by
        ext φ
        rcases eq_or_ne φ 0 with rfl | hφ
        · simp
        · have hcos2 : 1 - Real.cos (c₀ * ξ * Real.tanh φ) =
              2 * Real.sin (c₀ * ξ * Real.tanh φ / 2) ^ 2 := by
            have h1 := Real.cos_two_mul (c₀ * ξ * Real.tanh φ / 2)
            have h2 : 2 * (c₀ * ξ * Real.tanh φ / 2) = c₀ * ξ * Real.tanh φ := by ring
            rw [h2] at h1
            have h3 := Real.sin_sq_add_cos_sq (c₀ * ξ * Real.tanh φ / 2)
            linarith
          rw [hcos2]
          have hth_ne : Real.tanh φ ≠ 0 := by
            intro hth0
            have : Real.sinh φ = 0 := by
              have := Real.tanh_eq_sinh_div_cosh φ
              rw [hth0] at this
              exact (div_eq_zero_iff.mp this.symm).resolve_right (Real.cosh_pos φ).ne'
            simp only [Real.sinh_eq_zero] at this
            exact hφ this
          have hc₀_ne : c₀ ≠ 0 := hc₀.ne'
          field_simp [hc₀_ne, hξ, hth_ne]
      rw [hrew]
      have hlim := ((tendsto_const_nhds (x := (1 / 2 * c₀ ^ 2 * ξ ^ 2 : ℝ))).mul
        (hsin_comp.pow 2)).mul (htanh_lim.pow 2)
      simpa using hlim
  have hnum : Tendsto (fun φ : ℝ ↦ c₀ * ((Real.sinh φ / φ) ^ 2 / Real.cosh φ))
      (𝓝[>] 0) (𝓝 c₀) := by
    have h1 := (tendsto_const_nhds (x := c₀)).mul ((hsinh_lim.pow 2).div hcosh_lim one_ne_zero)
    simpa [Pi.div_apply] using h1
  have hden : Tendsto (fun φ : ℝ ↦ (Real.cosh φ - 1) / φ ^ 2 +
      (1 - Real.cos (c₀ * ξ * Real.tanh φ)) / φ ^ 2)
      (𝓝[>] 0) (𝓝 (1 / 2 + 1 / 2 * c₀ ^ 2 * ξ ^ 2)) :=
    hcosh_sub_lim.add hcos_sub_lim
  have hden_ne : (1 / 2 + 1 / 2 * c₀ ^ 2 * ξ ^ 2 : ℝ) ≠ 0 := by positivity
  have hquot := hnum.div hden hden_ne
  convert hquot using 2
  rw [solitaryWave_def]
  dsimp only [ξ]
  field_simp [hden_ne]

end Papers.arxiv_2312_10268

end
