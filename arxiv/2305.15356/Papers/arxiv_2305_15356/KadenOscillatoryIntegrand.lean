module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Bieganowski, Tomasz Cieślak, Jakub
   Siemianowski, "Time-zero limits of Kaden's spirals and 2D Euler", arXiv:2305.15356,
   https://arxiv.org/abs/2305.15356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15356.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Normal Vector and Oscillatory Integrand for Kaden's Spirals at $\mu = 2/3$

Foundational geometry and algebraic reduction for Proposition 4.3
(`\eqref{velmatch}`–`\eqref{calka}`) of Bieganowski–Cieślak–Siemianowski (`arXiv:2305.15356`) at the
critical exponent $\mu = 2/3$:

* Spiral parametrization $Z(\Gamma, 1) = \Gamma^2 e^{\frac{i}{2\pi}\Gamma^{-3}}$ at $\mu = 2/3$
  (`kadenSpiralParam_two_thirds`), its $\Gamma$-derivative
  (`hasDerivAt_kadenSpiralParam_two_thirds`), and the normal vector
  $n = i \frac{d}{d\Gamma} Z(\Gamma, 1)$ (`kadenTwoThirdsNormal`,
  `kadenTwoThirdsNormal_eq_I_mul_deriv`).
* Exact self-similar normal projection
  $n \cdot \bigl(\frac{2}{3} Z(\Gamma, 1)\bigr) = \frac{1}{\pi}$
  (`kaden_normal_dot_two_thirds_mul_self`).
* Principal-value normal profile velocity `kadenNormalVelocityPV` (`\eqref{nw}`), denominator and
  numerator trigonometric reductions (`kaden_two_thirds_norm_sq_eq`,
  `kaden_two_thirds_normal_num_eq`), and equivalence `kaden_normal_dot_kadenProfilePV` with
  `kadenOscillatoryPVIntegral` (`\eqref{calka}`).

## Source correspondence

* Section 4, Proposition 4.3 (`\eqref{velmatch}`–`\eqref{calka}`):
  `kadenTwoThirdsNormal`, `kadenSpiralParam_two_thirds`,
  `hasDerivAt_kadenSpiralParam_two_thirds`, `kadenTwoThirdsNormal_eq_I_mul_deriv`,
  `kaden_normal_dot_two_thirds_mul_self`, `kadenNormalVelocityIntegrand`,
  `kadenOscillatoryIntegrand`, `kadenNormalVelocityPV`, `kadenOscillatoryPVIntegral`,
  `kaden_two_thirds_norm_sq_eq`, `kaden_two_thirds_normal_num_eq`,
  `kadenNormalVelocityIntegrand_eq_kadenOscillatoryIntegrand`, `kaden_normal_dot_kadenProfilePV`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_15356

open Complex
open scoped Real

/-! ### Normal vector and spiral parametrization at $\mu = 2/3$ -/

/-- Normal vector $n = i \frac{d}{d\Gamma} Z(\Gamma, 1)$ along Kaden's unit-time spiral
$\Sigma_1$ at the critical exponent $\mu = 2/3$. -/
def kadenTwoThirdsNormal (Γ : ℝ) : ℂ :=
  Complex.I * (2 * (Γ : ℂ) - 3 * Complex.I / (2 * Real.pi) * ((Γ ^ (-2 : ℝ) : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((1 / (2 * Real.pi)) * Γ ^ (-3 : ℝ) : ℝ))

theorem kadenTwoThirdsNormal_def (Γ : ℝ) :
    kadenTwoThirdsNormal Γ =
      Complex.I * (2 * (Γ : ℂ) - 3 * Complex.I / (2 * Real.pi) * ((Γ ^ (-2 : ℝ) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((1 / (2 * Real.pi)) * Γ ^ (-3 : ℝ) : ℝ)) := by rfl

/-- Explicit formula $Z(\Gamma, 1) = \Gamma^2 e^{\frac{i}{2\pi}\Gamma^{-3}}$ for Kaden's
unit-time spiral parametrization at $\mu = 2/3$. -/
theorem kadenSpiralParam_two_thirds (Γ : ℝ) :
    kadenSpiralParam (2 / 3) Γ 1 =
      ((Γ ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((1 / (2 * Real.pi)) * Γ ^ (-3 : ℝ) : ℝ)) := by
  have hrad : kadenRadius (2 / 3) Γ = Γ ^ 2 := by
    rw [kadenRadius_def, show ((2 : ℝ) / 3) / (2 * (2 / 3) - 1) = 2 by norm_num, Real.rpow_two]
  have hang : kadenAngle (2 / 3) Γ 1 = (1 / (2 * Real.pi)) * Γ ^ (-3 : ℝ) := by
    rw [kadenAngle_def, show (1 : ℝ) / (1 - 2 * (2 / 3)) = -3 by norm_num]
  rw [kadenSpiralParam_def, hrad, hang, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_one]

/-- Derivative $\frac{d}{d\Gamma} Z(\Gamma, 1) =
\bigl(2\Gamma - \frac{3i}{2\pi}\Gamma^{-2}\bigr) e^{\frac{i}{2\pi}\Gamma^{-3}}$ along Kaden's
unit-time spiral at $\mu = 2/3$ for $\Gamma > 0$. -/
theorem hasDerivAt_kadenSpiralParam_two_thirds {Γ : ℝ} (hΓ : 0 < Γ) :
    HasDerivAt (fun x : ℝ ↦ kadenSpiralParam (2 / 3) x 1)
      ((2 * (Γ : ℂ) - 3 * Complex.I / (2 * Real.pi) * ((Γ ^ (-2 : ℝ) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((1 / (2 * Real.pi)) * Γ ^ (-3 : ℝ) : ℝ))) Γ := by
  have heq : (fun x : ℝ ↦ kadenSpiralParam (2 / 3) x 1) =
      fun x : ℝ ↦
        ((x ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((1 / (2 * Real.pi)) * x ^ (-3 : ℝ) : ℝ)) := by
    ext x; exact kadenSpiralParam_two_thirds x
  rw [heq]
  have h1 : HasDerivAt (fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ)) ((2 * Γ : ℝ) : ℂ) Γ :=
    (by simpa using hasDerivAt_pow 2 Γ : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * Γ) Γ).ofReal_comp
  have hang : HasDerivAt (fun x : ℝ ↦ (1 / (2 * Real.pi)) * x ^ (-3 : ℝ))
      ((1 / (2 * Real.pi)) * ((-3 : ℝ) * Γ ^ (-4 : ℝ))) Γ := by
    rw [show (-4 : ℝ) = (-3 : ℝ) - 1 by norm_num]
    exact (Real.hasDerivAt_rpow_const (Or.inl hΓ.ne')).const_mul (1 / (2 * Real.pi))
  have hexp :
      HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * ((1 / (2 * Real.pi)) * x ^ (-3 : ℝ) : ℝ)))
        (Complex.exp (Complex.I * ((1 / (2 * Real.pi)) * Γ ^ (-3 : ℝ) : ℝ)) *
          (Complex.I * (((1 / (2 * Real.pi)) * ((-3 : ℝ) * Γ ^ (-4 : ℝ)) : ℝ) : ℂ))) Γ :=
    (hang.ofReal_comp.const_mul Complex.I).cexp
  refine (h1.mul hexp).congr_deriv ?_
  have hΓ_powC : ((Γ : ℂ) ^ 2) * ((Γ ^ (-4 : ℝ) : ℝ) : ℂ) = ((Γ ^ (-2 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.rpow_two Γ, ← Real.rpow_add hΓ,
      show (2 : ℝ) + -4 = -2 by norm_num]
  calc
    ((2 * Γ : ℝ) : ℂ) * Complex.exp (Complex.I * ((1 / (2 * Real.pi)) * Γ ^ (-3 : ℝ) : ℝ)) +
        ((Γ ^ 2 : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((1 / (2 * Real.pi)) * Γ ^ (-3 : ℝ) : ℝ)) *
            (Complex.I * (((1 / (2 * Real.pi)) * ((-3 : ℝ) * Γ ^ (-4 : ℝ)) : ℝ) : ℂ))) =
        (2 * (Γ : ℂ) -
            3 * Complex.I / (2 * Real.pi) * (((Γ : ℂ) ^ 2) * ((Γ ^ (-4 : ℝ) : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((1 / (2 * Real.pi)) * Γ ^ (-3 : ℝ) : ℝ)) := by
      push_cast; ring
    _ = _ := by rw [hΓ_powC]

/-- Geometric characterization $n = i \frac{d}{d\Gamma} Z(\Gamma, 1)$ of `kadenTwoThirdsNormal`
for $\Gamma > 0$. -/
theorem kadenTwoThirdsNormal_eq_I_mul_deriv {Γ : ℝ} (hΓ : 0 < Γ) :
    kadenTwoThirdsNormal Γ =
      Complex.I * deriv (fun x : ℝ ↦ kadenSpiralParam (2 / 3) x 1) Γ := by
  rw [(hasDerivAt_kadenSpiralParam_two_thirds hΓ).deriv, kadenTwoThirdsNormal_def, mul_assoc]

/-- Exact self-similar projection $n \cdot \bigl(\frac{2}{3} Z(\Gamma, 1)\bigr) = \frac{1}{\pi}$
along Kaden's spiral at $\mu = 2/3$ for $\Gamma > 0$. -/
theorem kaden_normal_dot_two_thirds_mul_self {Γ : ℝ} (hΓ : 0 < Γ) :
    (kadenTwoThirdsNormal Γ * star ((2 / 3 : ℂ) * kadenSpiralParam (2 / 3) Γ 1)).re =
      1 / Real.pi := by
  rw [kadenTwoThirdsNormal_def, kadenSpiralParam_two_thirds Γ]
  have hstar :
      star ((2 / 3 : ℂ) * (((Γ ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((1 / (2 * Real.pi)) * Γ ^ (-3 : ℝ) : ℝ)))) =
        (2 / 3 : ℂ) * ((Γ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((1 / (2 * Real.pi)) * Γ ^ (-3 : ℝ) : ℝ)) := by
    simp only [star_mul, Complex.star_def, ← Complex.exp_conj, map_div₀, map_ofNat,
      Complex.conj_ofReal, map_mul, Complex.conj_I, neg_mul]; ring
  have hexp_cancel :
      Complex.exp (Complex.I * ((1 / (2 * Real.pi)) * Γ ^ (-3 : ℝ) : ℝ)) *
          Complex.exp (-Complex.I * ((1 / (2 * Real.pi)) * Γ ^ (-3 : ℝ) : ℝ)) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have hpow_cancel : ((Γ ^ (-2 : ℝ) : ℝ) : ℂ) * ((Γ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_two Γ, ← Real.rpow_add hΓ, neg_add_cancel,
      Real.rpow_zero, Complex.ofReal_one]
  rw [hstar]
  have hprod :
      Complex.I * (2 * (Γ : ℂ) - 3 * Complex.I / (2 * Real.pi) * ((Γ ^ (-2 : ℝ) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((1 / (2 * Real.pi)) * Γ ^ (-3 : ℝ) : ℝ)) *
          ((2 / 3 : ℂ) * ((Γ ^ 2 : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((1 / (2 * Real.pi)) * Γ ^ (-3 : ℝ) : ℝ))) =
        (2 / 3 : ℂ) * (2 * Complex.I * (Γ : ℂ) * ((Γ ^ 2 : ℝ) : ℂ) +
          ((3 / (2 * Real.pi) : ℝ) : ℂ)) := by
    calc
      _ = (2 / 3 : ℂ) *
            (2 * Complex.I * (Γ : ℂ) * ((Γ ^ 2 : ℝ) : ℂ) -
              (3 * (Complex.I * Complex.I) / (2 * Real.pi)) *
                (((Γ ^ (-2 : ℝ) : ℝ) : ℂ) * ((Γ ^ 2 : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((1 / (2 * Real.pi)) * Γ ^ (-3 : ℝ) : ℝ)) *
              Complex.exp (-Complex.I * ((1 / (2 * Real.pi)) * Γ ^ (-3 : ℝ) : ℝ))) := by ring
      _ = _ := by rw [hexp_cancel, mul_one, hpow_cancel, Complex.I_mul_I]; push_cast; ring
  rw [hprod]
  simp only [Complex.mul_re, Complex.div_ofNat, Complex.re_ofNat, Complex.im_ofNat,
    Complex.add_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  field_simp [Real.pi_ne_zero]; ring

/-! ### Principal-value normal velocity and oscillatory integral (`\eqref{nw}`, `\eqref{calka}`) -/

/-- Integrand of the normal Biot–Savart principal-value integral along $\Sigma_1$ at
$\mu = 2/3$. -/
def kadenNormalVelocityIntegrand (Γ t : ℝ) : ℝ :=
  -(Complex.I * kadenTwoThirdsNormal Γ *
    (star (kadenSpiralParam (2 / 3) Γ 1) -
      (t : ℂ) ^ 2 *
        Complex.exp (-Complex.I * ((1 / (2 * Real.pi)) * t ^ (-3 : ℝ) : ℝ)))).re /
    ‖kadenSpiralParam (2 / 3) Γ 1 -
      (t : ℂ) ^ 2 *
        Complex.exp (Complex.I * ((1 / (2 * Real.pi)) * t ^ (-3 : ℝ) : ℝ))‖ ^ 2

theorem kadenNormalVelocityIntegrand_def (Γ t : ℝ) :
    kadenNormalVelocityIntegrand Γ t =
      -(Complex.I * kadenTwoThirdsNormal Γ *
        (star (kadenSpiralParam (2 / 3) Γ 1) -
          (t : ℂ) ^ 2 *
            Complex.exp (-Complex.I * ((1 / (2 * Real.pi)) * t ^ (-3 : ℝ) : ℝ)))).re /
        ‖kadenSpiralParam (2 / 3) Γ 1 -
          (t : ℂ) ^ 2 *
            Complex.exp (Complex.I * ((1 / (2 * Real.pi)) * t ^ (-3 : ℝ) : ℝ))‖ ^ 2 := by rfl

/-- Integrand of the oscillatory principal-value normal matching integral at $\mu = 2/3$. -/
def kadenOscillatoryIntegrand (Γ t : ℝ) : ℝ :=
  let θ := (1 / (2 * Real.pi)) * (t ^ (-3 : ℝ) - Γ ^ (-3 : ℝ))
  (2 * Γ ^ 3 - 2 * Γ * t ^ 2 * Real.cos θ +
      (3 / (2 * Real.pi)) * Γ ^ (-2 : ℝ) * t ^ 2 * Real.sin θ) /
    (Γ ^ 4 + t ^ 4 - 2 * Γ ^ 2 * t ^ 2 * Real.cos θ)

theorem kadenOscillatoryIntegrand_def (Γ t : ℝ) :
    kadenOscillatoryIntegrand Γ t =
      let θ := (1 / (2 * Real.pi)) * (t ^ (-3 : ℝ) - Γ ^ (-3 : ℝ))
      (2 * Γ ^ 3 - 2 * Γ * t ^ 2 * Real.cos θ +
          (3 / (2 * Real.pi)) * Γ ^ (-2 : ℝ) * t ^ 2 * Real.sin θ) /
        (Γ ^ 4 + t ^ 4 - 2 * Γ ^ 2 * t ^ 2 * Real.cos θ) := by rfl

/-- Principal-value normal component $n \cdot w|_{\Sigma_1}$ of Kaden's unit-time spiral profile
velocity field at $\mu = 2/3$. -/
def kadenNormalVelocityPV (Γ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * cauchyPVPos (kadenNormalVelocityIntegrand Γ) Γ

theorem kadenNormalVelocityPV_def (Γ : ℝ) :
    kadenNormalVelocityPV Γ =
      (1 / (2 * Real.pi)) * cauchyPVPos (kadenNormalVelocityIntegrand Γ) Γ := by rfl

/-- Oscillatory Cauchy principal value integral appearing in the $\mu = 2/3$ normal velocity
matching condition. -/
def kadenOscillatoryPVIntegral (Γ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * cauchyPVPos (kadenOscillatoryIntegrand Γ) Γ

theorem kadenOscillatoryPVIntegral_def (Γ : ℝ) :
    kadenOscillatoryPVIntegral Γ =
      (1 / (2 * Real.pi)) * cauchyPVPos (kadenOscillatoryIntegrand Γ) Γ := by rfl

/-- Denominator identity for $\bigl|Z(\Gamma, 1) - t^2 e^{\frac{i}{2\pi} t^{-3}}\bigr|^2$. -/
theorem kaden_two_thirds_norm_sq_eq (Γ t : ℝ) :
    ‖kadenSpiralParam (2 / 3) Γ 1 -
        (t : ℂ) ^ 2 * Complex.exp (Complex.I * ((1 / (2 * Real.pi)) * t ^ (-3 : ℝ) : ℝ))‖ ^ 2 =
      Γ ^ 4 + t ^ 4 -
        2 * Γ ^ 2 * t ^ 2 * Real.cos ((1 / (2 * Real.pi)) * (t ^ (-3 : ℝ) - Γ ^ (-3 : ℝ))) := by
  let θΓ : ℝ := (1 / (2 * Real.pi)) * Γ ^ (-3 : ℝ)
  let θt : ℝ := (1 / (2 * Real.pi)) * t ^ (-3 : ℝ)
  let z : ℂ := ((Γ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * θΓ)
  let w : ℂ := (t : ℂ) ^ 2 * Complex.exp (Complex.I * θt)
  rw [kadenSpiralParam_two_thirds Γ]
  change ‖z - w‖ ^ 2 = _
  rw [Complex.sq_norm, Complex.normSq_sub]
  have hnz : Complex.normSq z = Γ ^ 4 := by
    rw [← Complex.sq_norm]; dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg Γ),
      Complex.norm_exp_I_mul_ofReal, mul_one]; ring
  have hnw : Complex.normSq w = t ^ 4 := by
    rw [← Complex.sq_norm]; dsimp only [w]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Complex.norm_exp_I_mul_ofReal, mul_one]; ring
  have hzw : (z * star w).re = Γ ^ 2 * t ^ 2 * Real.cos (θt - θΓ) := by
    have hstar_w : star w = (t : ℂ) ^ 2 * Complex.exp (-Complex.I * θt) := by
      simp only [w, star_mul, star_pow, Complex.star_def, ← Complex.exp_conj,
        Complex.conj_ofReal, map_mul, Complex.conj_I, neg_mul]; ring
    have hprod : z * star w =
        ((Γ ^ 2 * t ^ 2 : ℝ) : ℂ) * Complex.exp (((θΓ - θt : ℝ) : ℂ) * Complex.I) := by
      dsimp only [z]; rw [hstar_w]
      calc
        _ = ((Γ ^ 2 * t ^ 2 : ℝ) : ℂ) *
              (Complex.exp (Complex.I * θΓ) * Complex.exp (-Complex.I * θt)) := by push_cast; ring
        _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring
    rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re, ← Real.cos_neg, neg_sub]
  have hstar_eq : (z * starRingEnd ℂ w).re = (z * star w).re := rfl
  rw [hnz, hnw, hstar_eq, hzw,
    show θt - θΓ = (1 / (2 * Real.pi)) * (t ^ (-3 : ℝ) - Γ ^ (-3 : ℝ)) by
      dsimp only [θt, θΓ]; ring]
  ring

/-- Numerator identity for
$\Re\bigl(i n (\overline{Z(\Gamma, 1)} - t^2 e^{-\frac{i}{2\pi} t^{-3}})\bigr)$
for $\Gamma > 0$. -/
theorem kaden_two_thirds_normal_num_eq {Γ : ℝ} (hΓ : 0 < Γ) (t : ℝ) :
    (Complex.I * kadenTwoThirdsNormal Γ *
        (star (kadenSpiralParam (2 / 3) Γ 1) -
          (t : ℂ) ^ 2 *
            Complex.exp (-Complex.I * ((1 / (2 * Real.pi)) * t ^ (-3 : ℝ) : ℝ)))).re =
      -2 * Γ ^ 3 +
        2 * Γ * t ^ 2 * Real.cos ((1 / (2 * Real.pi)) * (t ^ (-3 : ℝ) - Γ ^ (-3 : ℝ))) -
        (3 / (2 * Real.pi)) * Γ ^ (-2 : ℝ) * t ^ 2 *
          Real.sin ((1 / (2 * Real.pi)) * (t ^ (-3 : ℝ) - Γ ^ (-3 : ℝ))) := by
  let θΓ : ℝ := (1 / (2 * Real.pi)) * Γ ^ (-3 : ℝ)
  let θt : ℝ := (1 / (2 * Real.pi)) * t ^ (-3 : ℝ)
  let φ : ℝ := θt - θΓ
  rw [kadenTwoThirdsNormal_def, kadenSpiralParam_two_thirds Γ]
  have hstar_z :
      star (((Γ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * θΓ)) =
        ((Γ ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * θΓ) := by
    simp only [star_mul, Complex.star_def, ← Complex.exp_conj, Complex.conj_ofReal, map_mul,
      Complex.conj_I, neg_mul]; ring
  have hexp_cancel : Complex.exp (Complex.I * θΓ) * Complex.exp (-Complex.I * θΓ) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have hpow_cancel : ((Γ ^ (-2 : ℝ) : ℝ) : ℂ) * ((Γ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_two Γ, ← Real.rpow_add hΓ, neg_add_cancel,
      Real.rpow_zero, Complex.ofReal_one]
  have hexp_rel : Complex.exp (-Complex.I * θt) =
      Complex.exp (-Complex.I * θΓ) * Complex.exp (-Complex.I * (φ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; dsimp only [φ]; push_cast; ring
  have hprod :
      Complex.I *
          (Complex.I * (2 * (Γ : ℂ) - 3 * Complex.I / (2 * Real.pi) * ((Γ ^ (-2 : ℝ) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * θΓ)) *
          (star (((Γ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * θΓ)) -
            (t : ℂ) ^ 2 * Complex.exp (-Complex.I * θt)) =
        ((-2 * Γ ^ 3 : ℝ) : ℂ) + ((3 / (2 * Real.pi) : ℝ) : ℂ) * Complex.I +
          ((2 * Γ * t ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) -
          ((3 / (2 * Real.pi)) * Γ ^ (-2 : ℝ) * t ^ 2 : ℝ) *
            (Complex.I * Complex.exp (-Complex.I * (φ : ℂ))) := by
    rw [hstar_z, hexp_rel]
    have hstep1 :
        Complex.I *
            (Complex.I * (2 * (Γ : ℂ) - 3 * Complex.I / (2 * Real.pi) * ((Γ ^ (-2 : ℝ) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * θΓ)) *
            (((Γ ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * θΓ) -
              (t : ℂ) ^ 2 * (Complex.exp (-Complex.I * θΓ) * Complex.exp (-Complex.I * (φ : ℂ)))) =
          (-2 * (Γ : ℂ) + 3 * Complex.I / (2 * Real.pi) * ((Γ ^ (-2 : ℝ) : ℝ) : ℂ)) *
            (((Γ ^ 2 : ℝ) : ℂ) - (t : ℂ) ^ 2 * Complex.exp (-Complex.I * (φ : ℂ))) *
            (Complex.exp (Complex.I * θΓ) * Complex.exp (-Complex.I * θΓ)) := by
      calc
        _ = (Complex.I * Complex.I) *
              (2 * (Γ : ℂ) - 3 * Complex.I / (2 * Real.pi) * ((Γ ^ (-2 : ℝ) : ℝ) : ℂ)) *
              (((Γ ^ 2 : ℝ) : ℂ) - (t : ℂ) ^ 2 * Complex.exp (-Complex.I * (φ : ℂ))) *
              (Complex.exp (Complex.I * θΓ) * Complex.exp (-Complex.I * θΓ)) := by ring
        _ = _ := by rw [Complex.I_mul_I]; ring
    rw [hstep1, hexp_cancel, mul_one]
    have hstep2 :
        (-2 * (Γ : ℂ) + 3 * Complex.I / (2 * Real.pi) * ((Γ ^ (-2 : ℝ) : ℝ) : ℂ)) *
            (((Γ ^ 2 : ℝ) : ℂ) - (t : ℂ) ^ 2 * Complex.exp (-Complex.I * (φ : ℂ))) =
          ((-2 * (Γ * Γ ^ 2) : ℝ) : ℂ) +
            ((3 / (2 * Real.pi) : ℝ) : ℂ) * Complex.I *
              (((Γ ^ (-2 : ℝ) : ℝ) : ℂ) * ((Γ ^ 2 : ℝ) : ℂ)) +
            ((2 * Γ * t ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) -
            ((3 / (2 * Real.pi)) * Γ ^ (-2 : ℝ) * t ^ 2 : ℝ) *
              (Complex.I * Complex.exp (-Complex.I * (φ : ℂ))) := by push_cast; ring
    rw [hstep2, hpow_cancel, mul_one]; congr 3; push_cast; ring
  have hre_exp_neg : (Complex.exp (-Complex.I * (φ : ℂ))).re = Real.cos φ := by
    rw [show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hre_I_exp_neg : (Complex.I * Complex.exp (-Complex.I * (φ : ℂ))).re = Real.sin φ := by
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_neg]
  rw [hprod]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero,
    hre_exp_neg, hre_I_exp_neg]
  rw [show φ = (1 / (2 * Real.pi)) * (t ^ (-3 : ℝ) - Γ ^ (-3 : ℝ)) by dsimp only [φ, θt, θΓ]; ring]
  ring

/-- Pointwise equality between `kadenNormalVelocityIntegrand Γ` and `kadenOscillatoryIntegrand Γ`
for $\Gamma > 0$. -/
theorem kadenNormalVelocityIntegrand_eq_kadenOscillatoryIntegrand {Γ : ℝ} (hΓ : 0 < Γ) (t : ℝ) :
    kadenNormalVelocityIntegrand Γ t = kadenOscillatoryIntegrand Γ t := by
  rw [kadenNormalVelocityIntegrand_def, kadenOscillatoryIntegrand_def,
    kaden_two_thirds_normal_num_eq hΓ t, kaden_two_thirds_norm_sq_eq Γ t]
  dsimp only; ring

/-- Equality `kadenNormalVelocityPV Γ = kadenOscillatoryPVIntegral Γ` between the principal-value
normal profile velocity and the oscillatory principal-value integral for $\Gamma > 0$. -/
theorem kaden_normal_dot_kadenProfilePV {Γ : ℝ} (hΓ : 0 < Γ) :
    kadenNormalVelocityPV Γ = kadenOscillatoryPVIntegral Γ := by
  rw [kadenNormalVelocityPV_def, kadenOscillatoryPVIntegral_def]
  congr 2; ext t; exact kadenNormalVelocityIntegrand_eq_kadenOscillatoryIntegrand hΓ t

end Papers.arxiv_2305_15356
