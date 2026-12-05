module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Şengül Kuru, Javier Negro, and Sergio Salamanca, "Quantum, classical symmetries and action-angle
variables by factorization of superintegrable systems", arXiv:2305.10147 (v1),
https://arxiv.org/abs/2305.10147 (DOI: 10.1140/epjp/s13360-023-04524-x). Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2305_10147.ClassicalKC
public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Classical Kepler–Coulomb Polynomial Symmetries and Runge–Lenz Vector

This module formalizes the real polynomial symmetries `\mathcal{S}_{r,\theta}` and
`\mathcal{A}_{r,\theta}` of the classical three-dimensional Kepler–Coulomb system on
`Papers.arxiv_2305_10147.PhaseSpace`, proves their spherical formulas, conservation laws, and
identification with the Cartesian Runge–Lenz vector `TauCeti.rungeLenz (1 / 2) k`, and records
explicit counterexamples for Section 5.2 statement discrepancies.

## Main declarations

* `Papers.arxiv_2305_10147.clKcSymS`, `Papers.arxiv_2305_10147.clKcSymA`,
  `Papers.arxiv_2305_10147.clKcRungeLenz`, `Papers.arxiv_2305_10147.clKcRungeLenz_eq_tauCeti`,
  `Papers.arxiv_2305_10147.clKcSymS_eq_spherical`,
  `Papers.arxiv_2305_10147.clKcSymS_eq_rungeLenz_z`,
  `Papers.arxiv_2305_10147.clKcSymA_eq_spherical`,
  `Papers.arxiv_2305_10147.clKcSymA_eq_neg_cross_z`,
  `Papers.arxiv_2305_10147.pb_clKcH_clKcSymS`,
  `Papers.arxiv_2305_10147.pb_clKcH_clKcSymA`: real polynomial symmetries, spherical expressions,
  Runge–Lenz identification with `TauCeti.rungeLenz (1 / 2) k`, and conservation laws.
* `Papers.arxiv_2305_10147.not_clKcSymA_eq_line1098`,
  `Papers.arxiv_2305_10147.not_clKcSymA_eq_pos_cross_z`,
  `Papers.arxiv_2305_10147.not_clKcSymS_eq_unnormalized_rungeLenz`,
  `Papers.arxiv_2305_10147.not_pbRC_clKcH_clKcLadder_line1071`: explicit counterexamples
  documenting statement discrepancies in `arXiv:2305.10147v1`.

## Source correspondence

Formalizes Section 5.2 (`\label{sim}`, lines 1084–1110) and records the
Section 5.2 errata counterexamples from `arXiv:2305.10147v1`.

## Formalization Notes

* In `\label{akc}`, the intermediate expression `{H, \Lambda^\pm_r} = \mp i 4 H \sqrt{-H}
  \Lambda^\pm_r` omits both the minus sign in `-H` and the factor `1 / k` present in the exact
  frequency `\alpha(H) = 4 (-H) \sqrt{-H} / k` stated immediately below `\label{akc}` and in
  `\label{timeCK}`; witnessed by `Papers.arxiv_2305_10147.not_pbRC_clKcH_clKcLadder_line1071`.
* Below `\label{sim}`, the expanded expression for `\mathcal{A}_{r,\theta}` omits a factor of
  `\ell` compared to `\frac{\ell}{2i}(\mathcal{S}^+_{r,\theta} - \mathcal{S}^-_{r,\theta})`,
  which is a cubic polynomial in momenta:
  `\sin\theta (\ell^2 p_\theta / r - k p_\theta / 2) - \ell^2 p_r \cos\theta`; witnessed by
  `Papers.arxiv_2305_10147.not_clKcSymA_eq_line1098`.
* In `\label{simkc}`, `\mathcal{A}_{r,\theta}` equals `-({\bf L} \times {\bf A})_z =
  -(L_x A_y - L_y A_x)` rather than `+(L_x A_y - L_y A_x)` under the standard right-handed
  spherical-to-Cartesian orientation; witnessed by
  `Papers.arxiv_2305_10147.not_clKcSymA_eq_pos_cross_z`.
* Below `\label{simkc}`, the Runge–Lenz vector is written `{\bf p} \times {\bf L} - (k / 2) {\bf r}`
  omitting the unit-vector normalization `1 / ‖{\bf r}‖` in the radial term
  `-(k / 2) {\bf r} / ‖{\bf r}‖`; witnessed by
  `Papers.arxiv_2305_10147.not_clKcSymS_eq_unnormalized_rungeLenz`.
-/

public section

namespace Papers.arxiv_2305_10147

open scoped InnerProductSpace Real Topology


/-- The symmetric real combination `\mathcal{S}_{r,\theta} = \tfrac{1}{2}(\mathcal{S}^+_{r,\theta}
+ \mathcal{S}^-_{r,\theta})`, a quadratic polynomial in the momenta. -/
noncomputable def clKcSymS (k : ℝ) (x : PhaseSpace) : ℝ :=
  ((clKcSym k 1 x + clKcSym k (-1) x) / 2).re

/-- The antisymmetric real combination
`\mathcal{A}_{r,\theta} = \frac{\sqrt{L²}}{2 i}(\mathcal{S}^+_{r,\theta} -
\mathcal{S}^-_{r,\theta})`, a cubic polynomial in the momenta. -/
noncomputable def clKcSymA (k : ℝ) (x : PhaseSpace) : ℝ :=
  (((Real.sqrt (clLSq x) : ℂ) / (2 * Complex.I)) * (clKcSym k 1 x - clKcSym k (-1) x)).re

/-- The three-dimensional Cartesian Runge–Lenz vector `{\bf A} = {\bf p} \times {\bf L} -
\frac{k}{2} \frac{{\bf q}}{\|{\bf q}\|}` for the Kepler–Coulomb system (`m = 1/2`). -/
noncomputable def clKcRungeLenz (k : ℝ) (y : PhaseSpace) : EuclideanSpace ℝ (Fin 3) :=
  phaseVec
    (y.2 1 * cartLz y - y.2 2 * cartLy y - (k / 2) * (y.1 0 / ‖y.1‖))
    (y.2 2 * cartLx y - y.2 0 * cartLz y - (k / 2) * (y.1 1 / ‖y.1‖))
    (y.2 0 * cartLy y - y.2 1 * cartLx y - (k / 2) * (y.1 2 / ‖y.1‖))

theorem clKcSymS_def (k : ℝ) (x : PhaseSpace) :
    clKcSymS k x = ((clKcSym k 1 x + clKcSym k (-1) x) / 2).re := (rfl)

theorem clKcSymA_def (k : ℝ) (x : PhaseSpace) :
    clKcSymA k x =
      (((Real.sqrt (clLSq x) : ℂ) / (2 * Complex.I)) *
        (clKcSym k 1 x - clKcSym k (-1) x)).re := (rfl)

theorem clKcRungeLenz_def (k : ℝ) (y : PhaseSpace) :
    clKcRungeLenz k y = phaseVec
      (y.2 1 * cartLz y - y.2 2 * cartLy y - (k / 2) * (y.1 0 / ‖y.1‖))
      (y.2 2 * cartLx y - y.2 0 * cartLz y - (k / 2) * (y.1 1 / ‖y.1‖))
      (y.2 0 * cartLy y - y.2 1 * cartLx y - (k / 2) * (y.1 2 / ‖y.1‖)) := (rfl)

/-- The Cartesian Runge–Lenz vector `clKcRungeLenz k y` coincides identically with
`TauCeti.rungeLenz (1 / 2) k y` across all of `PhaseSpace`. -/
theorem clKcRungeLenz_eq_tauCeti (k : ℝ) (y : PhaseSpace) :
    clKcRungeLenz k y = TauCeti.rungeLenz (1 / 2) k y := by
  rcases y with ⟨q, p⟩
  have hnorm_p : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_three]; ring
  have hqp : ⟪q, p⟫_ℝ = q 0 * p 0 + q 1 * p 1 + q 2 * p 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_three]; ring
  ext i
  rw [clKcRungeLenz_def, TauCeti.rungeLenz_apply, cartLx_eq, cartLy_eq, cartLz_eq]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, phaseVec_apply_zero, phaseVec_apply_one,
      phaseVec_apply_two, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hnorm_p, hqp] <;> ring

private theorem div_two_I_eq (a : ℝ) :
    (a : ℂ) / (2 * Complex.I) = Complex.I * ((-(a / 2) : ℝ) : ℂ) := by
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [div_eq_iff h2I]
  push_cast
  linear_combination (a : ℂ) * Complex.I_sq

/-- Explicit spherical-coordinate polynomial formula for `\mathcal{S}_{r,\theta}` (for `L² > 0`):
`\mathcal{S}_{r,\theta} = \cos\theta (L² / r - k / 2) + p_\theta p_r \sin\theta`. -/
theorem clKcSymS_eq_spherical (k : ℝ) {x : PhaseSpace} (hL : 0 < clLSq x) :
    clKcSymS k x =
      Real.cos (coordTheta x) * (clLSq x / coordR x - k / 2) +
        coordPtheta x * coordPr x * Real.sin (coordTheta x) := by
  have hl_ne : Real.sqrt (clLSq x) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hsq : Real.sqrt (clLSq x) ^ 2 = clLSq x := Real.sq_sqrt hL.le
  rw [clKcSymS_def, clKcSym_def, clKcSym_def]
  simp only [Complex.div_ofNat_re, Complex.add_re, Complex.mul_re, clKcShift_re, clKcShift_im,
    clThetaLadder_def, clThetaLadderParam_re, clThetaLadderParam_im]
  have hstep : ((Real.sqrt (clLSq x) / coordR x - k / (2 * Real.sqrt (clLSq x))) *
        (Real.sqrt (clLSq x) * Real.cos (coordTheta x)) -
      -(1 * coordPr x) * (1 * Real.sin (coordTheta x) * coordPtheta x) +
      ((Real.sqrt (clLSq x) / coordR x - k / (2 * Real.sqrt (clLSq x))) *
          (Real.sqrt (clLSq x) * Real.cos (coordTheta x)) -
        -(-1 * coordPr x) * (-1 * Real.sin (coordTheta x) * coordPtheta x))) / 2 =
      Real.cos (coordTheta x) * (Real.sqrt (clLSq x) ^ 2 / coordR x - k / 2) +
        coordPtheta x * coordPr x * Real.sin (coordTheta x) := by
    field_simp; ring
  rw [hstep, hsq]

/-- Explicit spherical-coordinate polynomial formula for `\mathcal{A}_{r,\theta}` (for `L² > 0`):
`\mathcal{A}_{r,\theta} = \sin\theta (L² p_\theta / r - k p_\theta / 2) - L² p_r \cos\theta`. -/
theorem clKcSymA_eq_spherical (k : ℝ) {x : PhaseSpace} (hL : 0 < clLSq x) :
    clKcSymA k x =
      Real.sin (coordTheta x) * (clLSq x * coordPtheta x / coordR x - k * coordPtheta x / 2) -
        clLSq x * coordPr x * Real.cos (coordTheta x) := by
  have hl_ne : Real.sqrt (clLSq x) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hsq : Real.sqrt (clLSq x) ^ 2 = clLSq x := Real.sq_sqrt hL.le
  rw [clKcSymA_def, clKcSym_def, clKcSym_def, div_two_I_eq]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, clKcShift_re, clKcShift_im,
    clThetaLadder_def, clThetaLadderParam_re, clThetaLadderParam_im]
  field_simp; rw [hsq]; ring

private theorem norm_sphToCartPos {x : PhaseSpace} (hr : 0 < coordR x) :
    ‖(sphToCart x).1‖ = coordR x := by
  have hsq := norm_sq_sphToCartPos x
  nlinarith [norm_nonneg (sphToCart x).1, sq_nonneg (‖(sphToCart x).1‖ - coordR x),
    sq_nonneg (‖(sphToCart x).1‖ + coordR x)]

private theorem inner_sphToCartPos_Mom {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) :
    ⟪(sphToCart x).1, (sphToCart x).2⟫_ℝ = coordR x * coordPr x := by
  rw [sphToCart_def, sphToCartPos_def, sphToCartMom_def, inner_phaseVec]
  have h1 := Real.sin_sq_add_cos_sq (coordPhi x)
  have h2 := Real.sin_sq_add_cos_sq (coordTheta x)
  field_simp
  linear_combination
    (Real.sin (coordTheta x) *
      (coordPr x * Real.sin (coordTheta x) * coordR x + coordPtheta x * Real.cos (coordTheta x))) *
      h1 +
    (coordR x * coordPr x) * h2

/-- Under `sphToCart`, `\mathcal{S}_{r,\theta}` equals the `z`-component `A_z` of the
Runge–Lenz vector (and hence `(TauCeti.rungeLenz (1 / 2) k (sphToCart x)) 2`) for `r > 0`,
`sin θ ≠ 0`, and `L² > 0`. -/
theorem clKcSymS_eq_rungeLenz_z (k : ℝ) {x : PhaseSpace}
    (hr : 0 < coordR x) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x) :
    clKcSymS k x = (clKcRungeLenz k (sphToCart x)) 2 := by
  rw [clKcSymS_eq_spherical k hL, clKcRungeLenz_eq_tauCeti, TauCeti.rungeLenz_apply]
  have hnorm := norm_sphToCartPos hr
  have hmom := norm_sq_sphToCartMom hr.ne' hsin
  have hqp := inner_sphToCartPos_Mom hr.ne' hsin
  have hq2 : (sphToCart x).1 2 = coordR x * Real.cos (coordTheta x) := by
    rw [sphToCart_def, sphToCartPos_def, phaseVec_apply_two]
  have hp2 : (sphToCart x).2 2 =
      coordPr x * Real.cos (coordTheta x) - (coordPtheta x / coordR x) * Real.sin (coordTheta x) :=
    by rw [sphToCart_def, sphToCartMom_def, phaseVec_apply_two]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hnorm, hmom, hqp, hq2, hp2]
  have hr_ne : coordR x ≠ 0 := hr.ne'
  field_simp; ring

/-- Under `sphToCart`, `\mathcal{A}_{r,\theta}` equals `-({\bf L} \times {\bf A})_z =
-(L_x A_y - L_y A_x)` for `r > 0`, `sin θ ≠ 0`, and `L² > 0`. -/
theorem clKcSymA_eq_neg_cross_z (k : ℝ) {x : PhaseSpace}
    (hr : 0 < coordR x) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x) :
    clKcSymA k x =
      -(cartLx (sphToCart x) * (clKcRungeLenz k (sphToCart x)) 1 -
        cartLy (sphToCart x) * (clKcRungeLenz k (sphToCart x)) 0) := by
  rw [clKcSymA_eq_spherical k hL, clKcRungeLenz_eq_tauCeti, TauCeti.rungeLenz_apply]
  have hnorm := norm_sphToCartPos hr
  have hmom := norm_sq_sphToCartMom hr.ne' hsin
  have hqp := inner_sphToCartPos_Mom hr.ne' hsin
  have hLx : cartLx (sphToCart x) =
      -coordPtheta x * Real.sin (coordPhi x) -
        coordPphi x * (Real.cos (coordTheta x) / Real.sin (coordTheta x)) *
          Real.cos (coordPhi x) := by
    rw [cartLx_eq, sphToCart_def, sphToCartPos_def, sphToCartMom_def]
    simp only [phaseVec_apply_one, phaseVec_apply_two]
    have hr_ne : coordR x ≠ 0 := hr.ne'
    field_simp
    linear_combination
      -coordPtheta x * Real.sin (coordPhi x) * Real.sin (coordTheta x) *
        Real.sin_sq_add_cos_sq (coordTheta x)
  have hLy : cartLy (sphToCart x) =
      coordPtheta x * Real.cos (coordPhi x) -
        coordPphi x * (Real.cos (coordTheta x) / Real.sin (coordTheta x)) *
          Real.sin (coordPhi x) := by
    rw [cartLy_eq, sphToCart_def, sphToCartPos_def, sphToCartMom_def]
    simp only [phaseVec_apply_zero, phaseVec_apply_two]
    have hr_ne : coordR x ≠ 0 := hr.ne'
    field_simp
    linear_combination
      coordPtheta x * Real.cos (coordPhi x) * Real.sin (coordTheta x) *
        Real.sin_sq_add_cos_sq (coordTheta x)
  have hq0 : (sphToCart x).1 0 =
      coordR x * Real.sin (coordTheta x) * Real.cos (coordPhi x) := by
    rw [sphToCart_def, sphToCartPos_def, phaseVec_apply_zero]
  have hq1 : (sphToCart x).1 1 =
      coordR x * Real.sin (coordTheta x) * Real.sin (coordPhi x) := by
    rw [sphToCart_def, sphToCartPos_def, phaseVec_apply_one]
  have hp0 : (sphToCart x).2 0 =
      coordPr x * Real.sin (coordTheta x) * Real.cos (coordPhi x) +
        (coordPtheta x / coordR x) * Real.cos (coordTheta x) * Real.cos (coordPhi x) -
        (coordPphi x / (coordR x * Real.sin (coordTheta x))) * Real.sin (coordPhi x) := by
    rw [sphToCart_def, sphToCartMom_def, phaseVec_apply_zero]
  have hp1 : (sphToCart x).2 1 =
      coordPr x * Real.sin (coordTheta x) * Real.sin (coordPhi x) +
        (coordPtheta x / coordR x) * Real.cos (coordTheta x) * Real.sin (coordPhi x) +
        (coordPphi x / (coordR x * Real.sin (coordTheta x))) * Real.cos (coordPhi x) := by
    rw [sphToCart_def, sphToCartMom_def, phaseVec_apply_one]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hnorm, hmom, hqp, hLx, hLy,
    hq0, hq1, hp0, hp1, clLSq_def]
  have hr_ne : coordR x ≠ 0 := hr.ne'
  have h1 := Real.sin_sq_add_cos_sq (coordPhi x)
  field_simp
  linear_combination
    (2 * coordR x * coordPr x * Real.cos (coordTheta x) *
        (coordPtheta x ^ 2 * Real.sin (coordTheta x) ^ 2 + coordPphi x ^ 2) +
      k * coordR x * coordPtheta x * Real.sin (coordTheta x) ^ 3 -
      2 * coordPtheta x * Real.sin (coordTheta x) *
        (coordPtheta x ^ 2 * Real.sin (coordTheta x) ^ 2 + coordPphi x ^ 2)) * h1

/-- Conservation of the quadratic polynomial symmetry `\mathcal{S}_{r,\theta}`:
`{H, \mathcal{S}_{r,\theta}} = 0` for `r ≠ 0`, `sin θ ≠ 0`, and `L² > 0`. -/
theorem pb_clKcH_clKcSymS (k : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x) :
    pb (clKcH k) (clKcSymS k) x = 0 := by
  have hfun : clKcSymS k =
      fun y ↦ (1 / 2 : ℝ) * ((clKcSym k 1 y).re + (clKcSym k (-1) y).re) := by
    ext y; rw [clKcSymS_def]; simp; ring
  have h1 : pb (clKcH k) (fun y ↦ (clKcSym k 1 y).re) x = 0 := by
    have h := congrArg Complex.re (pbRC_clKcH_clKcSym k hr hsin hL (by norm_num : (1 : ℝ) ^ 2 = 1))
    simpa [pbRC_re] using h
  have h2 : pb (clKcH k) (fun y ↦ (clKcSym k (-1) y).re) x = 0 := by
    have h := congrArg Complex.re
      (pbRC_clKcH_clKcSym k hr hsin hL (by norm_num : (-1 : ℝ) ^ 2 = 1))
    simpa [pbRC_re] using h
  rw [hfun, pb_const_mul_right,
    pb_add_right (clKcH k) (differentiableAt_clKcSym_re k 1 hr hsin hL)
      (differentiableAt_clKcSym_re k (-1) hr hsin hL), h1, h2]; ring

/-- Conservation of the cubic polynomial symmetry `\mathcal{A}_{r,\theta}`:
`{H, \mathcal{A}_{r,\theta}} = 0` for `r ≠ 0`, `sin θ ≠ 0`, and `L² > 0`. -/
theorem pb_clKcH_clKcSymA (k : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x) :
    pb (clKcH k) (clKcSymA k) x = 0 := by
  have hfun : clKcSymA k =
      fun y ↦ (1 / 2 : ℝ) *
        (Real.sqrt (clLSq y) * ((clKcSym k 1 y).im - (clKcSym k (-1) y).im)) := by
    ext y; rw [clKcSymA_def, div_two_I_eq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have h1 : pb (clKcH k) (fun y ↦ (clKcSym k 1 y).im) x = 0 := by
    have h := congrArg Complex.im (pbRC_clKcH_clKcSym k hr hsin hL (by norm_num : (1 : ℝ) ^ 2 = 1))
    simpa [pbRC_im] using h
  have h2 : pb (clKcH k) (fun y ↦ (clKcSym k (-1) y).im) x = 0 := by
    have h := congrArg Complex.im
      (pbRC_clKcH_clKcSym k hr hsin hL (by norm_num : (-1 : ℝ) ^ 2 = 1))
    simpa [pbRC_im] using h
  have hpb_L : pb (clKcH k) (fun y ↦ Real.sqrt (clLSq y)) x = 0 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clKcH k hr hsin) (hasFDerivAt_sqrt_clLSq hsin hL)]
    field_simp; ring
  have hd_diff : DifferentiableAt ℝ
      (fun y ↦ (clKcSym k 1 y).im - (clKcSym k (-1) y).im) x :=
    (differentiableAt_clKcSym_im k 1 hr hsin hL).sub (differentiableAt_clKcSym_im k (-1) hr hsin hL)
  rw [hfun, pb_const_mul_right,
    pb_leibniz_right (clKcH k) (hasFDerivAt_sqrt_clLSq hsin hL).differentiableAt hd_diff,
    pb_sub_right (clKcH k) (differentiableAt_clKcSym_im k 1 hr hsin hL)
      (differentiableAt_clKcSym_im k (-1) hr hsin hL), h1, h2, hpb_L]; ring

/-! ### 5. Explicit Counterexamples for Source Preprint Discrepancies -/

/-- Counterexample showing that the expanded formula for `\mathcal{A}_{r,\theta}` in the source
preprint (which omits a factor of `\ell = \sqrt{L²}`) disagrees with
`clKcSymA k x = (\sqrt{L²} / (2 i)) (\mathcal{S}^+_{r,\theta} - \mathcal{S}^-_{r,\theta})` on a
genuine bound KC point (`k = 20, r = 1, θ = π/2, φ = 0, p_r = 0, p_θ = 2, p_φ = 1`, where
`L² = 5 > 1`, `H = -15 < 0`). -/
theorem not_clKcSymA_eq_line1098 :
    let k : ℝ := 20
    let x : PhaseSpace := (phaseVec 1 (Real.pi / 2) 0, phaseVec 0 2 1)
    0 < k ∧ 0 < coordR x ∧ Real.sin (coordTheta x) ≠ 0 ∧ clKcH k x < 0 ∧
      clLz x ^ 2 < clLSq x ∧ 0 < clLz x ^ 2 ∧
      clKcSymA k x ≠
        Real.sin (coordTheta x) *
          (Real.sqrt (clLSq x) * coordPtheta x / coordR x -
            k * coordPtheta x / (2 * Real.sqrt (clLSq x))) -
          Real.sqrt (clLSq x) * coordPr x * Real.cos (coordTheta x) := by
  dsimp only
  set x : PhaseSpace := (phaseVec 1 (Real.pi / 2) 0, phaseVec 0 2 1)
  have hR : coordR x = 1 := by simp [x, coordR_apply]
  have hTh : coordTheta x = Real.pi / 2 := by simp [x, coordTheta_apply]
  have hPr : coordPr x = 0 := by simp [x, coordPr_apply]
  have hPth : coordPtheta x = 2 := by simp [x, coordPtheta_apply]
  have hPph : coordPphi x = 1 := by simp [x, coordPphi_apply]
  have hsin : Real.sin (coordTheta x) = 1 := by rw [hTh, Real.sin_pi_div_two]
  have hcos : Real.cos (coordTheta x) = 0 := by rw [hTh, Real.cos_pi_div_two]
  have hL : clLSq x = 5 := by rw [clLSq_def, hPth, hPph, hsin]; norm_num
  have hLz : clLz x = 1 := by rw [clLz_def, hPph]
  have hH : clKcH 20 x = -15 := by
    rw [clKcH_def, clCentralH_def, clKcPotential_def, hPr, hR, hL]; norm_num
  refine ⟨by norm_num, by rw [hR]; norm_num, by rw [hsin]; norm_num, by rw [hH]; norm_num,
    by rw [hLz, hL]; norm_num, by rw [hLz]; norm_num, ?_⟩
  rw [clKcSymA_eq_spherical 20 (by rw [hL]; norm_num), hsin, hcos, hL, hPth, hR, hPr]
  intro heq
  have hrt : Real.sqrt 5 ≠ 0 := by positivity
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : -10 * Real.sqrt 5 = 2 * Real.sqrt 5 ^ 2 - 20 := by
    field_simp at heq; linarith
  rw [hsq] at h2
  have h3 : Real.sqrt 5 = 1 := by linarith
  have h4 : (Real.sqrt 5) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h3
  rw [hsq] at h4
  norm_num at h4

/-- Counterexample showing that `\mathcal{A}_{r,\theta}` does not equal `+(L_x A_y - L_y A_x)`
(opposite sign to the source preprint) on a genuine bound KC point (`k = 20, r = 1, θ = π/2,
φ = 0, p_r = 0, p_θ = 2, p_φ = 1`, where `clKcSymA 20 x = -10` while `L_x A_y - L_y A_x = +10`).
-/
theorem not_clKcSymA_eq_pos_cross_z :
    let k : ℝ := 20
    let x : PhaseSpace := (phaseVec 1 (Real.pi / 2) 0, phaseVec 0 2 1)
    0 < k ∧ 0 < coordR x ∧ Real.sin (coordTheta x) ≠ 0 ∧ clKcH k x < 0 ∧
      clLz x ^ 2 < clLSq x ∧ 0 < clLz x ^ 2 ∧
      clKcSymA k x ≠
        cartLx (sphToCart x) * (clKcRungeLenz k (sphToCart x)) 1 -
          cartLy (sphToCart x) * (clKcRungeLenz k (sphToCart x)) 0 := by
  dsimp only
  set x : PhaseSpace := (phaseVec 1 (Real.pi / 2) 0, phaseVec 0 2 1)
  have hR : coordR x = 1 := by simp [x, coordR_apply]
  have hTh : coordTheta x = Real.pi / 2 := by simp [x, coordTheta_apply]
  have hPr : coordPr x = 0 := by simp [x, coordPr_apply]
  have hPth : coordPtheta x = 2 := by simp [x, coordPtheta_apply]
  have hPph : coordPphi x = 1 := by simp [x, coordPphi_apply]
  have hsin : Real.sin (coordTheta x) = 1 := by rw [hTh, Real.sin_pi_div_two]
  have hcos : Real.cos (coordTheta x) = 0 := by rw [hTh, Real.cos_pi_div_two]
  have hL : clLSq x = 5 := by rw [clLSq_def, hPth, hPph, hsin]; norm_num
  have hLz : clLz x = 1 := by rw [clLz_def, hPph]
  have hH : clKcH 20 x = -15 := by
    rw [clKcH_def, clCentralH_def, clKcPotential_def, hPr, hR, hL]; norm_num
  have hA : clKcSymA 20 x = -10 := by
    rw [clKcSymA_eq_spherical 20 (by rw [hL]; norm_num), hsin, hcos, hL, hPth, hR, hPr]; norm_num
  have hneg := clKcSymA_eq_neg_cross_z 20 (by rw [hR]; norm_num) (by rw [hsin]; norm_num)
    (by rw [hL]; norm_num)
  refine ⟨by norm_num, by rw [hR]; norm_num, by rw [hsin]; norm_num, by rw [hH]; norm_num,
    by rw [hLz, hL]; norm_num, by rw [hLz]; norm_num, ?_⟩
  linarith

/-- Counterexample showing that omitting the `1 / ‖{\bf r}‖` normalization in the Runge–Lenz
vector `{\bf p} \times {\bf L} - (k / 2) {\bf r}` breaks `\mathcal{S}_{r,\theta} = A_z` on a
genuine bound KC point with `r = 2` (`k = 20, r = 2, θ = π/4, φ = 0, p_r = 0, p_θ = 1, p_φ = 1`,
where `L² = 3`, `H = -37/4 < 0`). -/
theorem not_clKcSymS_eq_unnormalized_rungeLenz :
    let k : ℝ := 20
    let x : PhaseSpace := (phaseVec 2 (Real.pi / 4) 0, phaseVec 0 1 1)
    let y : PhaseSpace := sphToCart x
    0 < k ∧ 0 < coordR x ∧ Real.sin (coordTheta x) ≠ 0 ∧ clKcH k x < 0 ∧
      clLz x ^ 2 < clLSq x ∧ 0 < clLz x ^ 2 ∧
      clKcSymS k x ≠ y.2 0 * cartLy y - y.2 1 * cartLx y - (k / 2) * y.1 2 := by
  dsimp only
  set x : PhaseSpace := (phaseVec 2 (Real.pi / 4) 0, phaseVec 0 1 1)
  have hR : coordR x = 2 := by simp [x, coordR_apply]
  have hTh : coordTheta x = Real.pi / 4 := by simp [x, coordTheta_apply]
  have hPr : coordPr x = 0 := by simp [x, coordPr_apply]
  have hPth : coordPtheta x = 1 := by simp [x, coordPtheta_apply]
  have hPph : coordPphi x = 1 := by simp [x, coordPphi_apply]
  have hsin : Real.sin (coordTheta x) = Real.sqrt 2 / 2 := by rw [hTh, Real.sin_pi_div_four]
  have hcos : Real.cos (coordTheta x) = Real.sqrt 2 / 2 := by rw [hTh, Real.cos_pi_div_four]
  have hsin_ne : Real.sin (coordTheta x) ≠ 0 := by rw [hsin]; positivity
  have hL : clLSq x = 3 := by
    rw [clLSq_def, hPth, hPph, hsin]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp; nlinarith
  have hLz : clLz x = 1 := by rw [clLz_def, hPph]
  have hH : clKcH 20 x = -37 / 4 := by
    rw [clKcH_def, clCentralH_def, clKcPotential_def, hPr, hR, hL]; norm_num
  have hRL := clKcSymS_eq_rungeLenz_z 20 (by rw [hR]; norm_num) hsin_ne (by rw [hL]; norm_num)
  have hnorm : ‖(sphToCart x).1‖ = 2 := by
    rw [norm_sphToCartPos (by rw [hR]; norm_num), hR]
  have hy2 : (sphToCart x).1 2 = Real.sqrt 2 := by
    rw [sphToCart_def, sphToCartPos_def, phaseVec_apply_two, hR, hcos]; ring
  refine ⟨by norm_num, by rw [hR]; norm_num, hsin_ne, by rw [hH]; norm_num,
    by rw [hLz, hL]; norm_num, by rw [hLz]; norm_num, ?_⟩
  rw [hRL, clKcRungeLenz_def, phaseVec_apply_two, hnorm, hy2]
  intro heq
  have hrt : Real.sqrt 2 = 0 := by linarith
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Counterexample showing that the intermediate formula `{H, \Lambda^+_r} = -i 4 H \sqrt{-H}
\Lambda^+_r` in the source preprint (omitting both the minus sign in `-H` and `/ k`) fails on a
genuine bound KC point (`k = 5, r = 1, θ = π/2, φ = 0, p_r = 0, p_θ = 1, p_φ = 1`, where
`L² = 2`, `H = -3 < 0`, and `\Lambda^+_r ≠ 0`). -/
theorem not_pbRC_clKcH_clKcLadder_line1071 :
    let k : ℝ := 5
    let x : PhaseSpace := (phaseVec 1 (Real.pi / 2) 0, phaseVec 0 1 1)
    0 < k ∧ 0 < coordR x ∧ Real.sin (coordTheta x) ≠ 0 ∧ clKcH k x < 0 ∧
      clLz x ^ 2 < clLSq x ∧ 0 < clLz x ^ 2 ∧
      pbRC (clKcH k) (clKcLadder k 1) x ≠
        -Complex.I * ((4 * clKcH k x * Real.sqrt (-clKcH k x) : ℝ) : ℂ) * clKcLadder k 1 x := by
  dsimp only
  set x : PhaseSpace := (phaseVec 1 (Real.pi / 2) 0, phaseVec 0 1 1)
  have hR : coordR x = 1 := by simp [x, coordR_apply]
  have hTh : coordTheta x = Real.pi / 2 := by simp [x, coordTheta_apply]
  have hPr : coordPr x = 0 := by simp [x, coordPr_apply]
  have hPth : coordPtheta x = 1 := by simp [x, coordPtheta_apply]
  have hPph : coordPphi x = 1 := by simp [x, coordPphi_apply]
  have hsin : Real.sin (coordTheta x) = 1 := by rw [hTh, Real.sin_pi_div_two]
  have hL : clLSq x = 2 := by rw [clLSq_def, hPth, hPph, hsin]; norm_num
  have hLz : clLz x = 1 := by rw [clLz_def, hPph]
  have hH : clKcH 5 x = -3 := by
    rw [clKcH_def, clCentralH_def, clKcPotential_def, hPr, hR, hL]; norm_num
  refine ⟨by norm_num, by rw [hR]; norm_num, by rw [hsin]; norm_num, by rw [hH]; norm_num,
    by rw [hLz, hL]; norm_num, by rw [hLz]; norm_num, ?_⟩
  rw [pbRC_clKcH_clKcLadder (by norm_num) (by rw [hR]; norm_num) (by rw [hsin]; norm_num)
    (by rw [hH]; norm_num) (by norm_num)]
  intro heq
  have hnz : clKcLadder 5 1 x ≠ 0 := by
    intro h0
    have hns := clKcLadder_normSq 5 (by rw [hR]; norm_num) (by rw [hH]; norm_num)
      (by norm_num : (1 : ℝ) ^ 2 = 1)
    rw [h0, Complex.zero_re, Complex.zero_im, hH, hL] at hns
    norm_num at hns
  have hfac : (-Complex.I * ((clKcFreq 5 (clKcH 5 x) : ℝ) : ℂ) -
      (-Complex.I * ((4 * clKcH 5 x * Real.sqrt (-clKcH 5 x) : ℝ) : ℂ))) *
        clKcLadder 5 1 x = 0 := by
    rw [Complex.ofReal_one, mul_one] at heq
    linear_combination heq
  rcases mul_eq_zero.mp hfac with hcoeff | hzero
  · have him := congrArg Complex.im hcoeff
    simp only [Complex.sub_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im,
      clKcFreq_def, hH] at him
    have hrt_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  · exact hnz hzero


end Papers.arxiv_2305_10147
