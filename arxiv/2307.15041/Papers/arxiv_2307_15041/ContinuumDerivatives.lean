module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander K. Hartmann, Alexandre
   Krajenbrink, Pierre Le Doussal, "Probing the large deviations for the Beta random walk in
   random medium", arXiv:2307.15041 (v1), https://arxiv.org/abs/2307.15041. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15041.ContinuumCumulant

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Continuum Cumulant First Derivative Kernel and Global Differentiability

This module extends `Papers.«arxiv-2307.15041».ContinuumCumulant` to formalize the derivative
integrand `psiMainDerivIntegrand` and global differentiability of the main continuum branch
`Ψ_ξ^0(z)` on `ℝ` for all `ξ ≥ 0` from `arXiv:2307.15041v1` under standard Lean axioms:

1. **Derivative kernel `psiMainDerivIntegrand`**: explicit real-axis expression for `∂_z Ψ_ξ^0`,
   evenness in `q`, explicit real-log formula at `ξ = 0`, continuity away from `q = 0`, and
   integrability for all `ξ ≥ 0` and `z : ℝ`.
2. **Global differentiability on `ℝ`**: `hasDerivAt_psiMainBranch_zero_param` (at `ξ = 0`,
   including the Sokhotski–Plemelj `+1 / 2` term) and `hasDerivAt_psiMainBranch_of_pos` (for all
   `ξ > 0` and `z : ℝ`, including across `z = z_c(ξ)`).

## Main declarations

* `Papers.«arxiv-2307.15041».psiMainDerivIntegrand`,
  `Papers.«arxiv-2307.15041».psiMainDerivIntegrand_xi_zero_of_ne_zero`,
  `Papers.«arxiv-2307.15041».psiMainDerivIntegrand_neg_q`,
  `Papers.«arxiv-2307.15041».continuousOn_psiMainDerivIntegrand_compl_zero`,
  `Papers.«arxiv-2307.15041».integrable_psiMainDerivIntegrand`,
  `Papers.«arxiv-2307.15041».integrable_psiMainDerivIntegrand_zero`: derivative kernel, symmetry,
  continuity on `{0}ᶜ`, and integrability.
* `Papers.«arxiv-2307.15041».hasDerivAt_psiMainBranch_zero_param`,
  `Papers.«arxiv-2307.15041».deriv_psiMainBranch_zero_param`,
  `Papers.«arxiv-2307.15041».hasDerivAt_psiMainBranch_near_zero`,
  `Papers.«arxiv-2307.15041».hasDerivAt_psiMainBranch_of_ne_zero`,
  `Papers.«arxiv-2307.15041».hasDerivAt_psiMainBranch_of_pos`,
  `Papers.«arxiv-2307.15041».deriv_psiMainBranch_of_pos`: global first-derivative formulas for
  `Ψ_ξ^0(z)` across all `ξ ≥ 0` and `z : ℝ`.

## Source correspondence

* Section III.E, L539–557 (Eq. (36), Table I) and Appendix A.1, L1144–1150 (Eq. (A2)):
  `psiMainDerivIntegrand`, `psiMainDerivIntegrand_xi_zero_of_ne_zero`,
  `hasDerivAt_psiMainBranch_zero_param`, `deriv_psiMainBranch_zero_param`.
* Appendix A, L1131–1133 (Fig. 10) and L1259–1336 (Tables III–V):
  `integrable_psiMainDerivIntegrand`, `hasDerivAt_psiMainBranch_of_pos`,
  `deriv_psiMainBranch_of_pos`.

## Formalization notes

* Section III.E, L543 (Eq. (36)) and Appendix A.1, L1147 (Eq. (A2)): at `ξ = 0`, the derivative
  `deriv (psiMainBranch 0) z = (∫ q, psiMainDerivIntegrand 0 z q) + 1 / 2` includes the `+1 / 2`
  contribution from the Sokhotski–Plemelj half-residue `+z / 2`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Pointwise

namespace Papers.arxiv_2307_15041

/-! ### 1. Derivative integrand `psiMainDerivIntegrand` and internal bounds -/

/-- Derivative integrand `∂_z psiMainIntegrand(ξ, z, q)` of the main continuum branch:
at `z = 0` it equals `(ξ / 2) exp(-q² - ξ² / 4) / (2π (q² + (ξ / 2)²))`, and for `z ≠ 0` it
equals `Re(log(1 - z (i q - ξ / 2) exp(-q² - ξ² / 4)) / (z (i q - ξ / 2)² (2π)))`. -/
def psiMainDerivIntegrand (ξ z q : ℝ) : ℝ :=
  if z = 0 then
    (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2))
  else
    (Complex.log (1 - (z : ℂ) * ((Complex.I * q - ξ / 2) *
        Complex.exp (-((q : ℂ) ^ 2 + (ξ : ℂ) ^ 2 / 4)))) /
      ((z : ℂ) * (Complex.I * q - ξ / 2) ^ 2 * (2 * Real.pi))).re

/-- Definitional unfolding of `psiMainDerivIntegrand`. -/
theorem psiMainDerivIntegrand_def (ξ z q : ℝ) :
    psiMainDerivIntegrand ξ z q =
      if z = 0 then
        (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2))
      else
        (Complex.log (1 - (z : ℂ) * ((Complex.I * q - ξ / 2) *
            Complex.exp (-((q : ℂ) ^ 2 + (ξ : ℂ) ^ 2 / 4)))) /
          ((z : ℂ) * (Complex.I * q - ξ / 2) ^ 2 * (2 * Real.pi))).re := by
  unfold psiMainDerivIntegrand; rfl

/-- Evaluation of `psiMainDerivIntegrand` at `z = 0`. -/
@[simp]
theorem psiMainDerivIntegrand_zero_z (ξ q : ℝ) :
    psiMainDerivIntegrand ξ 0 q =
      (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2)) := by
  simp [psiMainDerivIntegrand_def]

/-- Evaluation of `psiMainDerivIntegrand` for `z ≠ 0`. -/
theorem psiMainDerivIntegrand_of_ne_zero {z : ℝ} (hz : z ≠ 0) (ξ q : ℝ) :
    psiMainDerivIntegrand ξ z q =
      (Complex.log (1 - (z : ℂ) * ((Complex.I * q - ξ / 2) *
          Complex.exp (-((q : ℂ) ^ 2 + (ξ : ℂ) ^ 2 / 4)))) /
        ((z : ℂ) * (Complex.I * q - ξ / 2) ^ 2 * (2 * Real.pi))).re := by
  simp [psiMainDerivIntegrand_def, hz]

/-- At `ξ = 0` and `z = 0`, `psiMainDerivIntegrand` vanishes identically. -/
theorem psiMainDerivIntegrand_xi_zero_z (q : ℝ) :
    psiMainDerivIntegrand 0 0 q = 0 := by
  simp

private def kDir (ξ q : ℝ) : ℂ :=
  (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) * Complex.exp (-((q : ℂ) ^ 2 + (ξ : ℂ) ^ 2 / 4))

private lemma kDir_eq_ofReal (ξ q : ℝ) :
    kDir ξ q =
      (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) * ((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) := by
  unfold kDir
  rw [show -((q : ℂ) ^ 2 + (ξ : ℂ) ^ 2 / 4) = ((-q ^ 2 - ξ ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp]

private lemma psiMainDerivIntegrand_of_ne_zero_kDir {z : ℝ} (hz : z ≠ 0) (ξ q : ℝ) :
    psiMainDerivIntegrand ξ z q =
      (Complex.log (1 - (z : ℂ) * kDir ξ q) /
        ((z : ℂ) * (Complex.I * q - ξ / 2) ^ 2 * (2 * Real.pi))).re := by
  rw [psiMainDerivIntegrand_of_ne_zero hz, kDir]

private lemma i_mul_sub_half_eq (ξ q : ℝ) :
    Complex.I * (q : ℂ) - (ξ : ℂ) / 2 = ((-ξ / 2 : ℝ) : ℂ) + (q : ℂ) * Complex.I := by
  push_cast; ring

private lemma norm_i_mul_sub_half_sq (ξ q : ℝ) :
    ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 = q ^ 2 + ξ ^ 2 / 4 := by
  rw [i_mul_sub_half_eq, Complex.sq_norm, Complex.normSq_add_mul_I]
  ring

private lemma half_abs_le_norm_i_mul_sub_half (ξ q : ℝ) :
    |ξ| / 2 ≤ ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ := by
  have h1 : (|ξ| / 2) ^ 2 ≤ ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 := by
    rw [norm_i_mul_sub_half_sq, div_pow, sq_abs]
    nlinarith [sq_nonneg q]
  nlinarith [norm_nonneg (Complex.I * (q : ℂ) - (ξ : ℂ) / 2), abs_nonneg ξ]

private lemma i_mul_sub_half_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) (q : ℝ) :
    Complex.I * (q : ℂ) - (ξ : ℂ) / 2 ≠ 0 := by
  intro h
  have hnorm := congrArg norm h
  simp only [norm_zero] at hnorm
  have hge := half_abs_le_norm_i_mul_sub_half ξ q
  have hpos : 0 < |ξ| / 2 := half_pos (abs_pos.mpr hξ)
  linarith

private lemma norm_kDir (ξ q : ℝ) :
    ‖kDir ξ q‖ = ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ * Real.exp (-q ^ 2 - ξ ^ 2 / 4) := by
  rw [kDir_eq_ofReal, norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _)]

private lemma norm_kDir_le_exp_neg_half_sq (ξ q : ℝ) :
    ‖kDir ξ q‖ ≤ Real.exp (-q ^ 2 / 2) := by
  have hsq : ‖kDir ξ q‖ ^ 2 ≤ (Real.exp (-q ^ 2 / 2)) ^ 2 := by
    rw [norm_kDir, mul_pow, norm_i_mul_sub_half_sq, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have h1 : (q ^ 2 + ξ ^ 2 / 4) * Real.exp (2 * (-q ^ 2 - ξ ^ 2 / 4)) ≤
        Real.exp (q ^ 2 + ξ ^ 2 / 4) * Real.exp (2 * (-q ^ 2 - ξ ^ 2 / 4)) := by
      gcongr
      linarith [Real.add_one_le_exp (q ^ 2 + ξ ^ 2 / 4)]
    refine h1.trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have hxi : 0 ≤ ξ ^ 2 / 4 := by positivity
    linarith
  nlinarith [norm_nonneg (kDir ξ q), Real.exp_pos (-q ^ 2 / 2)]

private lemma norm_kDir_le_one (ξ q : ℝ) :
    ‖kDir ξ q‖ ≤ 1 := by
  refine (norm_kDir_le_exp_neg_half_sq ξ q).trans ?_
  rw [Real.exp_le_one_iff]
  nlinarith [sq_nonneg q]

private lemma kDir_ne_zero_of_ne_zero {q : ℝ} (hq : q ≠ 0) (ξ : ℝ) :
    kDir ξ q ≠ 0 := by
  rw [kDir_eq_ofReal]
  refine mul_ne_zero ?_ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  intro h
  have him := congrArg Complex.im h
  rw [i_mul_sub_half_eq] at him
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add, Complex.zero_im] at him
  exact hq him

private lemma mul_kDir_im (ξ z q : ℝ) :
    ((z : ℂ) * kDir ξ q).im = z * q * Real.exp (-q ^ 2 - ξ ^ 2 / 4) := by
  rw [kDir_eq_ofReal, i_mul_sub_half_eq, ← mul_assoc]
  simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma one_sub_mul_kDir_mem_slitPlane {q : ℝ} (hq : q ≠ 0) (ξ z : ℝ) :
    1 - (z : ℂ) * kDir ξ q ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hz : z = 0
  · left; simp [hz]
  · right
    simp only [Complex.sub_im, Complex.one_im, zero_sub, mul_kDir_im]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hz hq) (Real.exp_pos _).ne')

private lemma div_ofReal_re (c : ℂ) (r : ℝ) :
    (c / (r : ℂ)).re = c.re / r := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, div_eq_mul_inv]

/-- Linearization identity for `-kDir ξ q / ((i q - ξ / 2)² (2π))`. -/
private lemma neg_kDir_div_re {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) :
    (-kDir ξ q / ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi))).re =
      (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2)) := by
  have hden_ne : (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (i_mul_sub_half_ne_zero hξ.ne' q))
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hconj : (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) * (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2) =
      ((q ^ 2 + (ξ / 2) ^ 2 : ℝ) : ℂ) := by
    rw [i_mul_sub_half_eq]
    calc (((-ξ / 2 : ℝ) : ℂ) + (q : ℂ) * Complex.I) * (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2)
        = (((-ξ / 2 : ℝ) : ℂ) + (q : ℂ) * Complex.I) *
            (((-ξ / 2 : ℝ) : ℂ) - (q : ℂ) * Complex.I) := by congr 1; push_cast; ring
      _ = ((-ξ / 2 : ℝ) : ℂ) ^ 2 - (q : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = ((q ^ 2 + (ξ / 2) ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
  have hquot : -kDir ξ q / ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)) =
      (-((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) * (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2)) /
        ((2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2) : ℝ) : ℂ) := by
    rw [kDir_eq_ofReal]
    have hden_eq : (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi) *
        (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2) =
        (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) *
          ((2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2) : ℝ) : ℂ) := by
      calc (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi) *
            (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2)
          = (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) *
              ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) * (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2)) *
              (2 * Real.pi) := by ring
        _ = (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) *
              ((2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2) : ℝ) : ℂ) := by rw [hconj]; push_cast; ring
    have hpi_ne : ((2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    rw [div_eq_div_iff hden_ne hpi_ne]
    calc -((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) * ((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ)) *
          ((2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2) : ℝ) : ℂ)
        = -((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) *
            ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) *
              ((2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2) : ℝ) : ℂ)) := by ring
      _ = -((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) *
            ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi) *
              (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2)) := by rw [← hden_eq]
      _ = -((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) * (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2) *
            ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)) := by ring
  rw [hquot, div_ofReal_re]
  have hnum_re : (-((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) *
      (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2)).re =
      (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) := by
    have hrew : -((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) *
        (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2) =
        ((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) *
          (((ξ / 2 : ℝ) : ℂ) + (q : ℂ) * Complex.I) := by push_cast; ring
    rw [hrew, Complex.mul_re]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hnum_re]

/-- Explicit real integral formula for `psiMainDerivIntegrand` at `ξ = 0` and `z ≠ 0`:
`-log(1 + z² q² exp(-2 q²)) / (4π z q²)`. -/
theorem psiMainDerivIntegrand_xi_zero_of_ne_zero {z q : ℝ} (hz : z ≠ 0) (hq : q ≠ 0) :
    psiMainDerivIntegrand 0 z q =
      -Real.log (1 + z ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2)) / (4 * Real.pi * z * q ^ 2) := by
  rw [psiMainDerivIntegrand_of_ne_zero_kDir hz]
  have harg : 1 - (z : ℂ) * kDir 0 q =
      ((1 : ℝ) : ℂ) - ((z * q * Real.exp (-q ^ 2) : ℝ) : ℂ) * Complex.I := by
    rw [kDir_eq_ofReal, i_mul_sub_half_eq]
    rw [show -q ^ 2 - (0 : ℝ) ^ 2 / 4 = -q ^ 2 by ring]
    push_cast; ring
  have hden : (z : ℂ) * (Complex.I * (q : ℂ) - ((0 : ℝ) : ℂ) / 2) ^ 2 * (2 * Real.pi) =
      ((-2 * Real.pi * z * q ^ 2 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_zero, zero_div, sub_zero]
    calc (z : ℂ) * (Complex.I * (q : ℂ)) ^ 2 * (2 * Real.pi)
        = (z : ℂ) * (q : ℂ) ^ 2 * Complex.I ^ 2 * (2 * Real.pi) := by ring
      _ = (z : ℂ) * (q : ℂ) ^ 2 * (-1) * (2 * Real.pi) := by rw [Complex.I_sq]
      _ = ((-2 * Real.pi * z * q ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [harg, hden, div_ofReal_re, Complex.log_re]
  have hnorm_sq : ‖((1 : ℝ) : ℂ) - ((z * q * Real.exp (-q ^ 2) : ℝ) : ℂ) * Complex.I‖ =
      Real.sqrt (1 + z ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2)) := by
    have hns : Complex.normSq
        (((1 : ℝ) : ℂ) - ((z * q * Real.exp (-q ^ 2) : ℝ) : ℂ) * Complex.I) =
        1 + z ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2) := by
      rw [sub_eq_add_neg, ← neg_mul, ← Complex.ofReal_neg, Complex.normSq_add_mul_I]
      have hexp : (Real.exp (-q ^ 2)) ^ 2 = Real.exp (-2 * q ^ 2) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [one_pow, neg_sq, mul_pow, mul_pow, hexp]
    rw [Complex.norm_def, hns]
  rw [hnorm_sq, Real.log_sqrt (by positivity)]
  ring

/-- Symmetry in `q`: `psiMainDerivIntegrand ξ z (-q) = psiMainDerivIntegrand ξ z q`. -/
theorem psiMainDerivIntegrand_neg_q (ξ z q : ℝ) :
    psiMainDerivIntegrand ξ z (-q) = psiMainDerivIntegrand ξ z q := by
  by_cases hz : z = 0
  · subst hz
    simp only [psiMainDerivIntegrand_zero_z, neg_sq]
  · by_cases hq : q = 0
    · subst hq; simp
    · rw [psiMainDerivIntegrand_of_ne_zero_kDir hz, psiMainDerivIntegrand_of_ne_zero_kDir hz]
      have hden_conj_lin : Complex.I * ((-q : ℝ) : ℂ) - (ξ : ℂ) / 2 =
          starRingEnd ℂ (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) := by
        rw [i_mul_sub_half_eq, i_mul_sub_half_eq, map_add, map_mul, Complex.conj_ofReal,
          Complex.conj_ofReal, Complex.conj_I]
        push_cast; ring
      have hconj_k : kDir ξ (-q) = starRingEnd ℂ (kDir ξ q) := by
        rw [kDir_eq_ofReal, kDir_eq_ofReal, neg_sq, hden_conj_lin, map_mul, Complex.conj_ofReal]
      have hconj_arg : 1 - (z : ℂ) * kDir ξ (-q) = starRingEnd ℂ (1 - (z : ℂ) * kDir ξ q) := by
        rw [hconj_k, map_sub, map_one, map_mul, Complex.conj_ofReal]
      have h1w : 1 - (z : ℂ) * kDir ξ q ∈ Complex.slitPlane :=
        one_sub_mul_kDir_mem_slitPlane hq ξ z
      have harg_ne_pi : (1 - (z : ℂ) * kDir ξ q).arg ≠ Real.pi := by
        intro hpi
        rw [Complex.arg_eq_pi_iff] at hpi
        rcases Complex.mem_slitPlane_iff.mp h1w with hre | him
        · linarith [hpi.1]
        · exact him hpi.2
      have hconj_den :
          (z : ℂ) * (Complex.I * ((-q : ℝ) : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi) =
          starRingEnd ℂ ((z : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)) := by
        rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
        simp only [map_mul, map_pow, Complex.conj_ofReal, hden_conj_lin]
      rw [hconj_arg, Complex.log_conj (1 - (z : ℂ) * kDir ξ q) harg_ne_pi, hconj_den,
        ← map_div₀ (starRingEnd ℂ), Complex.conj_re]

private lemma aestronglyMeasurable_of_continuousOn_compl_zero {f : ℝ → ℝ}
    (hcont : ContinuousOn f ({0}ᶜ)) :
    AEStronglyMeasurable f volume := by
  have hvol : volume.restrict ({0}ᶜ : Set ℝ) = volume :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simp)
  rw [← hvol]
  exact hcont.aestronglyMeasurable isOpen_compl_singleton.measurableSet

/-- Continuity of `psiMainDerivIntegrand ξ z` on `{0}ᶜ` for `ξ > 0` and any `z : ℝ`. -/
theorem continuousOn_psiMainDerivIntegrand_compl_zero {ξ : ℝ} (hξ : 0 < ξ) (z : ℝ) :
    ContinuousOn (psiMainDerivIntegrand ξ z) ({0}ᶜ) := by
  intro q hq
  have hq0 : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
  by_cases hz : z = 0
  · subst hz
    have hfun : psiMainDerivIntegrand ξ 0 = fun s : ℝ ↦
        (ξ / 2) * Real.exp (-s ^ 2 - ξ ^ 2 / 4) / (2 * Real.pi * (s ^ 2 + (ξ / 2) ^ 2)) :=
      funext (psiMainDerivIntegrand_zero_z ξ)
    rw [hfun]
    have hden_ne : 2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2) ≠ 0 := by positivity
    have hnum_c : Continuous fun s : ℝ ↦ (ξ / 2) * Real.exp (-s ^ 2 - ξ ^ 2 / 4) := by fun_prop
    have hden_c : Continuous fun s : ℝ ↦ 2 * Real.pi * (s ^ 2 + (ξ / 2) ^ 2) := by fun_prop
    exact (hnum_c.continuousAt.div hden_c.continuousAt hden_ne).continuousWithinAt
  · have h1w : 1 - (z : ℂ) * kDir ξ q ∈ Complex.slitPlane :=
      one_sub_mul_kDir_mem_slitPlane hq0 ξ z
    have harg_c : Continuous fun s : ℝ ↦ 1 - (z : ℂ) * kDir ξ s := by
      unfold kDir; fun_prop
    have hlog : ContinuousAt
        (fun s : ℝ ↦ Complex.log (1 - (z : ℂ) * kDir ξ s)) q :=
      ContinuousAt.comp (g := Complex.log) (f := fun s : ℝ ↦ 1 - (z : ℂ) * kDir ξ s)
        (Complex.hasDerivAt_log h1w).continuousAt harg_c.continuousAt
    have hden_ne : (z : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi) ≠ 0 :=
      mul_ne_zero
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr hz)
          (pow_ne_zero 2 (i_mul_sub_half_ne_zero hξ.ne' q)))
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hfun : psiMainDerivIntegrand ξ z = fun s : ℝ ↦
        (Complex.log (1 - (z : ℂ) * kDir ξ s) /
          ((z : ℂ) * (Complex.I * (s : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi))).re :=
      funext (psiMainDerivIntegrand_of_ne_zero_kDir hz ξ)
    rw [hfun]
    have hden_c : Continuous fun s : ℝ ↦
        (z : ℂ) * (Complex.I * (s : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi) := by fun_prop
    exact (Complex.continuous_re.continuousAt.comp
      (hlog.div hden_c.continuousAt hden_ne)).continuousWithinAt

private lemma exists_bound_psiMainDerivIntegrand {ξ z₀ : ℝ} (hξ : 0 < ξ) (δ : ℝ) (hδ : 0 < δ)
    (hz_lb : ∀ z ∈ Metric.ball z₀ δ, |z₀| / 2 ≤ |z|) (hz₀ : z₀ ≠ 0) :
    ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ q ∂volume, ∀ z ∈ Metric.ball z₀ δ, ‖psiMainDerivIntegrand ξ z q‖ ≤ bound q := by
  let M : ℝ := |z₀| + δ + 1
  have hM_pos : 0 < M := by positivity
  let Q : ℝ := max 1 (Real.sqrt (2 * Real.log (2 * M + 2)))
  have hQ_exp : M * Real.exp (-Q ^ 2 / 2) ≤ 1 / 2 := by
    have hsq : Real.sqrt (2 * Real.log (2 * M + 2)) ≤ Q := le_max_right _ _
    have h2 : 2 * Real.log (2 * M + 2) ≤ Q ^ 2 := by
      have hlog_nn : 0 ≤ 2 * Real.log (2 * M + 2) := by
        have : (1 : ℝ) ≤ 2 * M + 2 := by linarith
        exact mul_nonneg zero_le_two (Real.log_nonneg this)
      calc 2 * Real.log (2 * M + 2) = (Real.sqrt (2 * Real.log (2 * M + 2))) ^ 2 :=
            (Real.sq_sqrt hlog_nn).symm
        _ ≤ Q ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * Real.log (2 * M + 2))]) hsq
    have h3 : Real.exp (-Q ^ 2 / 2) ≤ (2 * M + 2)⁻¹ := by
      rw [← Real.exp_log (by linarith : 0 < 2 * M + 2), ← Real.exp_neg, Real.exp_le_exp]
      linarith
    calc M * Real.exp (-Q ^ 2 / 2)
        ≤ M * (2 * M + 2)⁻¹ := mul_le_mul_of_nonneg_left h3 hM_pos.le
      _ ≤ 1 / 2 := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) two_pos]
          linarith
  have hz_pos_lo : 0 < |z₀| / 2 := half_pos (abs_pos.mpr hz₀)
  let c₀ : ℝ := (|z₀| / 2) * Real.exp (-Q ^ 2 - ξ ^ 2 / 4)
  have hc₀_pos : 0 < c₀ := by positivity
  let M₁ : ℝ := 1 + M
  let denMin : ℝ := (|z₀| / 2) * (ξ / 2) ^ 2 * (2 * Real.pi)
  have hdenMin_pos : 0 < denMin := by positivity
  let C₁ : ℝ := (max |Real.log c₀| |Real.log M₁| + Real.pi) / denMin
  let C₂ : ℝ := (3 / 2) * M / denMin
  let bound : ℝ → ℝ := fun q ↦
    Set.indicator (Set.Icc (-Q) Q) (fun q ↦ C₁ + |(Real.log |q|)| / denMin) q +
      C₂ * Real.exp (-q ^ 2 / 2)
  refine ⟨bound, ?_, ?_⟩
  · have hint_const : IntegrableOn (fun _ : ℝ ↦ C₁) (Set.Icc (-Q) Q) :=
      continuousOn_const.integrableOn_Icc
    have hint_log_abs :
        IntegrableOn (fun q : ℝ ↦ |(Real.log |q|)| / denMin) (Set.Icc (-Q) Q) := by
      have hQ0 : 0 ≤ Q := le_trans zero_le_one (le_max_left _ _)
      have hsub : Set.Icc (-Q) Q = Set.Icc (-Q) 0 ∪ Set.Icc 0 Q :=
        (Set.Icc_union_Icc_eq_Icc (by linarith) hQ0).symm
      rw [hsub]
      refine IntegrableOn.union ?_ ?_
      · have h0 := (intervalIntegrable_iff_integrableOn_Icc_of_le hQ0).mp
          (intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := Q))
        have h1 := h0.comp_neg
        have hpre : -Set.Icc (0 : ℝ) Q = Set.Icc (-Q) 0 := by
          ext x
          simp only [Set.mem_neg, Set.mem_Icc]
          constructor <;> intro ⟨hx1, hx2⟩ <;> exact ⟨by linarith, by linarith⟩
        rw [hpre] at h1
        have hae : EqOn (fun q : ℝ ↦ |Real.log (-q)| / denMin)
            (fun q : ℝ ↦ |(Real.log |q|)| / denMin) (Set.Icc (-Q) 0) :=
          fun q hq ↦ by dsimp only; rw [abs_of_nonpos hq.2]
        exact IntegrableOn.congr_fun (h1.abs.div_const denMin) hae measurableSet_Icc
      · have h0 := (intervalIntegrable_iff_integrableOn_Icc_of_le hQ0).mp
          (intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := Q))
        have hae : EqOn (fun q : ℝ ↦ |Real.log q| / denMin)
            (fun q : ℝ ↦ |(Real.log |q|)| / denMin) (Set.Icc 0 Q) :=
          fun q hq ↦ by dsimp only; rw [abs_of_nonneg hq.1]
        exact IntegrableOn.congr_fun (h0.abs.div_const denMin) hae measurableSet_Icc
    have hint_ind : Integrable
        (Set.indicator (Set.Icc (-Q) Q) (fun q ↦ C₁ + |(Real.log |q|)| / denMin)) :=
      (integrable_indicator_iff measurableSet_Icc).mpr (hint_const.add hint_log_abs)
    have hint_gauss : Integrable (fun q : ℝ ↦ C₂ * Real.exp (-q ^ 2 / 2)) :=
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
        (Filter.Eventually.of_forall fun q ↦ by ring_nf)).const_mul C₂
    exact hint_ind.add hint_gauss
  · have hae : ∀ᵐ q : ℝ ∂volume, q ≠ 0 := by rw [ae_iff]; simp
    refine hae.mono fun q hq0 z hz ↦ ?_
    have hz_dist : |z - z₀| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.mp hz
    have hz_abs_hi : |z| ≤ M := by
      have := abs_sub_abs_le_abs_sub z z₀
      dsimp only [M]; linarith
    have hz_abs_lo : |z₀| / 2 ≤ |z| := hz_lb z hz
    have hz_ne : z ≠ 0 := abs_pos.mp (hz_pos_lo.trans_le hz_abs_lo)
    rw [Real.norm_eq_abs, psiMainDerivIntegrand_of_ne_zero_kDir hz_ne]
    have hden_ge : denMin ≤ ‖(z : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 *
        (2 * Real.pi)‖ := by
      have h2pi : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [h2pi, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have hnorm_q : (ξ / 2) ^ 2 ≤ ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 := by
        rw [norm_i_mul_sub_half_sq]; nlinarith [sq_nonneg q]
      dsimp only [denMin]
      gcongr
    have hre_le : |(Complex.log (1 - (z : ℂ) * kDir ξ q) /
        ((z : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi))).re| ≤
        ‖Complex.log (1 - (z : ℂ) * kDir ξ q)‖ / denMin := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hdenMin_pos hden_ge
    refine hre_le.trans ?_
    dsimp only [bound]
    by_cases hq_mem : q ∈ Set.Icc (-Q) Q
    · rw [Set.indicator_of_mem hq_mem]
      have hnorm_hi : ‖1 - (z : ℂ) * kDir ξ q‖ ≤ M₁ := by
        calc ‖1 - (z : ℂ) * kDir ξ q‖
            ≤ ‖(1 : ℂ)‖ + ‖(z : ℂ) * kDir ξ q‖ := norm_sub_le _ _
          _ ≤ 1 + |z| * ‖kDir ξ q‖ := by
              rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 1 + M * 1 := by gcongr; exact norm_kDir_le_one ξ q
          _ = M₁ := by dsimp only [M₁]; ring
      have hnorm_lo : c₀ * |q| ≤ ‖1 - (z : ℂ) * kDir ξ q‖ := by
        have him : c₀ * |q| ≤ |((1 - (z : ℂ) * kDir ξ q)).im| := by
          simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg, mul_kDir_im, abs_mul]
          have hexp_ge : Real.exp (-Q ^ 2 - ξ ^ 2 / 4) ≤ Real.exp (-q ^ 2 - ξ ^ 2 / 4) := by
            apply Real.exp_le_exp.mpr
            have hq_sq : q ^ 2 ≤ Q ^ 2 := by
              have hq_abs : |q| ≤ Q := abs_le.mpr hq_mem
              rw [← sq_abs q]
              nlinarith [abs_nonneg q]
            linarith
          rw [abs_of_pos (Real.exp_pos _)]
          dsimp only [c₀]
          calc (|z₀| / 2) * Real.exp (-Q ^ 2 - ξ ^ 2 / 4) * |q|
              ≤ |z| * Real.exp (-q ^ 2 - ξ ^ 2 / 4) * |q| := by gcongr
            _ = |z| * |q| * Real.exp (-q ^ 2 - ξ ^ 2 / 4) := by ring
        exact him.trans (Complex.abs_im_le_norm _)
      have hnorm_pos : 0 < ‖1 - (z : ℂ) * kDir ξ q‖ :=
        (mul_pos hc₀_pos (abs_pos.mpr hq0)).trans_le hnorm_lo
      have hlog_re : |Real.log ‖1 - (z : ℂ) * kDir ξ q‖| ≤
          max |Real.log c₀| |Real.log M₁| + |(Real.log |q|)| := by
        have hlo_log : Real.log c₀ + Real.log |q| ≤ Real.log ‖1 - (z : ℂ) * kDir ξ q‖ := by
          rw [← Real.log_mul hc₀_pos.ne' (abs_pos.mpr hq0).ne']
          exact Real.log_le_log (mul_pos hc₀_pos (abs_pos.mpr hq0)) hnorm_lo
        have hhi_log : Real.log ‖1 - (z : ℂ) * kDir ξ q‖ ≤ Real.log M₁ :=
          Real.log_le_log hnorm_pos hnorm_hi
        rw [abs_le]
        constructor
        · have := neg_abs_le (Real.log c₀)
          have := neg_abs_le (Real.log |q|)
          linarith [le_max_left |Real.log c₀| |Real.log M₁|]
        · have := le_abs_self (Real.log M₁)
          have := abs_nonneg (Real.log |q|)
          linarith [le_max_right |Real.log c₀| |Real.log M₁|]
      have hlog_norm : ‖Complex.log (1 - (z : ℂ) * kDir ξ q)‖ ≤
          max |Real.log c₀| |Real.log M₁| + Real.pi + |(Real.log |q|)| := by
        have hdecomp : Complex.log (1 - (z : ℂ) * kDir ξ q) =
            (Real.log ‖1 - (z : ℂ) * kDir ξ q‖ : ℂ) +
              (Complex.arg (1 - (z : ℂ) * kDir ξ q) : ℂ) * Complex.I := by
          rw [← Complex.log_re, ← Complex.log_im, Complex.re_add_im]
        calc ‖Complex.log (1 - (z : ℂ) * kDir ξ q)‖
            ≤ ‖(Real.log ‖1 - (z : ℂ) * kDir ξ q‖ : ℂ)‖ +
                ‖(Complex.arg (1 - (z : ℂ) * kDir ξ q) : ℂ) * Complex.I‖ := by
              rw [hdecomp]; exact norm_add_le _ _
          _ = |Real.log ‖1 - (z : ℂ) * kDir ξ q‖| + |Complex.arg (1 - (z : ℂ) * kDir ξ q)| := by
              rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
                Complex.norm_real, Real.norm_eq_abs]
          _ ≤ (max |Real.log c₀| |Real.log M₁| + |(Real.log |q|)|) + Real.pi :=
              add_le_add hlog_re (Complex.abs_arg_le_pi _)
          _ = max |Real.log c₀| |Real.log M₁| + Real.pi + |(Real.log |q|)| := by ring
      have hleft : ‖Complex.log (1 - (z : ℂ) * kDir ξ q)‖ / denMin ≤
          C₁ + |(Real.log |q|)| / denMin := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right hlog_norm hdenMin_pos.le
      have htail_nn : 0 ≤ C₂ * Real.exp (-q ^ 2 / 2) := by positivity
      linarith
    · rw [Set.indicator_of_notMem hq_mem, zero_add]
      have hq_gt : Q < |q| := by
        by_contra hle; push Not at hle
        exact hq_mem (abs_le.mp hle)
      have hw_le : ‖-(z : ℂ) * kDir ξ q‖ ≤ 1 / 2 := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        have hexp_le : Real.exp (-q ^ 2 / 2) ≤ Real.exp (-Q ^ 2 / 2) := by
          apply Real.exp_le_exp.mpr
          have hsq : Q ^ 2 ≤ q ^ 2 := by
            have hQ_nn : 0 ≤ Q := le_trans zero_le_one (le_max_left _ _)
            rw [← sq_abs q]
            nlinarith [hq_gt.le]
          linarith
        calc |z| * ‖kDir ξ q‖
            ≤ M * Real.exp (-q ^ 2 / 2) :=
              mul_le_mul hz_abs_hi (norm_kDir_le_exp_neg_half_sq ξ q) (norm_nonneg _) hM_pos.le
          _ ≤ M * Real.exp (-Q ^ 2 / 2) := mul_le_mul_of_nonneg_left hexp_le hM_pos.le
          _ ≤ 1 / 2 := hQ_exp
      have hlog := Complex.norm_log_one_add_half_le_self hw_le
      rw [show (1 : ℂ) + -(z : ℂ) * kDir ξ q = 1 - (z : ℂ) * kDir ξ q by ring] at hlog
      have hlog2 : ‖Complex.log (1 - (z : ℂ) * kDir ξ q)‖ ≤
          (3 / 2) * M * Real.exp (-q ^ 2 / 2) := by
        refine hlog.trans ?_
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        calc (3 / 2) * (|z| * ‖kDir ξ q‖)
            ≤ (3 / 2) * (M * Real.exp (-q ^ 2 / 2)) := by
              gcongr
              exact norm_kDir_le_exp_neg_half_sq ξ q
          _ = (3 / 2) * M * Real.exp (-q ^ 2 / 2) := by ring
      calc ‖Complex.log (1 - (z : ℂ) * kDir ξ q)‖ / denMin
          ≤ ((3 / 2) * M * Real.exp (-q ^ 2 / 2)) / denMin :=
            div_le_div_of_nonneg_right hlog2 hdenMin_pos.le
        _ = C₂ * Real.exp (-q ^ 2 / 2) := by dsimp only [C₂]; ring

/-- Integrability of `psiMainDerivIntegrand ξ z` on `ℝ` for every `ξ > 0` and `z : ℝ`. -/
theorem integrable_psiMainDerivIntegrand {ξ : ℝ} (hξ : 0 < ξ) (z : ℝ) :
    Integrable (psiMainDerivIntegrand ξ z) := by
  by_cases hz : z = 0
  · subst hz
    have hfun : psiMainDerivIntegrand ξ 0 = fun q : ℝ ↦
        (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2)) :=
      funext (psiMainDerivIntegrand_zero_z ξ)
    rw [hfun]
    let C : ℝ := (ξ / 2) / (2 * Real.pi * (ξ / 2) ^ 2)
    have hdom : Integrable (fun q : ℝ ↦ C * Real.exp (-q ^ 2)) :=
      ((integrable_exp_neg_mul_sq zero_lt_one).congr
        (Filter.Eventually.of_forall fun q ↦ by ring_nf)).const_mul C
    have hcont : Continuous fun q : ℝ ↦
        (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2)) :=
      (by fun_prop : Continuous fun q : ℝ ↦ (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4)).div
        (by fun_prop) fun q ↦ by positivity
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hexp : Real.exp (-q ^ 2 - ξ ^ 2 / 4) ≤ Real.exp (-q ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ξ])
    have hden : 2 * Real.pi * (ξ / 2) ^ 2 ≤ 2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2) := by
      nlinarith [sq_nonneg q, Real.pi_pos]
    calc (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2))
        ≤ (ξ / 2) * Real.exp (-q ^ 2) / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2)) := by gcongr
      _ ≤ (ξ / 2) * Real.exp (-q ^ 2) / (2 * Real.pi * (ξ / 2) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = C * Real.exp (-q ^ 2) := by dsimp only [C]; ring
  · obtain ⟨bound, hbound_int, hbound_ae⟩ := exists_bound_psiMainDerivIntegrand hξ (|z| / 2)
      (half_pos (abs_pos.mpr hz))
      (fun y hy ↦ by
        have hyd : |y - z| < |z| / 2 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hy
        have := abs_sub_abs_le_abs_sub z y
        linarith [abs_sub_comm y z]) hz
    exact hbound_int.mono'
      (aestronglyMeasurable_of_continuousOn_compl_zero
        (continuousOn_psiMainDerivIntegrand_compl_zero hξ z))
      (hbound_ae.mono fun q hq ↦ hq z (Metric.mem_ball_self (half_pos (abs_pos.mpr hz))))

private lemma abs_psiMainDerivIntegrand_zero_le {x q : ℝ} (hq : q ≠ 0) :
    ‖psiMainDerivIntegrand 0 x q‖ ≤ |x| / (4 * Real.pi) * Real.exp (-2 * q ^ 2) := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [Real.norm_eq_abs, psiMainDerivIntegrand_xi_zero_z, abs_zero]
    positivity
  · rw [Real.norm_eq_abs, psiMainDerivIntegrand_xi_zero_of_ne_zero hx0 hq, abs_div, abs_neg]
    have harg_ge1 : 1 ≤ 1 + x ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2) := by
      have : 0 ≤ x ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2) := by positivity
      linarith
    have hlog_nn : 0 ≤ Real.log (1 + x ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2)) :=
      Real.log_nonneg harg_ge1
    have hlog_le : Real.log (1 + x ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2)) ≤
        x ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2) := by
      have := Real.log_le_sub_one_of_pos
        (by positivity : 0 < 1 + x ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2))
      linarith
    rw [abs_of_nonneg hlog_nn]
    have hden_pos : 0 < 4 * Real.pi * |x| * q ^ 2 := by
      have := Real.pi_pos; have := abs_pos.mpr hx0; have := sq_pos_iff.mpr hq; positivity
    have hden_abs : |4 * Real.pi * x * q ^ 2| = 4 * Real.pi * |x| * q ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos Real.pi_pos, abs_of_nonneg (sq_nonneg q)]
    rw [hden_abs]
    calc Real.log (1 + x ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2)) / (4 * Real.pi * |x| * q ^ 2)
        ≤ (x ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2)) / (4 * Real.pi * |x| * q ^ 2) :=
          div_le_div_of_nonneg_right hlog_le hden_pos.le
      _ = |x| / (4 * Real.pi) * Real.exp (-2 * q ^ 2) := by
          rw [← sq_abs x]
          field_simp [abs_ne_zero.mpr hx0, hq, Real.pi_ne_zero]

/-- Integrability of `psiMainDerivIntegrand 0 z` on `ℝ` for every `z : ℝ`. -/
theorem integrable_psiMainDerivIntegrand_zero (z : ℝ) :
    Integrable (psiMainDerivIntegrand 0 z) := by
  by_cases hz : z = 0
  · subst hz
    have hfun : psiMainDerivIntegrand 0 0 = fun _ ↦ 0 := funext psiMainDerivIntegrand_xi_zero_z
    rw [hfun]; exact integrable_zero ℝ ℝ volume
  · have hae : ∀ᵐ q : ℝ ∂volume, q ≠ 0 := by rw [ae_iff]; simp
    have hcont : ContinuousOn (psiMainDerivIntegrand 0 z) ({0}ᶜ) := by
      have hfun : EqOn (psiMainDerivIntegrand 0 z)
          (fun s : ℝ ↦ -Real.log (1 + z ^ 2 * s ^ 2 * Real.exp (-2 * s ^ 2)) /
            (4 * Real.pi * z * s ^ 2)) ({0}ᶜ) :=
        fun s hs ↦ psiMainDerivIntegrand_xi_zero_of_ne_zero hz
          (Set.mem_compl_singleton_iff.mp hs)
      refine ContinuousOn.congr ?_ hfun
      intro q hq
      have hq0 : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
      have hden_ne : 4 * Real.pi * z * q ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hz)
          (pow_ne_zero 2 hq0)
      have harg_c : ContinuousAt (fun s : ℝ ↦ 1 + z ^ 2 * s ^ 2 * Real.exp (-2 * s ^ 2)) q := by
        fun_prop
      have hlog_c : ContinuousAt
          (fun s : ℝ ↦ -Real.log (1 + z ^ 2 * s ^ 2 * Real.exp (-2 * s ^ 2))) q :=
        (harg_c.log (by positivity)).neg
      have hden_c : Continuous fun s : ℝ ↦ 4 * Real.pi * z * s ^ 2 := by fun_prop
      exact (hlog_c.div hden_c.continuousAt hden_ne).continuousWithinAt
    let C : ℝ := |z| / (4 * Real.pi)
    have hdom : Integrable (fun q : ℝ ↦ C * Real.exp (-2 * q ^ 2)) :=
      (integrable_exp_neg_mul_sq two_pos).const_mul C
    refine hdom.mono' (aestronglyMeasurable_of_continuousOn_compl_zero hcont)
      (hae.mono fun q hq0 ↦ ?_)
    exact abs_psiMainDerivIntegrand_zero_le hq0

/-! ### 2. Global differentiability of `psiMainBranch` on `ℝ` -/

private lemma hasDerivAt_psiMainIntegrand_of_pos {ξ : ℝ} (hξ : 0 < ξ) {q : ℝ} (hq : q ≠ 0)
    (z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ psiMainIntegrand ξ x q) (psiMainDerivIntegrand ξ z q) z := by
  have hfun : (fun x : ℝ ↦ psiMainIntegrand ξ x q) = fun x : ℝ ↦
      (-TauCeti.Polylog.polylog 2 ((x : ℂ) * kDir ξ q) /
        ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi))).re := by
    funext x; rw [psiMainIntegrand_def, kDir, mul_assoc]
  rw [hfun]
  have hlin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * kDir ξ q) (1 * kDir ξ q) z :=
    (Complex.ofRealCLM.hasDerivAt).mul_const (kDir ξ q)
  simp only [one_mul] at hlin
  by_cases hz : z = 0
  · subst hz
    have hpoly : HasDerivAt (TauCeti.Polylog.polylog 2) 1 (((0 : ℝ) : ℂ) * kDir ξ q) := by
      simpa using TauCeti.Polylog.hasDerivAt_polylog_two_zero
    have hcomp := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hpoly.comp (0 : ℝ) hlin).neg.div_const
        ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)))
    refine hcomp.congr_deriv ?_
    rw [psiMainDerivIntegrand_zero_z, Complex.reCLM_apply, one_mul, ← neg_kDir_div_re hξ q]
  · have hw0 : (z : ℂ) * kDir ξ q ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hz) (kDir_ne_zero_of_ne_zero hq ξ)
    have hw_slit : 1 - (z : ℂ) * kDir ξ q ∈ Complex.slitPlane :=
      one_sub_mul_kDir_mem_slitPlane hq ξ z
    have hpoly := TauCeti.Polylog.hasDerivAt_polylog_two hw_slit hw0
    have hcomp := Complex.reCLM.hasFDerivAt.comp_hasDerivAt z
      ((hpoly.comp z hlin).neg.div_const
        ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)))
    refine hcomp.congr_deriv ?_
    rw [psiMainDerivIntegrand_of_ne_zero_kDir hz, Complex.reCLM_apply]
    congr 1
    have hker_ne : kDir ξ q ≠ 0 := kDir_ne_zero_of_ne_zero hq ξ
    field_simp [Complex.ofReal_ne_zero.mpr hz, hker_ne]

private lemma hasDerivAt_psiMainIntegrand_xi_zero {q : ℝ} (hq : q ≠ 0) (z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ psiMainIntegrand 0 x q) (psiMainDerivIntegrand 0 z q) z := by
  have hfun : (fun x : ℝ ↦ psiMainIntegrand 0 x q) = fun x : ℝ ↦
      (-TauCeti.Polylog.polylog 2 ((x : ℂ) * kDir 0 q) /
        ((Complex.I * (q : ℂ) - ((0 : ℝ) : ℂ) / 2) ^ 2 * (2 * Real.pi))).re := by
    funext x; rw [psiMainIntegrand_def, kDir, mul_assoc]
  rw [hfun]
  have hlin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * kDir 0 q) (1 * kDir 0 q) z :=
    (Complex.ofRealCLM.hasDerivAt).mul_const (kDir 0 q)
  simp only [one_mul] at hlin
  by_cases hz : z = 0
  · subst hz
    have hpoly : HasDerivAt (TauCeti.Polylog.polylog 2) 1 (((0 : ℝ) : ℂ) * kDir 0 q) := by
      simpa using TauCeti.Polylog.hasDerivAt_polylog_two_zero
    have hcomp := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hpoly.comp (0 : ℝ) hlin).neg.div_const
        ((Complex.I * (q : ℂ) - ((0 : ℝ) : ℂ) / 2) ^ 2 * (2 * Real.pi)))
    refine hcomp.congr_deriv ?_
    rw [psiMainDerivIntegrand_xi_zero_z, Complex.reCLM_apply, one_mul]
    have hker0 : kDir 0 q = ((q * Real.exp (-q ^ 2) : ℝ) : ℂ) * Complex.I := by
      rw [kDir_eq_ofReal, i_mul_sub_half_eq,
        show -q ^ 2 - (0 : ℝ) ^ 2 / 4 = -q ^ 2 by ring,
        show (-0 / 2 : ℝ) = 0 by ring]
      simp only [Complex.ofReal_zero, zero_add]
      push_cast; ring
    have hden0 : (Complex.I * (q : ℂ) - ((0 : ℝ) : ℂ) / 2) ^ 2 * (2 * Real.pi) =
        ((-2 * Real.pi * q ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_zero, zero_div, sub_zero]
      calc (Complex.I * (q : ℂ)) ^ 2 * (2 * Real.pi)
          = (q : ℂ) ^ 2 * Complex.I ^ 2 * (2 * Real.pi) := by ring
        _ = (q : ℂ) ^ 2 * (-1) * (2 * Real.pi) := by rw [Complex.I_sq]
        _ = ((-2 * Real.pi * q ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hker0, hden0, div_ofReal_re]
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  · have hw0 : (z : ℂ) * kDir 0 q ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hz) (kDir_ne_zero_of_ne_zero hq 0)
    have hw_slit : 1 - (z : ℂ) * kDir 0 q ∈ Complex.slitPlane :=
      one_sub_mul_kDir_mem_slitPlane hq 0 z
    have hpoly := TauCeti.Polylog.hasDerivAt_polylog_two hw_slit hw0
    have hcomp := Complex.reCLM.hasFDerivAt.comp_hasDerivAt z
      ((hpoly.comp z hlin).neg.div_const
        ((Complex.I * (q : ℂ) - ((0 : ℝ) : ℂ) / 2) ^ 2 * (2 * Real.pi)))
    refine hcomp.congr_deriv ?_
    rw [psiMainDerivIntegrand_of_ne_zero_kDir hz, Complex.reCLM_apply]
    congr 1
    have hker_ne : kDir 0 q ≠ 0 := kDir_ne_zero_of_ne_zero hq 0
    field_simp [Complex.ofReal_ne_zero.mpr hz, hker_ne]

private lemma integrable_psiMainIntegrand_xi_zero (z : ℝ) :
    Integrable (psiMainIntegrand 0 z) := by
  have hae : ∀ᵐ q : ℝ ∂volume, q ≠ 0 := by rw [ae_iff]; simp
  let C : ℝ := (1 + (2 + Real.pi ^ 2 / 6 + (1 / 2) * (|z| + Real.pi) ^ 2)) *
    (z ^ 2 + |z| ^ 2) / (2 * Real.pi)
  have hdom : Integrable (fun q : ℝ ↦ C * Real.exp (-q ^ 2)) :=
    ((integrable_exp_neg_mul_sq zero_lt_one).congr
      (Filter.Eventually.of_forall fun q ↦ by ring_nf)).const_mul C
  have hcont : ContinuousOn (psiMainIntegrand 0 z) ({0}ᶜ) := by
    intro q hq
    have hq0 : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
    by_cases hz : z = 0
    · subst hz
      have hfun : psiMainIntegrand 0 0 = fun _ ↦ 0 := funext (psiMainIntegrand_zero_z 0)
      rw [hfun]; exact continuousOn_const q hq
    · have h1w : 1 - (z : ℂ) * kDir 0 q ∈ Complex.slitPlane :=
        one_sub_mul_kDir_mem_slitPlane hq0 0 z
      have hopen : IsOpen {w : ℂ | 1 - w ∈ Complex.slitPlane} :=
        Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)
      have hpoly_cont : ContinuousAt
          (fun s : ℝ ↦ TauCeti.Polylog.polylog 2 ((z : ℂ) * kDir 0 s)) q :=
        (TauCeti.Polylog.continuousOn_polylog_two_slit.continuousAt (hopen.mem_nhds h1w)).comp
          (g := TauCeti.Polylog.polylog 2) (f := fun s : ℝ ↦ (z : ℂ) * kDir 0 s)
          (by unfold kDir; fun_prop)
      have hden_ne : (Complex.I * (q : ℂ) - ((0 : ℝ) : ℂ) / 2) ^ 2 * (2 * Real.pi) ≠ 0 := by
        simp only [Complex.ofReal_zero, zero_div, sub_zero]
        exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero Complex.I_ne_zero
          (Complex.ofReal_ne_zero.mpr hq0)))
          (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      have hfun : psiMainIntegrand 0 z = fun s : ℝ ↦
          (-TauCeti.Polylog.polylog 2 ((z : ℂ) * kDir 0 s) /
            ((Complex.I * (s : ℂ) - ((0 : ℝ) : ℂ) / 2) ^ 2 * (2 * Real.pi))).re := by
        funext s; rw [psiMainIntegrand_def, kDir, mul_assoc]
      rw [hfun]
      have hden_c : Continuous fun s : ℝ ↦
          (Complex.I * (s : ℂ) - ((0 : ℝ) : ℂ) / 2) ^ 2 * (2 * Real.pi) := by fun_prop
      exact (Complex.continuous_re.continuousAt.comp
        (hpoly_cont.neg.div hden_c.continuousAt hden_ne)).continuousWithinAt
  have hbound : ∀ᵐ q : ℝ ∂volume, ‖psiMainIntegrand 0 z q‖ ≤ C * Real.exp (-q ^ 2) := by
    refine hae.mono fun q hq0 ↦ ?_
    by_cases hz : z = 0
    · subst hz; simp [psiMainIntegrand_zero_z, C]
    · have hk : (Complex.I * (q : ℂ) - ((0 : ℝ) : ℂ) / 2) *
          Complex.exp (-((q : ℂ) ^ 2 + ((0 : ℝ) : ℂ) ^ 2 / 4)) = kDir 0 q := rfl
      rw [psiMainIntegrand_def, mul_assoc, hk]
      have hden0 : (Complex.I * (q : ℂ) - ((0 : ℝ) : ℂ) / 2) ^ 2 * (2 * Real.pi) =
          ((-2 * Real.pi * q ^ 2 : ℝ) : ℂ) := by
        simp only [Complex.ofReal_zero, zero_div, sub_zero]
        calc (Complex.I * (q : ℂ)) ^ 2 * (2 * Real.pi)
            = (q : ℂ) ^ 2 * Complex.I ^ 2 * (2 * Real.pi) := by ring
          _ = (q : ℂ) ^ 2 * (-1) * (2 * Real.pi) := by rw [Complex.I_sq]
          _ = ((-2 * Real.pi * q ^ 2 : ℝ) : ℂ) := by push_cast; ring
      let w : ℂ := (z : ℂ) * kDir 0 q
      have hw_norm : ‖w‖ = |z| * |q| * Real.exp (-q ^ 2) := by
        dsimp only [w]
        rw [norm_mul, norm_kDir, i_mul_sub_half_eq]
        simp [Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      have hw_le_z : ‖w‖ ≤ |z| := by
        dsimp only [w]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg z) (norm_kDir_le_one 0 q)
      have hker0 : kDir 0 q = ((q * Real.exp (-q ^ 2) : ℝ) : ℂ) * Complex.I := by
        rw [kDir_eq_ofReal, i_mul_sub_half_eq,
          show -q ^ 2 - (0 : ℝ) ^ 2 / 4 = -q ^ 2 by ring,
          show (-0 / 2 : ℝ) = 0 by ring]
        simp only [Complex.ofReal_zero, zero_add]
        push_cast; ring
      have hden_neg : -2 * Real.pi * q ^ 2 < 0 := by
        have := Real.pi_pos; have := sq_pos_iff.mpr hq0; nlinarith
      by_cases hw1 : ‖w‖ ≤ 1
      · have h1 := TauCeti.Polylog.norm_polylog_two_sub_sum_le hw1 (N := 1) le_rfl
        rw [Finset.sum_range_one] at h1
        simp only [pow_one, Nat.cast_zero, zero_add, one_pow, Nat.cast_one, div_one] at h1
        have hlin_re :
            (-(TauCeti.Polylog.polylog 2 w - w) / ((-2 * Real.pi * q ^ 2 : ℝ) : ℂ)).re =
            (-TauCeti.Polylog.polylog 2 w / ((-2 * Real.pi * q ^ 2 : ℝ) : ℂ)).re := by
          rw [div_ofReal_re, div_ofReal_re]
          have hw_re : w.re = 0 := by
            dsimp only [w]
            rw [hker0, ← mul_assoc, ← Complex.ofReal_mul]
            simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im]
            ring
          simp only [Complex.neg_re, Complex.sub_re, hw_re, sub_zero]
        rw [Real.norm_eq_abs, hden0, ← hlin_re]
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hden_neg,
          show -(-2 * Real.pi * q ^ 2) = 2 * Real.pi * q ^ 2 by ring]
        have hsq : ‖w‖ ^ 2 = z ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2) := by
          rw [hw_norm, mul_pow, mul_pow, sq_abs, sq_abs, ← Real.exp_nat_mul,
            show (2 : ℕ) * (-q ^ 2) = -2 * q ^ 2 by push_cast; ring]
        have hval : ‖TauCeti.Polylog.polylog 2 w - w‖ / (2 * Real.pi * q ^ 2) ≤
            z ^ 2 * Real.exp (-2 * q ^ 2) / (2 * Real.pi) := by
          calc ‖TauCeti.Polylog.polylog 2 w - w‖ / (2 * Real.pi * q ^ 2)
              ≤ (z ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2)) / (2 * Real.pi * q ^ 2) :=
                div_le_div_of_nonneg_right (h1.trans_eq hsq) (by positivity)
            _ = z ^ 2 * Real.exp (-2 * q ^ 2) / (2 * Real.pi) := by
                field_simp [hq0, Real.pi_ne_zero]
        have hexp21 : Real.exp (-2 * q ^ 2) ≤ Real.exp (-q ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg q])
        have hcoeff : z ^ 2 ≤
            (1 + (2 + Real.pi ^ 2 / 6 + (1 / 2) * (|z| + Real.pi) ^ 2)) * (z ^ 2 + |z| ^ 2) := by
          have hpi_nn : 0 ≤ 2 + Real.pi ^ 2 / 6 + (1 / 2) * (|z| + Real.pi) ^ 2 := by positivity
          have h1 : 1 ≤ 1 + (2 + Real.pi ^ 2 / 6 + (1 / 2) * (|z| + Real.pi) ^ 2) := by linarith
          nlinarith [sq_nonneg z, sq_nonneg |z|]
        calc ‖TauCeti.Polylog.polylog 2 w - w‖ / (2 * Real.pi * q ^ 2)
            ≤ z ^ 2 * Real.exp (-2 * q ^ 2) / (2 * Real.pi) := hval
          _ ≤ z ^ 2 * Real.exp (-q ^ 2) / (2 * Real.pi) := by gcongr
          _ ≤ C * Real.exp (-q ^ 2) := by
              dsimp only [C]
              rw [div_mul_eq_mul_div]
              gcongr
      · push Not at hw1
        have hw_im : w.im ≠ 0 := by
          dsimp only [w]; rw [mul_kDir_im]
          exact mul_ne_zero (mul_ne_zero hz hq0) (Real.exp_pos _).ne'
        have hneg : -w ∈ Complex.slitPlane := Or.inr (by simp [hw_im])
        have hinv_le1 : ‖w⁻¹‖ ≤ 1 := by
          rw [norm_inv]; exact inv_le_one_iff₀.mpr (Or.inr hw1.le)
        have h1 := TauCeti.Polylog.norm_polylog_two_sub_sum_le hinv_le1 (N := 1) le_rfl
        rw [Finset.sum_range_one] at h1
        simp only [pow_one, Nat.cast_zero, zero_add, one_pow, Nat.cast_one, div_one] at h1
        have htri_inv : ‖TauCeti.Polylog.polylog 2 w⁻¹‖ ≤ 2 := by
          have hadd := norm_add_le (TauCeti.Polylog.polylog 2 w⁻¹ - w⁻¹) w⁻¹
          simp only [sub_add_cancel] at hadd
          have hsq : ‖w⁻¹‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w⁻¹]
          linarith
        have heuler := TauCeti.Polylog.polylog_two_add_polylog_two_inv hneg
        have hpoly_eq : TauCeti.Polylog.polylog 2 w =
            -TauCeti.Polylog.polylog 2 w⁻¹ - (Real.pi ^ 2 / 6 : ℂ) -
              (1 / 2 : ℂ) * (Complex.log (-w)) ^ 2 := by
          linear_combination heuler
        have hlog_le : ‖Complex.log (-w)‖ ≤ |z| + Real.pi := by
          have hdecomp : Complex.log (-w) =
              (Real.log ‖-w‖ : ℂ) + (Complex.arg (-w) : ℂ) * Complex.I := by
            rw [← Complex.log_re, ← Complex.log_im, Complex.re_add_im]
          have hlog_norm : |Real.log ‖-w‖| ≤ |z| := by
            rw [norm_neg, abs_of_nonneg (Real.log_nonneg hw1.le)]
            exact ((Real.log_le_sub_one_of_pos (zero_lt_one.trans hw1)).trans (by linarith)).trans
              hw_le_z
          calc ‖Complex.log (-w)‖
              ≤ ‖(Real.log ‖-w‖ : ℂ)‖ + ‖(Complex.arg (-w) : ℂ) * Complex.I‖ := by
                rw [hdecomp]; exact norm_add_le _ _
            _ = |Real.log ‖-w‖| + |Complex.arg (-w)| := by
                rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
                  Complex.norm_real, Real.norm_eq_abs]
            _ ≤ |z| + Real.pi := add_le_add hlog_norm (Complex.abs_arg_le_pi _)
        have hpi_norm : ‖((Real.pi ^ 2 / 6 : ℂ))‖ = Real.pi ^ 2 / 6 := by
          have hcast : (Real.pi ^ 2 / 6 : ℂ) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by push_cast; rfl
          rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hhalf_norm : ‖((1 / 2 : ℂ))‖ = 1 / 2 := by
          have hcast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
          rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
        have hnorm_le_C0 : ‖TauCeti.Polylog.polylog 2 w‖ ≤
            2 + Real.pi ^ 2 / 6 + (1 / 2) * (|z| + Real.pi) ^ 2 := by
          rw [hpoly_eq]
          calc ‖-TauCeti.Polylog.polylog 2 w⁻¹ - (Real.pi ^ 2 / 6 : ℂ) -
                  (1 / 2 : ℂ) * (Complex.log (-w)) ^ 2‖
              ≤ ‖-TauCeti.Polylog.polylog 2 w⁻¹ - (Real.pi ^ 2 / 6 : ℂ)‖ +
                  ‖(1 / 2 : ℂ) * (Complex.log (-w)) ^ 2‖ := norm_sub_le _ _
            _ ≤ (‖-TauCeti.Polylog.polylog 2 w⁻¹‖ + ‖(Real.pi ^ 2 / 6 : ℂ)‖) +
                  ‖(1 / 2 : ℂ)‖ * ‖Complex.log (-w)‖ ^ 2 := by
                rw [norm_mul, norm_pow]; gcongr; exact norm_sub_le _ _
            _ ≤ (2 + Real.pi ^ 2 / 6) + (1 / 2) * (|z| + Real.pi) ^ 2 := by
                rw [norm_neg, hpi_norm, hhalf_norm]; gcongr
            _ = 2 + Real.pi ^ 2 / 6 + (1 / 2) * (|z| + Real.pi) ^ 2 := by ring
        have hzq_gt : 1 < |z| * |q| := by
          have hexp_le : Real.exp (-q ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg q])
          have h1' : 1 < |z| * |q| * Real.exp (-q ^ 2) := hw_norm ▸ hw1
          nlinarith [mul_nonneg (abs_nonneg z) (abs_nonneg q)]
        have hinv_q : 1 / |q| ≤ |z| := by
          rw [div_le_iff₀ (abs_pos.mpr hq0)]
          linarith
        rw [Real.norm_eq_abs]
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [hden0, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hden_neg,
          show -(-2 * Real.pi * q ^ 2) = 2 * Real.pi * q ^ 2 by ring]
        let K₀ : ℝ := 2 + Real.pi ^ 2 / 6 + (1 / 2) * (|z| + Real.pi) ^ 2
        have hK₀_nn : 0 ≤ K₀ := by positivity
        have hstep1 : ‖TauCeti.Polylog.polylog 2 w‖ ≤ K₀ * (|z| * |q| * Real.exp (-q ^ 2)) :=
          hnorm_le_C0.trans (by
            have := hw_norm ▸ hw1.le
            calc K₀ = K₀ * 1 := (mul_one K₀).symm
              _ ≤ K₀ * (|z| * |q| * Real.exp (-q ^ 2)) := mul_le_mul_of_nonneg_left this hK₀_nn)
        calc ‖TauCeti.Polylog.polylog 2 w‖ / (2 * Real.pi * q ^ 2)
            ≤ (K₀ * (|z| * |q| * Real.exp (-q ^ 2))) / (2 * Real.pi * q ^ 2) :=
              div_le_div_of_nonneg_right hstep1 (by positivity)
          _ = K₀ * |z| * (1 / |q|) * Real.exp (-q ^ 2) / (2 * Real.pi) := by
              rw [← sq_abs q]
              field_simp [abs_ne_zero.mpr hq0, Real.pi_ne_zero]
          _ ≤ K₀ * |z| * |z| * Real.exp (-q ^ 2) / (2 * Real.pi) := by gcongr
          _ = K₀ * |z| ^ 2 * Real.exp (-q ^ 2) / (2 * Real.pi) := by ring
          _ ≤ C * Real.exp (-q ^ 2) := by
              dsimp only [C, K₀]
              have : 0 ≤ z ^ 2 := sq_nonneg z
              have hle : (2 + Real.pi ^ 2 / 6 + (1 / 2) * (|z| + Real.pi) ^ 2) * |z| ^ 2 ≤
                  (1 + (2 + Real.pi ^ 2 / 6 + (1 / 2) * (|z| + Real.pi) ^ 2)) *
                    (z ^ 2 + |z| ^ 2) := by nlinarith [sq_nonneg |z|]
              rw [div_mul_eq_mul_div _ (2 * Real.pi)]
              gcongr
  exact hdom.mono' (aestronglyMeasurable_of_continuousOn_compl_zero hcont) hbound

/-- Global differentiability of `psiMainBranch 0` on `ℝ` (including the `+1 / 2` Sokhotski–Plemelj
term at `ξ = 0`). -/
theorem hasDerivAt_psiMainBranch_zero_param (z : ℝ) :
    HasDerivAt (psiMainBranch 0) ((∫ q : ℝ, psiMainDerivIntegrand 0 z q) + 1 / 2) z := by
  have hfun : psiMainBranch 0 = fun x ↦ (∫ q : ℝ, psiMainIntegrand 0 x q) + x / 2 :=
    funext psiMainBranch_zero_param
  rw [hfun]
  let C : ℝ := (|z| + 1) / (4 * Real.pi)
  have hC_int : Integrable (fun q : ℝ ↦ C * Real.exp (-2 * q ^ 2)) :=
    (integrable_exp_neg_mul_sq two_pos).const_mul C
  have hae : ∀ᵐ q : ℝ ∂volume, q ≠ 0 := by rw [ae_iff]; simp
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x q : ℝ ↦ psiMainIntegrand 0 x q)
    (F' := fun x q : ℝ ↦ psiMainDerivIntegrand 0 x q)
    (bound := fun q : ℝ ↦ C * Real.exp (-2 * q ^ 2))
    (s := Metric.ball z 1) (Metric.ball_mem_nhds z zero_lt_one)
    (Filter.Eventually.of_forall fun x ↦
      (integrable_psiMainIntegrand_xi_zero x).aestronglyMeasurable)
    (integrable_psiMainIntegrand_xi_zero z)
    (integrable_psiMainDerivIntegrand_zero z).aestronglyMeasurable
    (hae.mono fun q hq x hx ↦ ?_) hC_int
    (hae.mono fun q hq x _ ↦ hasDerivAt_psiMainIntegrand_xi_zero hq x)
  · exact hdiff.2.add ((hasDerivAt_id z).div_const 2)
  · have hx_lt : |x - z| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    have hx_le : |x| ≤ |z| + 1 := by
      have := abs_sub_abs_le_abs_sub x z
      linarith
    calc ‖psiMainDerivIntegrand 0 x q‖
        ≤ |x| / (4 * Real.pi) * Real.exp (-2 * q ^ 2) := abs_psiMainDerivIntegrand_zero_le hq
      _ ≤ C * Real.exp (-2 * q ^ 2) := by dsimp only [C]; gcongr

/-- Derivative evaluation for `psiMainBranch 0` on `ℝ`. -/
theorem deriv_psiMainBranch_zero_param (z : ℝ) :
    deriv (psiMainBranch 0) z = (∫ q : ℝ, psiMainDerivIntegrand 0 z q) + 1 / 2 :=
  (hasDerivAt_psiMainBranch_zero_param z).deriv

/-- Differentiability of `psiMainBranch ξ` on `Metric.ball 0 (1 / 2)` for `ξ > 0`. -/
theorem hasDerivAt_psiMainBranch_near_zero {ξ : ℝ} (hξ : 0 < ξ) {z : ℝ} (hz : |z| < 1 / 2) :
    HasDerivAt (psiMainBranch ξ) (∫ q : ℝ, psiMainDerivIntegrand ξ z q) z := by
  have hfun : psiMainBranch ξ = fun x ↦ ∫ q : ℝ, psiMainIntegrand ξ x q :=
    funext (psiMainBranch_of_ne_zero hξ.ne')
  rw [hfun]
  let C : ℝ := (3 / 2) / ((ξ / 2) * (2 * Real.pi))
  have hC_int : Integrable (fun q : ℝ ↦ C * Real.exp (-q ^ 2 / 2)) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
      (Filter.Eventually.of_forall fun q ↦ by ring_nf)).const_mul C
  have hae : ∀ᵐ q : ℝ ∂volume, q ≠ 0 := by rw [ae_iff]; simp
  have hz_mem : z ∈ Metric.ball (0 : ℝ) (1 / 2) := by
    simpa [Metric.mem_ball, Real.dist_eq] using hz
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x q : ℝ ↦ psiMainIntegrand ξ x q)
    (F' := fun x q : ℝ ↦ psiMainDerivIntegrand ξ x q)
    (bound := fun q : ℝ ↦ C * Real.exp (-q ^ 2 / 2))
    (s := Metric.ball (0 : ℝ) (1 / 2))
    (Metric.isOpen_ball.mem_nhds hz_mem)
    (Filter.Eventually.of_forall fun x ↦ (integrable_psiMainIntegrand hξ x).aestronglyMeasurable)
    (integrable_psiMainIntegrand hξ z)
    (integrable_psiMainDerivIntegrand hξ z).aestronglyMeasurable
    (hae.mono fun q hq x hx ↦ ?_) hC_int
    (hae.mono fun q hq x _ ↦ hasDerivAt_psiMainIntegrand_of_pos hξ hq x)).2
  have hx_lt : |x| < 1 / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
  by_cases hx0 : x = 0
  · subst hx0
    rw [Real.norm_eq_abs, psiMainDerivIntegrand_zero_z, abs_of_pos (by positivity)]
    have hexp : Real.exp (-q ^ 2 - ξ ^ 2 / 4) ≤ Real.exp (-q ^ 2 / 2) := by
      apply Real.exp_le_exp.mpr
      have hxi_nn : 0 ≤ ξ ^ 2 / 4 := by positivity
      nlinarith [sq_nonneg q]
    have hden : (ξ / 2) ^ 2 * (2 * Real.pi) ≤ 2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2) := by
      nlinarith [sq_nonneg q, Real.pi_pos]
    have h1 : (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2)) ≤
        1 / ((ξ / 2) * (2 * Real.pi)) * Real.exp (-q ^ 2 / 2) := by
      calc (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2))
          ≤ (ξ / 2) * Real.exp (-q ^ 2 / 2) / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2)) := by gcongr
        _ ≤ (ξ / 2) * Real.exp (-q ^ 2 / 2) / ((ξ / 2) ^ 2 * (2 * Real.pi)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = 1 / ((ξ / 2) * (2 * Real.pi)) * Real.exp (-q ^ 2 / 2) := by
            field_simp [hξ.ne', Real.pi_ne_zero]
    have h2 : 1 / ((ξ / 2) * (2 * Real.pi)) ≤ C := by
      dsimp only [C]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _))
  · rw [Real.norm_eq_abs, psiMainDerivIntegrand_of_ne_zero_kDir hx0]
    refine (Complex.abs_re_le_norm _).trans ?_
    have hw_le : ‖-(x : ℂ) * kDir ξ q‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [norm_kDir_le_one ξ q, norm_nonneg (kDir ξ q)]
    have hlog := Complex.norm_log_one_add_half_le_self hw_le
    rw [show (1 : ℂ) + -(x : ℂ) * kDir ξ q = 1 - (x : ℂ) * kDir ξ q by ring,
      norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hlog
    have hden_eq : ‖(x : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)‖ =
        |x| * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 * (2 * Real.pi) := by
      have h2pi : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [h2pi, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hden_pos : 0 < |x| * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 * (2 * Real.pi) := by
      have hne := i_mul_sub_half_ne_zero hξ.ne' q
      have := abs_pos.mpr hx0
      have := Real.pi_pos
      positivity
    rw [norm_div, hden_eq]
    calc ‖Complex.log (1 - (x : ℂ) * kDir ξ q)‖ /
          (|x| * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 * (2 * Real.pi))
        ≤ ((3 / 2) * (|x| * ‖kDir ξ q‖)) /
            (|x| * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 * (2 * Real.pi)) :=
          div_le_div_of_nonneg_right hlog hden_pos.le
      _ = (3 / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) /
            (‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ * (2 * Real.pi)) := by
          rw [norm_kDir]
          have hne_i : ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ≠ 0 :=
            norm_ne_zero_iff.mpr (i_mul_sub_half_ne_zero hξ.ne' q)
          field_simp [abs_ne_zero.mpr hx0, hne_i, Real.pi_ne_zero]
      _ ≤ (3 / 2) * Real.exp (-q ^ 2 / 2) / ((ξ / 2) * (2 * Real.pi)) := by
          have hexp : Real.exp (-q ^ 2 - ξ ^ 2 / 4) ≤ Real.exp (-q ^ 2 / 2) := by
            apply Real.exp_le_exp.mpr
            have hxi_nn : 0 ≤ ξ ^ 2 / 4 := by positivity
            nlinarith [sq_nonneg q]
          have hi_ge : ξ / 2 ≤ ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ := by
            simpa [abs_of_pos hξ] using half_abs_le_norm_i_mul_sub_half ξ q
          gcongr
      _ = C * Real.exp (-q ^ 2 / 2) := by dsimp only [C]; ring

/-- Differentiability of `psiMainBranch ξ` at every `z ≠ 0` for `ξ > 0` (including across
`z = zCrit ξ`). -/
theorem hasDerivAt_psiMainBranch_of_ne_zero {ξ z₀ : ℝ} (hξ : 0 < ξ) (hz₀ : z₀ ≠ 0) :
    HasDerivAt (psiMainBranch ξ) (∫ q : ℝ, psiMainDerivIntegrand ξ z₀ q) z₀ := by
  have hfun : psiMainBranch ξ = fun x ↦ ∫ q : ℝ, psiMainIntegrand ξ x q :=
    funext (psiMainBranch_of_ne_zero hξ.ne')
  rw [hfun]
  let δ : ℝ := |z₀| / 2
  have hδ : 0 < δ := half_pos (abs_pos.mpr hz₀)
  have hz_lb : ∀ z ∈ Metric.ball z₀ δ, |z₀| / 2 ≤ |z| := fun z hz ↦ by
    have hyd : |z - z₀| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.mp hz
    have := abs_sub_abs_le_abs_sub z₀ z
    rw [abs_sub_comm z₀ z] at this
    dsimp only [δ] at hyd
    linarith
  obtain ⟨bound, hbound_int, hbound_ae⟩ := exists_bound_psiMainDerivIntegrand hξ δ hδ hz_lb hz₀
  have hae : ∀ᵐ q : ℝ ∂volume, q ≠ 0 := by rw [ae_iff]; simp
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x q : ℝ ↦ psiMainIntegrand ξ x q)
    (F' := fun x q : ℝ ↦ psiMainDerivIntegrand ξ x q)
    (bound := bound) (s := Metric.ball z₀ δ) (Metric.ball_mem_nhds z₀ hδ)
    (Filter.Eventually.of_forall fun x ↦ (integrable_psiMainIntegrand hξ x).aestronglyMeasurable)
    (integrable_psiMainIntegrand hξ z₀)
    (integrable_psiMainDerivIntegrand hξ z₀).aestronglyMeasurable
    hbound_ae hbound_int
    (hae.mono fun q hq x _ ↦ hasDerivAt_psiMainIntegrand_of_pos hξ hq x)).2

/-- Global differentiability of `psiMainBranch ξ` on `ℝ` for every `ξ > 0`. -/
theorem hasDerivAt_psiMainBranch_of_pos {ξ : ℝ} (hξ : 0 < ξ) (z : ℝ) :
    HasDerivAt (psiMainBranch ξ) (∫ q : ℝ, psiMainDerivIntegrand ξ z q) z := by
  by_cases hz : z = 0
  · subst hz; exact hasDerivAt_psiMainBranch_near_zero hξ (by norm_num)
  · exact hasDerivAt_psiMainBranch_of_ne_zero hξ hz

/-- Derivative evaluation for `psiMainBranch ξ` on `ℝ` for `ξ > 0`. -/
theorem deriv_psiMainBranch_of_pos {ξ : ℝ} (hξ : 0 < ξ) (z : ℝ) :
    deriv (psiMainBranch ξ) z = ∫ q : ℝ, psiMainDerivIntegrand ξ z q :=
  (hasDerivAt_psiMainBranch_of_pos hξ z).deriv

end Papers.arxiv_2307_15041
end
