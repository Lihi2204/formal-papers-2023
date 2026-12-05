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

public import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
public import Papers.arxiv_2307_15041.BranchCutRoots
public import Papers.arxiv_2307_15041.KernelAsymptotics
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Continuum Cumulant Generating Function and Typical Value

This module formalizes Section III.E (Eq. (36) and `\eqref{Ztyp}`) and Appendix A.1 (Eq. (A2)) of
`arXiv:2307.15041v1` under standard Lean axioms:
- the main branch `Ψ_ξ^0(z)` (`psiMainBranch`) of the continuum sticky-Brownian cumulant
  generating function for `ξ ≥ 0`, integrability of the dilogarithm kernel, and continuity on
  `(z_c(ξ), +∞)` for `ξ > 0`;
- the typical right-tail value `Z_typ = Ψ_ξ'(0) = (1 / 2) Erfc(ξ / 2)` for all `ξ ≥ 0`
  (`hasDerivAt_psiMainBranch_zero`), proved via the Gaussian–Lorentzian integral identity
  `integral_lorentz_gaussian_eq_erfc_div_two`;
- the Erratum counterexample `literalPsiZeroIntegral` showing that omitting `+z / 2` in printed
  Eq. (36) and Eq. (A2) at `ξ = 0` yields an even function of `z` whose derivative at `z = 0`
  vanishes (`deriv literalPsiZeroIntegral 0 = 0 ≠ (1 / 2) Erfc(0)`).

## Main declarations

* `Papers.«arxiv-2307.15041».psiMainIntegrand`, `Papers.«arxiv-2307.15041».psiMainBranch`,
  `Papers.«arxiv-2307.15041».integrable_psiMainIntegrand`,
  `Papers.«arxiv-2307.15041».continuousAt_psiMainBranch`,
  `Papers.«arxiv-2307.15041».continuousOn_psiMainBranch`: main branch `Ψ_ξ^0(z)` and its
  branch-cut-free continuity domain.
* `Papers.«arxiv-2307.15041».integral_lorentz_gaussian_eq_erfc_div_two`,
  `Papers.«arxiv-2307.15041».hasDerivAt_psiMainBranch_zero`,
  `Papers.«arxiv-2307.15041».deriv_psiMainBranch_zero`: first derivative at `z = 0` and typical
  value `Z_typ = (1 / 2) Erfc(ξ / 2)`.
* `Papers.«arxiv-2307.15041».literalPsiZeroIntegral`,
  `Papers.«arxiv-2307.15041».literalPsiZeroIntegral_even`,
  `Papers.«arxiv-2307.15041».deriv_literalPsiZeroIntegral_zero_ne`: Sokhotski–Plemelj erratum
  counterexample at `ξ = 0`.

## Source correspondence

* Section III.E, L539–547 (Eq. (36)) and Appendix A.1, L1144–1150 (Eq. (A2)):
  `psiMainIntegrand`, `psiMainBranch`, `integrable_psiMainIntegrand`, `continuousOn_psiMainBranch`.
* Section III.E, L577–579 (`\eqref{Ztyp}`): `integral_lorentz_gaussian_eq_erfc_div_two`,
  `hasDerivAt_psiMainBranch_zero`, `deriv_psiMainBranch_zero`.

## Formalization notes

* Section III.E, L543 (Eq. (36)) and Appendix A.1, L1147 (Eq. (A2)): at `ξ = 0`, printed
  Eq. (36) and Eq. (A2) omit the Sokhotski–Plemelj half-residue `+z / 2` from the principal-value
  integral around the pole `q = 0`. Without `+z / 2`, `literalPsiZeroIntegral` is even in `z`
  (`literalPsiZeroIntegral_even`) with derivative `0 ≠ 1/2 = (1 / 2) Erfc(0)` at `z = 0`
  (`deriv_literalPsiZeroIntegral_zero_ne`), contradicting compiled `\eqref{Ztyp}`; including
  `+z / 2` in `psiMainBranch 0 z` restores `lim_{ξ → 0⁺} Ψ_ξ^0(z) = Ψ_0^0(z)` and `Ψ_0'(0) = 1/2`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology

namespace Papers.arxiv_2307_15041

/-! ### 1. Main branch `Ψ_ξ^0(z)` of the continuum cumulant generating function -/

/-- Dilogarithm integrand of the main branch `Ψ_ξ^0(z)`:
`Re(-Li₂(z (i q - ξ / 2) exp(-q² - ξ² / 4)) / ((i q - ξ / 2)² (2π)))`. -/
def psiMainIntegrand (ξ z q : ℝ) : ℝ :=
  (-TauCeti.Polylog.polylog 2
      ((z : ℂ) * (Complex.I * q - ξ / 2) *
        Complex.exp (-((q : ℂ) ^ 2 + (ξ : ℂ) ^ 2 / 4))) /
    ((Complex.I * q - ξ / 2) ^ 2 * (2 * Real.pi))).re

/-- Definitional unfolding of `psiMainIntegrand`. -/
theorem psiMainIntegrand_def (ξ z q : ℝ) :
    psiMainIntegrand ξ z q =
      (-TauCeti.Polylog.polylog 2
          ((z : ℂ) * (Complex.I * q - ξ / 2) *
            Complex.exp (-((q : ℂ) ^ 2 + (ξ : ℂ) ^ 2 / 4))) /
        ((Complex.I * q - ξ / 2) ^ 2 * (2 * Real.pi))).re := by
  unfold psiMainIntegrand; rfl

/-- At `z = 0`, `psiMainIntegrand` vanishes identically. -/
@[simp]
theorem psiMainIntegrand_zero_z (ξ q : ℝ) :
    psiMainIntegrand ξ 0 q = 0 := by
  simp [psiMainIntegrand_def]

/-- Main branch `Ψ_ξ^0(z)` of the continuum cumulant generating function, including the
Sokhotski–Plemelj half-residue `+z / 2` at `ξ = 0`. -/
def psiMainBranch (ξ z : ℝ) : ℝ :=
  if ξ = 0 then
    (∫ q : ℝ, psiMainIntegrand 0 z q) + z / 2
  else
    ∫ q : ℝ, psiMainIntegrand ξ z q

/-- Evaluation of `psiMainBranch` at `ξ = 0`. -/
theorem psiMainBranch_zero_param (z : ℝ) :
    psiMainBranch 0 z = (∫ q : ℝ, psiMainIntegrand 0 z q) + z / 2 := by
  simp [psiMainBranch]

/-- Evaluation of `psiMainBranch` for `ξ ≠ 0`. -/
theorem psiMainBranch_of_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) (z : ℝ) :
    psiMainBranch ξ z = ∫ q : ℝ, psiMainIntegrand ξ z q := by
  simp [psiMainBranch, hξ]

/-- At `z = 0`, the main branch vanishes for every `ξ : ℝ`. -/
@[simp]
theorem psiMainBranch_zero (ξ : ℝ) :
    psiMainBranch ξ 0 = 0 := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [psiMainBranch_zero_param]
  · simp [psiMainBranch_of_ne_zero hξ]

/-! #### Internal complex-analytic bounds for the dilogarithm kernel -/

private def kernelDir (ξ q : ℝ) : ℂ :=
  (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) *
    Complex.exp (-((q : ℂ) ^ 2 + (ξ : ℂ) ^ 2 / 4))

private lemma psiMainIntegrand_eq_kernelDir (ξ z q : ℝ) :
    psiMainIntegrand ξ z q =
      (-TauCeti.Polylog.polylog 2 ((z : ℂ) * kernelDir ξ q) /
        ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi))).re := by
  rw [psiMainIntegrand_def, kernelDir, mul_assoc]

private lemma kernelDir_eq_ofReal (ξ q : ℝ) :
    kernelDir ξ q =
      (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) *
        ((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) := by
  unfold kernelDir
  rw [show -((q : ℂ) ^ 2 + (ξ : ℂ) ^ 2 / 4) = ((-q ^ 2 - ξ ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp]

private lemma I_mul_sub_half_eq (ξ q : ℝ) :
    Complex.I * (q : ℂ) - (ξ : ℂ) / 2 = ((-ξ / 2 : ℝ) : ℂ) + (q : ℂ) * Complex.I := by
  push_cast; ring

private lemma normSq_I_mul_sub_half (ξ q : ℝ) :
    Complex.normSq (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) = q ^ 2 + ξ ^ 2 / 4 := by
  rw [I_mul_sub_half_eq, Complex.normSq_add_mul_I]
  ring

private lemma norm_I_mul_sub_half_sq (ξ q : ℝ) :
    ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 = q ^ 2 + ξ ^ 2 / 4 := by
  rw [Complex.sq_norm, normSq_I_mul_sub_half]

private lemma norm_I_mul_sub_half_ge_half_abs (ξ q : ℝ) :
    |ξ| / 2 ≤ ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ := by
  have h1 : (|ξ| / 2) ^ 2 ≤ ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 := by
    rw [norm_I_mul_sub_half_sq, div_pow, sq_abs]
    nlinarith [sq_nonneg q]
  nlinarith [norm_nonneg (Complex.I * (q : ℂ) - (ξ : ℂ) / 2), abs_nonneg ξ]

private lemma I_mul_sub_half_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) (q : ℝ) :
    Complex.I * (q : ℂ) - (ξ : ℂ) / 2 ≠ 0 := by
  intro h
  have hnorm := congrArg norm h
  simp only [norm_zero] at hnorm
  have hge := norm_I_mul_sub_half_ge_half_abs ξ q
  have hpos : 0 < |ξ| / 2 := half_pos (abs_pos.mpr hξ)
  linarith

private lemma norm_kernelDir (ξ q : ℝ) :
    ‖kernelDir ξ q‖ =
      ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ * Real.exp (-q ^ 2 - ξ ^ 2 / 4) := by
  rw [kernelDir_eq_ofReal, norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _)]

private lemma norm_kernelDir_le_exp_half (ξ q : ℝ) :
    ‖kernelDir ξ q‖ ≤ Real.exp (-(q ^ 2 + ξ ^ 2 / 4) / 2) := by
  have hsq : ‖kernelDir ξ q‖ ^ 2 ≤ (Real.exp (-(q ^ 2 + ξ ^ 2 / 4) / 2)) ^ 2 := by
    rw [norm_kernelDir, mul_pow, norm_I_mul_sub_half_sq, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have h1 : (q ^ 2 + ξ ^ 2 / 4) * Real.exp (2 * (-q ^ 2 - ξ ^ 2 / 4)) ≤
        Real.exp (q ^ 2 + ξ ^ 2 / 4) * Real.exp (2 * (-q ^ 2 - ξ ^ 2 / 4)) := by
      gcongr
      linarith [Real.add_one_le_exp (q ^ 2 + ξ ^ 2 / 4)]
    refine h1.trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  nlinarith [norm_nonneg (kernelDir ξ q), Real.exp_pos (-(q ^ 2 + ξ ^ 2 / 4) / 2)]

private lemma norm_kernelDir_le_exp_neg_half_sq (ξ q : ℝ) :
    ‖kernelDir ξ q‖ ≤ Real.exp (-q ^ 2 / 2) := by
  refine (norm_kernelDir_le_exp_half ξ q).trans ?_
  rw [Real.exp_le_exp]
  have : 0 ≤ ξ ^ 2 / 4 := by positivity
  linarith

private lemma norm_kernelDir_le_one (ξ q : ℝ) :
    ‖kernelDir ξ q‖ ≤ 1 := by
  refine (norm_kernelDir_le_exp_neg_half_sq ξ q).trans ?_
  rw [Real.exp_le_one_iff]
  nlinarith [sq_nonneg q]

private lemma mul_kernelDir_im (ξ z q : ℝ) :
    ((z : ℂ) * kernelDir ξ q).im = z * q * Real.exp (-q ^ 2 - ξ ^ 2 / 4) := by
  rw [kernelDir_eq_ofReal, I_mul_sub_half_eq, ← mul_assoc]
  simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma one_sub_mul_kernelDir_mem_slitPlane {ξ z : ℝ} (hξ : 0 < ξ) (hz : zCrit ξ < z)
    (q : ℝ) :
    1 - (z : ℂ) * kernelDir ξ q ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hqz : q = 0 ∨ z = 0
  · left
    rcases hqz with rfl | rfl
    · rw [kernelDir_eq_ofReal, I_mul_sub_half_eq, zCrit_apply] at *
      simp only [Complex.ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_mul,
        Complex.sub_re, Complex.one_re, Complex.ofReal_re]
      have hexp_inv : Real.exp (-0 ^ 2 - ξ ^ 2 / 4) = (Real.exp (ξ ^ 2 / 4))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      have hmul :
          -(2 / ξ) * Real.exp (ξ ^ 2 / 4) * (-ξ / 2 * Real.exp (-0 ^ 2 - ξ ^ 2 / 4)) = 1 := by
        rw [hexp_inv]
        field_simp [hξ.ne', (Real.exp_pos (ξ ^ 2 / 4)).ne']
      have hlt : z * (-ξ / 2 * Real.exp (-0 ^ 2 - ξ ^ 2 / 4)) <
          -(2 / ξ) * Real.exp (ξ ^ 2 / 4) * (-ξ / 2 * Real.exp (-0 ^ 2 - ξ ^ 2 / 4)) := by
        have hneg : -ξ / 2 * Real.exp (-0 ^ 2 - ξ ^ 2 / 4) < 0 := by
          have : 0 < Real.exp (-0 ^ 2 - ξ ^ 2 / 4) := Real.exp_pos _
          nlinarith
        nlinarith
      linarith
    · simp
  · push Not at hqz
    right
    simp only [Complex.sub_im, Complex.one_im, zero_sub, mul_kernelDir_im]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hqz.2 hqz.1) (Real.exp_pos _).ne')

private lemma norm_polylog_two_le_of_le_one {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖TauCeti.Polylog.polylog 2 w‖ ≤ 2 * ‖w‖ := by
  have h1 := TauCeti.Polylog.norm_polylog_two_sub_sum_le hw (N := 1) le_rfl
  rw [Finset.sum_range_one] at h1
  simp at h1
  have htri : ‖TauCeti.Polylog.polylog 2 w‖ ≤
      ‖TauCeti.Polylog.polylog 2 w - w‖ + ‖w‖ := by
    simpa using norm_add_le (TauCeti.Polylog.polylog 2 w - w) w
  have hsq : ‖w‖ ^ 2 ≤ ‖w‖ := by nlinarith [norm_nonneg w]
  linarith

private lemma norm_polylog_two_le_of_nonreal_of_norm_le {w : ℂ} (hw_im : w.im ≠ 0) {M : ℝ}
    (hM : 0 ≤ M) (hwM : ‖w‖ ≤ M) :
    ‖TauCeti.Polylog.polylog 2 w‖ ≤
      (2 + Real.pi ^ 2 / 6 + (1 / 2) * (M + Real.pi) ^ 2) * ‖w‖ := by
  let C : ℝ := 2 + Real.pi ^ 2 / 6 + (1 / 2) * (M + Real.pi) ^ 2
  have hC_ge2 : 2 ≤ C := by
    dsimp only [C]
    have h1 : 0 ≤ Real.pi ^ 2 / 6 := by positivity
    have h2 : 0 ≤ (1 / 2) * (M + Real.pi) ^ 2 := by positivity
    linarith
  by_cases hw1 : ‖w‖ ≤ 1
  · exact (norm_polylog_two_le_of_le_one hw1).trans
      (mul_le_mul_of_nonneg_right hC_ge2 (norm_nonneg w))
  · push Not at hw1
    have hneg : -w ∈ Complex.slitPlane := Or.inr (by simp [hw_im])
    have hinv_le1 : ‖w⁻¹‖ ≤ 1 := by
      rw [norm_inv]; exact (inv_le_one_iff₀.mpr (Or.inr hw1.le))
    have hinv_poly : ‖TauCeti.Polylog.polylog 2 w⁻¹‖ ≤ 2 := by
      have := norm_polylog_two_le_of_le_one hinv_le1
      linarith
    have heuler := TauCeti.Polylog.polylog_two_add_polylog_two_inv hneg
    have hpoly_eq : TauCeti.Polylog.polylog 2 w =
        -TauCeti.Polylog.polylog 2 w⁻¹ - (Real.pi ^ 2 / 6 : ℂ) -
          (1 / 2 : ℂ) * (Complex.log (-w)) ^ 2 := by
      linear_combination heuler
    have hlog_le : ‖Complex.log (-w)‖ ≤ M + Real.pi := by
      have hdecomp : Complex.log (-w) =
          (Real.log ‖-w‖ : ℂ) + (Complex.arg (-w) : ℂ) * Complex.I := by
        rw [← Complex.log_re, ← Complex.log_im, Complex.re_add_im]
      have hlog_norm : |Real.log ‖-w‖| ≤ M := by
        rw [norm_neg, abs_of_nonneg (Real.log_nonneg hw1.le)]
        exact ((Real.log_le_sub_one_of_pos (zero_lt_one.trans hw1)).trans (by linarith)).trans hwM
      calc ‖Complex.log (-w)‖
          ≤ ‖(Real.log ‖-w‖ : ℂ)‖ + ‖(Complex.arg (-w) : ℂ) * Complex.I‖ := by
            rw [hdecomp]; exact norm_add_le _ _
        _ = |Real.log ‖-w‖| + |Complex.arg (-w)| := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs]
        _ ≤ M + Real.pi := add_le_add hlog_norm (Complex.abs_arg_le_pi _)
    have hpi_norm : ‖((Real.pi ^ 2 / 6 : ℂ))‖ = Real.pi ^ 2 / 6 := by
      have hcast : (Real.pi ^ 2 / 6 : ℂ) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hhalf_norm : ‖((1 / 2 : ℂ))‖ = 1 / 2 := by
      have hcast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    have hnorm_le_C : ‖TauCeti.Polylog.polylog 2 w‖ ≤ C := by
      rw [hpoly_eq]
      calc ‖-TauCeti.Polylog.polylog 2 w⁻¹ - (Real.pi ^ 2 / 6 : ℂ) -
              (1 / 2 : ℂ) * (Complex.log (-w)) ^ 2‖
          ≤ ‖-TauCeti.Polylog.polylog 2 w⁻¹ - (Real.pi ^ 2 / 6 : ℂ)‖ +
              ‖(1 / 2 : ℂ) * (Complex.log (-w)) ^ 2‖ := norm_sub_le _ _
        _ ≤ (‖-TauCeti.Polylog.polylog 2 w⁻¹‖ + ‖(Real.pi ^ 2 / 6 : ℂ)‖) +
              ‖(1 / 2 : ℂ)‖ * ‖Complex.log (-w)‖ ^ 2 := by
            rw [norm_mul, norm_pow]; gcongr; exact norm_sub_le _ _
        _ ≤ (2 + Real.pi ^ 2 / 6) + (1 / 2) * (M + Real.pi) ^ 2 := by
            rw [norm_neg, hpi_norm, hhalf_norm]; gcongr
        _ = C := rfl
    have hC_nn : 0 ≤ C := by linarith
    calc ‖TauCeti.Polylog.polylog 2 w‖
        ≤ C := hnorm_le_C
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * ‖w‖ := mul_le_mul_of_nonneg_left hw1.le hC_nn

private lemma psiMainIntegrand_abs_le_of_norm_le {ξ M z q : ℝ} (hξ : 0 < ξ) (hM : 0 ≤ M)
    (hzM : |z| ≤ M) (hq : q ≠ 0) :
    |psiMainIntegrand ξ z q| ≤
      ((2 + Real.pi ^ 2 / 6 + (1 / 2) * (M + Real.pi) ^ 2) * M /
        ((ξ / 2) ^ 2 * (2 * Real.pi))) * Real.exp (-q ^ 2 / 2) := by
  by_cases hz0 : z = 0
  · subst hz0; simp only [psiMainIntegrand_zero_z, abs_zero]
    have := Real.pi_pos; positivity
  · rw [psiMainIntegrand_eq_kernelDir]
    let denomMin : ℝ := (ξ / 2) ^ 2 * (2 * Real.pi)
    have hdenom_pos : 0 < denomMin := by positivity
    let w : ℂ := (z : ℂ) * kernelDir ξ q
    have hw_im : w.im ≠ 0 := by
      dsimp only [w]; rw [mul_kernelDir_im]
      exact mul_ne_zero (mul_ne_zero hz0 hq) (Real.exp_pos _).ne'
    have hw_norm : ‖w‖ ≤ M * Real.exp (-q ^ 2 / 2) := by
      dsimp only [w]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hzM (norm_kernelDir_le_exp_neg_half_sq ξ q) (norm_nonneg _) hM
    have hw_le_M : ‖w‖ ≤ M := by
      refine hw_norm.trans ?_
      have : Real.exp (-q ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg q])
      nlinarith
    have hpoly := norm_polylog_two_le_of_nonreal_of_norm_le hw_im hM hw_le_M
    let C : ℝ := 2 + Real.pi ^ 2 / 6 + (1 / 2) * (M + Real.pi) ^ 2
    have hC_nn : 0 ≤ C := by dsimp only [C]; have := Real.pi_pos; positivity
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_div, norm_neg, norm_mul, norm_pow, norm_mul, Complex.norm_ofNat,
      Complex.norm_of_nonneg Real.pi_pos.le, norm_I_mul_sub_half_sq]
    have hden_ge : denomMin ≤ (q ^ 2 + ξ ^ 2 / 4) * (2 * Real.pi) := by
      dsimp only [denomMin]; nlinarith [sq_nonneg q, Real.pi_pos]
    calc ‖TauCeti.Polylog.polylog 2 w‖ / ((q ^ 2 + ξ ^ 2 / 4) * (2 * Real.pi))
        ≤ (C * (M * Real.exp (-q ^ 2 / 2))) / ((q ^ 2 + ξ ^ 2 / 4) * (2 * Real.pi)) :=
          div_le_div_of_nonneg_right
            (hpoly.trans (mul_le_mul_of_nonneg_left hw_norm hC_nn)) (by positivity)
      _ ≤ (C * (M * Real.exp (-q ^ 2 / 2))) / denomMin :=
          div_le_div_of_nonneg_left (by positivity) hdenom_pos hden_ge
      _ = (C * M / denomMin) * Real.exp (-q ^ 2 / 2) := by ring

private lemma aestronglyMeasurable_of_continuousOn_compl_zero {f : ℝ → ℝ}
    (hcont : ContinuousOn f ({0}ᶜ)) :
    AEStronglyMeasurable f volume := by
  have hvol : volume.restrict ({0}ᶜ : Set ℝ) = volume :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simp)
  rw [← hvol]
  exact hcont.aestronglyMeasurable isOpen_compl_singleton.measurableSet

/-- Integrability of `psiMainIntegrand ξ z` on `ℝ` for every `ξ > 0` and `z : ℝ`. -/
theorem integrable_psiMainIntegrand {ξ : ℝ} (hξ : 0 < ξ) (z : ℝ) :
    Integrable (psiMainIntegrand ξ z) := by
  let C : ℝ := (2 + Real.pi ^ 2 / 6 + (1 / 2) * (|z| + Real.pi) ^ 2) * |z| /
    ((ξ / 2) ^ 2 * (2 * Real.pi))
  have hg : Integrable (fun q : ℝ ↦ C * Real.exp (-q ^ 2 / 2)) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
      (Filter.Eventually.of_forall fun q ↦ by ring_nf)).const_mul C
  have hae_ne : ∀ᵐ q : ℝ ∂volume, q ≠ 0 := by rw [ae_iff]; simp
  refine hg.mono' (aestronglyMeasurable_of_continuousOn_compl_zero ?_)
    (hae_ne.mono fun q hq ↦ psiMainIntegrand_abs_le_of_norm_le hξ (abs_nonneg z) le_rfl hq)
  intro q hq
  have hq0 : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
  by_cases hz0 : z = 0
  · subst hz0
    have hfun : psiMainIntegrand ξ 0 = fun _ ↦ 0 := funext (psiMainIntegrand_zero_z ξ)
    rw [hfun]; exact continuousOn_const q hq
  · have h1w : 1 - (z : ℂ) * kernelDir ξ q ∈ Complex.slitPlane :=
      Or.inr (by
        simp only [Complex.sub_im, Complex.one_im, zero_sub]
        rw [mul_kernelDir_im]
        exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hz0 hq0) (Real.exp_pos _).ne'))
    have hopen : IsOpen {w : ℂ | 1 - w ∈ Complex.slitPlane} :=
      Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)
    have hpoly_cont : ContinuousAt
        (fun s : ℝ ↦ TauCeti.Polylog.polylog 2 ((z : ℂ) * kernelDir ξ s)) q :=
      (TauCeti.Polylog.continuousOn_polylog_two_slit.continuousAt (hopen.mem_nhds h1w)).comp
        (g := TauCeti.Polylog.polylog 2) (f := fun s : ℝ ↦ (z : ℂ) * kernelDir ξ s)
        (by unfold kernelDir; fun_prop)
    have hden_ne : (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (I_mul_sub_half_ne_zero hξ.ne' q))
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hfun : psiMainIntegrand ξ z = fun s : ℝ ↦
        (-TauCeti.Polylog.polylog 2 ((z : ℂ) * kernelDir ξ s) /
          ((Complex.I * (s : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi))).re :=
      funext (psiMainIntegrand_eq_kernelDir ξ z)
    rw [hfun]
    exact (Complex.continuous_re.continuousAt.comp
      (hpoly_cont.neg.div (by fun_prop) hden_ne)).continuousWithinAt

/-- Continuity of `z ↦ psiMainBranch ξ z` at any `z₀ > zCrit ξ` for `ξ > 0`. -/
theorem continuousAt_psiMainBranch {ξ z₀ : ℝ} (hξ : 0 < ξ) (hz₀ : zCrit ξ < z₀) :
    ContinuousAt (psiMainBranch ξ) z₀ := by
  have hfun : psiMainBranch ξ = fun z ↦ ∫ q : ℝ, psiMainIntegrand ξ z q :=
    funext (psiMainBranch_of_ne_zero hξ.ne')
  rw [hfun]
  have hae_ne : ∀ᵐ q : ℝ ∂volume, q ≠ 0 := by rw [ae_iff]; simp
  have hmeas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (psiMainIntegrand ξ z) volume :=
    Filter.Eventually.of_forall fun z ↦ (integrable_psiMainIntegrand hξ z).aestronglyMeasurable
  have hcont_q : ∀ᵐ q : ℝ ∂volume, ContinuousAt (fun z ↦ psiMainIntegrand ξ z q) z₀ := by
    refine Filter.Eventually.of_forall fun q ↦ ?_
    have h1w := one_sub_mul_kernelDir_mem_slitPlane hξ hz₀ q
    have hopen : IsOpen {w : ℂ | 1 - w ∈ Complex.slitPlane} :=
      Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)
    have hpoly_cont : ContinuousAt
        (fun z : ℝ ↦ TauCeti.Polylog.polylog 2 ((z : ℂ) * kernelDir ξ q)) z₀ :=
      (TauCeti.Polylog.continuousOn_polylog_two_slit.continuousAt (hopen.mem_nhds h1w)).comp
        (g := TauCeti.Polylog.polylog 2) (f := fun z : ℝ ↦ (z : ℂ) * kernelDir ξ q)
        (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    have hrew : (fun z : ℝ ↦ psiMainIntegrand ξ z q) = fun z : ℝ ↦
        (-TauCeti.Polylog.polylog 2 ((z : ℂ) * kernelDir ξ q) /
          ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi))).re :=
      funext fun z ↦ psiMainIntegrand_eq_kernelDir ξ z q
    rw [hrew]
    exact Complex.continuous_re.continuousAt.comp (hpoly_cont.neg.div_const _)
  let M : ℝ := |z₀| + 1
  have hM : 0 ≤ M := by positivity
  let C : ℝ := (2 + Real.pi ^ 2 / 6 + (1 / 2) * (M + Real.pi) ^ 2) * M /
    ((ξ / 2) ^ 2 * (2 * Real.pi))
  have hg : Integrable (fun q : ℝ ↦ C * Real.exp (-q ^ 2 / 2)) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
      (Filter.Eventually.of_forall fun q ↦ by ring_nf)).const_mul C
  refine continuousAt_of_dominated hmeas ?_ hg hcont_q
  filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz
  have hz_dist : |z - z₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hz
  have hzM : |z| ≤ M := by
    have := abs_sub_abs_le_abs_sub z z₀
    dsimp only [M]; linarith
  exact hae_ne.mono fun q hq ↦ psiMainIntegrand_abs_le_of_norm_le hξ hM hzM hq

/-- Continuity of `psiMainBranch ξ` on `(zCrit ξ, ∞)` for `ξ > 0`. -/
theorem continuousOn_psiMainBranch {ξ : ℝ} (hξ : 0 < ξ) :
    ContinuousOn (psiMainBranch ξ) (Set.Ioi (zCrit ξ)) :=
  fun _ hz ↦ (continuousAt_psiMainBranch hξ hz).continuousWithinAt

/-! ### 2. Typical value `Z_typ = Ψ_ξ'(0) = (1 / 2) Erfc(ξ / 2)` (`\eqref{Ztyp}`) -/

private noncomputable def lorentzGaussianAux (a : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ u : ℝ, Real.exp (-a ^ 2 * (u ^ 2 + 1)) / (u ^ 2 + 1)

private lemma continuous_lorentzGaussianIntegrand (a : ℝ) :
    Continuous fun u : ℝ ↦ Real.exp (-a ^ 2 * (u ^ 2 + 1)) / (u ^ 2 + 1) :=
  (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-a ^ 2 * (u ^ 2 + 1))).div₀
    (by fun_prop) fun u ↦ by positivity

private lemma integrable_lorentzGaussianAux (a : ℝ) :
    Integrable fun u : ℝ ↦ Real.exp (-a ^ 2 * (u ^ 2 + 1)) / (u ^ 2 + 1) := by
  refine integrable_inv_one_add_sq.mono'
    (continuous_lorentzGaussianIntegrand a).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ ?_)
  have hden : 0 < u ^ 2 + 1 := by positivity
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) hden), div_eq_mul_inv,
    add_comm 1 (u ^ 2)]
  have hexp : Real.exp (-a ^ 2 * (u ^ 2 + 1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg a, sq_nonneg u])
  nlinarith [inv_pos.mpr (show 0 < u ^ 2 + 1 by positivity)]

private lemma continuous_lorentzGaussianAux : Continuous lorentzGaussianAux := by
  unfold lorentzGaussianAux
  refine continuous_const.mul (continuous_of_dominated
    (fun a ↦ (continuous_lorentzGaussianIntegrand a).aestronglyMeasurable)
    (fun a ↦ Filter.Eventually.of_forall fun u ↦ ?_) integrable_inv_one_add_sq
    (Filter.Eventually.of_forall fun u ↦ ?_))
  · have hden : 0 < u ^ 2 + 1 := by positivity
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) hden), div_eq_mul_inv,
      add_comm 1 (u ^ 2)]
    have hexp : Real.exp (-a ^ 2 * (u ^ 2 + 1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg a, sq_nonneg u])
    nlinarith [inv_pos.mpr (show 0 < u ^ 2 + 1 by positivity)]
  · exact ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x ^ 2 * (u ^ 2 + 1))).div_const
      (u ^ 2 + 1))

private lemma lorentzGaussianAux_zero :
    lorentzGaussianAux 0 = TauCeti.Real.erfc 0 / 2 := by
  rw [lorentzGaussianAux, TauCeti.Real.erfc_zero]
  have hcongr : (fun u : ℝ ↦ Real.exp (-0 ^ 2 * (u ^ 2 + 1)) / (u ^ 2 + 1)) =
      fun u : ℝ ↦ (1 + u ^ 2)⁻¹ := by
    funext u; simp [add_comm]
  rw [hcongr, integral_univ_inv_one_add_sq]
  field_simp [Real.pi_ne_zero]

private lemma hasDerivAt_lorentzGaussianAux {a : ℝ} (ha : 0 < a) :
    HasDerivAt lorentzGaussianAux (-Real.exp (-a ^ 2) / Real.sqrt Real.pi) a := by
  let δ : ℝ := min (a / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos ha) zero_lt_one
  have hδ_half : δ ≤ a / 2 := min_le_left _ _
  have hδ_one : δ ≤ 1 := min_le_right _ _
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x u : ℝ ↦ Real.exp (-x ^ 2 * (u ^ 2 + 1)) / (u ^ 2 + 1))
    (F' := fun x u : ℝ ↦ -2 * x * Real.exp (-x ^ 2) * Real.exp (-x ^ 2 * u ^ 2))
    (bound := fun u : ℝ ↦ 2 * (a + 1) * Real.exp (-δ ^ 2 * u ^ 2))
    (s := Metric.ball a δ) (Metric.ball_mem_nhds a hδ_pos)
    (Filter.Eventually.of_forall fun x ↦
      (continuous_lorentzGaussianIntegrand x).aestronglyMeasurable)
    (integrable_lorentzGaussianAux a) (by fun_prop)
    (Filter.Eventually.of_forall fun u x hx ↦ ?_)
    ((integrable_exp_neg_mul_sq (sq_pos_of_pos hδ_pos)).const_mul (2 * (a + 1)))
    (Filter.Eventually.of_forall fun u x _ ↦ ?_)
  · have hmul := hdiff.2.const_mul (1 / (2 * Real.pi))
    have hint_val : ∫ u : ℝ, -2 * a * Real.exp (-a ^ 2) * Real.exp (-a ^ 2 * u ^ 2) =
        -2 * a * Real.exp (-a ^ 2) * (Real.sqrt Real.pi / a) := by
      rw [integral_const_mul, integral_gaussian (a ^ 2), Real.sqrt_div Real.pi_pos.le,
        Real.sqrt_sq ha.le]
    rw [hint_val] at hmul
    refine hmul.congr_deriv ?_
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    calc (1 / (2 * Real.pi)) * (-2 * a * Real.exp (-a ^ 2) * (Real.sqrt Real.pi / a))
        = -Real.exp (-a ^ 2) * Real.sqrt Real.pi / Real.pi := by
          field_simp [ha.ne', Real.pi_ne_zero]
      _ = -Real.exp (-a ^ 2) * Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 2 := by
          rw [Real.sq_sqrt Real.pi_pos.le]
      _ = -Real.exp (-a ^ 2) / Real.sqrt Real.pi := by
          field_simp [hsqrt_ne]
  · have hx_dist : |x - a| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.mp hx
    have hx_bounds := abs_lt.mp hx_dist
    have hx_lo : δ ≤ x := by linarith [hx_bounds.1]
    have hx_hi : x ≤ a + 1 := by linarith [hx_bounds.2]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
      abs_of_pos (hδ_pos.trans_le hx_lo), abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have hexp1 : Real.exp (-x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    have hexp2 : Real.exp (-x ^ 2 * u ^ 2) ≤ Real.exp (-δ ^ 2 * u ^ 2) := by
      apply Real.exp_le_exp.mpr
      have : δ ^ 2 ≤ x ^ 2 := by nlinarith
      nlinarith [sq_nonneg u]
    calc 2 * x * Real.exp (-x ^ 2) * Real.exp (-x ^ 2 * u ^ 2)
        ≤ 2 * (a + 1) * 1 * Real.exp (-δ ^ 2 * u ^ 2) := by gcongr
      _ = 2 * (a + 1) * Real.exp (-δ ^ 2 * u ^ 2) := by ring
  · have hden : u ^ 2 + 1 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun y : ℝ ↦ -y ^ 2 * (u ^ 2 + 1)) (-2 * x * (u ^ 2 + 1)) x := by
      convert (((hasDerivAt_pow 2 x).neg).mul_const (u ^ 2 + 1)) using 1; ring
    refine ((h1.exp).div_const (u ^ 2 + 1)).congr_deriv ?_
    have hexp_eq : Real.exp (-x ^ 2 * (u ^ 2 + 1)) =
        Real.exp (-x ^ 2) * Real.exp (-x ^ 2 * u ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_eq]
    field_simp [hden]

private lemma lorentzGaussianAux_eq_erfc_div_two {a : ℝ} (ha : 0 ≤ a) :
    lorentzGaussianAux a = TauCeti.Real.erfc a / 2 := by
  let g : ℝ → ℝ := fun x ↦ lorentzGaussianAux x - TauCeti.Real.erfc x / 2
  have hg_cont : Continuous g :=
    continuous_lorentzGaussianAux.sub (TauCeti.Real.continuous_erfc.div_const 2)
  have hg_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g 0 x := by
    intro x hx
    have h1 := hasDerivAt_lorentzGaussianAux hx
    have h2 := (TauCeti.Real.hasDerivAt_erfc x).div_const 2
    refine (h1.sub h2).congr_deriv ?_
    ring
  have hg0 : g 0 = 0 := sub_eq_zero.mpr lorentzGaussianAux_zero
  rcases ha.eq_or_lt with rfl | ha_pos
  · exact sub_eq_zero.mp hg0
  · have hconst : ∀ x ∈ Set.Ioi (0 : ℝ), g x = g 1 := fun x hx ↦
      isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi 0).isPreconnected
        (fun y hy ↦ (hg_deriv y hy).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ (hg_deriv y hy).deriv) hx zero_lt_one
    have hlim : Tendsto g (𝓝[>] 0) (𝓝 (g 1)) :=
      tendsto_const_nhds.congr'
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦ (hconst x hx).symm)
    have hlim0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
      (hg_cont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hg1 : g 1 = g 0 := tendsto_nhds_unique hlim hlim0
    exact sub_eq_zero.mp ((hconst a ha_pos).trans (hg1.trans hg0))

/-- Gaussian–Lorentzian integral identity: for `ξ > 0`,
`(ξ / 2) ∫_ℝ exp(-q² - ξ² / 4) / (2π (q² + (ξ / 2)²)) dq = (1 / 2) Erfc(ξ / 2)`. -/
theorem integral_lorentz_gaussian_eq_erfc_div_two {ξ : ℝ} (hξ : 0 < ξ) :
    (ξ / 2) * ∫ q : ℝ, Real.exp (-q ^ 2 - ξ ^ 2 / 4) / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2)) =
      TauCeti.Real.erfc (ξ / 2) / 2 := by
  let a : ℝ := ξ / 2
  have ha : 0 < a := half_pos hξ
  have hcomp := Measure.integral_comp_mul_left
    (fun q : ℝ ↦ Real.exp (-q ^ 2 - a ^ 2) / (2 * Real.pi * (q ^ 2 + a ^ 2))) a
  rw [abs_inv, abs_of_pos ha, smul_eq_mul] at hcomp
  have hrew :
      (fun u : ℝ ↦ Real.exp (-(a * u) ^ 2 - a ^ 2) / (2 * Real.pi * ((a * u) ^ 2 + a ^ 2))) =
      fun u : ℝ ↦
        (1 / (2 * Real.pi * a ^ 2)) * (Real.exp (-a ^ 2 * (u ^ 2 + 1)) / (u ^ 2 + 1)) := by
    funext u
    have hden : u ^ 2 + 1 ≠ 0 := by positivity
    have hexp : -(a * u) ^ 2 - a ^ 2 = -a ^ 2 * (u ^ 2 + 1) := by ring
    have hpoly : (a * u) ^ 2 + a ^ 2 = a ^ 2 * (u ^ 2 + 1) := by ring
    rw [hexp, hpoly]
    field_simp [ha.ne', Real.pi_ne_zero, hden]
  rw [hrew, integral_const_mul] at hcomp
  have hq_eq : (ξ / 2) * ∫ q : ℝ, Real.exp (-q ^ 2 - ξ ^ 2 / 4) /
      (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2)) = lorentzGaussianAux a := by
    have hξ4 : ξ ^ 2 / 4 = a ^ 2 := by dsimp only [a]; ring
    rw [hξ4]
    have hval : ∫ q : ℝ, Real.exp (-q ^ 2 - a ^ 2) / (2 * Real.pi * (q ^ 2 + a ^ 2)) =
        a * ((1 / (2 * Real.pi * a ^ 2)) *
          ∫ u : ℝ, Real.exp (-a ^ 2 * (u ^ 2 + 1)) / (u ^ 2 + 1)) := by
      have h1 := congrArg (fun x ↦ a * x) hcomp
      rw [← mul_assoc a a⁻¹] at h1
      rw [mul_inv_cancel₀ ha.ne', one_mul] at h1
      exact h1.symm
    change a * ∫ q : ℝ, Real.exp (-q ^ 2 - a ^ 2) / (2 * Real.pi * (q ^ 2 + a ^ 2)) = _
    rw [hval, lorentzGaussianAux]
    field_simp [ha.ne', Real.pi_ne_zero]
  rw [hq_eq]
  exact lorentzGaussianAux_eq_erfc_div_two ha.le

private lemma psiMainIntegrand_zero_bound {z q : ℝ} (hz : |z| ≤ 1) :
    |psiMainIntegrand 0 z q| ≤ z ^ 2 * Real.exp (-2 * q ^ 2) / (2 * Real.pi) := by
  by_cases hq : q = 0
  · subst hq
    rw [psiMainIntegrand_def]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, zero_div, zero_pow two_ne_zero,
      div_zero, Complex.zero_re, abs_zero]
    positivity
  · rw [psiMainIntegrand_eq_kernelDir]
    have hw_norm : ‖(z : ℂ) * kernelDir 0 q‖ = |z| * |q| * Real.exp (-q ^ 2) := by
      rw [norm_mul, norm_kernelDir, I_mul_sub_half_eq]
      simp [Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    have hw_le1 : ‖(z : ℂ) * kernelDir 0 q‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [norm_kernelDir_le_one 0 q, norm_nonneg (kernelDir 0 q)]
    have h1 := TauCeti.Polylog.norm_polylog_two_sub_sum_le hw_le1 (N := 1) le_rfl
    rw [Finset.sum_range_one] at h1
    simp only [pow_one, Nat.cast_one, zero_add, div_one] at h1
    have hker0 : kernelDir 0 q = ((q * Real.exp (-q ^ 2) : ℝ) : ℂ) * Complex.I := by
      rw [kernelDir_eq_ofReal, I_mul_sub_half_eq]
      simp only [neg_zero, zero_div, Complex.ofReal_zero, zero_add]
      push_cast; ring
    have hden : (Complex.I * (q : ℂ) - (0 : ℝ) / 2) ^ 2 * (2 * Real.pi) =
        ((-2 * Real.pi * q ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_zero, zero_div, sub_zero]
      calc (Complex.I * (q : ℂ)) ^ 2 * (2 * Real.pi)
          = (q : ℂ) ^ 2 * Complex.I ^ 2 * (2 * Real.pi) := by ring
        _ = (q : ℂ) ^ 2 * (-1) * (2 * Real.pi) := by rw [Complex.I_sq]
        _ = ((-2 * Real.pi * q ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hdiv_re : ∀ (c : ℂ) (r : ℝ), (c / (r : ℂ)).re = c.re / r := by
      intro c r
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
    have hlin_re :
        (-(TauCeti.Polylog.polylog 2 ((z : ℂ) * kernelDir 0 q) - (z : ℂ) * kernelDir 0 q) /
          ((-2 * Real.pi * q ^ 2 : ℝ) : ℂ)).re =
        (-TauCeti.Polylog.polylog 2 ((z : ℂ) * kernelDir 0 q) /
          ((-2 * Real.pi * q ^ 2 : ℝ) : ℂ)).re := by
      rw [hdiv_re, hdiv_re, hker0, ← mul_assoc, ← Complex.ofReal_mul]
      simp only [Complex.neg_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one]
    rw [hden, ← hlin_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    have hden_neg : -2 * Real.pi * q ^ 2 < 0 := by
      have := Real.pi_pos
      have : 0 < q ^ 2 := sq_pos_iff.mpr hq
      nlinarith
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hden_neg]
    have hsq : ‖(z : ℂ) * kernelDir 0 q‖ ^ 2 = z ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2) := by
      rw [hw_norm, mul_pow, mul_pow, sq_abs, sq_abs, ← Real.exp_nat_mul]
      congr 1; ring
    have hnum : ‖TauCeti.Polylog.polylog 2 ((z : ℂ) * kernelDir 0 q) - (z : ℂ) * kernelDir 0 q‖ ≤
        z ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2) := by
      rw [← hsq]
      simpa using h1
    calc ‖TauCeti.Polylog.polylog 2 ((z : ℂ) * kernelDir 0 q) - (z : ℂ) * kernelDir 0 q‖ /
          -(-2 * Real.pi * q ^ 2)
        ≤ (z ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2)) / (2 * Real.pi * q ^ 2) := by
          rw [show -(-2 * Real.pi * q ^ 2) = 2 * Real.pi * q ^ 2 by ring]
          exact div_le_div_of_nonneg_right hnum (by positivity)
      _ = z ^ 2 * Real.exp (-2 * q ^ 2) / (2 * Real.pi) := by
          field_simp [hq, Real.pi_ne_zero]

private lemma integrable_psiMainIntegrand_zero {z : ℝ} (hz : |z| ≤ 1) :
    Integrable (psiMainIntegrand 0 z) := by
  have hg : Integrable (fun q : ℝ ↦ z ^ 2 * Real.exp (-2 * q ^ 2) / (2 * Real.pi)) :=
    ((integrable_exp_neg_mul_sq two_pos).const_mul (z ^ 2 / (2 * Real.pi))).congr
      (Filter.Eventually.of_forall fun q ↦ by ring)
  refine hg.mono' (aestronglyMeasurable_of_continuousOn_compl_zero ?_)
    (Filter.Eventually.of_forall fun q ↦ psiMainIntegrand_zero_bound hz)
  intro q hq
  have hq0 : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
  by_cases hz0 : z = 0
  · subst hz0
    have hfun : psiMainIntegrand 0 0 = fun _ ↦ 0 := funext (psiMainIntegrand_zero_z 0)
    rw [hfun]; exact continuousOn_const q hq
  · have h1w : 1 - (z : ℂ) * kernelDir 0 q ∈ Complex.slitPlane :=
      Or.inr (by
        simp only [Complex.sub_im, Complex.one_im, zero_sub]
        rw [mul_kernelDir_im]
        exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hz0 hq0) (Real.exp_pos _).ne'))
    have hopen : IsOpen {w : ℂ | 1 - w ∈ Complex.slitPlane} :=
      Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)
    have hpoly_cont : ContinuousAt
        (fun s : ℝ ↦ TauCeti.Polylog.polylog 2 ((z : ℂ) * kernelDir 0 s)) q :=
      (TauCeti.Polylog.continuousOn_polylog_two_slit.continuousAt (hopen.mem_nhds h1w)).comp
        (g := TauCeti.Polylog.polylog 2) (f := fun s : ℝ ↦ (z : ℂ) * kernelDir 0 s)
        (by unfold kernelDir; fun_prop)
    have hden_ne : (Complex.I * (q : ℂ) - (0 : ℝ) / 2) ^ 2 * (2 * Real.pi) ≠ 0 := by
      simp only [Complex.ofReal_zero, zero_div, sub_zero]
      exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero Complex.I_ne_zero
        (Complex.ofReal_ne_zero.mpr hq0)))
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hfun : psiMainIntegrand 0 z = fun s : ℝ ↦
        (-TauCeti.Polylog.polylog 2 ((z : ℂ) * kernelDir 0 s) /
          ((Complex.I * (s : ℂ) - (0 : ℝ) / 2) ^ 2 * (2 * Real.pi))).re :=
      funext (psiMainIntegrand_eq_kernelDir 0 z)
    rw [hfun]
    exact (Complex.continuous_re.continuousAt.comp
      (hpoly_cont.neg.div (by fun_prop) hden_ne)).continuousWithinAt

private lemma psiMainIntegrand_pos_linear_re {ξ z q : ℝ} (hξ : 0 < ξ) :
    (-((z : ℂ) * kernelDir ξ q) /
      ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi))).re =
    z * ((ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2))) := by
  have hu_ne : Complex.I * (q : ℂ) - (ξ : ℂ) / 2 ≠ 0 := I_mul_sub_half_ne_zero hξ.ne' q
  have hconj_prod : (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) *
      (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2) = ((q ^ 2 + (ξ / 2) ^ 2 : ℝ) : ℂ) := by
    rw [I_mul_sub_half_eq]
    calc (((-ξ / 2 : ℝ) : ℂ) + (q : ℂ) * Complex.I) *
          (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2)
        = (((-ξ / 2 : ℝ) : ℂ) + (q : ℂ) * Complex.I) *
          (((-ξ / 2 : ℝ) : ℂ) - (q : ℂ) * Complex.I) := by congr 1; push_cast; ring
      _ = ((-ξ / 2 : ℝ) : ℂ) ^ 2 - ((q : ℂ) * Complex.I) ^ 2 := by ring
      _ = ((-ξ / 2 : ℝ) : ℂ) ^ 2 - (q : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = ((q ^ 2 + (ξ / 2) ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
  have hquot : -((z : ℂ) * kernelDir ξ q) /
      ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)) =
      (-(z : ℂ) * ((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) *
        (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2)) /
      ((2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2) : ℝ) : ℂ) := by
    rw [kernelDir_eq_ofReal]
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
              ((q ^ 2 + (ξ / 2) ^ 2 : ℝ) : ℂ) * (2 * Real.pi) := by rw [hconj_prod]
        _ = (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) *
              ((2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2) : ℝ) : ℂ) := by push_cast; ring
    have hpi_ne : ((2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hden1 : (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hu_ne)
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    rw [div_eq_div_iff hden1 hpi_ne]
    calc -((z : ℂ) * ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) *
          ((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ))) *
          ((2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2) : ℝ) : ℂ)
        = -((z : ℂ) * ((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ)) *
            ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) *
              ((2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2) : ℝ) : ℂ)) := by ring
      _ = -((z : ℂ) * ((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ)) *
            ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi) *
              (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2)) := by rw [← hden_eq]
      _ = -(z : ℂ) * ((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) *
            (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2) *
            ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)) := by ring
  rw [hquot, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  have hnum_re : (-(z : ℂ) * ((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) *
      (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2)).re =
      z * (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) := by
    have hrew : -(z : ℂ) * ((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) *
        (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2) =
        ((z * Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) *
          (((ξ / 2 : ℝ) : ℂ) + (q : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hrew, Complex.mul_re]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hnum_re]
  ring

/-- **Typical right-tail value `Z_typ = Ψ_ξ'(0) = (1 / 2) Erfc(ξ / 2)`** for all `ξ ≥ 0`. -/
theorem hasDerivAt_psiMainBranch_zero {ξ : ℝ} (hξ : 0 ≤ ξ) :
    HasDerivAt (psiMainBranch ξ) (TauCeti.Real.erfc (ξ / 2) / 2) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, ← tendsto_sub_nhds_zero_iff]
  simp only [zero_add]
  rcases hξ.eq_or_lt with rfl | hξ_pos
  · rw [zero_div, TauCeti.Real.erfc_zero]
    let C : ℝ := ∫ q : ℝ, Real.exp (-2 * q ^ 2) / (2 * Real.pi)
    have hC_lim : Tendsto (fun t : ℝ ↦ C * |t|) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Tendsto (fun t : ℝ ↦ C * |t|) (𝓝 0) (𝓝 (C * |(0 : ℝ)|)) :=
        tendsto_const_nhds.mul continuous_abs.continuousAt
      simpa using hc.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hC_lim
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
      self_mem_nhdsWithin] with t ht (ht0 : t ≠ 0)
    have ht_le : |t| ≤ 1 := by simpa [Real.dist_eq] using (Metric.mem_ball.mp ht).le
    rw [psiMainBranch_zero_param, psiMainBranch_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs]
    have hsub : t⁻¹ * ((∫ q : ℝ, psiMainIntegrand 0 t q) + t / 2) - 1 / 2 =
        t⁻¹ * ∫ q : ℝ, psiMainIntegrand 0 t q := by
      field_simp [ht0]; ring
    rw [hsub, abs_mul, abs_inv]
    have hint_le : |∫ q : ℝ, psiMainIntegrand 0 t q| ≤ t ^ 2 * C := by
      calc |∫ q : ℝ, psiMainIntegrand 0 t q|
          ≤ ∫ q : ℝ, |psiMainIntegrand 0 t q| := abs_integral_le_integral_abs
        _ ≤ ∫ q : ℝ, t ^ 2 * Real.exp (-2 * q ^ 2) / (2 * Real.pi) :=
            integral_mono (integrable_psiMainIntegrand_zero ht_le).abs
              (((integrable_exp_neg_mul_sq two_pos).const_mul (t ^ 2 / (2 * Real.pi))).congr
                (Filter.Eventually.of_forall fun q ↦ by ring))
              (fun q ↦ psiMainIntegrand_zero_bound ht_le)
        _ = t ^ 2 * C := by
            have hrew : (fun q : ℝ ↦ t ^ 2 * Real.exp (-2 * q ^ 2) / (2 * Real.pi)) =
                fun q : ℝ ↦ t ^ 2 * (Real.exp (-2 * q ^ 2) / (2 * Real.pi)) := by
              funext q; ring
            rw [hrew, integral_const_mul]
    calc |t|⁻¹ * |∫ q : ℝ, psiMainIntegrand 0 t q|
        ≤ |t|⁻¹ * (t ^ 2 * C) := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = C * |t| := by
          rw [← sq_abs]
          field_simp [abs_ne_zero.mpr ht0]
  · rw [← integral_lorentz_gaussian_eq_erfc_div_two hξ_pos]
    let f₀ : ℝ → ℝ := fun q ↦
      Real.exp (-q ^ 2 - ξ ^ 2 / 4) / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2))
    have hf₀_int : Integrable f₀ := by
      have hdom : Integrable fun q : ℝ ↦
          (1 / (2 * Real.pi * (ξ / 2) ^ 2)) * Real.exp (-q ^ 2) :=
        ((integrable_exp_neg_mul_sq zero_lt_one).congr
          (Filter.Eventually.of_forall fun q ↦ by ring_nf)).const_mul _
      refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun q ↦ ?_)
      dsimp only [f₀]
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hexp : Real.exp (-q ^ 2 - ξ ^ 2 / 4) ≤ Real.exp (-q ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ξ])
      have hden : 2 * Real.pi * (ξ / 2) ^ 2 ≤ 2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2) := by
        nlinarith [sq_nonneg q, Real.pi_pos]
      calc Real.exp (-q ^ 2 - ξ ^ 2 / 4) / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2))
          ≤ Real.exp (-q ^ 2) / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2)) :=
            div_le_div_of_nonneg_right hexp (by positivity)
        _ ≤ Real.exp (-q ^ 2) / (2 * Real.pi * (ξ / 2) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = 1 / (2 * Real.pi * (ξ / 2) ^ 2) * Real.exp (-q ^ 2) := by ring
    let C : ℝ := ∫ q : ℝ, Real.exp (-2 * q ^ 2 - ξ ^ 2 / 2) / (2 * Real.pi)
    have hC_lim : Tendsto (fun t : ℝ ↦ C * |t|) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Tendsto (fun t : ℝ ↦ C * |t|) (𝓝 0) (𝓝 (C * |(0 : ℝ)|)) :=
        tendsto_const_nhds.mul continuous_abs.continuousAt
      simpa using hc.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hC_lim
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
      self_mem_nhdsWithin] with t ht (ht0 : t ≠ 0)
    have ht_le : |t| ≤ 1 := by simpa [Real.dist_eq] using (Metric.mem_ball.mp ht).le
    rw [psiMainBranch_of_ne_zero hξ_pos.ne', psiMainBranch_zero, sub_zero, smul_eq_mul,
      Real.norm_eq_abs]
    have hsub : t⁻¹ * (∫ q : ℝ, psiMainIntegrand ξ t q) - (ξ / 2) * ∫ q : ℝ, f₀ q =
        t⁻¹ * ∫ q : ℝ, (psiMainIntegrand ξ t q - t * ((ξ / 2) * f₀ q)) := by
      rw [integral_sub (integrable_psiMainIntegrand hξ_pos t)
        ((hf₀_int.const_mul (ξ / 2)).const_mul t), integral_const_mul, integral_const_mul]
      field_simp [ht0]
    rw [hsub, abs_mul, abs_inv]
    have hpt : ∀ q : ℝ, |psiMainIntegrand ξ t q - t * ((ξ / 2) * f₀ q)| ≤
        t ^ 2 * Real.exp (-2 * q ^ 2 - ξ ^ 2 / 2) / (2 * Real.pi) := by
      intro q
      dsimp only [f₀]
      have hlin := psiMainIntegrand_pos_linear_re (z := t) hξ_pos (q := q)
      have heq_f : t * ((ξ / 2) * (Real.exp (-q ^ 2 - ξ ^ 2 / 4) /
            (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2)))) =
          t * ((ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) /
            (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2))) := by ring
      rw [heq_f, psiMainIntegrand_eq_kernelDir, ← hlin, ← Complex.sub_re]
      have hw_le1 : ‖(t : ℂ) * kernelDir ξ q‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        nlinarith [norm_kernelDir_le_one ξ q, norm_nonneg (kernelDir ξ q)]
      have h1 := TauCeti.Polylog.norm_polylog_two_sub_sum_le hw_le1 (N := 1) le_rfl
      rw [Finset.sum_range_one] at h1
      simp only [pow_one, Nat.cast_zero, zero_add, one_pow, Nat.cast_one, div_one,
        Nat.reduceAdd] at h1
      have hdiff_c : -TauCeti.Polylog.polylog 2 ((t : ℂ) * kernelDir ξ q) /
            ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)) -
          -((t : ℂ) * kernelDir ξ q) /
            ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)) =
          -(TauCeti.Polylog.polylog 2 ((t : ℂ) * kernelDir ξ q) - (t : ℂ) * kernelDir ξ q) /
            ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)) := by ring
      rw [hdiff_c]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_div, norm_neg, norm_mul, norm_pow, norm_mul, Complex.norm_ofNat,
        Complex.norm_of_nonneg Real.pi_pos.le, norm_I_mul_sub_half_sq]
      have hsq : ‖(t : ℂ) * kernelDir ξ q‖ ^ 2 =
          t ^ 2 * (q ^ 2 + ξ ^ 2 / 4) * Real.exp (-2 * q ^ 2 - ξ ^ 2 / 2) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_kernelDir, mul_pow, mul_pow,
          sq_abs, norm_I_mul_sub_half_sq, ← Real.exp_nat_mul,
          show (2 : ℕ) * (-q ^ 2 - ξ ^ 2 / 4) = -2 * q ^ 2 - ξ ^ 2 / 2 by push_cast; ring]
        ring
      have hden_pos : 0 < (q ^ 2 + ξ ^ 2 / 4) * (2 * Real.pi) := by positivity
      calc ‖TauCeti.Polylog.polylog 2 ((t : ℂ) * kernelDir ξ q) - (t : ℂ) * kernelDir ξ q‖ /
            ((q ^ 2 + ξ ^ 2 / 4) * (2 * Real.pi))
          ≤ (t ^ 2 * (q ^ 2 + ξ ^ 2 / 4) * Real.exp (-2 * q ^ 2 - ξ ^ 2 / 2)) /
              ((q ^ 2 + ξ ^ 2 / 4) * (2 * Real.pi)) :=
            div_le_div_of_nonneg_right (h1.trans_eq hsq) hden_pos.le
        _ = t ^ 2 * Real.exp (-2 * q ^ 2 - ξ ^ 2 / 2) / (2 * Real.pi) := by
            have hqξ_ne : q ^ 2 + ξ ^ 2 / 4 ≠ 0 := by positivity
            field_simp [hqξ_ne, Real.pi_ne_zero]
    have hg_int :
        Integrable fun q : ℝ ↦ t ^ 2 * Real.exp (-2 * q ^ 2 - ξ ^ 2 / 2) / (2 * Real.pi) :=
      ((integrable_exp_neg_mul_sq two_pos).const_mul
        (t ^ 2 * Real.exp (-ξ ^ 2 / 2) / (2 * Real.pi))).congr
        (Filter.Eventually.of_forall fun q ↦ by
          dsimp only
          rw [show -2 * q ^ 2 - ξ ^ 2 / 2 = (-ξ ^ 2 / 2) + (-2 * q ^ 2) by ring,
            Real.exp_add]; ring)
    have hint_le : |∫ q : ℝ, (psiMainIntegrand ξ t q - t * ((ξ / 2) * f₀ q))| ≤ t ^ 2 * C := by
      calc |∫ q : ℝ, (psiMainIntegrand ξ t q - t * ((ξ / 2) * f₀ q))|
          ≤ ∫ q : ℝ, |psiMainIntegrand ξ t q - t * ((ξ / 2) * f₀ q)| := abs_integral_le_integral_abs
        _ ≤ ∫ q : ℝ, t ^ 2 * Real.exp (-2 * q ^ 2 - ξ ^ 2 / 2) / (2 * Real.pi) :=
            integral_mono ((integrable_psiMainIntegrand hξ_pos t).sub
              ((hf₀_int.const_mul (ξ / 2)).const_mul t)).abs hg_int hpt
        _ = t ^ 2 * C := by
            have hrew : (fun q : ℝ ↦ t ^ 2 * Real.exp (-2 * q ^ 2 - ξ ^ 2 / 2) / (2 * Real.pi)) =
                fun q : ℝ ↦ t ^ 2 * (Real.exp (-2 * q ^ 2 - ξ ^ 2 / 2) / (2 * Real.pi)) := by
              funext q; ring
            rw [hrew, integral_const_mul]
    calc |t|⁻¹ * |∫ q : ℝ, (psiMainIntegrand ξ t q - t * ((ξ / 2) * f₀ q))|
        ≤ |t|⁻¹ * (t ^ 2 * C) := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = C * |t| := by
          rw [← sq_abs]
          field_simp [abs_ne_zero.mpr ht0]

/-- Evaluation of `deriv (psiMainBranch ξ) 0 = (1 / 2) Erfc(ξ / 2)` for `ξ ≥ 0`. -/
theorem deriv_psiMainBranch_zero {ξ : ℝ} (hξ : 0 ≤ ξ) :
    deriv (psiMainBranch ξ) 0 = TauCeti.Real.erfc (ξ / 2) / 2 :=
  (hasDerivAt_psiMainBranch_zero hξ).deriv

/-! ### 3. Erratum 2: Literal principal-value integral at `ξ = 0` without `+z / 2` -/

/-- Literal principal-value integral of the dilogarithm kernel at `ξ = 0` omitting the
Sokhotski–Plemelj half-residue `+z / 2`. -/
def literalPsiZeroIntegral (z : ℝ) : ℝ :=
  ∫ q : ℝ, psiMainIntegrand 0 z q

/-- Definitional unfolding of `literalPsiZeroIntegral`. -/
theorem literalPsiZeroIntegral_def (z : ℝ) :
    literalPsiZeroIntegral z = ∫ q : ℝ, psiMainIntegrand 0 z q := by
  unfold literalPsiZeroIntegral; rfl

/-- At `ξ = 0`, `psiMainIntegrand 0 z q` is even in `z` by Schwarz reflection of `polylog 2`. -/
theorem psiMainIntegrand_zero_neg (z q : ℝ) :
    psiMainIntegrand 0 (-z) q = psiMainIntegrand 0 z q := by
  by_cases hq : q = 0
  · subst hq
    simp only [psiMainIntegrand_def, Complex.ofReal_zero, mul_zero, zero_div, sub_zero,
      zero_pow two_ne_zero]
  · rw [psiMainIntegrand_eq_kernelDir, psiMainIntegrand_eq_kernelDir]
    have hker0 : kernelDir 0 q = ((q * Real.exp (-q ^ 2) : ℝ) : ℂ) * Complex.I := by
      rw [kernelDir_eq_ofReal, I_mul_sub_half_eq]
      simp only [neg_zero, zero_div, Complex.ofReal_zero, zero_add]
      push_cast; ring
    have hker_re : (kernelDir 0 q).re = 0 := by
      rw [hker0]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, sub_self]
    have hre_z : ((z : ℂ) * kernelDir 0 q).re = 0 := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hker_re, mul_zero,
        zero_mul, sub_self]
    have hw_conj :
        ((-z : ℝ) : ℂ) * kernelDir 0 q = starRingEnd ℂ ((z : ℂ) * kernelDir 0 q) := by
      apply Complex.ext
      · simp only [Complex.conj_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          hker_re, mul_zero, zero_mul, sub_self]
      · rw [Complex.ofReal_neg, neg_mul, Complex.neg_im, Complex.conj_im]
    have h1w : 1 - (z : ℂ) * kernelDir 0 q ∈ Complex.slitPlane := by
      left
      simp only [Complex.sub_re, Complex.one_re, hre_z, sub_zero, zero_lt_one]
    have hden : (Complex.I * (q : ℂ) - ((0 : ℝ) : ℂ) / 2) ^ 2 * (2 * Real.pi) =
        ((-2 * Real.pi * q ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_zero, zero_div, sub_zero]
      calc (Complex.I * (q : ℂ)) ^ 2 * (2 * Real.pi)
          = (q : ℂ) ^ 2 * Complex.I ^ 2 * (2 * Real.pi) := by ring
        _ = (q : ℂ) ^ 2 * (-1) * (2 * Real.pi) := by rw [Complex.I_sq]
        _ = ((-2 * Real.pi * q ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hdiv_re : ∀ (c : ℂ) (r : ℝ), (c / (r : ℂ)).re = c.re / r := by
      intro c r
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
    rw [hw_conj, TauCeti.Polylog.polylog_two_conj (Or.inl h1w), hden, hdiv_re, hdiv_re,
      Complex.neg_re, Complex.neg_re, Complex.conj_re]

/-- Because `psiMainIntegrand 0 z q` is even in `z`, `literalPsiZeroIntegral` is even in `z`. -/
theorem literalPsiZeroIntegral_even (z : ℝ) :
    literalPsiZeroIntegral (-z) = literalPsiZeroIntegral z := by
  simp only [literalPsiZeroIntegral_def]
  congr 1
  funext q
  exact psiMainIntegrand_zero_neg z q

/-- Without the `+z / 2` half-residue, `literalPsiZeroIntegral` has derivative `0` at `z = 0`. -/
theorem hasDerivAt_literalPsiZeroIntegral_zero :
    HasDerivAt literalPsiZeroIntegral 0 0 := by
  have hfun : literalPsiZeroIntegral = fun z : ℝ ↦ psiMainBranch 0 z - z / 2 := by
    funext z
    rw [literalPsiZeroIntegral_def, psiMainBranch_zero_param]
    ring
  rw [hfun]
  have h0 := hasDerivAt_psiMainBranch_zero (le_refl (0 : ℝ))
  rw [zero_div, TauCeti.Real.erfc_zero] at h0
  exact ((h0.fun_sub ((hasDerivAt_id (0 : ℝ)).div_const 2)).congr_deriv (by ring))

/-- Counterexample at `ξ = 0`: the literal principal-value integral `literalPsiZeroIntegral` has
derivative `0 ≠ (1 / 2) Erfc(0) = 1 / 2` at `z = 0`. -/
theorem deriv_literalPsiZeroIntegral_zero_ne :
    deriv literalPsiZeroIntegral 0 ≠ TauCeti.Real.erfc (0 / 2) / 2 := by
  rw [hasDerivAt_literalPsiZeroIntegral_zero.deriv, zero_div, TauCeti.Real.erfc_zero]
  norm_num

end Papers.arxiv_2307_15041
end
