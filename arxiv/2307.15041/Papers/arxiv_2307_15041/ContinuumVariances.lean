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

public import Papers.arxiv_2307_15041.ContinuumDerivatives

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Continuum Cumulant Second-Order Variances, Asymptotics, and Positivity

This module extends `Papers.«arxiv-2307.15041».ContinuumDerivatives` to formalize the
second-order variance predictions (Eqs. (37)–(38) and Eq. (45)) and asymptotic
vanishing/positivity properties of `Ψ_ξ'(z)` from `arXiv:2307.15041v1` under standard Lean
axioms:

1. **Second derivative at `z = 0` and variances of `Z` and `H` (Eqs. (37)–(38), Eq. (45))**:
   `hasDerivAt_deriv_psiMainBranch_zero` proves `Ψ_ξ''(0) = -exp(-ξ² / 2) / (4 √(2π))` for all
   `ξ ≥ 0`, yielding `continuumVarZ`, `continuumVarH`, and the Beta random-walk scaled variances
   `rwVarZ` and `rwVarH` (`rwVarH_zero_mul_sqrt` at `ξ = 0`, Eq. (45)).
2. **Asymptotics and positivity of `Ψ_ξ'(z)`**:
   `tendsto_deriv_psiMainBranch_atTop` (`Ψ_ξ'(+∞) = 0`), `tendsto_deriv_psiMainBranch_atBot`
   (`Ψ_ξ'(-∞) = 0`), pointwise positivity `psiMainDerivIntegrand_pos_of_Ioc` for `z ∈ (z_c(ξ), 0]`,
   and `deriv_psiMainBranch_pos_of_sqrt_two_le` (`Ψ_ξ'(z) > 0` for all `ξ ≥ √2` and `z ≥ z_c(ξ)`).

## Main declarations

* `Papers.«arxiv-2307.15041».hasDerivAt_deriv_psiMainBranch_zero`,
  `Papers.«arxiv-2307.15041».second_deriv_psiMainBranch_zero`,
  `Papers.«arxiv-2307.15041».continuumVarZ`, `Papers.«arxiv-2307.15041».continuumVarH`,
  `Papers.«arxiv-2307.15041».rwVarZ`, `Papers.«arxiv-2307.15041».rwVarH`,
  `Papers.«arxiv-2307.15041».rwVarH_zero_mul_sqrt`: second derivative at `z = 0` and variance
  predictions (Eqs. (37)–(38) and Eq. (45)).
* `Papers.«arxiv-2307.15041».tendsto_deriv_psiMainBranch_atTop`,
  `Papers.«arxiv-2307.15041».tendsto_deriv_psiMainBranch_atBot`,
  `Papers.«arxiv-2307.15041».psiMainDerivIntegrand_pos_of_Ioc`,
  `Papers.«arxiv-2307.15041».psiMainDerivIntegrand_pos_at_zCrit`,
  `Papers.«arxiv-2307.15041».deriv_psiMainBranch_pos_of_Icc_zero`,
  `Papers.«arxiv-2307.15041».deriv_psiMainBranch_pos_of_sqrt_two_le`: `±∞` limits and strict
  positivity of `Ψ_ξ'(z)`.

## Source correspondence

* Section III.E, L577–588 (`\eqref{Ztyp}`, Eqs. (37)–(38)): `hasDerivAt_deriv_psiMainBranch_zero`,
  `second_deriv_psiMainBranch_zero`, `continuumVarZ`, `continuumVarH`, `rwVarZ`, `rwVarH`,
  `continuumVarZ_eq_neg_second_deriv_div_sqrt`, `continuumVarH_eq_continuumVarZ_div`.
* Section V.B, L724–734 (Eq. (45)): `rwVarH_zero_eq`, `rwVarH_zero_mul_sqrt`.
* Appendix A, L1131–1133 (Fig. 10) and L1259–1336 (Tables III–V):
  `tendsto_deriv_psiMainBranch_atTop`, `tendsto_deriv_psiMainBranch_atBot`,
  `deriv_psiMainBranch_pos_of_Icc_zero`, `deriv_psiMainBranch_pos_of_sqrt_two_le`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology

namespace Papers.arxiv_2307_15041

/-! ### 1. Internal kernel helpers -/

private def kDirV (ξ q : ℝ) : ℂ :=
  (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) * Complex.exp (-((q : ℂ) ^ 2 + (ξ : ℂ) ^ 2 / 4))

private lemma kDirV_eq_ofReal (ξ q : ℝ) :
    kDirV ξ q =
      (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) * ((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) := by
  unfold kDirV
  rw [show -((q : ℂ) ^ 2 + (ξ : ℂ) ^ 2 / 4) = ((-q ^ 2 - ξ ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp]

private lemma psiMainDerivIntegrand_of_ne_zero_kDirV {z : ℝ} (hz : z ≠ 0) (ξ q : ℝ) :
    psiMainDerivIntegrand ξ z q =
      (Complex.log (1 - (z : ℂ) * kDirV ξ q) /
        ((z : ℂ) * (Complex.I * q - ξ / 2) ^ 2 * (2 * Real.pi))).re := by
  rw [psiMainDerivIntegrand_of_ne_zero hz, kDirV]

private lemma i_mul_sub_half_eqV (ξ q : ℝ) :
    Complex.I * (q : ℂ) - (ξ : ℂ) / 2 = ((-ξ / 2 : ℝ) : ℂ) + (q : ℂ) * Complex.I := by
  push_cast; ring

private lemma norm_i_mul_sub_half_sqV (ξ q : ℝ) :
    ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 = q ^ 2 + ξ ^ 2 / 4 := by
  rw [i_mul_sub_half_eqV, Complex.sq_norm, Complex.normSq_add_mul_I]
  ring

private lemma i_mul_sub_half_ne_zeroV {ξ : ℝ} (hξ : ξ ≠ 0) (q : ℝ) :
    Complex.I * (q : ℂ) - (ξ : ℂ) / 2 ≠ 0 := by
  intro h
  have hnorm : ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 = 0 := by
    rw [h, norm_zero, zero_pow two_ne_zero]
  rw [norm_i_mul_sub_half_sqV] at hnorm
  have : 0 < q ^ 2 + ξ ^ 2 / 4 := by positivity
  linarith

private lemma norm_kDirV (ξ q : ℝ) :
    ‖kDirV ξ q‖ = ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ * Real.exp (-q ^ 2 - ξ ^ 2 / 4) := by
  rw [kDirV_eq_ofReal, norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _)]

private lemma norm_kDirV_le_one (ξ q : ℝ) :
    ‖kDirV ξ q‖ ≤ 1 := by
  have hsq : ‖kDirV ξ q‖ ^ 2 ≤ 1 ^ 2 := by
    rw [norm_kDirV, mul_pow, norm_i_mul_sub_half_sqV, ← Real.exp_nat_mul]
    have h1 : (q ^ 2 + ξ ^ 2 / 4) * Real.exp (2 * (-q ^ 2 - ξ ^ 2 / 4)) ≤
        Real.exp (q ^ 2 + ξ ^ 2 / 4) * Real.exp (2 * (-q ^ 2 - ξ ^ 2 / 4)) := by
      gcongr; linarith [Real.add_one_le_exp (q ^ 2 + ξ ^ 2 / 4)]
    refine h1.trans ?_
    rw [← Real.exp_add, one_pow, Real.exp_le_one_iff]
    have hq : 0 ≤ q ^ 2 := sq_nonneg q
    have hxi : 0 ≤ ξ ^ 2 / 4 := by positivity
    linarith
  nlinarith [norm_nonneg (kDirV ξ q)]

private lemma mul_kDirV_re (ξ z q : ℝ) :
    ((z : ℂ) * kDirV ξ q).re = -z * (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) := by
  rw [kDirV_eq_ofReal, i_mul_sub_half_eqV, ← mul_assoc]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma mul_kDirV_im (ξ z q : ℝ) :
    ((z : ℂ) * kDirV ξ q).im = z * q * Real.exp (-q ^ 2 - ξ ^ 2 / 4) := by
  rw [kDirV_eq_ofReal, i_mul_sub_half_eqV, ← mul_assoc]
  simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma one_sub_mul_kDirV_mem_slitPlane {q : ℝ} (hq : q ≠ 0) (ξ z : ℝ) :
    1 - (z : ℂ) * kDirV ξ q ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hz : z = 0
  · left; simp [hz]
  · right
    simp only [Complex.sub_im, Complex.one_im, zero_sub, mul_kDirV_im]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hz hq) (Real.exp_pos _).ne')

private lemma div_ofReal_reV (c : ℂ) (r : ℝ) :
    (c / (r : ℂ)).re = c.re / r := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, div_eq_mul_inv]

private lemma neg_kDirV_div_re {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) :
    (-kDirV ξ q / ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi))).re =
      (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2)) := by
  have hden_ne : (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (i_mul_sub_half_ne_zeroV hξ.ne' q))
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hconj : (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) * (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2) =
      ((q ^ 2 + (ξ / 2) ^ 2 : ℝ) : ℂ) := by
    rw [i_mul_sub_half_eqV]
    calc (((-ξ / 2 : ℝ) : ℂ) + (q : ℂ) * Complex.I) * (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2)
        = (((-ξ / 2 : ℝ) : ℂ) + (q : ℂ) * Complex.I) *
            (((-ξ / 2 : ℝ) : ℂ) - (q : ℂ) * Complex.I) := by congr 1; push_cast; ring
      _ = ((-ξ / 2 : ℝ) : ℂ) ^ 2 - (q : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = ((q ^ 2 + (ξ / 2) ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
  have hquot : -kDirV ξ q / ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)) =
      (-((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) * (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2)) /
        ((2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2) : ℝ) : ℂ) := by
    rw [kDirV_eq_ofReal]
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
  rw [hquot, div_ofReal_reV]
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

/-! ### 2. Second derivative at `z = 0` and variances (Eqs. (37)–(38), Eq. (45)) -/

private lemma norm_log_one_add_sub_quadratic_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 + w) - w + w ^ 2 / 2‖ ≤ 2 * ‖w‖ ^ 3 := by
  let g : ℝ → ℂ := fun t ↦
    Complex.log (1 + (t : ℂ) * w) - (t : ℂ) * w + ((t : ℂ) * w) ^ 2 / 2
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g (((t : ℂ) ^ 2 * w ^ 3) / (1 + (t : ℂ) * w)) t := by
    intro t ht
    have htw_le : ‖(t : ℂ) * w‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg w]
    have hslit : 1 + (t : ℂ) * w ∈ Complex.slitPlane := by
      left
      have hre_ge : -(1 / 2 : ℝ) ≤ ((t : ℂ) * w).re := by
        have := Complex.abs_re_le_norm ((t : ℂ) * w)
        linarith [abs_le.mp (this.trans htw_le)]
      simp only [Complex.add_re, Complex.one_re]
      linarith
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) (1 * w) t :=
      (Complex.ofRealCLM.hasDerivAt).mul_const w
    simp only [one_mul] at hlin
    have hlog := (Complex.hasDerivAt_log hslit).comp t (hlin.const_add 1)
    have hsq := ((hlin.pow 2).div_const 2)
    have hne : 1 + (t : ℂ) * w ≠ 0 := Complex.slitPlane_ne_zero hslit
    refine ((hlog.sub hlin).add hsq).congr_deriv ?_
    field_simp [hne]
    ring
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖((t : ℂ) ^ 2 * w ^ 3) / (1 + (t : ℂ) * w)‖ ≤ 2 * ‖w‖ ^ 3 := by
    intro t ht
    have htw_le : ‖(t : ℂ) * w‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg w]
    have hden_ge : 1 / 2 ≤ ‖1 + (t : ℂ) * w‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * w))
      simp only [norm_one, norm_neg, sub_neg_eq_add] at h1
      linarith
    rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    have hnum_le : t ^ 2 * ‖w‖ ^ 3 ≤ 1 * ‖w‖ ^ 3 := by
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      gcongr
    calc t ^ 2 * ‖w‖ ^ 3 / ‖1 + (t : ℂ) * w‖
        ≤ ‖w‖ ^ 3 / (1 / 2) := by
          rw [one_mul] at hnum_le
          exact div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
      _ = 2 * ‖w‖ ^ 3 := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t ht ↦ (hderiv t ht).differentiableAt)
    (fun t ht ↦ by rw [(hderiv t ht).deriv]; exact hbound t ht)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = Complex.log (1 + w) - w + w ^ 2 / 2 := by simp [g]
  rw [hg1, hg0, sub_zero] at hmvt
  simpa only [sub_zero, norm_one, mul_one] using hmvt

/-- **Second derivative of `Ψ_ξ^0(z)` at `z = 0`**: for every `ξ ≥ 0`,
`Ψ_ξ''(0) = -exp(-ξ² / 2) / (4 √(2π))`. -/
theorem hasDerivAt_deriv_psiMainBranch_zero {ξ : ℝ} (hξ : 0 ≤ ξ) :
    HasDerivAt (deriv (psiMainBranch ξ))
      (-Real.exp (-ξ ^ 2 / 2) / (4 * Real.sqrt (2 * Real.pi))) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add]
  have hae : ∀ᵐ q : ℝ ∂volume, q ≠ 0 := by rw [ae_iff]; simp
  rcases hξ.eq_or_lt with rfl | hξ_pos
  · have h0_eq : -Real.exp (-(0 : ℝ) ^ 2 / 2) / (4 * Real.sqrt (2 * Real.pi)) =
        -1 / (4 * Real.sqrt (2 * Real.pi)) := by norm_num
    rw [h0_eq]
    let g_lim : ℝ → ℝ := fun q ↦ -Real.exp (-2 * q ^ 2) / (4 * Real.pi)
    have hg_val : ∫ q : ℝ, g_lim q = -1 / (4 * Real.sqrt (2 * Real.pi)) := by
      have hrew : (fun q : ℝ ↦ g_lim q) =
          fun q : ℝ ↦ (-1 / (4 * Real.pi)) * Real.exp (-2 * q ^ 2) :=
        funext fun q ↦ by dsimp [g_lim]; ring
      rw [hrew, integral_const_mul, integral_gaussian 2, Real.sqrt_div Real.pi_pos.le]
      have hsqrt_pi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hsqrt_two_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      calc (-1 / (4 * Real.pi)) * (Real.sqrt Real.pi / Real.sqrt 2)
          = -(Real.sqrt Real.pi) / (4 * Real.pi * Real.sqrt 2) := by ring
        _ = -(Real.sqrt Real.pi) / (4 * (Real.sqrt Real.pi) ^ 2 * Real.sqrt 2) := by
            rw [Real.sq_sqrt Real.pi_pos.le]
        _ = -1 / (4 * (Real.sqrt 2 * Real.sqrt Real.pi)) := by
            field_simp [hsqrt_pi_ne, hsqrt_two_ne]
        _ = -1 / (4 * Real.sqrt (2 * Real.pi)) := by
            rw [← Real.sqrt_mul zero_le_two]
    rw [← hg_val]
    let F : ℝ → ℝ → ℝ := fun t q ↦
      if q = 0 ∨ t = 0 then 0 else
        -Real.log (1 + t ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2)) / (4 * Real.pi * t ^ 2 * q ^ 2)
    have hF_eq : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        t⁻¹ • (deriv (psiMainBranch 0) t - deriv (psiMainBranch 0) 0) = ∫ q : ℝ, F t q := by
      filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
      rw [deriv_psiMainBranch_zero_param t, deriv_psiMainBranch_zero_param 0]
      have hint0 : ∫ q : ℝ, psiMainDerivIntegrand 0 0 q = 0 := by simp
      rw [hint0, zero_add, add_sub_cancel_right, smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (hae.mono fun q hq0 ↦ ?_)
      dsimp only [F]
      simp only [hq0, ht0, or_self, ↓reduceIte, psiMainDerivIntegrand_xi_zero_of_ne_zero ht0 hq0]
      field_simp [ht0, hq0, Real.pi_ne_zero]
    refine Tendsto.congr' (EventuallyEq.symm hF_eq) ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (fun q : ℝ ↦ Real.exp (-2 * q ^ 2) / (4 * Real.pi)) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
      have hae_eq : F t =ᵐ[volume] fun q ↦ t⁻¹ * psiMainDerivIntegrand 0 t q :=
        hae.mono fun q hq0 ↦ by
          dsimp only [F]
          simp only [hq0, ht0, or_self, ↓reduceIte,
            psiMainDerivIntegrand_xi_zero_of_ne_zero ht0 hq0]
          field_simp [ht0, hq0, Real.pi_ne_zero]
      exact ((integrable_psiMainDerivIntegrand_zero t).const_mul t⁻¹).aestronglyMeasurable.congr
        hae_eq.symm
    · filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
      filter_upwards with q
      dsimp only [F]
      by_cases hq0 : q = 0
      · simp only [hq0, true_or, ↓reduceIte, norm_zero]; positivity
      · simp only [hq0, ht0, or_self, ↓reduceIte, Real.norm_eq_abs, abs_div, abs_neg]
        have harg_ge1 : 1 ≤ 1 + t ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2) := by
          have : 0 ≤ t ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2) := by positivity
          linarith
        have hlog_nn : 0 ≤ Real.log (1 + t ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2)) :=
          Real.log_nonneg harg_ge1
        have hlog_le : Real.log (1 + t ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2)) ≤
            t ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2) := by
          have := Real.log_le_sub_one_of_pos
            (by positivity : 0 < 1 + t ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2))
          linarith
        rw [abs_of_nonneg hlog_nn]
        have hden_pos : 0 < 4 * Real.pi * t ^ 2 * q ^ 2 := by
          have := Real.pi_pos; have := sq_pos_iff.mpr ht0; have := sq_pos_iff.mpr hq0; positivity
        rw [abs_of_pos hden_pos]
        calc Real.log (1 + t ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2)) / (4 * Real.pi * t ^ 2 * q ^ 2)
            ≤ (t ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2)) / (4 * Real.pi * t ^ 2 * q ^ 2) :=
              div_le_div_of_nonneg_right hlog_le hden_pos.le
          _ = Real.exp (-2 * q ^ 2) / (4 * Real.pi) := by
              field_simp [ht0, hq0, Real.pi_ne_zero]
    · exact ((integrable_exp_neg_mul_sq two_pos).div_const (4 * Real.pi))
    · refine hae.mono fun q hq0 ↦ ?_
      have hslope_log : Tendsto (fun u : ℝ ↦ Real.log (1 + u) / u) (𝓝[≠] 0) (𝓝 1) := by
        have hd : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) 1 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
        simpa [hasDerivAt_iff_tendsto_slope_zero, smul_eq_mul, div_eq_inv_mul] using hd
      let u : ℝ → ℝ := fun t ↦ t ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2)
      have hu_lim : Tendsto u (𝓝[≠] (0 : ℝ)) (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        constructor
        · have hc : Tendsto u (𝓝 (0 : ℝ)) (𝓝 (u 0)) :=
            (by dsimp only [u]; fun_prop : Continuous u).continuousAt
          simpa [u] using hc.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
          exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ht0) (pow_ne_zero 2 hq0))
            (Real.exp_pos _).ne'
      have hcomp := (hslope_log.comp hu_lim).mul_const (g_lim q)
      simp only [one_mul] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
      dsimp only [Function.comp_apply, F, u, g_lim]
      simp only [hq0, ht0, or_self, ↓reduceIte]
      field_simp [ht0, hq0, Real.pi_ne_zero, (Real.exp_pos (-2 * q ^ 2)).ne']
  · let g_lim : ℝ → ℝ := fun q ↦ -Real.exp (-2 * q ^ 2 - ξ ^ 2 / 2) / (4 * Real.pi)
    have hg_val : ∫ q : ℝ, g_lim q =
        -Real.exp (-ξ ^ 2 / 2) / (4 * Real.sqrt (2 * Real.pi)) := by
      have hrew : (fun q : ℝ ↦ g_lim q) = fun q : ℝ ↦
          (-Real.exp (-ξ ^ 2 / 2) / (4 * Real.pi)) * Real.exp (-2 * q ^ 2) :=
        funext fun q ↦ by
          dsimp [g_lim]
          rw [show -2 * q ^ 2 - ξ ^ 2 / 2 = (-ξ ^ 2 / 2) + (-2 * q ^ 2) by ring, Real.exp_add]
          ring
      rw [hrew, integral_const_mul, integral_gaussian 2, Real.sqrt_div Real.pi_pos.le]
      have hsqrt_pi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hsqrt_two_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      calc (-Real.exp (-ξ ^ 2 / 2) / (4 * Real.pi)) * (Real.sqrt Real.pi / Real.sqrt 2)
          = -Real.exp (-ξ ^ 2 / 2) * Real.sqrt Real.pi / (4 * Real.pi * Real.sqrt 2) := by ring
        _ = -Real.exp (-ξ ^ 2 / 2) * Real.sqrt Real.pi /
              (4 * (Real.sqrt Real.pi) ^ 2 * Real.sqrt 2) := by rw [Real.sq_sqrt Real.pi_pos.le]
        _ = -Real.exp (-ξ ^ 2 / 2) / (4 * (Real.sqrt 2 * Real.sqrt Real.pi)) := by
            field_simp [hsqrt_pi_ne, hsqrt_two_ne]
        _ = -Real.exp (-ξ ^ 2 / 2) / (4 * Real.sqrt (2 * Real.pi)) := by
            rw [← Real.sqrt_mul zero_le_two]
    rw [← hg_val]
    let F : ℝ → ℝ → ℝ := fun t q ↦ t⁻¹ * (psiMainDerivIntegrand ξ t q - psiMainDerivIntegrand ξ 0 q)
    have hF_eq : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        t⁻¹ • (deriv (psiMainBranch ξ) t - deriv (psiMainBranch ξ) 0) = ∫ q : ℝ, F t q := by
      filter_upwards [self_mem_nhdsWithin] with t _
      rw [deriv_psiMainBranch_of_pos hξ_pos t, deriv_psiMainBranch_of_pos hξ_pos 0, smul_eq_mul,
        ← integral_sub (integrable_psiMainDerivIntegrand hξ_pos t)
          (integrable_psiMainDerivIntegrand hξ_pos 0),
        ← integral_const_mul]
    refine Tendsto.congr' (EventuallyEq.symm hF_eq) ?_
    let bound : ℝ → ℝ := fun q ↦ Real.exp (-2 * q ^ 2 - ξ ^ 2 / 2) / (2 * Real.pi)
    have hbound_int : Integrable bound :=
      ((integrable_exp_neg_mul_sq two_pos).const_mul
        (Real.exp (-ξ ^ 2 / 2) / (2 * Real.pi))).congr
        (Filter.Eventually.of_forall fun q ↦ by
          dsimp [bound]
          rw [show -2 * q ^ 2 - ξ ^ 2 / 2 = (-ξ ^ 2 / 2) + (-2 * q ^ 2) by ring, Real.exp_add]
          ring)
    have hF_id : ∀ {t q : ℝ}, t ≠ 0 → q ≠ 0 →
        F t q = ((Complex.log (1 + (-(t : ℂ) * kDirV ξ q)) - (-(t : ℂ) * kDirV ξ q)) /
          ((t : ℂ) ^ 2 * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi))).re := by
      intro t q ht0 hq0
      dsimp only [F]
      rw [psiMainDerivIntegrand_of_ne_zero_kDirV ht0, psiMainDerivIntegrand_zero_z,
        ← neg_kDirV_div_re hξ_pos q, sub_eq_add_neg (1 : ℂ), ← neg_mul]
      have ht_re : ∀ c : ℂ, t⁻¹ * c.re = ((t⁻¹ : ℝ) • c).re := fun c ↦ by simp
      rw [← Complex.sub_re, ht_re, Complex.real_smul, Complex.ofReal_inv]
      congr 1
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
      have hi_ne : Complex.I * (q : ℂ) - (ξ : ℂ) / 2 ≠ 0 := i_mul_sub_half_ne_zeroV hξ_pos.ne' q
      have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      field_simp [htc, hi_ne, hpi_ne]
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with t _
      exact (((integrable_psiMainDerivIntegrand hξ_pos t).sub
        (integrable_psiMainDerivIntegrand hξ_pos 0)).const_mul t⁻¹).aestronglyMeasurable
    · filter_upwards
        [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)),
        self_mem_nhdsWithin] with t ht (ht0 : t ≠ 0)
      have ht_le : |t| ≤ 1 / 2 := by simpa [Real.dist_eq] using (Metric.mem_ball.mp ht).le
      refine hae.mono fun q hq0 ↦ ?_
      rw [Real.norm_eq_abs, hF_id ht0 hq0]
      refine (Complex.abs_re_le_norm _).trans ?_
      have hw_le : ‖-(t : ℂ) * kDirV ξ q‖ ≤ 1 / 2 := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        nlinarith [norm_kDirV_le_one ξ q, norm_nonneg (kDirV ξ q)]
      have h1 := Complex.norm_log_one_add_sub_self_le (hw_le.trans_lt (by norm_num))
      have hinv_le : (1 - ‖-(t : ℂ) * kDirV ξ q‖)⁻¹ ≤ 2 :=
        (inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
      have hlog_le : ‖Complex.log (1 + -(t : ℂ) * kDirV ξ q) - -(t : ℂ) * kDirV ξ q‖ ≤
          t ^ 2 * ‖kDirV ξ q‖ ^ 2 := by
        have hsq : ‖-(t : ℂ) * kDirV ξ q‖ ^ 2 = t ^ 2 * ‖kDirV ξ q‖ ^ 2 := by
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        nlinarith [h1, hinv_le, hsq, sq_nonneg ‖-(t : ℂ) * kDirV ξ q‖]
      have hden_eq : ‖(t : ℂ) ^ 2 * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)‖ =
          t ^ 2 * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 * (2 * Real.pi) := by
        have h2pi : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
        rw [h2pi, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have hden_pos : 0 < t ^ 2 * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 * (2 * Real.pi) := by
        have := sq_pos_iff.mpr ht0
        have := norm_pos_iff.mpr (i_mul_sub_half_ne_zeroV hξ_pos.ne' q)
        have := Real.pi_pos
        positivity
      rw [norm_div, hden_eq]
      calc ‖Complex.log (1 + -(t : ℂ) * kDirV ξ q) - -(t : ℂ) * kDirV ξ q‖ /
            (t ^ 2 * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 * (2 * Real.pi))
          ≤ (t ^ 2 * ‖kDirV ξ q‖ ^ 2) /
              (t ^ 2 * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 * (2 * Real.pi)) :=
            div_le_div_of_nonneg_right hlog_le hden_pos.le
        _ = bound q := by
            dsimp only [bound]
            have hne_i : ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ≠ 0 :=
              norm_ne_zero_iff.mpr (i_mul_sub_half_ne_zeroV hξ_pos.ne' q)
            rw [norm_kDirV, mul_pow, ← Real.exp_nat_mul,
              show (2 : ℕ) * (-q ^ 2 - ξ ^ 2 / 4) = -2 * q ^ 2 - ξ ^ 2 / 2 by push_cast; ring]
            have hfac :
                (t ^ 2 * (‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 *
                    Real.exp (-2 * q ^ 2 - ξ ^ 2 / 2))) /
                  (t ^ 2 * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 * (2 * Real.pi)) =
                ((t ^ 2 * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2) /
                    (t ^ 2 * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2)) *
                  (Real.exp (-2 * q ^ 2 - ξ ^ 2 / 2) / (2 * Real.pi)) := by ring
            rw [hfac, div_self (mul_ne_zero (pow_ne_zero 2 ht0) (pow_ne_zero 2 hne_i)), one_mul]
    · refine hae.mono fun q hq0 ↦ ?_
      rw [Metric.tendsto_nhds]
      intro ε hε
      let K : ℝ := 2 * ‖kDirV ξ q‖ ^ 3 / (‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 * (2 * Real.pi))
      have hK_nn : 0 ≤ K := by positivity
      let δ : ℝ := min (1 / 2) (ε / (K + 1))
      have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ),
        self_mem_nhdsWithin] with t ht (ht0 : t ≠ 0)
      have ht_lt : |t| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
      have ht_half : |t| ≤ 1 / 2 := ht_lt.le.trans (min_le_left _ _)
      have ht_eps : K * |t| < ε := by
        by_cases hK0 : K = 0
        · rw [hK0, zero_mul]; exact hε
        · have h1 : |t| < ε / (K + 1) := ht_lt.trans_le (min_le_right _ _)
          have h2 : K * |t| < K * (ε / (K + 1)) :=
            mul_lt_mul_of_pos_left h1 (lt_of_le_of_ne hK_nn (Ne.symm hK0))
          have h3 : K * (ε / (K + 1)) ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ (by linarith)]
            nlinarith
          exact h2.trans_le h3
      rw [Real.dist_eq, hF_id ht0 hq0]
      have hlim_eq : g_lim q = ((-kDirV ξ q ^ 2 / 2) /
          ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi))).re := by
        dsimp only [g_lim]
        have hsq_k : (-kDirV ξ q ^ 2 / 2) /
            ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)) =
            ((-Real.exp (-2 * q ^ 2 - ξ ^ 2 / 2) / (4 * Real.pi) : ℝ) : ℂ) := by
          rw [kDirV_eq_ofReal]
          have hpow : ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) *
              ((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ)) ^ 2 =
              (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 *
                ((Real.exp (-2 * q ^ 2 - ξ ^ 2 / 2) : ℝ) : ℂ) := by
            rw [mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul,
              show (2 : ℕ) * (-q ^ 2 - ξ ^ 2 / 4) = -2 * q ^ 2 - ξ ^ 2 / 2 by push_cast; ring]
          rw [hpow]
          have hne_i2 : (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 ≠ 0 :=
            pow_ne_zero 2 (i_mul_sub_half_ne_zeroV hξ_pos.ne' q)
          have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          have hden_ne : (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi) ≠ 0 :=
            mul_ne_zero hne_i2 (mul_ne_zero two_ne_zero hpi_ne)
          rw [div_eq_iff hden_ne]
          apply mul_left_cancel₀ (two_ne_zero' ℂ)
          push_cast
          field_simp [hpi_ne]
          ring
        rw [hsq_k, Complex.ofReal_re]
      rw [hlim_eq, ← Complex.sub_re]
      refine (Complex.abs_re_le_norm _).trans_lt ?_
      have hw_le : ‖-(t : ℂ) * kDirV ξ q‖ ≤ 1 / 2 := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        nlinarith [norm_kDirV_le_one ξ q, norm_nonneg (kDirV ξ q)]
      have hquad := norm_log_one_add_sub_quadratic_le hw_le
      have hdiff_c :
          (Complex.log (1 + -(t : ℂ) * kDirV ξ q) - -(t : ℂ) * kDirV ξ q) /
              ((t : ℂ) ^ 2 * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)) -
            (-kDirV ξ q ^ 2 / 2) / ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)) =
          (Complex.log (1 + -(t : ℂ) * kDirV ξ q) - -(t : ℂ) * kDirV ξ q +
              (-(t : ℂ) * kDirV ξ q) ^ 2 / 2) /
            ((t : ℂ) ^ 2 * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)) := by
        have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
        have hne_i : Complex.I * (q : ℂ) - (ξ : ℂ) / 2 ≠ 0 := i_mul_sub_half_ne_zeroV hξ_pos.ne' q
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        field_simp [htc, hne_i, hpi_ne]
        ring
      rw [hdiff_c, norm_div]
      have hden_eq : ‖(t : ℂ) ^ 2 * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)‖ =
          t ^ 2 * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 * (2 * Real.pi) := by
        have h2pi : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
        rw [h2pi, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have hden_pos : 0 < t ^ 2 * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 * (2 * Real.pi) := by
        have := sq_pos_iff.mpr ht0
        have := norm_pos_iff.mpr (i_mul_sub_half_ne_zeroV hξ_pos.ne' q)
        have := Real.pi_pos
        positivity
      rw [hden_eq]
      have hquad2 : ‖Complex.log (1 + -(t : ℂ) * kDirV ξ q) - -(t : ℂ) * kDirV ξ q +
          (-(t : ℂ) * kDirV ξ q) ^ 2 / 2‖ ≤ 2 * |t| ^ 3 * ‖kDirV ξ q‖ ^ 3 := by
        refine hquad.trans_eq ?_
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        ring
      calc ‖Complex.log (1 + -(t : ℂ) * kDirV ξ q) - -(t : ℂ) * kDirV ξ q +
              (-(t : ℂ) * kDirV ξ q) ^ 2 / 2‖ /
            (t ^ 2 * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 * (2 * Real.pi))
          ≤ (2 * |t| ^ 3 * ‖kDirV ξ q‖ ^ 3) /
              (t ^ 2 * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 * (2 * Real.pi)) :=
            div_le_div_of_nonneg_right hquad2 hden_pos.le
        _ = K * |t| := by
            dsimp only [K]
            rw [← sq_abs t]
            have hne_i : ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ≠ 0 :=
              norm_ne_zero_iff.mpr (i_mul_sub_half_ne_zeroV hξ_pos.ne' q)
            field_simp [abs_ne_zero.mpr ht0, hne_i, Real.pi_ne_zero]
        _ < ε := ht_eps

/-- Evaluation of the second derivative `Ψ_ξ''(0) = -exp(-ξ² / 2) / (4 √(2π))` for `ξ ≥ 0`. -/
theorem second_deriv_psiMainBranch_zero {ξ : ℝ} (hξ : 0 ≤ ξ) :
    deriv (deriv (psiMainBranch ξ)) 0 =
      -Real.exp (-ξ ^ 2 / 2) / (4 * Real.sqrt (2 * Real.pi)) :=
  (hasDerivAt_deriv_psiMainBranch_zero hξ).deriv

/-- Continuum variance of `Z`: `overline{Z²}^c = exp(-ξ² / 2) / (4 √(2π T̃))`. -/
def continuumVarZ (ξ Ttilde : ℝ) : ℝ :=
  Real.exp (-ξ ^ 2 / 2) / (4 * Real.sqrt (2 * Real.pi * Ttilde))

/-- Definitional unfolding of `continuumVarZ`. -/
theorem continuumVarZ_def (ξ Ttilde : ℝ) :
    continuumVarZ ξ Ttilde = Real.exp (-ξ ^ 2 / 2) / (4 * Real.sqrt (2 * Real.pi * Ttilde)) := by
  unfold continuumVarZ; rfl

/-- Continuum variance of `H = log Z`:
`overline{H²}^c = exp(-ξ² / 2) / (√(2π T̃) Erfc(ξ / 2)²)`. -/
def continuumVarH (ξ Ttilde : ℝ) : ℝ :=
  Real.exp (-ξ ^ 2 / 2) /
    (Real.sqrt (2 * Real.pi * Ttilde) * (TauCeti.Real.erfc (ξ / 2)) ^ 2)

/-- Definitional unfolding of `continuumVarH`. -/
theorem continuumVarH_def (ξ Ttilde : ℝ) :
    continuumVarH ξ Ttilde =
      Real.exp (-ξ ^ 2 / 2) /
        (Real.sqrt (2 * Real.pi * Ttilde) * (TauCeti.Real.erfc (ξ / 2)) ^ 2) := by
  unfold continuumVarH; rfl

/-- Beta random-walk variance prediction for `Z` at large time `T` via `T̃ = α² T / 2`. -/
def rwVarZ (α ξ T : ℝ) : ℝ :=
  continuumVarZ ξ (continuumTimeFromDiscrete α T)

/-- Beta random-walk variance prediction for `H = log Z` at large time `T` via `T̃ = α² T / 2`. -/
def rwVarH (α ξ T : ℝ) : ℝ :=
  continuumVarH ξ (continuumTimeFromDiscrete α T)

/-- Connection between `continuumVarZ` and the second derivative `Ψ_ξ''(0)`:
`continuumVarZ ξ Ttilde = -Ψ_ξ''(0) / √T̃` for `ξ ≥ 0` and `T̃ > 0`. -/
theorem continuumVarZ_eq_neg_second_deriv_div_sqrt {ξ Ttilde : ℝ} (hξ : 0 ≤ ξ)
    (hT : 0 < Ttilde) :
    continuumVarZ ξ Ttilde = -deriv (deriv (psiMainBranch ξ)) 0 / Real.sqrt Ttilde := by
  rw [continuumVarZ_def, second_deriv_psiMainBranch_zero hξ,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
  have h1 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h2 : Real.sqrt Ttilde ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
  field_simp [h1, h2]

/-- Delta-method variance relation `continuumVarH ξ Ttilde = continuumVarZ ξ Ttilde / Z_typ²`
for `ξ ≥ 0` and `T̃ > 0`. -/
theorem continuumVarH_eq_continuumVarZ_div {ξ Ttilde : ℝ} (hξ : 0 ≤ ξ) (hT : 0 < Ttilde) :
    continuumVarH ξ Ttilde =
      continuumVarZ ξ Ttilde / (deriv (psiMainBranch ξ) 0) ^ 2 := by
  have hsq : Real.sqrt (2 * Real.pi * Ttilde) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have herfc : TauCeti.Real.erfc (ξ / 2) ≠ 0 := (TauCeti.Real.erfc_pos (ξ / 2)).ne'
  have hden1 : Real.sqrt (2 * Real.pi * Ttilde) * TauCeti.Real.erfc (ξ / 2) ^ 2 ≠ 0 :=
    mul_ne_zero hsq (pow_ne_zero 2 herfc)
  have hden2 : 4 * Real.sqrt (2 * Real.pi * Ttilde) * (TauCeti.Real.erfc (ξ / 2) / 2) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hsq) (pow_ne_zero 2 (div_ne_zero herfc two_ne_zero))
  rw [continuumVarH_def, continuumVarZ_def, deriv_psiMainBranch_zero hξ, div_div]
  exact (div_eq_div_iff hden1 hden2).mpr (by ring)

/-- Variance of `H` for the Beta random walk at `ξ = 0` for `α > 0` and `T > 0`:
`rwVarH α 0 T = 1 / (√(2π) * √(α² T / 2))`. -/
theorem rwVarH_zero_eq {α T : ℝ} (hα : 0 < α) (hT : 0 < T) :
    rwVarH α 0 T = 1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (α ^ 2 * T / 2)) := by
  have hpi_nonneg : 0 ≤ 2 * Real.pi := by positivity
  have hsq_pos : 0 < Real.sqrt (α ^ 2 * T / 2) := Real.sqrt_pos.mpr (by positivity)
  have hden1 : Real.sqrt (2 * Real.pi * (α ^ 2 * T / 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hden2 : Real.sqrt (2 * Real.pi) * Real.sqrt (α ^ 2 * T / 2) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' hsq_pos.ne'
  rw [rwVarH, continuumVarH_def, continuumTimeFromDiscrete_def, zero_div,
    TauCeti.Real.erfc_zero, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero,
    one_pow, mul_one]
  exact (div_eq_div_iff hden1 hden2).mpr (by rw [Real.sqrt_mul hpi_nonneg])

/-- Universal scaled variance identity at `ξ = 0`:
`rwVarH α 0 T * √(α² T / 2) = 1 / √(2π)` for `α > 0` and `T > 0`. -/
theorem rwVarH_zero_mul_sqrt {α T : ℝ} (hα : 0 < α) (hT : 0 < T) :
    rwVarH α 0 T * Real.sqrt (α ^ 2 * T / 2) = 1 / Real.sqrt (2 * Real.pi) := by
  rw [rwVarH_zero_eq hα hT]
  have hsqrt_pos : Real.sqrt (α ^ 2 * T / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hpi_pos : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsqrt_pos, hpi_pos]

/-! ### 3. Asymptotics at `±∞` and strict positivity of `Ψ_ξ'(z)` -/

private lemma integrable_inv_sq_add_half_sq {ξ : ℝ} (hξ : 0 < ξ) :
    Integrable fun q : ℝ ↦ 1 / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2)) := by
  let C : ℝ := 1 / (2 * Real.pi * (ξ / 2) ^ 2)
  have hcomp : Integrable fun q : ℝ ↦ (1 + (q / (ξ / 2)) ^ 2)⁻¹ := by
    have := integrable_inv_one_add_sq.comp_div (half_pos hξ).ne'
    simpa [div_eq_mul_inv] using this
  refine (hcomp.const_mul C).congr (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only [C]
  have hden : q ^ 2 + (ξ / 2) ^ 2 ≠ 0 := by positivity
  have h1 : 1 + (q / (ξ / 2)) ^ 2 ≠ 0 := by positivity
  field_simp [hξ.ne', Real.pi_ne_zero, hden, h1]; ring

/-- Asymptotic vanishing at `+∞`: `Ψ_ξ'(z) → 0` as `z → +∞` for `ξ > 0`. -/
theorem tendsto_deriv_psiMainBranch_atTop {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (deriv (psiMainBranch ξ)) atTop (𝓝 0) := by
  let I₀ : ℝ := ∫ q : ℝ, 1 / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2))
  have hlog_div : Tendsto (fun z : ℝ ↦ (Real.log (1 + z) + Real.pi) / z) atTop (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ ↦ Real.log z / z) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h2 : Tendsto (fun z : ℝ ↦ Real.log (1 + z) / (1 + z)) atTop (𝓝 0) :=
      h1.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    have h3 : Tendsto (fun z : ℝ ↦ (1 + z) / z) atTop (𝓝 1) := by
      have h0 : Tendsto (fun z : ℝ ↦ 1 / z + 1) atTop (𝓝 (0 + 1)) :=
        (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
      rw [zero_add] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz1
      field_simp [show z ≠ 0 by linarith]
    have h4 : Tendsto (fun z : ℝ ↦ (Real.log (1 + z) / (1 + z)) * ((1 + z) / z) +
        Real.pi / z) atTop (𝓝 (0 * 1 + 0)) :=
      (h2.mul h3).add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [zero_mul, zero_add] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz1
    have hz_pos : 0 < z := by linarith
    have hz1_pos : 0 < 1 + z := by linarith
    field_simp [hz_pos.ne', hz1_pos.ne']
  refine squeeze_zero_norm' ?_ (hlog_div.mul_const I₀ |>.trans (by simp))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz1
  have hz_pos : 0 < z := zero_lt_one.trans_le hz1
  rw [Real.norm_eq_abs, deriv_psiMainBranch_of_pos hξ z]
  calc |∫ q : ℝ, psiMainDerivIntegrand ξ z q|
      ≤ ∫ q : ℝ, |psiMainDerivIntegrand ξ z q| := abs_integral_le_integral_abs
    _ ≤ ∫ q : ℝ, ((Real.log (1 + z) + Real.pi) / z) *
          (1 / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2))) := by
        refine integral_mono (integrable_psiMainDerivIntegrand hξ z).abs
          ((integrable_inv_sq_add_half_sq hξ).const_mul _) fun q ↦ ?_
        rw [psiMainDerivIntegrand_of_ne_zero_kDirV hz_pos.ne']
        refine (Complex.abs_re_le_norm _).trans ?_
        have hre_ge1 : 1 ≤ (1 - (z : ℂ) * kDirV ξ q).re := by
          simp only [Complex.sub_re, Complex.one_re, mul_kDirV_re]
          have : 0 ≤ z * (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) := by positivity
          linarith
        have hnorm_ge1 : 1 ≤ ‖1 - (z : ℂ) * kDirV ξ q‖ :=
          hre_ge1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
        have hnorm_le : ‖1 - (z : ℂ) * kDirV ξ q‖ ≤ 1 + z := by
          calc ‖1 - (z : ℂ) * kDirV ξ q‖
              ≤ ‖(1 : ℂ)‖ + ‖(z : ℂ) * kDirV ξ q‖ := norm_sub_le _ _
            _ ≤ 1 + z * 1 := by
                rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz_pos]
                gcongr; exact norm_kDirV_le_one ξ q
            _ = 1 + z := by ring
        have hlog_re : |Real.log ‖1 - (z : ℂ) * kDirV ξ q‖| ≤ Real.log (1 + z) := by
          rw [abs_of_nonneg (Real.log_nonneg hnorm_ge1)]
          exact Real.log_le_log (zero_lt_one.trans_le hnorm_ge1) hnorm_le
        have hlog_norm : ‖Complex.log (1 - (z : ℂ) * kDirV ξ q)‖ ≤ Real.log (1 + z) + Real.pi := by
          have hdecomp : Complex.log (1 - (z : ℂ) * kDirV ξ q) =
              (Real.log ‖1 - (z : ℂ) * kDirV ξ q‖ : ℂ) +
                (Complex.arg (1 - (z : ℂ) * kDirV ξ q) : ℂ) * Complex.I := by
            rw [← Complex.log_re, ← Complex.log_im, Complex.re_add_im]
          calc ‖Complex.log (1 - (z : ℂ) * kDirV ξ q)‖
              ≤ ‖(Real.log ‖1 - (z : ℂ) * kDirV ξ q‖ : ℂ)‖ +
                  ‖(Complex.arg (1 - (z : ℂ) * kDirV ξ q) : ℂ) * Complex.I‖ := by
                rw [hdecomp]; exact norm_add_le _ _
            _ = |Real.log ‖1 - (z : ℂ) * kDirV ξ q‖| + |Complex.arg (1 - (z : ℂ) * kDirV ξ q)| := by
                rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
                  Complex.norm_real, Real.norm_eq_abs]
            _ ≤ Real.log (1 + z) + Real.pi := add_le_add hlog_re (Complex.abs_arg_le_pi _)
        have hden_eq : ‖(z : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)‖ =
            z * (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2)) := by
          have h2pi : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
          rw [h2pi, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hz_pos,
            abs_of_pos (by positivity : 0 < 2 * Real.pi), norm_i_mul_sub_half_sqV]
          ring
        rw [norm_div, hden_eq]
        calc ‖Complex.log (1 - (z : ℂ) * kDirV ξ q)‖ /
              (z * (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2)))
            ≤ (Real.log (1 + z) + Real.pi) / (z * (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2))) :=
              div_le_div_of_nonneg_right hlog_norm (by positivity)
          _ = ((Real.log (1 + z) + Real.pi) / z) *
                (1 / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2))) := by
              field_simp [hz_pos.ne', Real.pi_ne_zero,
                show q ^ 2 + (ξ / 2) ^ 2 ≠ 0 by positivity]
    _ = ((Real.log (1 + z) + Real.pi) / z) * I₀ := integral_const_mul _ _

/-- Asymptotic vanishing at `-∞`: `Ψ_ξ'(z) → 0` as `z → -∞` for `ξ > 0`. -/
theorem tendsto_deriv_psiMainBranch_atBot {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (deriv (psiMainBranch ξ)) atBot (𝓝 0) := by
  let I₀ : ℝ := ∫ q : ℝ, 1 / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2))
  let m : ℝ := min (1 / 2) (Real.sqrt (Real.log (4 / 3)) / ξ)
  have hlog43_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hm_pos : 0 < m := lt_min (by norm_num) (div_pos (Real.sqrt_pos.mpr hlog43_pos) hξ)
  let C₀ : ℝ := |Real.log m| + Real.pi
  have hlim : Tendsto (fun z : ℝ ↦ (C₀ + Real.log (1 + (-z))) / (-z)) atBot (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h2 : Tendsto (fun u : ℝ ↦ Real.log (1 + u) / (1 + u)) atTop (𝓝 0) :=
      h1.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    have h3 : Tendsto (fun u : ℝ ↦ (1 + u) / u) atTop (𝓝 1) := by
      have h0 : Tendsto (fun u : ℝ ↦ 1 / u + 1) atTop (𝓝 (0 + 1)) :=
        (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
      rw [zero_add] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu1
      field_simp [show u ≠ 0 by linarith]
    have htop : Tendsto (fun u : ℝ ↦ (C₀ + Real.log (1 + u)) / u) atTop (𝓝 0) := by
      have h4 : Tendsto (fun u : ℝ ↦ C₀ / u + (Real.log (1 + u) / (1 + u)) * ((1 + u) / u))
          atTop (𝓝 (0 + 0 * 1)) :=
        (tendsto_const_nhds.div_atTop tendsto_id).add (h2.mul h3)
      rw [zero_mul, zero_add] at h4
      refine h4.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu1
      have hu_pos : 0 < u := by linarith
      have hu1_pos : 0 < 1 + u := by linarith
      field_simp [hu_pos.ne', hu1_pos.ne']
    exact htop.comp tendsto_neg_atBot_atTop
  refine squeeze_zero_norm' ?_ (hlim.mul_const I₀ |>.trans (by simp))
  let z₀ : ℝ := min (-1) (2 * zCrit ξ)
  filter_upwards [eventually_le_atBot z₀] with z hz
  have hz_neg1 : z ≤ -1 := hz.trans (min_le_left _ _)
  have hz_zc : z ≤ 2 * zCrit ξ := hz.trans (min_le_right _ _)
  have hz_neg : z < 0 := by linarith
  have hnegz_ge1 : 1 ≤ -z := by linarith
  rw [Real.norm_eq_abs, deriv_psiMainBranch_of_pos hξ z]
  calc |∫ q : ℝ, psiMainDerivIntegrand ξ z q|
      ≤ ∫ q : ℝ, |psiMainDerivIntegrand ξ z q| := abs_integral_le_integral_abs
    _ ≤ ∫ q : ℝ, ((C₀ + Real.log (1 + (-z))) / (-z)) *
          (1 / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2))) := by
        refine integral_mono (integrable_psiMainDerivIntegrand hξ z).abs
          ((integrable_inv_sq_add_half_sq hξ).const_mul _) fun q ↦ ?_
        rw [psiMainDerivIntegrand_of_ne_zero_kDirV hz_neg.ne]
        refine (Complex.abs_re_le_norm _).trans ?_
        have hnorm_lo : m ≤ ‖1 - (z : ℂ) * kDirV ξ q‖ := by
          by_cases hre : 1 / 2 ≤ |(1 - (z : ℂ) * kDirV ξ q).re|
          · exact (min_le_left _ _).trans (hre.trans (Complex.abs_re_le_norm _))
          · push Not at hre
            have hre_val : (1 - (z : ℂ) * kDirV ξ q).re =
                1 - (-z) * (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) := by
              simp only [Complex.sub_re, Complex.one_re, mul_kDirV_re]
            rw [hre_val, abs_lt] at hre
            have hprod_lo : 1 / 2 < (-z) * (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) := by
              linarith [hre.2]
            have hprod_hi : (-z) * (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) < 3 / 2 := by
              linarith [hre.1]
            have hzc_neg : -z ≥ (4 / ξ) * Real.exp (ξ ^ 2 / 4) := by
              rw [zCrit_apply] at hz_zc
              linarith [show 2 * (-(2 / ξ) * Real.exp (ξ ^ 2 / 4)) =
                -((4 / ξ) * Real.exp (ξ ^ 2 / 4)) by ring]
            have hexp_split : Real.exp (-q ^ 2 - ξ ^ 2 / 4) =
                Real.exp (-q ^ 2) * (Real.exp (ξ ^ 2 / 4))⁻¹ := by
              rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg (ξ ^ 2 / 4)]
            have hprod_ge2 : 2 * Real.exp (-q ^ 2) ≤
                (-z) * (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) := by
              rw [hexp_split]
              have h4 : 2 * Real.exp (-q ^ 2) =
                  ((4 / ξ) * Real.exp (ξ ^ 2 / 4)) * (ξ / 2) *
                    (Real.exp (-q ^ 2) * (Real.exp (ξ ^ 2 / 4))⁻¹) := by
                field_simp [hξ.ne', (Real.exp_pos (ξ ^ 2 / 4)).ne']
                ring
              rw [h4]
              gcongr
            have hexp_lt : Real.exp (-q ^ 2) < 3 / 4 := by linarith
            have hq_sq : Real.log (4 / 3) < q ^ 2 := by
              have h1 : Real.exp (-q ^ 2) < Real.exp (-Real.log (4 / 3)) := by
                rw [Real.exp_neg (Real.log (4 / 3)), Real.exp_log (by norm_num)]
                linarith
              rw [Real.exp_lt_exp] at h1
              linarith
            have hq_abs : Real.sqrt (Real.log (4 / 3)) < |q| := by
              rw [← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_lt_sqrt hlog43_pos.le hq_sq
            have him : Real.sqrt (Real.log (4 / 3)) / ξ ≤
                |(1 - (z : ℂ) * kDirV ξ q).im| := by
              simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg, mul_kDirV_im, abs_mul,
                abs_of_neg hz_neg, abs_of_pos (Real.exp_pos _)]
              have hid : (-z) * |q| * Real.exp (-q ^ 2 - ξ ^ 2 / 4) =
                  ((-z) * (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4)) * (2 * |q| / ξ) := by
                field_simp [hξ.ne']
              rw [hid]
              have h2q : 2 * Real.sqrt (Real.log (4 / 3)) / ξ ≤ 2 * |q| / ξ := by gcongr
              have hmul_le : Real.sqrt (Real.log (4 / 3)) / ξ ≤
                  (1 / 2) * (2 * |q| / ξ) := by
                calc Real.sqrt (Real.log (4 / 3)) / ξ
                    = (1 / 2) * (2 * Real.sqrt (Real.log (4 / 3)) / ξ) := by ring
                  _ ≤ (1 / 2) * (2 * |q| / ξ) := by gcongr
              exact hmul_le.trans (mul_le_mul_of_nonneg_right hprod_lo.le (by positivity))
            exact (min_le_right _ _).trans (him.trans (Complex.abs_im_le_norm _))
        have hnorm_hi : ‖1 - (z : ℂ) * kDirV ξ q‖ ≤ 1 + (-z) := by
          calc ‖1 - (z : ℂ) * kDirV ξ q‖
              ≤ ‖(1 : ℂ)‖ + ‖(z : ℂ) * kDirV ξ q‖ := norm_sub_le _ _
            _ ≤ 1 + (-z) * 1 := by
                rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hz_neg]
                gcongr; exact norm_kDirV_le_one ξ q
            _ = 1 + (-z) := by ring
        have hnorm_pos : 0 < ‖1 - (z : ℂ) * kDirV ξ q‖ := hm_pos.trans_le hnorm_lo
        have hlog_re : |Real.log ‖1 - (z : ℂ) * kDirV ξ q‖| ≤
            |Real.log m| + Real.log (1 + (-z)) := by
          have hlo : Real.log m ≤ Real.log ‖1 - (z : ℂ) * kDirV ξ q‖ :=
            Real.log_le_log hm_pos hnorm_lo
          have hhi : Real.log ‖1 - (z : ℂ) * kDirV ξ q‖ ≤ Real.log (1 + (-z)) :=
            Real.log_le_log hnorm_pos hnorm_hi
          have h1 : 0 ≤ Real.log (1 + (-z)) := Real.log_nonneg (by linarith)
          rw [abs_le]
          constructor
          · linarith [neg_abs_le (Real.log m)]
          · linarith [abs_nonneg (Real.log m)]
        have hlog_norm : ‖Complex.log (1 - (z : ℂ) * kDirV ξ q)‖ ≤
            C₀ + Real.log (1 + (-z)) := by
          have hdecomp : Complex.log (1 - (z : ℂ) * kDirV ξ q) =
              (Real.log ‖1 - (z : ℂ) * kDirV ξ q‖ : ℂ) +
                (Complex.arg (1 - (z : ℂ) * kDirV ξ q) : ℂ) * Complex.I := by
            rw [← Complex.log_re, ← Complex.log_im, Complex.re_add_im]
          calc ‖Complex.log (1 - (z : ℂ) * kDirV ξ q)‖
              ≤ ‖(Real.log ‖1 - (z : ℂ) * kDirV ξ q‖ : ℂ)‖ +
                  ‖(Complex.arg (1 - (z : ℂ) * kDirV ξ q) : ℂ) * Complex.I‖ := by
                rw [hdecomp]; exact norm_add_le _ _
            _ = |Real.log ‖1 - (z : ℂ) * kDirV ξ q‖| + |Complex.arg (1 - (z : ℂ) * kDirV ξ q)| := by
                rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
                  Complex.norm_real, Real.norm_eq_abs]
            _ ≤ (|Real.log m| + Real.log (1 + (-z))) + Real.pi :=
                add_le_add hlog_re (Complex.abs_arg_le_pi _)
            _ = C₀ + Real.log (1 + (-z)) := by dsimp only [C₀]; ring
        have hden_eq : ‖(z : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)‖ =
            (-z) * (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2)) := by
          have h2pi : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
          rw [h2pi, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg hz_neg,
            abs_of_pos (by positivity : 0 < 2 * Real.pi), norm_i_mul_sub_half_sqV]
          ring
        rw [norm_div, hden_eq]
        calc ‖Complex.log (1 - (z : ℂ) * kDirV ξ q)‖ /
              ((-z) * (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2)))
            ≤ (C₀ + Real.log (1 + (-z))) / ((-z) * (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2))) :=
              div_le_div_of_nonneg_right hlog_norm (by positivity)
          _ = ((C₀ + Real.log (1 + (-z))) / (-z)) *
                (1 / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2))) := by
              field_simp [hz_neg.ne, Real.pi_ne_zero,
                show q ^ 2 + (ξ / 2) ^ 2 ≠ 0 by positivity]
    _ = ((C₀ + Real.log (1 + (-z))) / (-z)) * I₀ := integral_const_mul _ _

private lemma psiMainDerivIntegrand_pos_of_neg_bound {ξ z q : ℝ} (hξ : 0 < ξ) (hz_neg : z < 0)
    (hprod : -z * (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) < 1) :
    0 < psiMainDerivIntegrand ξ z q := by
  let s : ℝ := -z
  have hs_pos : 0 < s := neg_pos.mpr hz_neg
  let a : ℝ := s * Real.exp (-q ^ 2 - ξ ^ 2 / 4)
  have ha_pos : 0 < a := by positivity
  have ha_xi : a * (ξ / 2) < 1 := by
    dsimp only [a, s]; linarith
  let w₀ : ℂ := Complex.I * (q : ℂ) - (ξ : ℂ) / 2
  have hw₀_ne : w₀ ≠ 0 := i_mul_sub_half_ne_zeroV hξ.ne' q
  let f : ℝ → ℝ := fun t ↦ (Complex.log (1 + (t : ℂ) * w₀) / (-w₀ ^ 2)).re
  have hf0 : f 0 = 0 := by simp [f]
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) a,
      HasDerivAt f (((ξ / 2) * (1 - t * ξ / 2) + t * q ^ 2) /
        ((q ^ 2 + (ξ / 2) ^ 2) * ((1 - t * ξ / 2) ^ 2 + (t * q) ^ 2))) t := by
    intro t ht
    have hre_pos : 0 < (1 + (t : ℂ) * w₀).re := by
      have hrew : (1 + (t : ℂ) * w₀).re = 1 - t * ξ / 2 := by
        dsimp only [w₀]; rw [i_mul_sub_half_eqV]
        simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      rw [hrew]
      have h1 : t * ξ / 2 ≤ a * (ξ / 2) := by
        have := ht.2
        nlinarith [hξ]
      linarith
    have hslit : 1 + (t : ℂ) * w₀ ∈ Complex.slitPlane := Or.inl hre_pos
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + (x : ℂ) * w₀) w₀ t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt).mul_const w₀).const_add 1
    have hlog := (Complex.hasDerivAt_log hslit).comp t hlin
    have hdiv := hlog.div_const (-w₀ ^ 2)
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdiv
    refine hre.congr_deriv ?_
    rw [Complex.reCLM_apply]
    have h1tw_ne : 1 + (t : ℂ) * w₀ ≠ 0 := Complex.slitPlane_ne_zero hslit
    have hsimp : (1 + (t : ℂ) * w₀)⁻¹ * w₀ / (-w₀ ^ 2) = -1 / (w₀ * (1 + (t : ℂ) * w₀)) := by
      field_simp [hw₀_ne, h1tw_ne]
    rw [hsimp]
    let c₁ : ℂ := ((q : ℂ) * Complex.I + ((ξ / 2 : ℝ) : ℂ))
    let c₂ : ℂ := (((1 - t * ξ / 2 : ℝ) : ℂ) - ((t * q : ℝ) : ℂ) * Complex.I)
    have h1w_eq : 1 + (t : ℂ) * w₀ =
        (((1 - t * ξ / 2 : ℝ) : ℂ) + ((t * q : ℝ) : ℂ) * Complex.I) := by
      dsimp only [w₀]; rw [i_mul_sub_half_eqV]; push_cast; ring
    have hc₁ : (-w₀) * c₁ = ((q ^ 2 + (ξ / 2) ^ 2 : ℝ) : ℂ) := by
      dsimp only [w₀, c₁]; rw [i_mul_sub_half_eqV]
      calc -(((-ξ / 2 : ℝ) : ℂ) + (q : ℂ) * Complex.I) *
            ((q : ℂ) * Complex.I + ((ξ / 2 : ℝ) : ℂ))
          = ((ξ / 2 : ℝ) : ℂ) ^ 2 - (q : ℂ) ^ 2 * Complex.I ^ 2 := by push_cast; ring
        _ = ((q ^ 2 + (ξ / 2) ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
    have hc₂ : (1 + (t : ℂ) * w₀) * c₂ = (((1 - t * ξ / 2) ^ 2 + (t * q) ^ 2 : ℝ) : ℂ) := by
      rw [h1w_eq]; dsimp only [c₂]
      calc (((1 - t * ξ / 2 : ℝ) : ℂ) + ((t * q : ℝ) : ℂ) * Complex.I) *
            (((1 - t * ξ / 2 : ℝ) : ℂ) - ((t * q : ℝ) : ℂ) * Complex.I)
          = ((1 - t * ξ / 2 : ℝ) : ℂ) ^ 2 - ((t * q : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = (((1 - t * ξ / 2) ^ 2 + (t * q) ^ 2 : ℝ) : ℂ) := by
            rw [Complex.I_sq]; push_cast; ring
    have hden_pos : 0 < (q ^ 2 + (ξ / 2) ^ 2) * ((1 - t * ξ / 2) ^ 2 + (t * q) ^ 2) := by
      have hden2 : 0 < (1 - t * ξ / 2) ^ 2 + (t * q) ^ 2 := by
        have h1 : 0 < 1 - t * ξ / 2 := by
          have : t * ξ / 2 ≤ a * (ξ / 2) := by nlinarith [ht.2, hξ]
          linarith
        positivity
      positivity
    have hquot : -1 / (w₀ * (1 + (t : ℂ) * w₀)) =
        (c₁ * c₂) / (((q ^ 2 + (ξ / 2) ^ 2) * ((1 - t * ξ / 2) ^ 2 + (t * q) ^ 2) : ℝ) : ℂ) := by
      have hden_ne : w₀ * (1 + (t : ℂ) * w₀) ≠ 0 := mul_ne_zero hw₀_ne h1tw_ne
      have hdenR_ne :
          (((q ^ 2 + (ξ / 2) ^ 2) * ((1 - t * ξ / 2) ^ 2 + (t * q) ^ 2) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hden_pos.ne'
      rw [div_eq_div_iff hden_ne hdenR_ne]
      calc -1 * (((q ^ 2 + (ξ / 2) ^ 2) * ((1 - t * ξ / 2) ^ 2 + (t * q) ^ 2) : ℝ) : ℂ)
          = -(((-w₀) * c₁) * ((1 + (t : ℂ) * w₀) * c₂)) := by
              rw [hc₁, hc₂]; push_cast; ring
        _ = (c₁ * c₂) * (w₀ * (1 + (t : ℂ) * w₀)) := by ring
    rw [hquot, div_ofReal_reV]
    have hnum_re : (c₁ * c₂).re = (ξ / 2) * (1 - t * ξ / 2) + t * q ^ 2 := by
      dsimp only [c₁, c₂]
      simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [hnum_re]
  have hf_mono : StrictMonoOn f (Set.Icc 0 a) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 a)
      (fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hf_deriv t (Set.Ioo_subset_Icc_self ht)).deriv]
    have h1 : 0 < 1 - t * ξ / 2 := by
      have : t * ξ / 2 ≤ a * (ξ / 2) := by nlinarith [ht.2.le, hξ]
      linarith
    have hnum : 0 < (ξ / 2) * (1 - t * ξ / 2) + t * q ^ 2 := by
      have : 0 ≤ t * q ^ 2 := mul_nonneg ht.1.le (sq_nonneg q)
      have : 0 < (ξ / 2) * (1 - t * ξ / 2) := mul_pos (half_pos hξ) h1
      linarith
    have hden : 0 < (q ^ 2 + (ξ / 2) ^ 2) * ((1 - t * ξ / 2) ^ 2 + (t * q) ^ 2) := by
      have : 0 < (1 - t * ξ / 2) ^ 2 + (t * q) ^ 2 := by positivity
      positivity
    exact div_pos hnum hden
  have hfa_pos : 0 < f a := hf0 ▸ hf_mono (Set.left_mem_Icc.mpr ha_pos.le)
    (Set.right_mem_Icc.mpr ha_pos.le) ha_pos
  have hfa_eq : psiMainDerivIntegrand ξ z q = f a / (2 * Real.pi * s) := by
    rw [psiMainDerivIntegrand_of_ne_zero_kDirV hz_neg.ne]
    have harg : 1 - (z : ℂ) * kDirV ξ q = 1 + (a : ℂ) * w₀ := by
      rw [kDirV_eq_ofReal]
      dsimp only [a, s, w₀]
      push_cast; ring
    have hden : (z : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi) =
        (-w₀ ^ 2) * ((2 * Real.pi * s : ℝ) : ℂ) := by
      dsimp only [s, w₀]
      push_cast; ring
    rw [harg, hden, ← div_div, div_ofReal_reV]
  rw [hfa_eq]
  exact div_pos hfa_pos (by positivity)

/-- Pointwise strict positivity of `psiMainDerivIntegrand ξ z q` for all `ξ > 0`,
`zCrit ξ < z ≤ 0`, and `q : ℝ`. -/
theorem psiMainDerivIntegrand_pos_of_Ioc {ξ z q : ℝ} (hξ : 0 < ξ) (hz_lo : zCrit ξ < z)
    (hz_hi : z ≤ 0) :
    0 < psiMainDerivIntegrand ξ z q := by
  rcases hz_hi.eq_or_lt with rfl | hz_neg
  · rw [psiMainDerivIntegrand_zero_z]; positivity
  · have hprod : -z * (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) < 1 := by
      rw [zCrit_apply] at hz_lo
      have hneg_z : -z < (2 / ξ) * Real.exp (ξ ^ 2 / 4) := by linarith
      have hexp_le : Real.exp (-q ^ 2 - ξ ^ 2 / 4) ≤ Real.exp (-ξ ^ 2 / 4) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg q])
      calc -z * (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4)
          < ((2 / ξ) * Real.exp (ξ ^ 2 / 4)) * (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) := by
            gcongr
        _ ≤ ((2 / ξ) * Real.exp (ξ ^ 2 / 4)) * (ξ / 2) * Real.exp (-ξ ^ 2 / 4) := by
            gcongr
        _ = ((2 / ξ) * (ξ / 2)) * (Real.exp (ξ ^ 2 / 4) * Real.exp (-ξ ^ 2 / 4)) := by ring
        _ = 1 := by
            rw [← Real.exp_add, show ξ ^ 2 / 4 + -ξ ^ 2 / 4 = 0 by ring, Real.exp_zero, mul_one]
            field_simp [hξ.ne']
    exact psiMainDerivIntegrand_pos_of_neg_bound hξ hz_neg hprod

/-- Pointwise strict positivity of `psiMainDerivIntegrand ξ (zCrit ξ) q` for all `ξ > 0`
and `q ≠ 0`. -/
theorem psiMainDerivIntegrand_pos_at_zCrit {ξ q : ℝ} (hξ : 0 < ξ) (hq : q ≠ 0) :
    0 < psiMainDerivIntegrand ξ (zCrit ξ) q := by
  have hzc_neg : zCrit ξ < 0 := zCrit_neg hξ
  have hprod : -zCrit ξ * (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) < 1 := by
    have hq_sq : 0 < q ^ 2 := sq_pos_iff.mpr hq
    have hexp_lt : Real.exp (-q ^ 2 - ξ ^ 2 / 4) < Real.exp (-ξ ^ 2 / 4) :=
      Real.exp_lt_exp.mpr (by linarith)
    calc -zCrit ξ * (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4)
        = Real.exp (ξ ^ 2 / 4) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) := by
          rw [zCrit_apply]; field_simp [hξ.ne']
      _ < Real.exp (ξ ^ 2 / 4) * Real.exp (-ξ ^ 2 / 4) := by gcongr
      _ = 1 := by rw [← Real.exp_add, show ξ ^ 2 / 4 + -ξ ^ 2 / 4 = 0 by ring, Real.exp_zero]
  exact psiMainDerivIntegrand_pos_of_neg_bound hξ hzc_neg hprod

private lemma integral_pos_of_continuousOn_Icc_one_two {f : ℝ → ℝ} (hf_int : Integrable f)
    (hf_ae : ∀ᵐ q ∂volume, 0 ≤ f q) (hf_cont : ContinuousOn f (Set.Icc 1 2))
    (hf_pos : ∀ q ∈ Set.Icc (1 : ℝ) 2, 0 < f q) :
    0 < ∫ q : ℝ, f q := by
  obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := isCompact_Icc.exists_isMinOn
    (⟨1, by norm_num⟩ : (Set.Icc (1 : ℝ) 2).Nonempty) hf_cont
  have hm_pos : 0 < f q₀ := hf_pos q₀ hq₀_mem
  have hset_ge : f q₀ ≤ ∫ q in Set.Icc (1 : ℝ) 2, f q := by
    have hconst : ∫ _ in Set.Icc (1 : ℝ) 2, f q₀ = f q₀ := by
      simp; norm_num
    rw [← hconst]
    exact setIntegral_mono_on continuousOn_const.integrableOn_Icc (hf_int.integrableOn)
      measurableSet_Icc fun q hq ↦ hq₀_min hq
  have hle_univ : ∫ q in Set.Icc (1 : ℝ) 2, f q ≤ ∫ q : ℝ, f q :=
    setIntegral_le_integral hf_int hf_ae
  linarith

/-- Strict positivity `0 < Ψ_ξ'(z)` for all `ξ > 0` and `zCrit ξ ≤ z ≤ 0`. -/
theorem deriv_psiMainBranch_pos_of_Icc_zero {ξ z : ℝ} (hξ : 0 < ξ) (hz_lo : zCrit ξ ≤ z)
    (hz_hi : z ≤ 0) :
    0 < deriv (psiMainBranch ξ) z := by
  rw [deriv_psiMainBranch_of_pos hξ z]
  have hae : ∀ᵐ q : ℝ ∂volume, q ≠ 0 := by rw [ae_iff]; simp
  have hpos_ae : ∀ q ≠ (0 : ℝ), 0 < psiMainDerivIntegrand ξ z q := fun q hq ↦ by
    rcases eq_or_lt_of_le hz_lo with rfl | hz_lt
    · exact psiMainDerivIntegrand_pos_at_zCrit hξ hq
    · exact psiMainDerivIntegrand_pos_of_Ioc hξ hz_lt hz_hi
  refine integral_pos_of_continuousOn_Icc_one_two (integrable_psiMainDerivIntegrand hξ z)
    (hae.mono fun q hq ↦ (hpos_ae q hq).le) ?_ fun q hq ↦ hpos_ae q (by linarith [hq.1])
  exact (continuousOn_psiMainDerivIntegrand_compl_zero hξ z).mono fun q hq ↦
    Set.mem_compl_singleton_iff.mpr (by linarith [hq.1])

/-- Strict positivity `0 < Ψ_ξ'(z)` for all `ξ ≥ √2` and `z ≥ zCrit ξ` (covering all
`ξ ≥ ξ₁ = √8`). -/
theorem deriv_psiMainBranch_pos_of_sqrt_two_le {ξ z : ℝ} (hξ2 : Real.sqrt 2 ≤ ξ)
    (hz : zCrit ξ ≤ z) :
    0 < deriv (psiMainBranch ξ) z := by
  have hξ : 0 < ξ := lt_of_lt_of_le (Real.sqrt_pos.mpr zero_lt_two) hξ2
  by_cases hz0 : z ≤ 0
  · exact deriv_psiMainBranch_pos_of_Icc_zero hξ hz hz0
  · push Not at hz0
    rw [deriv_psiMainBranch_of_pos hξ z]
    have hsplit : ∫ q : ℝ, psiMainDerivIntegrand ξ z q =
        2 * ∫ q in Set.Ioi (0 : ℝ), psiMainDerivIntegrand ξ z q := by
      have hf_int := integrable_psiMainDerivIntegrand hξ z
      have hadd := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hf_int
      have hcompl : (Set.Iic (0 : ℝ))ᶜ = Set.Ioi 0 := Set.compl_Iic
      have hneg_iic : ∫ q in Set.Iic (0 : ℝ), psiMainDerivIntegrand ξ z q =
          ∫ q in Set.Ioi (0 : ℝ), psiMainDerivIntegrand ξ z q := by
        have hcomp := integral_comp_neg_Iic (0 : ℝ) (psiMainDerivIntegrand ξ z)
        simp only [neg_zero] at hcomp
        rw [← hcomp]
        refine setIntegral_congr_fun measurableSet_Iic fun q _ ↦ ?_
        exact (psiMainDerivIntegrand_neg_q ξ z q).symm
      rw [hcompl, hneg_iic] at hadd
      linarith
    rw [hsplit]
    suffices hpos : 0 < ∫ q in Set.Ioi (0 : ℝ), psiMainDerivIntegrand ξ z q by linarith
    let u : ℝ := ξ / 2
    have hu_pos : 0 < u := half_pos hξ
    have hu_sq_ge : 1 / 2 ≤ u ^ 2 := by
      have hsq : 2 ≤ ξ ^ 2 := by
        have := sq_le_sq' (by linarith [Real.sqrt_nonneg 2]) hξ2
        rwa [Real.sq_sqrt zero_le_two] at this
      dsimp only [u]; nlinarith
    let r : ℝ → ℝ := fun q ↦ q ^ 2 + u ^ 2
    let a : ℝ → ℝ := fun q ↦ z * Real.exp (-r q)
    let D : ℝ → ℝ := fun q ↦ 1 + a q * ξ + a q ^ 2 * r q
    let L : ℝ → ℝ := fun q ↦ Real.log (D q) / 2
    let θ : ℝ → ℝ := fun q ↦ Complex.arg (1 - (z : ℂ) * kDirV ξ q)
    let term1 : ℝ → ℝ := fun q ↦ ((u ^ 2 - q ^ 2) / (r q) ^ 2) * L q
    let term2 : ℝ → ℝ := fun q ↦ -((2 * u * q) / (r q) ^ 2) * θ q
    have ha_pos : ∀ q, 0 < a q := fun q ↦ mul_pos hz0 (Real.exp_pos _)
    have hr_pos : ∀ q, 0 < r q := fun q ↦ by dsimp [r]; positivity
    have hD_ge1 : ∀ q, 1 ≤ D q := fun q ↦ by
      dsimp only [D]
      have : 0 ≤ a q * ξ + a q ^ 2 * r q := by
        have := (ha_pos q).le; have := (hr_pos q).le; positivity
      linarith
    have hL_nn : ∀ q, 0 ≤ L q := fun q ↦ by
      dsimp only [L]; exact div_nonneg (Real.log_nonneg (hD_ge1 q)) (by norm_num)
    have hD_eq_normSq : ∀ q, Complex.normSq (1 - (z : ℂ) * kDirV ξ q) = D q := fun q ↦ by
      have hexp_eq : Real.exp (-q ^ 2 - ξ ^ 2 / 4) = Real.exp (-r q) := by
        dsimp only [r, u]; congr 1; ring
      have hre : (1 - (z : ℂ) * kDirV ξ q).re = 1 + a q * u := by
        simp only [Complex.sub_re, Complex.one_re, mul_kDirV_re, hexp_eq]
        dsimp only [a, u]; ring
      have him : (1 - (z : ℂ) * kDirV ξ q).im = -(a q * q) := by
        simp only [Complex.sub_im, Complex.one_im, zero_sub, mul_kDirV_im, hexp_eq]
        dsimp only [a]; ring
      rw [Complex.normSq_apply, hre, him]
      dsimp only [D, r, u]; ring
    have hid : ∀ q : ℝ, 2 * Real.pi * z * psiMainDerivIntegrand ξ z q = term1 q + term2 q := by
      intro q
      rw [psiMainDerivIntegrand_of_ne_zero_kDirV hz0.ne']
      have harg_log : (Complex.log (1 - (z : ℂ) * kDirV ξ q)).re = L q := by
        rw [Complex.log_re, Complex.norm_def, Real.log_sqrt (Complex.normSq_nonneg _),
          hD_eq_normSq]
      have harg_im : (Complex.log (1 - (z : ℂ) * kDirV ξ q)).im = θ q := by
        rw [Complex.log_im]
      have hden_sq : (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 =
          ((u ^ 2 - q ^ 2 : ℝ) : ℂ) - ((2 * u * q : ℝ) : ℂ) * Complex.I := by
        have hu_eq : (ξ : ℂ) / 2 = (u : ℂ) := by dsimp only [u]; push_cast; ring
        rw [hu_eq]
        calc (Complex.I * (q : ℂ) - (u : ℂ)) ^ 2
            = (u : ℂ) ^ 2 + (q : ℂ) ^ 2 * Complex.I ^ 2 -
                2 * (u : ℂ) * (q : ℂ) * Complex.I := by ring
          _ = ((u ^ 2 - q ^ 2 : ℝ) : ℂ) - ((2 * u * q : ℝ) : ℂ) * Complex.I := by
              rw [Complex.I_sq]; push_cast; ring
      have hden_conj : ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2) *
          (((u ^ 2 - q ^ 2 : ℝ) : ℂ) + ((2 * u * q : ℝ) : ℂ) * Complex.I) =
          (((r q) ^ 2 : ℝ) : ℂ) := by
        rw [hden_sq]
        calc (((u ^ 2 - q ^ 2 : ℝ) : ℂ) - ((2 * u * q : ℝ) : ℂ) * Complex.I) *
              (((u ^ 2 - q ^ 2 : ℝ) : ℂ) + ((2 * u * q : ℝ) : ℂ) * Complex.I)
            = ((u ^ 2 - q ^ 2 : ℝ) : ℂ) ^ 2 -
                ((2 * u * q : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 := by ring
          _ = (((r q) ^ 2 : ℝ) : ℂ) := by
              rw [Complex.I_sq]; dsimp only [r]; push_cast; ring
      have hquot : Complex.log (1 - (z : ℂ) * kDirV ξ q) /
          ((z : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)) =
          (Complex.log (1 - (z : ℂ) * kDirV ξ q) *
            (((u ^ 2 - q ^ 2 : ℝ) : ℂ) + ((2 * u * q : ℝ) : ℂ) * Complex.I)) /
          (((2 * Real.pi * z * (r q) ^ 2 : ℝ) : ℂ)) := by
        have h1 : (z : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hz0.ne')
            (pow_ne_zero 2 (i_mul_sub_half_ne_zeroV hξ.ne' q)))
            (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        have h2 : (((2 * Real.pi * z * (r q) ^ 2 : ℝ) : ℂ)) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by have := (hr_pos q).ne'; positivity)
        rw [div_eq_div_iff h1 h2]
        calc Complex.log (1 - (z : ℂ) * kDirV ξ q) *
              (((2 * Real.pi * z * (r q) ^ 2 : ℝ) : ℂ))
            = Complex.log (1 - (z : ℂ) * kDirV ξ q) * ((2 * Real.pi * z : ℝ) : ℂ) *
                (((r q) ^ 2 : ℝ) : ℂ) := by push_cast; ring
          _ = Complex.log (1 - (z : ℂ) * kDirV ξ q) * ((2 * Real.pi * z : ℝ) : ℂ) *
                ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 *
                  (((u ^ 2 - q ^ 2 : ℝ) : ℂ) + ((2 * u * q : ℝ) : ℂ) * Complex.I)) := by
                rw [hden_conj]
          _ = (Complex.log (1 - (z : ℂ) * kDirV ξ q) *
                (((u ^ 2 - q ^ 2 : ℝ) : ℂ) + ((2 * u * q : ℝ) : ℂ) * Complex.I)) *
                ((z : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)) := by
                push_cast; ring
      rw [hquot, div_ofReal_reV]
      have hnum : (Complex.log (1 - (z : ℂ) * kDirV ξ q) *
          (((u ^ 2 - q ^ 2 : ℝ) : ℂ) + ((2 * u * q : ℝ) : ℂ) * Complex.I)).re =
          L q * (u ^ 2 - q ^ 2) - θ q * (2 * u * q) := by
        rw [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
        simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          harg_log, harg_im]
        ring
      rw [hnum]
      dsimp only [term1, term2]
      have hden_ne : (r q) ^ 2 ≠ 0 := pow_ne_zero 2 (hr_pos q).ne'
      field_simp [hz0.ne', Real.pi_ne_zero, hden_ne]
      ring
    have hterm2_int : IntegrableOn term2 (Set.Ioi 0) := by
      have hdom : Integrable (fun q : ℝ ↦ Real.pi / r q) := by
        have hrew : (fun q : ℝ ↦ Real.pi / r q) =
            fun q : ℝ ↦ (2 * Real.pi ^ 2) * (1 / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2))) :=
          funext fun q ↦ by
            dsimp only [r, u]
            field_simp [Real.pi_ne_zero, (hr_pos q).ne']
        rw [hrew]
        exact (integrable_inv_sq_add_half_sq hξ).const_mul _
      refine hdom.integrableOn.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun q hq ↦ ?_)
      · have hcont : ContinuousOn term2 (Set.Ioi 0) := by
          intro q hq
          have hq0 : q ≠ 0 := (Set.mem_Ioi.mp hq).ne'
          have h1w : 1 - (z : ℂ) * kDirV ξ q ∈ Complex.slitPlane :=
            one_sub_mul_kDirV_mem_slitPlane hq0 ξ z
          have harg_cont : Continuous fun s : ℝ ↦ 1 - (z : ℂ) * kDirV ξ s := by
            unfold kDirV; fun_prop
          have hlog_c : ContinuousAt
              (fun s : ℝ ↦ Complex.log (1 - (z : ℂ) * kDirV ξ s)) q :=
            ContinuousAt.comp (g := Complex.log) (f := fun s : ℝ ↦ 1 - (z : ℂ) * kDirV ξ s)
              (Complex.hasDerivAt_log h1w).continuousAt harg_cont.continuousAt
          have harg_c : ContinuousAt (fun s : ℝ ↦ θ s) q :=
            (Complex.continuous_im.continuousAt.comp hlog_c).congr
              (Filter.Eventually.of_forall fun s ↦ Complex.log_im _)
          have hden_ne : (r q) ^ 2 ≠ 0 := pow_ne_zero 2 (hr_pos q).ne'
          have hden_c : Continuous fun s : ℝ ↦ (r s) ^ 2 := by dsimp only [r]; fun_prop
          have hpre_c : ContinuousAt (fun s : ℝ ↦ -(2 * u * s / (r s) ^ 2)) q :=
            ((by fun_prop : Continuous fun s : ℝ ↦ 2 * u * s).continuousAt.div
              hden_c.continuousAt hden_ne).neg
          exact (hpre_c.mul harg_c).continuousWithinAt
        exact hcont.aestronglyMeasurable measurableSet_Ioi
      · dsimp only [term2]
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div,
          abs_of_nonneg (mul_nonneg (by positivity) (Set.mem_Ioi.mp hq).le),
          abs_of_pos (sq_pos_of_pos (hr_pos q))]
        have h2uq : 2 * u * q ≤ r q := by
          dsimp only [r]; nlinarith [sq_nonneg (q - u)]
        have hθ : |θ q| ≤ Real.pi := Complex.abs_arg_le_pi _
        calc 2 * u * q / (r q) ^ 2 * |θ q|
            ≤ r q / (r q) ^ 2 * Real.pi := by gcongr
          _ = Real.pi / r q := by
              have := (hr_pos q).ne'
              field_simp
    have hterm1_int : IntegrableOn term1 (Set.Ioi 0) := by
      have hsub : term1 = fun q : ℝ ↦ 2 * Real.pi * z * psiMainDerivIntegrand ξ z q - term2 q :=
        funext fun q ↦ by rw [hid q]; ring
      rw [hsub]
      exact ((integrable_psiMainDerivIntegrand hξ z).const_mul _).integrableOn.sub hterm2_int
    have hterm1_nn : 0 ≤ ∫ q in Set.Ioi (0 : ℝ), term1 q := by
      have hlim : Tendsto (fun B : ℝ ↦ ∫ q in (0 : ℝ)..B, term1 q) atTop
          (𝓝 (∫ q in Set.Ioi (0 : ℝ), term1 q)) :=
        intervalIntegral_tendsto_integral_Ioi 0 hterm1_int tendsto_id
      refine ge_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with B hB1
      let g : ℝ → ℝ := fun q ↦ q / r q
      have hg_deriv : ∀ q ∈ Set.uIcc 0 B, HasDerivAt g ((u ^ 2 - q ^ 2) / (r q) ^ 2) q := by
        intro q _
        have hnum : HasDerivAt (fun x : ℝ ↦ x) 1 q := hasDerivAt_id q
        have hden : HasDerivAt r (2 * q) q := by
          dsimp only [r]
          simpa using ((hasDerivAt_pow 2 q).add_const (u ^ 2))
        refine (hnum.div hden (hr_pos q).ne').congr_deriv ?_
        dsimp only [r]; ring
      let L' : ℝ → ℝ := fun q ↦
        -(q * a q * (ξ + a q * (2 * r q - 1))) / D q
      have hL_deriv : ∀ q ∈ Set.uIcc 0 B, HasDerivAt L (L' q) q := by
        intro q _
        have hr_d : HasDerivAt r (2 * q) q := by
          dsimp only [r]
          simpa using ((hasDerivAt_pow 2 q).add_const (u ^ 2))
        have ha_d : HasDerivAt a (-2 * q * a q) q := by
          have := (hr_d.neg.exp).const_mul z
          refine this.congr_deriv ?_
          simp only [Pi.neg_apply, a]; ring
        have hD_d : HasDerivAt D (-2 * q * a q * (ξ + a q * (2 * r q - 1))) q := by
          have h1 := (ha_d.mul_const ξ).const_add 1
          have h2 := (ha_d.pow 2).mul hr_d
          refine (h1.add h2).congr_deriv ?_
          simp only [Pi.pow_apply, a]; ring
        refine ((hD_d.log (by linarith [hD_ge1 q])).div_const 2).congr_deriv ?_
        dsimp only [L']; ring
      have hg'_cont : Continuous fun q : ℝ ↦ (u ^ 2 - q ^ 2) / (r q) ^ 2 :=
        (by fun_prop : Continuous fun q : ℝ ↦ u ^ 2 - q ^ 2).div
          (by dsimp only [r]; fun_prop) fun q ↦ pow_ne_zero 2 (hr_pos q).ne'
      have hL'_cont : Continuous L' :=
        (by dsimp only [a, r]; fun_prop :
          Continuous fun q : ℝ ↦ -(q * a q * (ξ + a q * (2 * r q - 1)))).div
          (by dsimp only [D, a, r]; fun_prop) fun q ↦ by linarith [hD_ge1 q]
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hg_deriv hL_deriv
        (hg'_cont.intervalIntegrable 0 B) (hL'_cont.intervalIntegrable 0 B)
      have hrew_lhs : ∫ q in (0 : ℝ)..B, ((u ^ 2 - q ^ 2) / (r q) ^ 2) * L q =
          ∫ q in (0 : ℝ)..B, term1 q := rfl
      rw [← hrew_lhs]
      have hibp' : ∫ q in (0 : ℝ)..B, ((u ^ 2 - q ^ 2) / (r q) ^ 2) * L q =
          g B * L B - g 0 * L 0 - ∫ q in (0 : ℝ)..B, g q * L' q := by
        linarith
      rw [hibp']
      have hg0 : g 0 = 0 := by dsimp [g]; simp
      have hgB_nn : 0 ≤ g B * L B := by
        dsimp only [g]
        exact mul_nonneg (div_nonneg (by linarith) (hr_pos B).le) (hL_nn B)
      have hint_nonpos : ∫ q in (0 : ℝ)..B, g q * L' q ≤ 0 := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        refine setIntegral_nonpos measurableSet_Ioc fun q hq ↦ ?_
        have hq_nn : 0 ≤ q := hq.1.le
        have h2r : 0 ≤ 2 * r q - 1 := by
          dsimp only [r]; nlinarith [sq_nonneg q]
        have hL'_nonpos : L' q ≤ 0 := by
          dsimp only [L']
          have hnum_nn : 0 ≤ q * a q * (ξ + a q * (2 * r q - 1)) := by
            have := (ha_pos q).le
            positivity
          have hden_pos : 0 < D q := by linarith [hD_ge1 q]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum_nn) hden_pos.le
        exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hq_nn (hr_pos q).le) hL'_nonpos
      rw [hg0, zero_mul, sub_zero]
      linarith
    have hterm2_pos : 0 < ∫ q in Set.Ioi (0 : ℝ), term2 q := by
      have hpos_on : ∀ q ∈ Set.Ioi (0 : ℝ), 0 < term2 q := fun q hq ↦ by
        have hq_pos : 0 < q := Set.mem_Ioi.mp hq
        have him_neg : (1 - (z : ℂ) * kDirV ξ q).im < 0 := by
          simp only [Complex.sub_im, Complex.one_im, zero_sub, mul_kDirV_im]
          have := mul_pos (mul_pos hz0 hq_pos) (Real.exp_pos (-q ^ 2 - ξ ^ 2 / 4))
          linarith
        have hθ_neg : θ q < 0 := Complex.arg_neg_iff.mpr him_neg
        dsimp only [term2]
        have hcoeff_neg : -(2 * u * q / (r q) ^ 2) < 0 :=
          neg_neg_of_pos (div_pos (by positivity) (sq_pos_of_pos (hr_pos q)))
        exact mul_pos_of_neg_of_neg hcoeff_neg hθ_neg
      have hcont_on : ContinuousOn term2 (Set.Icc 1 2) := by
        intro q hq
        have hq0 : q ≠ 0 := by linarith [hq.1]
        have h1w : 1 - (z : ℂ) * kDirV ξ q ∈ Complex.slitPlane :=
          one_sub_mul_kDirV_mem_slitPlane hq0 ξ z
        have harg_cont : Continuous fun s : ℝ ↦ 1 - (z : ℂ) * kDirV ξ s := by
          unfold kDirV; fun_prop
        have hlog_c : ContinuousAt
            (fun s : ℝ ↦ Complex.log (1 - (z : ℂ) * kDirV ξ s)) q :=
          ContinuousAt.comp (g := Complex.log) (f := fun s : ℝ ↦ 1 - (z : ℂ) * kDirV ξ s)
            (Complex.hasDerivAt_log h1w).continuousAt harg_cont.continuousAt
        have harg_c : ContinuousAt (fun s : ℝ ↦ θ s) q :=
          (Complex.continuous_im.continuousAt.comp hlog_c).congr
            (Filter.Eventually.of_forall fun s ↦ Complex.log_im _)
        have hden_ne : (r q) ^ 2 ≠ 0 := pow_ne_zero 2 (hr_pos q).ne'
        have hden_c : Continuous fun s : ℝ ↦ (r s) ^ 2 := by dsimp only [r]; fun_prop
        have hpre_c : ContinuousAt (fun s : ℝ ↦ -(2 * u * s / (r s) ^ 2)) q :=
          ((by fun_prop : Continuous fun s : ℝ ↦ 2 * u * s).continuousAt.div
            hden_c.continuousAt hden_ne).neg
        exact (hpre_c.mul harg_c).continuousWithinAt
      obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := isCompact_Icc.exists_isMinOn
        (⟨1, by norm_num⟩ : (Set.Icc (1 : ℝ) 2).Nonempty) hcont_on
      have hm_pos : 0 < term2 q₀ := hpos_on q₀ (Set.mem_Ioi.mpr (by linarith [hq₀_mem.1]))
      have hset_ge : term2 q₀ ≤ ∫ q in Set.Icc (1 : ℝ) 2, term2 q := by
        have hconst : ∫ _ in Set.Icc (1 : ℝ) 2, term2 q₀ = term2 q₀ := by
          simp; norm_num
        rw [← hconst]
        exact setIntegral_mono_on continuousOn_const.integrableOn_Icc (hterm2_int.mono_set
          fun q hq ↦ Set.mem_Ioi.mpr (by linarith [hq.1])) measurableSet_Icc
          fun q hq ↦ hq₀_min hq
      have hmono : ∫ q in Set.Icc (1 : ℝ) 2, term2 q ≤ ∫ q in Set.Ioi (0 : ℝ), term2 q :=
        setIntegral_mono_set hterm2_int
          (ae_restrict_of_forall_mem measurableSet_Ioi fun q hq ↦ (hpos_on q hq).le)
          (Filter.Eventually.of_forall fun q hq ↦ Set.mem_Ioi.mpr (by linarith [hq.1]))
      linarith
    have hmul_pos : 0 < 2 * Real.pi * z * ∫ q in Set.Ioi (0 : ℝ), psiMainDerivIntegrand ξ z q := by
      have hcongr : (fun q : ℝ ↦ 2 * Real.pi * z * psiMainDerivIntegrand ξ z q) =
          fun q : ℝ ↦ term1 q + term2 q := funext hid
      rw [← smul_eq_mul, ← integral_smul, show (fun q : ℝ ↦ (2 * Real.pi * z) •
          psiMainDerivIntegrand ξ z q) = fun q : ℝ ↦ term1 q + term2 q from hcongr,
        integral_add hterm1_int hterm2_int]
      linarith
    have hpref_pos : 0 < 2 * Real.pi * z := by positivity
    exact (mul_pos_iff_of_pos_left hpref_pos).mp hmul_pos

end Papers.arxiv_2307_15041
end
