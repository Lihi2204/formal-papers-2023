module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janos Pintz, "A remark on density theorems
   for Riemann's zeta-function", arXiv:2310.04544, https://arxiv.org/abs/2310.04544. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04544.MollifierLineShift

import Papers.arxiv_2310_04544.PerronBound
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Mollified Zeta Contour Upper Bound and Dyadic Pigeonholing (`\eqref{eq:3.7}`–`\eqref{eq:3.11}`)

Formalizes the contour upper bound, zero-detection lower bound, and dyadic subdivision in
Section 3 of János Pintz, *"A remark on density theorems for Riemann's zeta-function"*
(`arXiv:2310.04544v1`):

- `mollifier_gauss_contour_bound` (`\eqref{eq:3.7}`): bounds `‖mollifierGaussIntegral X L lam ρ‖`
  by estimating the residue at `s = 1 - ρ` and splitting the shifted line `Re s = α - ρ.re` into
  the near-pole neighborhood, main body `|t| ≤ T`, and Gaussian tail `|t| > T`.
- `exists_mollifier_zero_lower_bound` (`\eqref{eq:3.9}`): combines
  `norm_mollifierGaussIntegral_sub_sum_le` with `‖mollifierGaussIntegral X L lam ρ‖ ≤ 1 / 4` to
  deduce `1 / 2 ≤ ‖∑_{X < n ≤ Y₁} a_n f(n) n^{-ρ}‖` at every zero `ρ`.
- `exists_dyadic_mollifier_pigeonhole` (`\eqref{eq:3.11}`): subdivides `(X, Y₁]` into `O(L)` dyadic
  blocks `(U, min Y₁ (2U)]` and averages over `ρ ∈ S` to isolate a single dyadic interval `I(U)`.
-/

open scoped Real Topology ArithmeticFunction.Moebius
open Complex Filter MeasureTheory Set

namespace Papers.arxiv_2310_04544

/-! ### Section 1: Contour Upper Bound (`\eqref{eq:3.7}`) -/

/-- Residue bound at `p₀ = 1 - ρ` (`\eqref{eq:3.7}`): for `2 ≤ L`, `0 ≤ lam`, `α < ρ.re < 1`, and
`T / 2 ≤ |ρ.im|` with `8 ≤ T`, the residue `M_X(1) e^{p₀² / L + λ p₀} / p₀` has norm at most
`X * e * e^{λ(1 - ρ.re)} * e^{-T² / (4L)}`. -/
private lemma mollifier_residue_bound (X : ℕ) {α T L lam : ℝ} (hα0 : 0 ≤ α) (hT8 : 8 ≤ T)
    (hL2 : 2 ≤ L) (_hlam0 : 0 ≤ lam) {ρ : ℂ} (hαρ : α < ρ.re) (hρ1 : ρ.re < 1)
    (hρ_im_lo : T / 2 ≤ |ρ.im|) :
    ‖mollifierPoly X 1 *
      Complex.exp ((1 - ρ) ^ 2 / (L : ℂ) + (lam : ℂ) * (1 - ρ)) / (1 - ρ)‖ ≤
      (X : ℝ) * Real.exp 1 * Real.exp (lam * (1 - ρ.re)) * Real.exp (-(T ^ 2 / (4 * L))) := by
  have hL_pos : 0 < L := by linarith
  have hT_pos : 0 < T := by linarith
  have h4_im : 4 ≤ |ρ.im| := by linarith
  have hp₀_norm : (1 : ℝ) ≤ ‖(1 : ℂ) - ρ‖ := by
    calc (1 : ℝ) ≤ 4 := by norm_num
      _ ≤ |ρ.im| := h4_im
      _ = |((1 : ℂ) - ρ).im| := by simp
      _ ≤ ‖(1 : ℂ) - ρ‖ := Complex.abs_im_le_norm _
  have hp₀_re_exp : ((1 - ρ) ^ 2 / (L : ℂ) + (lam : ℂ) * (1 - ρ)).re ≤
      1 + lam * (1 - ρ.re) - T ^ 2 / (4 * L) := by
    have hp_re : ((1 : ℂ) - ρ).re = 1 - ρ.re := by simp
    have hp_im : ((1 : ℂ) - ρ).im = -ρ.im := by simp
    have hsq : ((1 : ℂ) - ρ) ^ 2 / (L : ℂ) =
        (((((1 : ℂ) - ρ).re ^ 2 - ((1 : ℂ) - ρ).im ^ 2) / L : ℝ) : ℂ) +
          (((2 * ((1 : ℂ) - ρ).re * ((1 : ℂ) - ρ).im / L : ℝ) : ℂ)) * I := by
      apply Complex.ext
      · simp [sq, div_ofReal_re]
      · simp [sq, div_ofReal_im]; ring
    rw [hsq]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, hp_re, hp_im]
    have h1r_sq : (1 - ρ.re) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ 1 - ρ.re := by linarith only [hρ1]
      have h1 : 1 - ρ.re ≤ 1 := by linarith only [hα0, hαρ]
      nlinarith only [h0, h1]
    have h1r_div : (1 - ρ.re) ^ 2 / L ≤ 1 := by
      rw [div_le_iff₀ hL_pos]; linarith only [h1r_sq, hL2]
    have him_sq : T ^ 2 / 4 ≤ (-ρ.im) ^ 2 := by
      have : (T / 2) ^ 2 ≤ |ρ.im| ^ 2 := pow_le_pow_left₀ (by linarith) hρ_im_lo 2
      rw [sq_abs] at this
      linarith [show (T / 2) ^ 2 = T ^ 2 / 4 by ring, show (-ρ.im) ^ 2 = ρ.im ^ 2 by ring]
    have him_div : T ^ 2 / (4 * L) ≤ (-ρ.im) ^ 2 / L := by
      rw [show T ^ 2 / (4 * L) = (T ^ 2 / 4) / L by ring]
      exact div_le_div_of_nonneg_right him_sq hL_pos.le
    have hident : ((1 - ρ.re) ^ 2 - (-ρ.im) ^ 2) / L =
        (1 - ρ.re) ^ 2 / L - (-ρ.im) ^ 2 / L := by ring
    linarith [h1r_div, him_div, hident]
  rw [norm_div, norm_mul, Complex.norm_exp]
  calc ‖mollifierPoly X 1‖ *
        Real.exp (((1 - ρ) ^ 2 / (L : ℂ) + (lam : ℂ) * (1 - ρ)).re) / ‖(1 : ℂ) - ρ‖
      ≤ (X : ℝ) * Real.exp (1 + lam * (1 - ρ.re) - T ^ 2 / (4 * L)) / 1 := by
        refine div_le_div₀ (by positivity)
          (mul_le_mul (norm_mollifierPoly_le_nat X zero_le_one)
            (Real.exp_le_exp.mpr hp₀_re_exp) (Real.exp_nonneg _) (Nat.cast_nonneg X))
          zero_lt_one hp₀_norm
    _ = (X : ℝ) * Real.exp 1 * Real.exp (lam * (1 - ρ.re)) * Real.exp (-(T ^ 2 / (4 * L))) := by
        rw [div_one, sub_eq_add_neg, Real.exp_add, Real.exp_add]; ring

private lemma norm_mollifier_shifted_integrand_le (X : ℕ) {α L lam B t : ℝ} {ρ : ℂ}
    (hα0 : 0 ≤ α) (hαρ : α < ρ.re) (hB : 0 ≤ B)
    (hζ : ‖riemannZeta ((((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) + ρ)‖ ≤ B)
    (hdslope : dslope riemannZeta ρ ((((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) + ρ) =
      riemannZeta ((((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) + ρ) /
        (((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I))
    (hre : ((((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
        (lam : ℂ) * (((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I)).re ≤
      1 - lam * (ρ.re - α) - t ^ 2 / L) :
    ‖mollifierPoly X ((((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) + ρ) *
        dslope riemannZeta ρ ((((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) + ρ) *
        Complex.exp ((((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
          (lam : ℂ) * (((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤
      (X : ℝ) * (B / (ρ.re - α)) * Real.exp (1 - lam * (ρ.re - α) - t ^ 2 / L) := by
  have hra_pos : 0 < ρ.re - α := by linarith
  set u₁ : ℝ := α - ρ.re
  have hu₁_abs : |u₁| = ρ.re - α := by dsimp only [u₁]; rw [abs_of_neg (by linarith)]; ring
  have hsp_re : (((u₁ : ℂ) + (t : ℂ) * I) + ρ).re = α := by simp [u₁]
  have hden : ρ.re - α ≤ ‖(u₁ : ℂ) + (t : ℂ) * I‖ := by
    rw [← hu₁_abs]; simpa using Complex.abs_re_le_norm ((u₁ : ℂ) + (t : ℂ) * I)
  have hdiv_le : ‖riemannZeta (((u₁ : ℂ) + (t : ℂ) * I) + ρ)‖ / ‖(u₁ : ℂ) + (t : ℂ) * I‖ ≤
      B / (ρ.re - α) :=
    div_le_div₀ hB hζ hra_pos hden
  have hprod_le : ‖mollifierPoly X (((u₁ : ℂ) + (t : ℂ) * I) + ρ)‖ *
      (‖riemannZeta (((u₁ : ℂ) + (t : ℂ) * I) + ρ)‖ / ‖(u₁ : ℂ) + (t : ℂ) * I‖) ≤
      (X : ℝ) * (B / (ρ.re - α)) :=
    mul_le_mul (norm_mollifierPoly_le_nat X (by linarith)) hdiv_le
      (div_nonneg (norm_nonneg _) (norm_nonneg _)) (Nat.cast_nonneg X)
  rw [hdslope, norm_mul, norm_mul, norm_div, Complex.norm_exp]
  exact mul_le_mul hprod_le (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _)
    (mul_nonneg (Nat.cast_nonneg X) (div_nonneg hB hra_pos.le))

/-- Gaussian tail bound on `S_tail = {t | 1 ≤ |ρ.im + t| ∧ T < |t|}` (`\eqref{eq:3.7}`). -/
private lemma mollifier_tail_integral_bound {C_z : ℝ} (hCz_pos : 0 < C_z)
    (hzeta_strip4 : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 4 → 1 ≤ |z.im| →
      ‖riemannZeta z‖ ≤ C_z * |z.im| ^ (3 / 4 : ℝ))
    (X : ℕ) {α T L lam : ℝ} (hα0 : 0 ≤ α) (hT8 : 8 ≤ T) (hL2 : 2 ≤ L)
    (hlam0 : 0 ≤ lam) {ρ : ℂ} (hαρ : α < ρ.re) (hρ1 : ρ.re < 1) (hρ_im_hi : |ρ.im| ≤ T)
    (hdslope_u1 : ∀ t : ℝ,
      dslope riemannZeta ρ ((((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) + ρ) =
        riemannZeta ((((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) + ρ) /
          (((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I))
    (hre_u1 : ∀ t : ℝ,
      ((((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
        (lam : ℂ) * (((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I)).re ≤
        1 - lam * (ρ.re - α) - t ^ 2 / L)
    (hg_u1_int : Integrable (fun t : ℝ ↦
      mollifierPoly X ((((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) + ρ) *
        dslope riemannZeta ρ ((((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) + ρ) *
        Complex.exp ((((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
          (lam : ℂ) * (((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I))) volume) :
    ‖∫ t : ℝ in {t : ℝ | 1 ≤ |ρ.im + t| ∧ T < |t|},
      mollifierPoly X ((((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) + ρ) *
        dslope riemannZeta ρ ((((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) + ρ) *
        Complex.exp ((((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
          (lam : ℂ) * (((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤
      32 * C_z * Real.exp 1 * (X : ℝ) * (ρ.re - α)⁻¹ * L ^ 2 *
        (Real.exp (lam * (1 - ρ.re)) * Real.exp (-(T ^ 2 / (4 * L)))) := by
  have hL_pos : 0 < L := by linarith
  have hT_pos : 0 < T := by linarith
  have hra_pos : 0 < ρ.re - α := by linarith
  set u₁ : ℝ := α - ρ.re
  have hu₁_abs : |u₁| = ρ.re - α := by dsimp only [u₁]; rw [abs_of_neg (by linarith)]; ring
  let S_tail : Set ℝ := {t : ℝ | 1 ≤ |ρ.im + t| ∧ T < |t|}
  have hS_tail_meas : MeasurableSet S_tail :=
    (isClosed_le continuous_const (continuous_const.add continuous_id).abs).measurableSet.inter
      (isOpen_lt continuous_const continuous_abs).measurableSet
  set C_tl : ℝ := 4 * C_z * Real.exp 1 * (X : ℝ) * (ρ.re - α)⁻¹ * L *
    (Real.exp (lam * (1 - ρ.re)) * Real.exp (-(T ^ 2 / (4 * L))))
  have hdom_tl : Integrable (fun t : ℝ ↦ C_tl * Real.exp (-(t ^ 2 / (4 * L)))) volume := by
    convert (integrable_exp_neg_mul_sq
      (one_div_pos.mpr (by linarith : 0 < 4 * L))).const_mul C_tl using 1
    ext t; ring_nf
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt_tl : ∀ t ∈ S_tail,
      ‖mollifierPoly X (((u₁ : ℂ) + (t : ℂ) * I) + ρ) *
        dslope riemannZeta ρ (((u₁ : ℂ) + (t : ℂ) * I) + ρ) *
        Complex.exp (((u₁ : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
          (lam : ℂ) * ((u₁ : ℂ) + (t : ℂ) * I))‖ ≤
        C_tl * Real.exp (-(t ^ 2 / (4 * L))) := by
    intro t ht
    change 1 ≤ |ρ.im + t| ∧ T < |t| at ht
    have hsp_re : (((u₁ : ℂ) + (t : ℂ) * I) + ρ).re = α := by simp [u₁]
    have hsp_im_eq : (((u₁ : ℂ) + (t : ℂ) * I) + ρ).im = ρ.im + t := by simp [add_comm]
    have hsp_im_hi : |(((u₁ : ℂ) + (t : ℂ) * I) + ρ).im| ≤ 2 * |t| := by
      rw [hsp_im_eq]
      calc |ρ.im + t| ≤ |ρ.im| + |t| := abs_add_le _ _
        _ ≤ T + |t| := add_le_add_left hρ_im_hi _
        _ ≤ 2 * |t| := by linarith only [ht.2]
    have hζ_le : ‖riemannZeta (((u₁ : ℂ) + (t : ℂ) * I) + ρ)‖ ≤ 2 * C_z * |t| := by
      have h1 := hzeta_strip4 (((u₁ : ℂ) + (t : ℂ) * I) + ρ) (by linarith) (by linarith)
        (by rw [hsp_im_eq]; exact ht.1)
      have h2 : |(((u₁ : ℂ) + (t : ℂ) * I) + ρ).im| ^ (3 / 4 : ℝ) ≤ (2 * |t|) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (abs_nonneg _) hsp_im_hi (by norm_num)
      have h3 : (2 * |t|) ^ (3 / 4 : ℝ) ≤ 2 * |t| := by
        calc (2 * |t|) ^ (3 / 4 : ℝ) ≤ (2 * |t|) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hT8, ht.2]) (by norm_num)
          _ = 2 * |t| := Real.rpow_one _
      calc ‖riemannZeta (((u₁ : ℂ) + (t : ℂ) * I) + ρ)‖
          ≤ C_z * |(((u₁ : ℂ) + (t : ℂ) * I) + ρ).im| ^ (3 / 4 : ℝ) := h1
        _ ≤ C_z * (2 * |t|) := mul_le_mul_of_nonneg_left (h2.trans h3) hCz_pos.le
        _ = 2 * C_z * |t| := by ring
    have ht_exp_le : |t| * Real.exp (-(t ^ 2 / L)) ≤
        (2 * L) * Real.exp (-(T ^ 2 / (4 * L))) * Real.exp (-(t ^ 2 / (4 * L))) := by
      have hlin : |t| ≤ (2 * L) * Real.exp (t ^ 2 / (2 * L)) := by
        have h1 := Real.add_one_le_exp (t ^ 2 / (2 * L))
        have ht_sq : |t| ≤ t ^ 2 + 1 := by
          have hsq1 : 0 ≤ (|t| - 1) ^ 2 := sq_nonneg _
          have habs2 : |t| ^ 2 = t ^ 2 := sq_abs t
          have habs0 : 0 ≤ |t| := abs_nonneg t
          linarith only [hsq1, habs2, habs0, show (|t| - 1) ^ 2 = |t| ^ 2 - 2 * |t| + 1 by ring]
        have h2 : |t| ≤ (2 * L) * (t ^ 2 / (2 * L) + 1) := by
          have : (2 * L) * (t ^ 2 / (2 * L) + 1) = t ^ 2 + 2 * L := by
            field_simp [hL_pos.ne']
          linarith only [ht_sq, this, sq_nonneg t, hL2]
        exact h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith only [hL_pos]))
      have hT_le : Real.exp (-(t ^ 2 / (4 * L))) ≤ Real.exp (-(T ^ 2 / (4 * L))) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : T ^ 2 ≤ t ^ 2 := by
          have : T ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ hT_pos.le ht.2.le 2
          rwa [sq_abs] at this
        exact neg_le_neg (div_le_div_of_nonneg_right hsq (by linarith only [hL_pos]))
      calc |t| * Real.exp (-(t ^ 2 / L))
          ≤ ((2 * L) * Real.exp (t ^ 2 / (2 * L))) * Real.exp (-(t ^ 2 / L)) :=
            mul_le_mul_of_nonneg_right hlin (Real.exp_nonneg _)
        _ = (2 * L) * (Real.exp (t ^ 2 / (2 * L)) * Real.exp (-(t ^ 2 / L))) := by ring
        _ = (2 * L) * Real.exp (-(t ^ 2 / (2 * L))) := by
            rw [← Real.exp_add]; congr 2; ring
        _ = (2 * L) * (Real.exp (-(t ^ 2 / (4 * L))) * Real.exp (-(t ^ 2 / (4 * L)))) := by
            rw [← Real.exp_add]; congr 2; ring
        _ ≤ (2 * L) * (Real.exp (-(T ^ 2 / (4 * L))) * Real.exp (-(t ^ 2 / (4 * L)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hT_le (Real.exp_nonneg _)) (by linarith only [hL_pos])
        _ = (2 * L) * Real.exp (-(T ^ 2 / (4 * L))) * Real.exp (-(t ^ 2 / (4 * L))) := by ring
    have hlam_mono : Real.exp (-lam * (ρ.re - α)) ≤ Real.exp (lam * (1 - ρ.re)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : 0 ≤ lam * (ρ.re - α) := mul_nonneg hlam0 hra_pos.le
      have h2 : 0 ≤ lam * (1 - ρ.re) := mul_nonneg hlam0 (by linarith only [hρ1])
      linarith only [h1, h2]
    have h2Cz_nn : 0 ≤ 2 * C_z * |t| :=
      mul_nonneg (mul_nonneg zero_le_two hCz_pos.le) (abs_nonneg t)
    have hpre_nn : 0 ≤ 2 * C_z * Real.exp 1 * (X : ℝ) * (ρ.re - α)⁻¹ := by
      refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCz_pos.le)
        (Real.exp_nonneg 1)) (Nat.cast_nonneg X)) (inv_nonneg.mpr hra_pos.le)
    calc ‖mollifierPoly X (((u₁ : ℂ) + (t : ℂ) * I) + ρ) *
            dslope riemannZeta ρ (((u₁ : ℂ) + (t : ℂ) * I) + ρ) *
            Complex.exp (((u₁ : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
              (lam : ℂ) * ((u₁ : ℂ) + (t : ℂ) * I))‖
        ≤ (X : ℝ) * (2 * C_z * |t| / (ρ.re - α)) *
            Real.exp (1 - lam * (ρ.re - α) - t ^ 2 / L) :=
          norm_mollifier_shifted_integrand_le X hα0 hαρ h2Cz_nn hζ_le (hdslope_u1 t) (hre_u1 t)
      _ = 2 * C_z * Real.exp 1 * (X : ℝ) * (ρ.re - α)⁻¹ *
            Real.exp (-lam * (ρ.re - α)) * (|t| * Real.exp (-(t ^ 2 / L))) := by
          rw [show 1 - lam * (ρ.re - α) - t ^ 2 / L =
              1 + (-lam * (ρ.re - α)) + (-(t ^ 2 / L)) by ring,
            Real.exp_add, Real.exp_add, div_eq_mul_inv]; ring
      _ ≤ 2 * C_z * Real.exp 1 * (X : ℝ) * (ρ.re - α)⁻¹ *
            Real.exp (lam * (1 - ρ.re)) *
            ((2 * L) * Real.exp (-(T ^ 2 / (4 * L))) * Real.exp (-(t ^ 2 / (4 * L)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlam_mono hpre_nn) ht_exp_le
            (mul_nonneg (abs_nonneg t) (Real.exp_nonneg _))
            (mul_nonneg hpre_nn (Real.exp_nonneg _))
      _ = C_tl * Real.exp (-(t ^ 2 / (4 * L))) := by dsimp only [C_tl]; ring
  have hCtl_nn : 0 ≤ C_tl := by
    dsimp only [C_tl]
    refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (by norm_num) hCz_pos.le) (Real.exp_nonneg 1)) (Nat.cast_nonneg X))
      (inv_nonneg.mpr hra_pos.le)) hL_pos.le) (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  calc ∫ t in S_tail, ‖mollifierPoly X (((u₁ : ℂ) + (t : ℂ) * I) + ρ) *
        dslope riemannZeta ρ (((u₁ : ℂ) + (t : ℂ) * I) + ρ) *
        Complex.exp (((u₁ : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
          (lam : ℂ) * ((u₁ : ℂ) + (t : ℂ) * I))‖
      ≤ ∫ t in S_tail, C_tl * Real.exp (-(t ^ 2 / (4 * L))) :=
        setIntegral_mono_on hg_u1_int.integrableOn.norm hdom_tl.integrableOn hS_tail_meas hpt_tl
    _ ≤ ∫ t : ℝ, C_tl * Real.exp (-(t ^ 2 / (4 * L))) :=
        setIntegral_le_integral hdom_tl (Eventually.of_forall fun _ ↦
          mul_nonneg hCtl_nn (Real.exp_nonneg _))
    _ = C_tl * ∫ t : ℝ, Real.exp (-(t ^ 2 / (4 * L))) := integral_const_mul _ _
    _ ≤ C_tl * (2 * Real.sqrt (4 * L)) :=
        mul_le_mul_of_nonneg_left (integral_exp_neg_sq_div_le (by linarith only [hL_pos])) hCtl_nn
    _ ≤ C_tl * (8 * L) := by
        have hsqrt4L : 2 * Real.sqrt (4 * L) ≤ 8 * L := by
          have h1 : Real.sqrt (4 * L) ≤ 4 * L := by
            rw [Real.sqrt_le_left (by linarith only [hL_pos])]; nlinarith only [hL2]
          linarith only [h1]
        exact mul_le_mul_of_nonneg_left hsqrt4L hCtl_nn
    _ = 32 * C_z * Real.exp 1 * (X : ℝ) * (ρ.re - α)⁻¹ * L ^ 2 *
          (Real.exp (lam * (1 - ρ.re)) * Real.exp (-(T ^ 2 / (4 * L)))) := by
        dsimp only [C_tl]; ring

/-- Main-body bound on `S_mid = {t | 1 ≤ |ρ.im + t| ∧ |t| ≤ T}` (`\eqref{eq:3.7}`). -/
private lemma mollifier_mid_integral_bound (X : ℕ) {α T L lam μ_α ε₁ C_μ : ℝ}
    (hα0 : 0 ≤ α) (hT8 : 8 ≤ T) (hL2 : 2 ≤ L) (hC_μ : 1 ≤ C_μ)
    (hζ_left : ∀ τ : ℝ, 1 ≤ |τ| → |τ| ≤ 2 * T →
      ‖riemannZeta ((α : ℂ) + (τ : ℂ) * I)‖ ≤ C_μ * (2 * T) ^ (μ_α + ε₁))
    {ρ : ℂ} (hαρ : α < ρ.re) (hρ_im_hi : |ρ.im| ≤ T)
    (hdslope_u1 : ∀ t : ℝ,
      dslope riemannZeta ρ ((((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) + ρ) =
        riemannZeta ((((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) + ρ) /
          (((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I))
    (hre_u1 : ∀ t : ℝ,
      ((((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
        (lam : ℂ) * (((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I)).re ≤
        1 - lam * (ρ.re - α) - t ^ 2 / L)
    (hg_u1_int : Integrable (fun t : ℝ ↦
      mollifierPoly X ((((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) + ρ) *
        dslope riemannZeta ρ ((((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) + ρ) *
        Complex.exp ((((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
          (lam : ℂ) * (((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I))) volume) :
    ‖∫ t : ℝ in {t : ℝ | 1 ≤ |ρ.im + t| ∧ |t| ≤ T},
      mollifierPoly X ((((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) + ρ) *
        dslope riemannZeta ρ ((((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) + ρ) *
        Complex.exp ((((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
          (lam : ℂ) * (((α - ρ.re : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤
      2 * Real.exp 1 * (X : ℝ) * (ρ.re - α)⁻¹ * Real.sqrt L *
        (C_μ * (2 * T) ^ (μ_α + ε₁) * Real.exp (-lam * (ρ.re - α))) := by
  have hL_pos : 0 < L := by linarith
  have hT_pos : 0 < T := by linarith
  have hra_pos : 0 < ρ.re - α := by linarith
  set u₁ : ℝ := α - ρ.re
  have hu₁_abs : |u₁| = ρ.re - α := by dsimp only [u₁]; rw [abs_of_neg (by linarith)]; ring
  let S_mid : Set ℝ := {t : ℝ | 1 ≤ |ρ.im + t| ∧ |t| ≤ T}
  have hS_mid_meas : MeasurableSet S_mid :=
    (isClosed_le continuous_const (continuous_const.add continuous_id).abs).measurableSet.inter
      (isClosed_le continuous_abs continuous_const).measurableSet
  set C_m : ℝ := Real.exp 1 * (X : ℝ) * (ρ.re - α)⁻¹ *
    (C_μ * (2 * T) ^ (μ_α + ε₁) * Real.exp (-lam * (ρ.re - α)))
  have hdom_m : Integrable (fun t : ℝ ↦ C_m * Real.exp (-(t ^ 2 / L))) volume := by
    convert (integrable_exp_neg_mul_sq (one_div_pos.mpr hL_pos)).const_mul C_m using 1
    ext t; ring_nf
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt_m : ∀ t ∈ S_mid,
      ‖mollifierPoly X (((u₁ : ℂ) + (t : ℂ) * I) + ρ) *
        dslope riemannZeta ρ (((u₁ : ℂ) + (t : ℂ) * I) + ρ) *
        Complex.exp (((u₁ : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
          (lam : ℂ) * ((u₁ : ℂ) + (t : ℂ) * I))‖ ≤ C_m * Real.exp (-(t ^ 2 / L)) := by
    intro t ht
    change 1 ≤ |ρ.im + t| ∧ |t| ≤ T at ht
    have hsp_re : (((u₁ : ℂ) + (t : ℂ) * I) + ρ).re = α := by simp [u₁]
    have hsp_eq : ((u₁ : ℂ) + (t : ℂ) * I) + ρ =
        (α : ℂ) + ((ρ.im + t : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [u₁, add_comm]
    have hτ_hi : |ρ.im + t| ≤ 2 * T := by
      calc |ρ.im + t| ≤ |ρ.im| + |t| := abs_add_le _ _
        _ ≤ T + T := add_le_add hρ_im_hi ht.2
        _ = 2 * T := by ring
    have hζ := hζ_left (ρ.im + t) ht.1 hτ_hi
    rw [← hsp_eq] at hζ
    have hnum_nn : 0 ≤ C_μ * (2 * T) ^ (μ_α + ε₁) :=
      mul_nonneg (zero_le_one.trans hC_μ) (Real.rpow_nonneg (by linarith only [hT_pos]) _)
    calc ‖mollifierPoly X (((u₁ : ℂ) + (t : ℂ) * I) + ρ) *
            dslope riemannZeta ρ (((u₁ : ℂ) + (t : ℂ) * I) + ρ) *
            Complex.exp (((u₁ : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
              (lam : ℂ) * ((u₁ : ℂ) + (t : ℂ) * I))‖
        ≤ (X : ℝ) * (C_μ * (2 * T) ^ (μ_α + ε₁) / (ρ.re - α)) *
            Real.exp (1 - lam * (ρ.re - α) - t ^ 2 / L) :=
          norm_mollifier_shifted_integrand_le X hα0 hαρ hnum_nn hζ (hdslope_u1 t) (hre_u1 t)
      _ = C_m * Real.exp (-(t ^ 2 / L)) := by
          dsimp only [C_m]
          rw [show 1 - lam * (ρ.re - α) - t ^ 2 / L =
              1 + (-lam * (ρ.re - α)) + (-(t ^ 2 / L)) by ring,
            Real.exp_add, Real.exp_add, div_eq_mul_inv]
          ring
  have hCm_nn : 0 ≤ C_m := by
    dsimp only [C_m]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg 1) (Nat.cast_nonneg X))
      (inv_nonneg.mpr hra_pos.le))
      (mul_nonneg (mul_nonneg (zero_le_one.trans hC_μ)
        (Real.rpow_nonneg (by linarith only [hT_pos]) _)) (Real.exp_nonneg _))
  calc ∫ t in S_mid, ‖mollifierPoly X (((u₁ : ℂ) + (t : ℂ) * I) + ρ) *
        dslope riemannZeta ρ (((u₁ : ℂ) + (t : ℂ) * I) + ρ) *
        Complex.exp (((u₁ : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
          (lam : ℂ) * ((u₁ : ℂ) + (t : ℂ) * I))‖
      ≤ ∫ t in S_mid, C_m * Real.exp (-(t ^ 2 / L)) :=
        setIntegral_mono_on hg_u1_int.integrableOn.norm hdom_m.integrableOn hS_mid_meas hpt_m
    _ ≤ ∫ t : ℝ, C_m * Real.exp (-(t ^ 2 / L)) :=
        setIntegral_le_integral hdom_m (Eventually.of_forall fun _ ↦
          mul_nonneg hCm_nn (Real.exp_nonneg _))
    _ = C_m * ∫ t : ℝ, Real.exp (-(t ^ 2 / L)) := integral_const_mul _ _
    _ ≤ C_m * (2 * Real.sqrt L) :=
        mul_le_mul_of_nonneg_left (integral_exp_neg_sq_div_le hL_pos) hCm_nn
    _ = 2 * Real.exp 1 * (X : ℝ) * (ρ.re - α)⁻¹ * Real.sqrt L *
          (C_μ * (2 * T) ^ (μ_α + ε₁) * Real.exp (-lam * (ρ.re - α))) := by
        dsimp only [C_m]; ring

/-- Upper bound for `mollifierGaussIntegral` obtained by shifting `Re s = 3` to `Re s = α - ρ.re`
(`\eqref{eq:3.7}`): there exists an absolute constant `C_cont > 0` such that for every zero `ρ`
with `α < ρ.re < 1` and `T / 2 ≤ |ρ.im| ≤ T` (`8 ≤ T`),
`‖I(ρ)‖ ≤ C_cont * X * (ρ.re - α)⁻¹ * (L² + (1 - α)⁻¹) *
  (C_μ * (2 * T)^{μ_α + ε₁} * e^{-λ(ρ.re - α)} + e^{λ(1 - ρ.re)} * e^{-T² / (4L)})`. -/
public theorem mollifier_gauss_contour_bound :
    ∃ C_cont : ℝ, 0 < C_cont ∧ ∀ {X : ℕ}, 1 ≤ X → ∀ {α : ℝ}, 0 ≤ α → α < 1 →
      ∀ {T L lam μ_α ε₁ C_μ : ℝ}, 8 ≤ T → 2 ≤ L → 0 ≤ lam → lam ≤ L →
        0 ≤ μ_α → 0 < ε₁ → 1 ≤ C_μ →
        (∀ τ : ℝ, 1 ≤ |τ| → |τ| ≤ 2 * T →
          ‖riemannZeta ((α : ℂ) + (τ : ℂ) * I)‖ ≤ C_μ * (2 * T) ^ (μ_α + ε₁)) →
        ∀ {ρ : ℂ}, riemannZeta ρ = 0 → α < ρ.re → ρ.re < 1 → T / 2 ≤ |ρ.im| → |ρ.im| ≤ T →
          ‖mollifierGaussIntegral X L lam ρ‖ ≤
            C_cont * (X : ℝ) * (ρ.re - α)⁻¹ * (L ^ 2 + (1 - α)⁻¹) *
              (C_μ * (2 * T) ^ (μ_α + ε₁) * Real.exp (-lam * (ρ.re - α)) +
                Real.exp (lam * (1 - ρ.re)) * Real.exp (-(T ^ 2 / (4 * L)))) := by
  obtain ⟨C_conv, hC_conv, hconv⟩ := exists_norm_riemannZeta_convexity_strip
  set C_z : ℝ := max C_conv 2
  have hCz_pos : 0 < C_z := lt_of_lt_of_le hC_conv (le_max_left _ _)
  have hzeta_strip4 : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 4 → 1 ≤ |z.im| →
      ‖riemannZeta z‖ ≤ C_z * |z.im| ^ (3 / 4 : ℝ) := by
    intro z hz0 hz4 hzim
    by_cases hz2 : z.re ≤ 2
    · have h1 := hconv z hz0 hz2 hzim
      have hexp_le : max 0 ((1 - z.re) / 2) + 1 / 4 ≤ (3 / 4 : ℝ) := by
        have : max 0 ((1 - z.re) / 2) ≤ 1 / 2 := max_le (by norm_num) (by linarith)
        linarith
      calc ‖riemannZeta z‖ ≤ C_conv * |z.im| ^ (max 0 ((1 - z.re) / 2) + 1 / 4 : ℝ) := h1
        _ ≤ C_z * |z.im| ^ (3 / 4 : ℝ) :=
            mul_le_mul (le_max_left _ _)
              (Real.rpow_le_rpow_of_exponent_le hzim hexp_le) (by positivity) hCz_pos.le
    · push Not at hz2
      have h2 := RiemannZeta.norm_riemannZeta_le_one_add_inv (s := z) (by linarith)
      have hpow1 : (1 : ℝ) ≤ |z.im| ^ (3 / 4 : ℝ) := Real.one_le_rpow hzim (by norm_num)
      calc ‖riemannZeta z‖ ≤ 1 + 1 / (z.re - 1) := h2
        _ ≤ 2 := by
            have : 1 / (z.re - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
            linarith
        _ ≤ C_z * 1 := by linarith [le_max_right C_conv 2]
        _ ≤ C_z * |z.im| ^ (3 / 4 : ℝ) := by gcongr
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-2 : ℝ) 2) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn
    differentiable_riemannZeta₁.continuous.continuousOn
  set M₁_bd : ℝ := max 1 M₀
  have hM1_ge1 : 1 ≤ M₁_bd := le_max_left _ _
  have hzeta_near1 : ∀ z : ℂ, 0 ≤ z.re → z.re < 1 → |z.im| ≤ 1 →
      ‖riemannZeta z‖ ≤ M₁_bd * (1 - z.re)⁻¹ := by
    intro z hz0 hz1 hzim
    have hz_ne1 : z ≠ 1 := fun h1 ↦ by rw [h1, one_re] at hz1; linarith
    have hz_mem : z ∈ Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-2 : ℝ) 2 := by
      refine ⟨⟨hz0, hz1.le⟩, ?_⟩
      change z.im ∈ Set.Icc (-2 : ℝ) 2
      have := abs_le.mp hzim
      constructor <;> linarith
    have hz1_eq : riemannZeta z = riemannZeta₁ z / (z - 1) := by
      rw [riemannZeta_eq_inv_sub_mul hz_ne1]; ring
    have hz1_norm : 1 - z.re ≤ ‖z - 1‖ := by
      calc 1 - z.re = |(z - 1).re| := by
            simp only [sub_re, one_re, abs_of_neg (by linarith : z.re - 1 < 0)]; ring
        _ ≤ ‖z - 1‖ := Complex.abs_re_le_norm (z - 1)
    rw [hz1_eq, norm_div]
    calc ‖riemannZeta₁ z‖ / ‖z - 1‖ ≤ M₀ / (1 - z.re) :=
          div_le_div₀ ((norm_nonneg _).trans (hM₀ z hz_mem)) (hM₀ z hz_mem) (by linarith) hz1_norm
      _ ≤ M₁_bd / (1 - z.re) :=
          div_le_div_of_nonneg_right (le_max_right _ _) (by linarith)
      _ = M₁_bd * (1 - z.re)⁻¹ := div_eq_mul_inv _ _
  refine ⟨64 * Real.exp 1 * max C_z M₁_bd, by positivity, ?_⟩
  intro X hX α hα0 hα1 T L lam μ_α ε₁ C_μ hT8 hL2 hlam0 hlamL _hμα _hε₁ hC_μ hζ_left
    ρ hρ_zero hαρ hρ1 hρ_im_lo hρ_im_hi
  have hL_pos : 0 < L := by linarith
  have hT_pos : 0 < T := by linarith
  have hra_pos : 0 < ρ.re - α := by linarith
  have h1a_pos : 0 < 1 - α := by linarith
  have h1_le_ra_inv : 1 ≤ (ρ.re - α)⁻¹ := (one_le_inv₀ hra_pos).mpr (by linarith)
  have h1_le_1a_inv : 1 ≤ (1 - α)⁻¹ := (one_le_inv₀ h1a_pos).mpr (by linarith)
  set u₁ : ℝ := α - ρ.re
  set p₀ : ℂ := 1 - ρ
  let g : ℂ → ℂ := fun s ↦
    mollifierPoly X (s + ρ) * dslope riemannZeta ρ (s + ρ) *
      Complex.exp (s ^ 2 / (L : ℂ) + (lam : ℂ) * s)
  have hline := mollifier_gauss_line_eq (X := X) (lam := lam) hCz_pos hzeta_strip4 hzeta_near1
    hα0 hL_pos hρ_zero hαρ hρ1 (by linarith) hρ_im_hi
  dsimp only at hline
  change mollifierGaussIntegral X L lam ρ =
    mollifierPoly X 1 * Complex.exp (p₀ ^ 2 / (L : ℂ) + (lam : ℂ) * p₀) / p₀ +
    (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, g ((u₁ : ℂ) + (t : ℂ) * I) at hline
  have hres_bd : ‖mollifierPoly X 1 *
      Complex.exp (p₀ ^ 2 / (L : ℂ) + (lam : ℂ) * p₀) / p₀‖ ≤
      (X : ℝ) * Real.exp 1 * Real.exp (lam * (1 - ρ.re)) * Real.exp (-(T ^ 2 / (4 * L))) :=
    mollifier_residue_bound X hα0 hT8 hL2 hlam0 hαρ hρ1 hρ_im_lo
  -- Bound the shifted vertical integral on `Re s = u₁ = α - ρ.re`
  have hu₁_neg : u₁ < 0 := by dsimp only [u₁]; linarith
  have hu₁_abs : |u₁| = ρ.re - α := by dsimp only [u₁]; rw [abs_of_neg (by linarith)]; ring
  have hdslope_u1 : ∀ t : ℝ,
      dslope riemannZeta ρ (((u₁ : ℂ) + (t : ℂ) * I) + ρ) =
        riemannZeta (((u₁ : ℂ) + (t : ℂ) * I) + ρ) / ((u₁ : ℂ) + (t : ℂ) * I) := by
    intro t
    have hs_ne : (u₁ : ℂ) + (t : ℂ) * I ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this; linarith
    have hsp_ne : ((u₁ : ℂ) + (t : ℂ) * I) + ρ ≠ ρ := fun h ↦
      hs_ne (by linear_combination h)
    rw [dslope_of_ne _ hsp_ne, slope_def_field, hρ_zero, sub_zero, add_sub_cancel_right]
  have hre_u1 : ∀ t : ℝ,
      (((u₁ : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) + (lam : ℂ) * ((u₁ : ℂ) + (t : ℂ) * I)).re ≤
        1 - lam * (ρ.re - α) - t ^ 2 / L := by
    intro t
    have hsq : ((u₁ : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) =
        (((u₁ ^ 2 - t ^ 2) / L : ℝ) : ℂ) + (((2 * u₁ * t / L : ℝ) : ℂ)) * I := by
      apply Complex.ext
      · simp [sq, div_ofReal_re]
      · simp [sq, div_ofReal_im]; ring
    rw [hsq]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    have hu1_sq : u₁ ^ 2 ≤ 1 := by dsimp only [u₁]; nlinarith
    have hu1_div : u₁ ^ 2 / L ≤ 1 := by rw [div_le_iff₀ hL_pos]; linarith
    have hlam_u1 : lam * u₁ = -lam * (ρ.re - α) := by dsimp only [u₁]; ring
    linarith [show (u₁ ^ 2 - t ^ 2) / L = u₁ ^ 2 / L - t ^ 2 / L by ring]
  let S_near : Set ℝ := {t : ℝ | |ρ.im + t| < 1}
  let S_mid : Set ℝ := {t : ℝ | 1 ≤ |ρ.im + t| ∧ |t| ≤ T}
  let S_tail : Set ℝ := {t : ℝ | 1 ≤ |ρ.im + t| ∧ T < |t|}
  have hS_near_meas : MeasurableSet S_near :=
    isOpen_lt (continuous_const.add continuous_id).abs continuous_const |>.measurableSet
  have hS_mid_meas : MeasurableSet S_mid :=
    (isClosed_le continuous_const (continuous_const.add continuous_id).abs).measurableSet.inter
      (isClosed_le continuous_abs continuous_const).measurableSet
  have hS_tail_meas : MeasurableSet S_tail :=
    (isClosed_le continuous_const (continuous_const.add continuous_id).abs).measurableSet.inter
      (isOpen_lt continuous_const continuous_abs).measurableSet
  have hg_u1_int : Integrable (fun t : ℝ ↦ g ((u₁ : ℂ) + (t : ℂ) * I)) volume := by
    have hcont : Continuous (fun t : ℝ ↦ g ((u₁ : ℂ) + (t : ℂ) * I)) := by
      have heq : (fun t : ℝ ↦ g ((u₁ : ℂ) + (t : ℂ) * I)) = fun t : ℝ ↦
          mollifierPoly X (((u₁ : ℂ) + (t : ℂ) * I) + ρ) *
            (riemannZeta (((u₁ : ℂ) + (t : ℂ) * I) + ρ) / ((u₁ : ℂ) + (t : ℂ) * I)) *
            Complex.exp (((u₁ : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
              (lam : ℂ) * ((u₁ : ℂ) + (t : ℂ) * I)) := by
        ext t; dsimp only [g]; rw [hdslope_u1 t]
      rw [heq]
      refine Continuous.mul (Continuous.mul ?_ (Continuous.div ?_ (by fun_prop) fun t ↦ ?_))
        (by fun_prop)
      · exact (differentiable_mollifierPoly_add X ρ).continuous.comp (by fun_prop)
      · refine differentiableOn_riemannZeta.continuousOn.comp_continuous (by fun_prop) fun t h1 ↦ ?_
        have := congrArg Complex.re h1; simp [u₁] at this; linarith
      · intro h0; have := congrArg Complex.re h0; simp at this; linarith
    set B_int : ℝ := (X : ℝ) * max (C_z * (1 + T) ^ (3 / 4 : ℝ)) (M₁_bd * (1 - α)⁻¹) *
      Real.exp (1 - lam * (ρ.re - α)) / (ρ.re - α)
    have hdom : Integrable (fun t : ℝ ↦
        (B_int * (2 * (2 * L) + 1)) * Real.exp (-(1 / (2 * L)) * t ^ 2)) volume := by
      convert (integrable_exp_neg_mul_sq
        (one_div_pos.mpr (by linarith : 0 < 2 * L))).const_mul (B_int * (2 * (2 * L) + 1))
        using 1
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    dsimp only [g]
    rw [hdslope_u1 t, norm_mul, norm_mul, norm_div, Complex.norm_exp]
    have hsp_re : (((u₁ : ℂ) + (t : ℂ) * I) + ρ).re = α := by simp [u₁]
    have hden : ρ.re - α ≤ ‖(u₁ : ℂ) + (t : ℂ) * I‖ := by
      rw [← hu₁_abs]; simpa using Complex.abs_re_le_norm ((u₁ : ℂ) + (t : ℂ) * I)
    have hζ_t : ‖riemannZeta (((u₁ : ℂ) + (t : ℂ) * I) + ρ)‖ ≤
        max (C_z * (1 + T) ^ (3 / 4 : ℝ)) (M₁_bd * (1 - α)⁻¹) * (1 + |t|) ^ (3 / 4 : ℝ) := by
      by_cases him : 1 ≤ |(((u₁ : ℂ) + (t : ℂ) * I) + ρ).im|
      · have him_le : |(((u₁ : ℂ) + (t : ℂ) * I) + ρ).im| ≤ (1 + T) * (1 + |t|) := by
          simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one, zero_add,
            ofReal_re, add_zero]
          calc |t + ρ.im| ≤ |t| + |ρ.im| := abs_add_le _ _
            _ ≤ |t| + T := by linarith
            _ ≤ (1 + T) * (1 + |t|) := by nlinarith [abs_nonneg t]
        calc ‖riemannZeta (((u₁ : ℂ) + (t : ℂ) * I) + ρ)‖
            ≤ C_z * |(((u₁ : ℂ) + (t : ℂ) * I) + ρ).im| ^ (3 / 4 : ℝ) :=
              hzeta_strip4 _ (by linarith) (by linarith) him
          _ ≤ C_z * ((1 + T) * (1 + |t|)) ^ (3 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by linarith) him_le (by norm_num)) hCz_pos.le
          _ = (C_z * (1 + T) ^ (3 / 4 : ℝ)) * (1 + |t|) ^ (3 / 4 : ℝ) := by
              rw [Real.mul_rpow (by linarith) (by linarith [abs_nonneg t])]; ring
          _ ≤ max (C_z * (1 + T) ^ (3 / 4 : ℝ)) (M₁_bd * (1 - α)⁻¹) *
                (1 + |t|) ^ (3 / 4 : ℝ) := by gcongr; exact le_max_left _ _
      · push Not at him
        have hpow1 : (1 : ℝ) ≤ (1 + |t|) ^ (3 / 4 : ℝ) :=
          Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
        have h1 := hzeta_near1 (((u₁ : ℂ) + (t : ℂ) * I) + ρ) (by linarith) (by linarith) him.le
        rw [hsp_re] at h1
        calc ‖riemannZeta (((u₁ : ℂ) + (t : ℂ) * I) + ρ)‖ ≤ M₁_bd * (1 - α)⁻¹ := h1
          _ ≤ max (C_z * (1 + T) ^ (3 / 4 : ℝ)) (M₁_bd * (1 - α)⁻¹) * 1 := by
              rw [mul_one]; exact le_max_right _ _
          _ ≤ max (C_z * (1 + T) ^ (3 / 4 : ℝ)) (M₁_bd * (1 - α)⁻¹) *
                (1 + |t|) ^ (3 / 4 : ℝ) := by gcongr
    have hpow_le : (1 + |t|) ^ (3 / 4 : ℝ) ≤ 1 + |t| := by
      calc (1 + |t|) ^ (3 / 4 : ℝ) ≤ (1 + |t|) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by norm_num)
        _ = 1 + |t| := Real.rpow_one _
    have ht_exp : (1 + |t|) * Real.exp (-(t ^ 2 / L)) ≤
        (2 * (2 * L) + 1) * Real.exp (-(1 / (2 * L)) * t ^ 2) := by
      have h1_le : Real.exp (-(t ^ 2 / L)) ≤ Real.exp (-(1 / (2 * L)) * t ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
        have hL_le : 1 / (2 * L) ≤ 1 / L := one_div_le_one_div_of_le (by positivity) (by linarith)
        have : t ^ 2 / L = (1 / L) * t ^ 2 := by ring
        nlinarith
      have ht_le : |t| * Real.exp (-(t ^ 2 / L)) ≤
          (2 * (2 * L)) * Real.exp (-(1 / (2 * L)) * t ^ 2) := by
        have hlin : |t| ≤ (2 * (2 * L)) * Real.exp ((1 / (2 * L)) * t ^ 2) := by
          have h1 := Real.add_one_le_exp ((1 / (2 * L)) * t ^ 2)
          have ht_sq : |t| ≤ t ^ 2 + 1 := by
            have : 0 ≤ (|t| - 1) ^ 2 := sq_nonneg _
            nlinarith [sq_abs t]
          have h2 : |t| ≤ (2 * (2 * L)) * ((1 / (2 * L)) * t ^ 2 + 1) := by
            have : (2 * (2 * L)) * ((1 / (2 * L)) * t ^ 2 + 1) = 2 * t ^ 2 + 4 * L := by
              field_simp [hL_pos.ne']; ring
            linarith only [ht_sq, this, sq_nonneg t, hL2]
          exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
        calc |t| * Real.exp (-(t ^ 2 / L))
            ≤ ((2 * (2 * L)) * Real.exp ((1 / (2 * L)) * t ^ 2)) *
                Real.exp (-(t ^ 2 / L)) :=
              mul_le_mul_of_nonneg_right hlin (Real.exp_nonneg _)
          _ = (2 * (2 * L)) * Real.exp (-(1 / (2 * L)) * t ^ 2) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      calc (1 + |t|) * Real.exp (-(t ^ 2 / L))
          = 1 * Real.exp (-(t ^ 2 / L)) + |t| * Real.exp (-(t ^ 2 / L)) := by ring
        _ ≤ 1 * Real.exp (-(1 / (2 * L)) * t ^ 2) +
              (2 * (2 * L)) * Real.exp (-(1 / (2 * L)) * t ^ 2) :=
            add_le_add (by simpa only [one_mul] using h1_le) ht_le
        _ = (2 * (2 * L) + 1) * Real.exp (-(1 / (2 * L)) * t ^ 2) := by ring
    calc ‖mollifierPoly X (((u₁ : ℂ) + (t : ℂ) * I) + ρ)‖ *
          (‖riemannZeta (((u₁ : ℂ) + (t : ℂ) * I) + ρ)‖ / ‖(u₁ : ℂ) + (t : ℂ) * I‖) *
          Real.exp ((((u₁ : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
            (lam : ℂ) * ((u₁ : ℂ) + (t : ℂ) * I)).re)
        ≤ (X : ℝ) *
            (max (C_z * (1 + T) ^ (3 / 4 : ℝ)) (M₁_bd * (1 - α)⁻¹) *
              (1 + |t|) ^ (3 / 4 : ℝ) / (ρ.re - α)) *
            (Real.exp (1 - lam * (ρ.re - α)) * Real.exp (-(t ^ 2 / L))) := by
          refine mul_le_mul (mul_le_mul
            (norm_mollifierPoly_le_nat X (by linarith))
            (div_le_div₀ (by positivity) hζ_t hra_pos hden) (by positivity) (by positivity))
            ?_ (by positivity) (by positivity)
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (hre_u1 t)
      _ = B_int * ((1 + |t|) ^ (3 / 4 : ℝ) * Real.exp (-(t ^ 2 / L))) := by
          dsimp only [B_int]; ring
      _ ≤ B_int * ((1 + |t|) * Real.exp (-(t ^ 2 / L))) := by gcongr
      _ ≤ B_int * ((2 * (2 * L) + 1) * Real.exp (-(1 / (2 * L)) * t ^ 2)) := by gcongr
      _ = (B_int * (2 * (2 * L) + 1)) * Real.exp (-(1 / (2 * L)) * t ^ 2) := by ring
  -- Split `∫ t : ℝ, g (u₁ + t I)` into `S_near`, `S_mid`, and `S_tail`
  have huniv_split : (univ : Set ℝ) = S_near ∪ (S_mid ∪ S_tail) := by
    ext t
    simp only [mem_univ, mem_union, S_near, S_mid, S_tail, true_iff]
    change |ρ.im + t| < 1 ∨ (1 ≤ |ρ.im + t| ∧ |t| ≤ T) ∨ (1 ≤ |ρ.im + t| ∧ T < |t|)
    by_cases h1 : |ρ.im + t| < 1
    · exact Or.inl h1
    · push Not at h1
      by_cases h2 : |t| ≤ T
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · push Not at h2
        exact Or.inr (Or.inr ⟨h1, h2⟩)
  have hdisj1 : Disjoint S_near (S_mid ∪ S_tail) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    change |ρ.im + t| < 1 at ht1
    rcases ht2 with ht2 | ht2
    · change 1 ≤ |ρ.im + t| ∧ _ at ht2; linarith only [ht1, ht2.1]
    · change 1 ≤ |ρ.im + t| ∧ _ at ht2; linarith only [ht1, ht2.1]
  have hdisj2 : Disjoint S_mid S_tail := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    change _ ∧ |t| ≤ T at ht1
    change _ ∧ T < |t| at ht2
    linarith only [ht1.2, ht2.2]
  have hint_split : ∫ t : ℝ, g ((u₁ : ℂ) + (t : ℂ) * I) =
      (∫ t : ℝ in S_near, g ((u₁ : ℂ) + (t : ℂ) * I)) +
      ((∫ t : ℝ in S_mid, g ((u₁ : ℂ) + (t : ℂ) * I)) +
        ∫ t : ℝ in S_tail, g ((u₁ : ℂ) + (t : ℂ) * I)) := by
    rw [← setIntegral_univ, huniv_split,
      setIntegral_union hdisj1 (hS_mid_meas.union hS_tail_meas)
        hg_u1_int.integrableOn hg_u1_int.integrableOn,
      setIntegral_union hdisj2 hS_tail_meas
        hg_u1_int.integrableOn hg_u1_int.integrableOn]
  -- 1. Near-pole set `S_near`
  have hnear_bd : ‖∫ t : ℝ in S_near, g ((u₁ : ℂ) + (t : ℂ) * I)‖ ≤
      2 * M₁_bd * Real.exp 1 * (X : ℝ) * (ρ.re - α)⁻¹ * (1 - α)⁻¹ *
        Real.exp (-lam * (ρ.re - α)) := by
    have hsub : S_near ⊆ Set.Ioo (-ρ.im - 1) (-ρ.im + 1) := by
      intro t ht
      change |ρ.im + t| < 1 at ht
      have h1 := abs_lt.mp ht
      exact ⟨by linarith only [h1.1], by linarith only [h1.2]⟩
    refine (norm_integral_le_integral_norm _).trans ?_
    have hM1_inv_nn : 0 ≤ M₁_bd * (1 - α)⁻¹ :=
      mul_nonneg (zero_le_one.trans hM1_ge1) (inv_nonneg.mpr h1a_pos.le)
    have hconst : ∀ t ∈ S_near, ‖g ((u₁ : ℂ) + (t : ℂ) * I)‖ ≤
        M₁_bd * Real.exp 1 * (X : ℝ) * (ρ.re - α)⁻¹ * (1 - α)⁻¹ *
          Real.exp (-lam * (ρ.re - α)) := by
      intro t ht
      change |ρ.im + t| < 1 at ht
      have hsp_re : (((u₁ : ℂ) + (t : ℂ) * I) + ρ).re = α := by simp [u₁]
      have hsp_im : |(((u₁ : ℂ) + (t : ℂ) * I) + ρ).im| ≤ 1 := by
        simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one, zero_add,
          ofReal_re, add_zero]
        rw [add_comm t ρ.im]
        linarith only [ht]
      have hζ := hzeta_near1 (((u₁ : ℂ) + (t : ℂ) * I) + ρ) (by linarith) (by linarith) hsp_im
      rw [hsp_re] at hζ
      have hsq_nn : 0 ≤ t ^ 2 / L := div_nonneg (sq_nonneg t) hL_pos.le
      dsimp only [g]
      calc ‖mollifierPoly X (((u₁ : ℂ) + (t : ℂ) * I) + ρ) *
              dslope riemannZeta ρ (((u₁ : ℂ) + (t : ℂ) * I) + ρ) *
              Complex.exp (((u₁ : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
                (lam : ℂ) * ((u₁ : ℂ) + (t : ℂ) * I))‖
          ≤ (X : ℝ) * (M₁_bd * (1 - α)⁻¹ / (ρ.re - α)) *
              Real.exp (1 - lam * (ρ.re - α) - t ^ 2 / L) :=
            norm_mollifier_shifted_integrand_le X hα0 hαρ hM1_inv_nn hζ (hdslope_u1 t) (hre_u1 t)
        _ ≤ (X : ℝ) * (M₁_bd * (1 - α)⁻¹ / (ρ.re - α)) *
              Real.exp (1 - lam * (ρ.re - α)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hsq_nn]))
              (mul_nonneg (Nat.cast_nonneg X) (div_nonneg hM1_inv_nn hra_pos.le))
        _ = M₁_bd * Real.exp 1 * (X : ℝ) * (ρ.re - α)⁻¹ * (1 - α)⁻¹ *
              Real.exp (-lam * (ρ.re - α)) := by
            rw [show 1 - lam * (ρ.re - α) = 1 + (-lam * (ρ.re - α)) by ring,
              Real.exp_add, div_eq_mul_inv]; ring
    have hS_near_fin : volume S_near ≠ ⊤ :=
      ((measure_mono hsub).trans_lt measure_Ioo_lt_top).ne
    refine (setIntegral_mono_on hg_u1_int.integrableOn.norm
      (integrableOn_const (hs := hS_near_fin)) hS_near_meas hconst).trans ?_
    rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
    have hvol : (volume S_near).toReal ≤ 2 := by
      calc (volume S_near).toReal ≤ (volume (Set.Ioo (-ρ.im - 1) (-ρ.im + 1))).toReal :=
            ENNReal.toReal_mono measure_Ioo_lt_top.ne (measure_mono hsub)
        _ = 2 := by rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
    calc M₁_bd * Real.exp 1 * (X : ℝ) * (ρ.re - α)⁻¹ * (1 - α)⁻¹ *
          Real.exp (-lam * (ρ.re - α)) * (volume S_near).toReal
        ≤ M₁_bd * Real.exp 1 * (X : ℝ) * (ρ.re - α)⁻¹ * (1 - α)⁻¹ *
            Real.exp (-lam * (ρ.re - α)) * 2 := by gcongr
      _ = 2 * M₁_bd * Real.exp 1 * (X : ℝ) * (ρ.re - α)⁻¹ * (1 - α)⁻¹ *
            Real.exp (-lam * (ρ.re - α)) := by ring
  -- 2. Main body `S_mid` (`1 ≤ |ρ.im + t|`, `|t| ≤ T`)
  have hmid_bd : ‖∫ t : ℝ in S_mid, g ((u₁ : ℂ) + (t : ℂ) * I)‖ ≤
      2 * Real.exp 1 * (X : ℝ) * (ρ.re - α)⁻¹ * Real.sqrt L *
        (C_μ * (2 * T) ^ (μ_α + ε₁) * Real.exp (-lam * (ρ.re - α))) :=
    mollifier_mid_integral_bound X hα0 hT8 hL2 hC_μ hζ_left hαρ hρ_im_hi hdslope_u1 hre_u1 hg_u1_int
  -- 3. Gaussian tail `S_tail` (`1 ≤ |ρ.im + t|`, `T < |t|`)
  have htail_bd : ‖∫ t : ℝ in S_tail, g ((u₁ : ℂ) + (t : ℂ) * I)‖ ≤
      32 * C_z * Real.exp 1 * (X : ℝ) * (ρ.re - α)⁻¹ * L ^ 2 *
        (Real.exp (lam * (1 - ρ.re)) * Real.exp (-(T ^ 2 / (4 * L)))) :=
    mollifier_tail_integral_bound hCz_pos hzeta_strip4 X hα0 hT8 hL2 hlam0 hαρ hρ1 hρ_im_hi
      hdslope_u1 hre_u1 hg_u1_int
  -- Combine all four bounds under `64 * exp 1 * max C_z M₁_bd`
  set M_c : ℝ := max C_z M₁_bd
  have hCz_le_M : C_z ≤ M_c := le_max_left _ _
  have hM1_le_M : M₁_bd ≤ M_c := le_max_right _ _
  have hMc_pos : 0 < M_c := lt_of_lt_of_le hCz_pos hCz_le_M
  have h1_le_Mc : (1 : ℝ) ≤ M_c := by linarith only [hCz_le_M, le_max_right C_conv 2]
  have hsqrtL_le_L2 : Real.sqrt L ≤ L ^ 2 := by
    have h1 : Real.sqrt L ≤ L := by rw [Real.sqrt_le_left hL_pos.le]; nlinarith only [hL2]
    nlinarith only [h1, hL2]
  have hpi_inv : (2 * Real.pi)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  set E₁ : ℝ := C_μ * (2 * T) ^ (μ_α + ε₁) * Real.exp (-lam * (ρ.re - α))
  set E₂ : ℝ := Real.exp (lam * (1 - ρ.re)) * Real.exp (-(T ^ 2 / (4 * L)))
  set P_pre : ℝ := (X : ℝ) * (ρ.re - α)⁻¹ * (L ^ 2 + (1 - α)⁻¹)
  have hE1_nn : 0 ≤ E₁ := mul_nonneg (mul_nonneg (zero_le_one.trans hC_μ)
    (Real.rpow_nonneg (by linarith only [hT_pos]) _)) (Real.exp_nonneg _)
  have hE2_nn : 0 ≤ E₂ := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hP_nn : 0 ≤ P_pre := mul_nonneg (mul_nonneg (Nat.cast_nonneg X)
    (inv_nonneg.mpr hra_pos.le)) (add_nonneg (sq_nonneg L) (inv_nonneg.mpr h1a_pos.le))
  have h1_le_L2_1a : 1 ≤ L ^ 2 + (1 - α)⁻¹ := by nlinarith only [hL2, h1_le_1a_inv]
  have h1_le_CμT : 1 ≤ C_μ * (2 * T) ^ (μ_α + ε₁) := by
    have hpow1 : 1 ≤ (2 * T) ^ (μ_α + ε₁) :=
      Real.one_le_rpow (by linarith only [hT8]) (add_nonneg _hμα _hε₁.le)
    nlinarith only [hC_μ, hpow1]
  have hX_nn : 0 ≤ (X : ℝ) := Nat.cast_nonneg X
  have hL2_nn : 0 ≤ L ^ 2 := sq_nonneg L
  have h1a_inv_nn : 0 ≤ (1 - α)⁻¹ := inv_nonneg.mpr h1a_pos.le
  have hres_le : ‖mollifierPoly X 1 *
      Complex.exp (p₀ ^ 2 / (L : ℂ) + (lam : ℂ) * p₀) / p₀‖ ≤
      M_c * Real.exp 1 * P_pre * E₂ := by
    refine hres_bd.trans ?_
    have hP1 : (X : ℝ) * 1 * 1 ≤ P_pre := by
      dsimp only [P_pre]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1_le_ra_inv hX_nn) h1_le_L2_1a
        zero_le_one (mul_nonneg hX_nn (zero_le_one.trans h1_le_ra_inv))
    calc (X : ℝ) * Real.exp 1 * Real.exp (lam * (1 - ρ.re)) * Real.exp (-(T ^ 2 / (4 * L)))
        = (1 * Real.exp 1) * ((X : ℝ) * 1 * 1) * E₂ := by dsimp only [E₂]; ring
      _ ≤ (M_c * Real.exp 1) * P_pre * E₂ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_right h1_le_Mc (Real.exp_nonneg 1)) hP1
              (mul_nonneg (mul_nonneg hX_nn zero_le_one) zero_le_one)
              (mul_nonneg hMc_pos.le (Real.exp_nonneg 1))) hE2_nn
      _ = M_c * Real.exp 1 * P_pre * E₂ := by ring
  have hnear_le : ‖∫ t : ℝ in S_near, g ((u₁ : ℂ) + (t : ℂ) * I)‖ ≤
      2 * M_c * Real.exp 1 * P_pre * E₁ := by
    refine hnear_bd.trans ?_
    have hP2 : (X : ℝ) * (ρ.re - α)⁻¹ * (1 - α)⁻¹ ≤ P_pre := by
      dsimp only [P_pre]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hL2_nn)
        (mul_nonneg hX_nn (inv_nonneg.mpr hra_pos.le))
    have hE1_1 : 1 * Real.exp (-lam * (ρ.re - α)) ≤ E₁ := by
      dsimp only [E₁]
      exact mul_le_mul_of_nonneg_right h1_le_CμT (Real.exp_nonneg _)
    calc 2 * M₁_bd * Real.exp 1 * (X : ℝ) * (ρ.re - α)⁻¹ * (1 - α)⁻¹ *
          Real.exp (-lam * (ρ.re - α))
        = (2 * M₁_bd * Real.exp 1) * ((X : ℝ) * (ρ.re - α)⁻¹ * (1 - α)⁻¹) *
            (1 * Real.exp (-lam * (ρ.re - α))) := by ring
      _ ≤ (2 * M_c * Real.exp 1) * P_pre * E₁ :=
          mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hM1_le_M zero_le_two) (Real.exp_nonneg 1)) hP2
              (mul_nonneg (mul_nonneg hX_nn (inv_nonneg.mpr hra_pos.le)) h1a_inv_nn)
              (mul_nonneg (mul_nonneg zero_le_two hMc_pos.le) (Real.exp_nonneg 1)))
            hE1_1 (mul_nonneg zero_le_one (Real.exp_nonneg _))
            (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hMc_pos.le) (Real.exp_nonneg 1)) hP_nn)
      _ = 2 * M_c * Real.exp 1 * P_pre * E₁ := by ring
  have hmid_le : ‖∫ t : ℝ in S_mid, g ((u₁ : ℂ) + (t : ℂ) * I)‖ ≤
      2 * M_c * Real.exp 1 * P_pre * E₁ := by
    refine hmid_bd.trans ?_
    have hP3 : (X : ℝ) * (ρ.re - α)⁻¹ * Real.sqrt L ≤ P_pre := by
      dsimp only [P_pre]
      exact mul_le_mul_of_nonneg_left
        (hsqrtL_le_L2.trans (le_add_of_nonneg_right h1a_inv_nn))
        (mul_nonneg hX_nn (inv_nonneg.mpr hra_pos.le))
    calc 2 * Real.exp 1 * (X : ℝ) * (ρ.re - α)⁻¹ * Real.sqrt L *
          (C_μ * (2 * T) ^ (μ_α + ε₁) * Real.exp (-lam * (ρ.re - α)))
        = (2 * 1 * Real.exp 1) * ((X : ℝ) * (ρ.re - α)⁻¹ * Real.sqrt L) * E₁ := by
            dsimp only [E₁]; ring
      _ ≤ (2 * M_c * Real.exp 1) * P_pre * E₁ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1_le_Mc zero_le_two) (Real.exp_nonneg 1)) hP3
              (mul_nonneg (mul_nonneg hX_nn (inv_nonneg.mpr hra_pos.le)) (Real.sqrt_nonneg L))
              (mul_nonneg (mul_nonneg zero_le_two hMc_pos.le) (Real.exp_nonneg 1))) hE1_nn
      _ = 2 * M_c * Real.exp 1 * P_pre * E₁ := by ring
  have htail_le : ‖∫ t : ℝ in S_tail, g ((u₁ : ℂ) + (t : ℂ) * I)‖ ≤
      32 * M_c * Real.exp 1 * P_pre * E₂ := by
    refine htail_bd.trans ?_
    have hP4 : (X : ℝ) * (ρ.re - α)⁻¹ * L ^ 2 ≤ P_pre := by
      dsimp only [P_pre]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h1a_inv_nn)
        (mul_nonneg hX_nn (inv_nonneg.mpr hra_pos.le))
    calc 32 * C_z * Real.exp 1 * (X : ℝ) * (ρ.re - α)⁻¹ * L ^ 2 *
          (Real.exp (lam * (1 - ρ.re)) * Real.exp (-(T ^ 2 / (4 * L))))
        = (32 * C_z * Real.exp 1) * ((X : ℝ) * (ρ.re - α)⁻¹ * L ^ 2) * E₂ := by
            dsimp only [E₂]; ring
      _ ≤ (32 * M_c * Real.exp 1) * P_pre * E₂ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hCz_le_M (by norm_num)) (Real.exp_nonneg 1)) hP4
              (mul_nonneg (mul_nonneg hX_nn (inv_nonneg.mpr hra_pos.le)) hL2_nn)
              (mul_nonneg (mul_nonneg (by norm_num) hMc_pos.le) (Real.exp_nonneg 1))) hE2_nn
      _ = 32 * M_c * Real.exp 1 * P_pre * E₂ := by ring
  have hu1_total : ‖((2 * Real.pi : ℂ))⁻¹ * ∫ t : ℝ, g ((u₁ : ℂ) + (t : ℂ) * I)‖ ≤
      4 * M_c * Real.exp 1 * P_pre * E₁ + 32 * M_c * Real.exp 1 * P_pre * E₂ := by
    rw [norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, hint_split]
    calc (2 * Real.pi)⁻¹ *
          ‖(∫ t in S_near, g ((u₁ : ℂ) + (t : ℂ) * I)) +
            ((∫ t in S_mid, g ((u₁ : ℂ) + (t : ℂ) * I)) +
              ∫ t in S_tail, g ((u₁ : ℂ) + (t : ℂ) * I))‖
        ≤ 1 * (‖∫ t in S_near, g ((u₁ : ℂ) + (t : ℂ) * I)‖ +
            (‖∫ t in S_mid, g ((u₁ : ℂ) + (t : ℂ) * I)‖ +
              ‖∫ t in S_tail, g ((u₁ : ℂ) + (t : ℂ) * I)‖)) :=
          mul_le_mul hpi_inv ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _))
            (norm_nonneg _) zero_le_one
      _ ≤ 1 * (2 * M_c * Real.exp 1 * P_pre * E₁ +
            (2 * M_c * Real.exp 1 * P_pre * E₁ + 32 * M_c * Real.exp 1 * P_pre * E₂)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add hnear_le (add_le_add hmid_le htail_le)) zero_le_one
      _ = 4 * M_c * Real.exp 1 * P_pre * E₁ + 32 * M_c * Real.exp 1 * P_pre * E₂ := by ring
  rw [hline]
  refine (norm_add_le _ _).trans ?_
  calc ‖mollifierPoly X 1 *
          Complex.exp (p₀ ^ 2 / (L : ℂ) + (lam : ℂ) * p₀) / p₀‖ +
        ‖((2 * Real.pi : ℂ))⁻¹ * ∫ t : ℝ, g ((u₁ : ℂ) + (t : ℂ) * I)‖
      ≤ M_c * Real.exp 1 * P_pre * E₂ +
          (4 * M_c * Real.exp 1 * P_pre * E₁ + 32 * M_c * Real.exp 1 * P_pre * E₂) :=
        add_le_add hres_le hu1_total
    _ ≤ 64 * Real.exp 1 * M_c * P_pre * (E₁ + E₂) := by
        have h1 : 0 ≤ M_c * Real.exp 1 * P_pre * E₁ :=
          mul_nonneg (mul_nonneg (mul_nonneg hMc_pos.le (Real.exp_nonneg 1)) hP_nn) hE1_nn
        have h2 : 0 ≤ M_c * Real.exp 1 * P_pre * E₂ :=
          mul_nonneg (mul_nonneg (mul_nonneg hMc_pos.le (Real.exp_nonneg 1)) hP_nn) hE2_nn
        have halg : 64 * Real.exp 1 * M_c * P_pre * (E₁ + E₂) =
            64 * (M_c * Real.exp 1 * P_pre * E₁) + 64 * (M_c * Real.exp 1 * P_pre * E₂) := by ring
        linarith only [h1, h2, halg]
    _ = 64 * Real.exp 1 * M_c * (X : ℝ) * (ρ.re - α)⁻¹ * (L ^ 2 + (1 - α)⁻¹) * (E₁ + E₂) := by
        dsimp only [P_pre]; ring

/-! ### Section 2: Zero-Detection Lower Bound (`\eqref{eq:3.9}`) -/

/-- Zero-detection lower bound (`\eqref{eq:3.9}`): if all four contour and series truncation error
terms are bounded by `1 / 8`, then at every zero `ρ` we have
`1 / 2 ≤ ‖∑ n ∈ Finset.Ioc X ⌊e^{λ + 3}⌋, a_n n^{-ρ} f(n)‖`. -/
public theorem exists_mollifier_zero_lower_bound {X : ℕ} (hX : 1 ≤ X)
    {L lam : ℝ} (hL : 2 ≤ L) (hlam0 : 0 ≤ lam) (hlamL : lam ≤ L)
    {ρ : ℂ} (hρ0 : 0 ≤ ρ.re)
    (herr1 : Real.exp 8 * Real.sqrt L * Real.exp (-4 * lam) ≤ 1 / 8)
    (herr2 : 16 * Real.exp (9 / 2 : ℝ) * Real.sqrt L * Real.exp (-L / 2) ≤ 1 / 8)
    (herr3 : ‖mollifierGaussIntegral X L lam ρ‖ ≤ 1 / 4) :
    (1 / 2 : ℝ) ≤
      ‖∑ n ∈ Finset.Ioc X (Nat.floor (Real.exp (lam + 3))),
        mollifierCoeff X n * (n : ℂ) ^ (-ρ) * gaussianPerronWeight L lam n‖ := by
  have hsub := norm_mollifierGaussIntegral_sub_sum_le hX hL hlam0 hlamL hρ0
  dsimp only at hsub
  set Y₁_nat : ℕ := Nat.floor (Real.exp (lam + 3))
  set S_sum : ℂ := ∑ n ∈ Finset.Ioc X Y₁_nat,
    mollifierCoeff X n * (n : ℂ) ^ (-ρ) * gaussianPerronWeight L lam n
  have htri : (1 : ℝ) ≤ ‖mollifierGaussIntegral X L lam ρ‖ +
      ‖mollifierGaussIntegral X L lam ρ - 1 - S_sum‖ + ‖S_sum‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
      _ = ‖(mollifierGaussIntegral X L lam ρ -
            (mollifierGaussIntegral X L lam ρ - 1 - S_sum)) - S_sum‖ := by congr 1; ring
      _ ≤ ‖mollifierGaussIntegral X L lam ρ -
            (mollifierGaussIntegral X L lam ρ - 1 - S_sum)‖ + ‖S_sum‖ := norm_sub_le _ _
      _ ≤ ‖mollifierGaussIntegral X L lam ρ‖ +
            ‖mollifierGaussIntegral X L lam ρ - 1 - S_sum‖ + ‖S_sum‖ :=
          add_le_add_left (norm_sub_le _ _) _
  linarith

/-! ### Section 3: Dyadic Subdivision Pigeonholing (`\eqref{eq:3.11}`) -/

/-- Dyadic subdivision of `(X, ⌊e^{λ + 3}⌋]` (`\eqref{eq:3.11}`): if `S` is a nonempty finite set of
points `ρ` at each of which `1 / 2 ≤ ‖∑_{n ∈ (X, ⌊e^{λ + 3}⌋]} a_n n^{-ρ} f(n)‖`, then there exists
a dyadic scale `U` (`X ≤ U ≤ ⌊e^{λ + 3}⌋`) such that
`(S.card : ℝ) / (4 * (L + 4)) ≤
  ∑ ρ ∈ S, ‖∑ n ∈ Finset.Ioc U (min ⌊e^{λ + 3}⌋ (2 * U)), a_n n^{-ρ} f(n)‖`. -/
public theorem exists_dyadic_mollifier_pigeonhole {X : ℕ} (hX : 1 ≤ X)
    {L lam : ℝ} (hL : 2 ≤ L) (_hlam0 : 0 ≤ lam) (hlamL : lam ≤ L)
    {S : Finset ℂ} (hS : S.Nonempty)
    (hzero_lb : ∀ ρ ∈ S, (1 / 2 : ℝ) ≤
      ‖∑ n ∈ Finset.Ioc X (Nat.floor (Real.exp (lam + 3))),
        mollifierCoeff X n * (n : ℂ) ^ (-ρ) * gaussianPerronWeight L lam n‖) :
    let Y₁_nat : ℕ := Nat.floor (Real.exp (lam + 3))
    ∃ U : ℕ, X ≤ U ∧ U ≤ Y₁_nat ∧
      (S.card : ℝ) / (4 * (L + 4)) ≤
        ∑ ρ ∈ S, ‖∑ n ∈ Finset.Ioc U (min Y₁_nat (2 * U)),
          mollifierCoeff X n * (n : ℂ) ^ (-ρ) * gaussianPerronWeight L lam n‖ := by
  intro Y₁_nat
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
      have h1 := Real.exp_one_lt_d9
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h1 := Real.log_lt_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at h1
  have hX_lt_Y1 : X < Y₁_nat := by
    by_contra hle
    push Not at hle
    obtain ⟨ρ₀, hρ₀⟩ := hS
    have hemp : Finset.Ioc X Y₁_nat = ∅ := Finset.Ioc_eq_empty (by omega)
    have h0 := hzero_lb ρ₀ hρ₀
    rw [hemp, Finset.sum_empty, norm_zero] at h0
    norm_num at h0
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hY1_pos : (0 : ℝ) < (Y₁_nat : ℝ) := Nat.cast_pos.mpr (by omega)
  have hY1_le_exp : (Y₁_nat : ℝ) ≤ Real.exp (lam + 3) :=
    Nat.floor_le (Real.exp_nonneg _)
  have hdiv_ge1 : (1 : ℝ) ≤ (Y₁_nat : ℝ) / (X : ℝ) :=
    (one_le_div hX_pos).mpr (Nat.cast_le.mpr hX_lt_Y1.le)
  have hlog_div_nn : 0 ≤ Real.log ((Y₁_nat : ℝ) / (X : ℝ)) :=
    Real.log_nonneg hdiv_ge1
  set K_dyad : ℕ := Nat.floor (Real.log ((Y₁_nat : ℝ) / (X : ℝ)) / Real.log 2)
  have hK_le_real : (K_dyad : ℝ) ≤ Real.log ((Y₁_nat : ℝ) / (X : ℝ)) / Real.log 2 :=
    Nat.floor_le (div_nonneg hlog_div_nn hlog2_pos.le)
  have hlt_K_succ : Real.log ((Y₁_nat : ℝ) / (X : ℝ)) / Real.log 2 < (K_dyad : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hK1_le : ((K_dyad + 1 : ℕ) : ℝ) ≤ 2 * (L + 4) := by
    have hlog_le_lam3 : Real.log ((Y₁_nat : ℝ) / (X : ℝ)) ≤ lam + 3 := by
      have hdiv_le : (Y₁_nat : ℝ) / (X : ℝ) ≤ Real.exp (lam + 3) := by
        calc (Y₁_nat : ℝ) / (X : ℝ) ≤ (Y₁_nat : ℝ) / 1 :=
              div_le_div_of_nonneg_left hY1_pos.le zero_lt_one (Nat.one_le_cast.mpr hX)
          _ = (Y₁_nat : ℝ) := div_one _
          _ ≤ Real.exp (lam + 3) := hY1_le_exp
      calc Real.log ((Y₁_nat : ℝ) / (X : ℝ)) ≤ Real.log (Real.exp (lam + 3)) :=
            Real.log_le_log (div_pos hY1_pos hX_pos) hdiv_le
        _ = lam + 3 := Real.log_exp _
    have hdiv_le_2 : Real.log ((Y₁_nat : ℝ) / (X : ℝ)) / Real.log 2 ≤ 2 * (lam + 3) := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith [show 0 ≤ lam + 3 by linarith]
    push_cast
    linarith
  let Uk : ℕ → ℕ := fun k ↦ 2 ^ k * X
  let Ik : ℕ → Finset ℕ := fun k ↦ Finset.Ioc (Uk k) (min Y₁_nat (2 * Uk k))
  have hdisj : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → Disjoint (Ik k₁) (Ik k₂) := by
    intro k₁ k₂ hne
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_Ioc, le_min_iff] at hn1 hn2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk_le : k₁ + 1 ≤ k₂ := hlt
      have hpow_le : 2 * Uk k₁ ≤ Uk k₂ := by
        dsimp only [Uk]
        have : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by omega) hk_le
        calc 2 * (2 ^ k₁ * X) = 2 ^ (k₁ + 1) * X := by rw [pow_succ]; ring
          _ ≤ 2 ^ k₂ * X := Nat.mul_le_mul_right X this
      omega
    · have hk_le : k₂ + 1 ≤ k₁ := hgt
      have hpow_le : 2 * Uk k₂ ≤ Uk k₁ := by
        dsimp only [Uk]
        have : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by omega) hk_le
        calc 2 * (2 ^ k₂ * X) = 2 ^ (k₂ + 1) * X := by rw [pow_succ]; ring
          _ ≤ 2 ^ k₁ * X := Nat.mul_le_mul_right X this
      omega
  have hcover : Finset.Ioc X Y₁_nat = (Finset.range (K_dyad + 1)).biUnion Ik := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_range, Ik, le_min_iff]
    constructor
    · rintro ⟨hXn, hnY⟩
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn1_geX : (X : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      have hn1_leY : ((n - 1 : ℕ) : ℝ) ≤ (Y₁_nat : ℝ) := Nat.cast_le.mpr (by omega)
      have hdiv_ge1' : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / (X : ℝ) := (one_le_div hX_pos).mpr hn1_geX
      have hlog_nn : 0 ≤ Real.log (((n - 1 : ℕ) : ℝ) / (X : ℝ)) := Real.log_nonneg hdiv_ge1'
      set k : ℕ := Nat.floor (Real.log (((n - 1 : ℕ) : ℝ) / (X : ℝ)) / Real.log 2)
      have hk_le : (k : ℝ) ≤ Real.log (((n - 1 : ℕ) : ℝ) / (X : ℝ)) / Real.log 2 :=
        Nat.floor_le (div_nonneg hlog_nn hlog2_pos.le)
      have hk_lt : Real.log (((n - 1 : ℕ) : ℝ) / (X : ℝ)) / Real.log 2 < (k : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hk_lt_K : k < K_dyad + 1 := by
        have hk_le_K : k ≤ K_dyad := Nat.floor_mono
          (div_le_div_of_nonneg_right
            (Real.log_le_log (div_pos hn1_pos hX_pos)
              (div_le_div_of_nonneg_right hn1_leY hX_pos.le)) hlog2_pos.le)
        omega
      have h2k_le : (2 : ℝ) ^ k ≤ ((n - 1 : ℕ) : ℝ) / (X : ℝ) := by
        rw [le_div_iff₀ hlog2_pos] at hk_le
        calc (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two, mul_comm]
          _ ≤ Real.exp (Real.log (((n - 1 : ℕ) : ℝ) / (X : ℝ))) := Real.exp_le_exp.mpr hk_le
          _ = ((n - 1 : ℕ) : ℝ) / (X : ℝ) := Real.exp_log (div_pos hn1_pos hX_pos)
      have h2k1_gt : ((n - 1 : ℕ) : ℝ) / (X : ℝ) < (2 : ℝ) ^ (k + 1) := by
        rw [div_lt_iff₀ hlog2_pos] at hk_lt
        calc ((n - 1 : ℕ) : ℝ) / (X : ℝ)
            = Real.exp (Real.log (((n - 1 : ℕ) : ℝ) / (X : ℝ))) :=
              (Real.exp_log (div_pos hn1_pos hX_pos)).symm
          _ < Real.exp (((k : ℝ) + 1) * Real.log 2) := Real.exp_lt_exp.mpr hk_lt
          _ = (2 : ℝ) ^ (k + 1) := by
              rw [← Real.rpow_natCast (2 : ℝ) (k + 1), Real.rpow_def_of_pos zero_lt_two, mul_comm]
              push_cast; rfl
      refine ⟨k, hk_lt_K, ?_, hnY, ?_⟩
      · have hle_nat : Uk k ≤ n - 1 := by
          have h1 : (Uk k : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
            dsimp only [Uk]; push_cast
            rw [le_div_iff₀ hX_pos] at h2k_le; exact h2k_le
          exact Nat.cast_le.mp h1
        omega
      · have hlt_nat : n - 1 < 2 * Uk k := by
          have h1 : ((n - 1 : ℕ) : ℝ) < ((2 * Uk k : ℕ) : ℝ) := by
            dsimp only [Uk]; push_cast
            rw [div_lt_iff₀ hX_pos] at h2k1_gt
            linarith [show (2 : ℝ) ^ (k + 1) * (X : ℝ) = 2 * ((2 : ℝ) ^ k * (X : ℝ)) by
              rw [pow_succ]; ring]
          exact Nat.cast_lt.mp h1
        omega
    · rintro ⟨k, _, hnk1, hnk2⟩
      have hU_ge : X ≤ Uk k := by
        dsimp only [Uk]
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        nlinarith
      exact ⟨by omega, hnk2.1⟩
  let term : ℕ → ℂ → ℂ := fun n ρ ↦
    mollifierCoeff X n * (n : ℂ) ^ (-ρ) * gaussianPerronWeight L lam n
  have hsum_ge : (S.card : ℝ) / 2 ≤
      ∑ k ∈ Finset.range (K_dyad + 1),
        ∑ ρ ∈ S, ‖∑ n ∈ Ik k, term n ρ‖ := by
    calc (S.card : ℝ) / 2 = ∑ _ρ ∈ S, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ ρ ∈ S, ‖∑ n ∈ Finset.Ioc X Y₁_nat, term n ρ‖ :=
          Finset.sum_le_sum fun ρ hρ ↦ hzero_lb ρ hρ
      _ = ∑ ρ ∈ S, ‖∑ k ∈ Finset.range (K_dyad + 1), ∑ n ∈ Ik k, term n ρ‖ := by
          refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          rw [hcover, Finset.sum_biUnion (fun k₁ _ k₂ _ hne ↦ hdisj k₁ k₂ hne)]
      _ ≤ ∑ ρ ∈ S, ∑ k ∈ Finset.range (K_dyad + 1), ‖∑ n ∈ Ik k, term n ρ‖ :=
          Finset.sum_le_sum fun ρ _ ↦ norm_sum_le _ _
      _ = ∑ k ∈ Finset.range (K_dyad + 1), ∑ ρ ∈ S, ‖∑ n ∈ Ik k, term n ρ‖ :=
          Finset.sum_comm
  have hne_range : (Finset.range (K_dyad + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨k_max, _, hk_max_ge⟩ := Finset.exists_max_image
    (Finset.range (K_dyad + 1))
    (fun k ↦ ∑ ρ ∈ S, ‖∑ n ∈ Ik k, term n ρ‖) hne_range
  set M_max : ℝ := ∑ ρ ∈ S, ‖∑ n ∈ Ik k_max, term n ρ‖
  have hM_nn : 0 ≤ M_max := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hM_lb : (S.card : ℝ) / (4 * (L + 4)) ≤ M_max := by
    have htot : (S.card : ℝ) / 2 ≤ (2 * (L + 4)) * M_max := by
      calc (S.card : ℝ) / 2
          ≤ ∑ k ∈ Finset.range (K_dyad + 1), ∑ ρ ∈ S, ‖∑ n ∈ Ik k, term n ρ‖ := hsum_ge
        _ ≤ ∑ _k ∈ Finset.range (K_dyad + 1), M_max :=
            Finset.sum_le_sum fun k hk ↦ hk_max_ge k hk
        _ = ((K_dyad + 1 : ℕ) : ℝ) * M_max := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (2 * (L + 4)) * M_max := by gcongr
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hU_geX : X ≤ Uk k_max := by
    dsimp only [Uk]; have : 1 ≤ 2 ^ k_max := Nat.one_le_two_pow; nlinarith
  have hU_leY1 : Uk k_max ≤ Y₁_nat := by
    by_contra hgt
    push Not at hgt
    have hemp : Ik k_max = ∅ := Finset.Ioc_eq_empty (by omega)
    have hM0 : M_max = 0 := by
      dsimp only [M_max]; simp [hemp]
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have hpos : 0 < (S.card : ℝ) / (4 * (L + 4)) := div_pos hcard_pos (by linarith)
    linarith
  exact ⟨Uk k_max, hU_geX, hU_leY1, hM_lb⟩

end Papers.arxiv_2310_04544
