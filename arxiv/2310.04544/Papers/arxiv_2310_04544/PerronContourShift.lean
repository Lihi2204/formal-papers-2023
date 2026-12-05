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

public import Papers.arxiv_2310_04544.PerronBound

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Vertical Contour Shift for Short Dirichlet Sums (`\eqref{eq:3.3}`–`\eqref{eq:3.4}`)

Establishes the vertical contour shift `perron_contour_bound` of Section 3 of János Pintz,
*"A remark on density theorems for Riemann's zeta-function"* (`arXiv:2310.04544v1`), deforming
the Perron integral of `∑_{M₁ < n ≤ M₂} n^{-s}` from `Re w = 1 - σ₀ + 1 / L` to
`Re w = α - σ₀` (`\eqref{eq:3.3}`–`\eqref{eq:3.4}` for `α = α_{ℓ - 1}` and `\eqref{eq:3.17}`
for `α = 0`).
-/

open scoped Real Topology Interval
open Complex Filter MeasureTheory Set

namespace Papers.arxiv_2310_04544

/-- Horizontal segment bound on `Im w = ± R_v`, `x ∈ [α - σ₀, 1 - σ₀ + 1 / L]`, using the
Phragmén--Lindelöf strip convexity bound for `riemannZeta`. -/
private lemma perron_horiz_segment_bound {C_conv : ℝ} (hC_conv : 0 < C_conv)
    (hconv : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 2 → 1 ≤ |z.im| →
      ‖riemannZeta z‖ ≤ C_conv * |z.im| ^ (max 0 ((1 - z.re) / 2) + 1 / 4))
    {α σ₀ : ℝ} (hα0 : 0 ≤ α) (hασ : α < σ₀) (hσ1 : σ₀ ≤ 1)
    {N M₁ M₂ : ℕ} (hN1 : 1 ≤ N) (hNM₁ : N ≤ M₁) (hM₁M₂ : M₁ ≤ M₂) (hM₂ : M₂ ≤ 2 * N)
    {T L δ t y0 : ℝ} (hT2 : 2 ≤ T) (hNT : (N : ℝ) ≤ T) (hL2 : 2 ≤ L)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 24) (ht_hi : |t| ≤ T)
    (hy0 : |y0| = 2 * T ^ (1 + δ)) :
    ‖∫ x : ℝ in (α - σ₀)..(1 - σ₀ + 1 / L),
        riemannZeta (((σ₀ : ℂ) + (t : ℂ) * I) + ((x : ℂ) + (y0 : ℂ) * I)) *
          logPerronKernel M₁ M₂ ((x : ℂ) + (y0 : ℂ) * I)‖ ≤
      2 * (192 * C_conv * T ^ (max (-1 / 24 : ℝ) (1 / 4 - σ₀ + 1 / L))) := by
  have hT_pos : 0 < T := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  set R_v : ℝ := 2 * T ^ (1 + δ)
  have hT_le_T1d : T ≤ T ^ (1 + δ) := by
    conv_lhs => rw [← Real.rpow_one T]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hRv_ge_2T : 2 * T ≤ R_v := by dsimp only [R_v]; linarith
  have hRv_pos : 0 < R_v := by linarith
  have hL_inv : 1 / L ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hL2
  have hc_ge_u : α - σ₀ ≤ 1 - σ₀ + 1 / L := by linarith [show 0 < 1 / L by positivity]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := α - σ₀) (b := 1 - σ₀ + 1 / L)
    (C := 192 * C_conv * T ^ (max (-1 / 24 : ℝ) (1 / 4 - σ₀ + 1 / L))) ?_).trans ?_
  · intro x hx
    rw [uIoc_of_le hc_ge_u] at hx
    set s : ℂ := (σ₀ : ℂ) + (t : ℂ) * I
    set w : ℂ := (x : ℂ) + (y0 : ℂ) * I
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      have : y0 = 0 := by
        have := congrArg Complex.im h0
        simp only [w, add_im, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one, zero_add,
          zero_im, ofReal_re] at this
        linarith
      rw [this, abs_zero] at hy0; linarith
    have hw_norm : R_v ≤ ‖w‖ := by
      calc R_v = |y0| := hy0.symm
        _ = |w.im| := by simp [w]
        _ ≤ ‖w‖ := Complex.abs_im_le_norm w
    have hsw_re : (s + w).re = σ₀ + x := by simp [s, w]
    have hsw_im : (s + w).im = t + y0 := by simp [s, w]
    have hsw_re0 : 0 ≤ (s + w).re := by rw [hsw_re]; linarith [hx.1]
    have hsw_re2 : (s + w).re ≤ 2 := by rw [hsw_re]; linarith [hx.2]
    have hsw_im_lo : R_v / 2 ≤ |(s + w).im| := by
      rw [hsw_im]
      have h1 : R_v ≤ |t| + |t + y0| := by
        calc R_v = |y0| := hy0.symm
          _ = |(t + y0) - t| := by ring_nf
          _ ≤ |t + y0| + |t| := abs_sub _ _
          _ = |t| + |t + y0| := add_comm _ _
      linarith
    have hsw_im_hi : |(s + w).im| ≤ 2 * R_v := by
      rw [hsw_im]
      calc |t + y0| ≤ |t| + |y0| := abs_add_le _ _
        _ ≤ R_v / 2 + R_v := by linarith
        _ ≤ 2 * R_v := by linarith
    have hζ_w := hconv (s + w) hsw_re0 hsw_re2 (by linarith)
    have hker_w := norm_logPerronKernel_le hN1 hNM₁ hM₁M₂ hM₂ hw_ne (by simp [w]; linarith [hx.2])
    simp only [w, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero] at hker_w
    set p_exp : ℝ := max 0 ((1 - (s + w).re) / 2) + 1 / 4
    have hp_nn : 0 ≤ p_exp := by dsimp only [p_exp]; positivity
    have hp_le : p_exp ≤ 3 / 4 := by
      dsimp only [p_exp]
      have : max 0 ((1 - (s + w).re) / 2) ≤ 1 / 2 := max_le (by norm_num) (by linarith)
      linarith
    have hTrv : (T ^ (1 + δ)) ^ p_exp / R_v = (1 / 2) * T ^ ((1 + δ) * p_exp - (1 + δ)) := by
      dsimp only [R_v]
      calc (T ^ (1 + δ)) ^ p_exp / (2 * T ^ (1 + δ))
          = (1 / 2) * (T ^ ((1 + δ) * p_exp) * T ^ (-(1 + δ))) := by
            rw [← Real.rpow_mul hT_pos.le, Real.rpow_neg hT_pos.le]; ring
        _ = (1 / 2) * T ^ ((1 + δ) * p_exp - (1 + δ)) := by
            rw [← Real.rpow_add hT_pos, sub_eq_add_neg]
    have hpow_comb : (N : ℝ) ^ x * ((T ^ (1 + δ)) ^ p_exp / R_v) ≤
        T ^ (max (-1 / 24 : ℝ) (1 / 4 - σ₀ + 1 / L)) := by
      rw [hTrv]
      by_cases hx0 : x ≤ 0
      · have hNx : (N : ℝ) ^ x ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hN1) hx0
        have hexp_le : (1 + δ) * p_exp - (1 + δ) ≤ -1 / 24 := by nlinarith
        calc (N : ℝ) ^ x * ((1 / 2) * T ^ ((1 + δ) * p_exp - (1 + δ)))
            ≤ 1 * (1 * T ^ (max (-1 / 24 : ℝ) (1 / 4 - σ₀ + 1 / L))) := by
              refine mul_le_mul hNx (mul_le_mul (by norm_num)
                (Real.rpow_le_rpow_of_exponent_le (by linarith) (hexp_le.trans (le_max_left _ _)))
                (by positivity) zero_le_one) (by positivity) zero_le_one
          _ = _ := by ring
      · push Not at hx0
        have hNx : (N : ℝ) ^ x ≤ T ^ x := Real.rpow_le_rpow hN_pos.le hNT hx0.le
        have hexp_le : x + ((1 + δ) * p_exp - (1 + δ)) ≤
            max (-1 / 24 : ℝ) (1 / 4 - σ₀ + 1 / L) := by
          refine le_trans ?_ (le_max_right _ _)
          dsimp only [p_exp]
          rw [hsw_re]
          by_cases h1 : σ₀ + x ≤ 1
          · rw [max_eq_right (by linarith)]
            have hp_neg : (1 - (σ₀ + x)) / 2 + 1 / 4 - 1 ≤ 0 := by linarith
            have hd_nn : δ * ((1 - (σ₀ + x)) / 2 + 1 / 4 - 1) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hδ0.le hp_neg
            have hlin : (1 + δ) * ((1 - (σ₀ + x)) / 2 + 1 / 4) - (1 + δ) =
                ((1 - (σ₀ + x)) / 2 + 1 / 4 - 1) + δ * ((1 - (σ₀ + x)) / 2 + 1 / 4 - 1) := by
              ring
            have hx_c : x ≤ 1 - σ₀ + 1 / L := hx.2
            have hL_nn : 0 ≤ 1 / L := by positivity
            linarith
          · push Not at h1
            rw [max_eq_left (by linarith)]
            have hx_c : x ≤ 1 - σ₀ + 1 / L := hx.2
            nlinarith
        calc (N : ℝ) ^ x * ((1 / 2) * T ^ ((1 + δ) * p_exp - (1 + δ)))
            ≤ T ^ x * (1 * T ^ ((1 + δ) * p_exp - (1 + δ))) := by
              refine mul_le_mul hNx (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
                (by positivity) (by positivity)
          _ = T ^ (x + ((1 + δ) * p_exp - (1 + δ))) := by
              rw [one_mul, ← Real.rpow_add hT_pos]
          _ ≤ T ^ (max (-1 / 24 : ℝ) (1 / 4 - σ₀ + 1 / L)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
    rw [norm_mul]
    calc ‖riemannZeta (s + w)‖ * ‖logPerronKernel M₁ M₂ w‖
        ≤ (C_conv * |(s + w).im| ^ p_exp) * (48 * (N : ℝ) ^ x / R_v) := by
          refine mul_le_mul hζ_w (hker_w.trans ?_) (norm_nonneg _) (by positivity)
          exact div_le_div_of_nonneg_left (by positivity) hRv_pos hw_norm
      _ ≤ (C_conv * (4 * (T ^ (1 + δ)) ^ p_exp)) * (48 * (N : ℝ) ^ x / R_v) := by
          have him4 : |(s + w).im| ^ p_exp ≤ 4 * (T ^ (1 + δ)) ^ p_exp := by
            calc |(s + w).im| ^ p_exp ≤ (2 * R_v) ^ p_exp :=
                  Real.rpow_le_rpow (by linarith) hsw_im_hi hp_nn
              _ = (4 * T ^ (1 + δ)) ^ p_exp := by dsimp only [R_v]; ring_nf
              _ = (4 : ℝ) ^ p_exp * (T ^ (1 + δ)) ^ p_exp :=
                  Real.mul_rpow (by norm_num) (by positivity)
              _ ≤ 4 * (T ^ (1 + δ)) ^ p_exp := by
                  have h4 : (4 : ℝ) ^ p_exp ≤ (4 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                  rw [Real.rpow_one] at h4
                  exact mul_le_mul_of_nonneg_right h4 (by positivity)
          gcongr
      _ = 192 * C_conv * ((N : ℝ) ^ x * ((T ^ (1 + δ)) ^ p_exp / R_v)) := by ring
      _ ≤ 192 * C_conv * T ^ (max (-1 / 24 : ℝ) (1 / 4 - σ₀ + 1 / L)) := by gcongr
  · have hwidth : |(1 - σ₀ + 1 / L) - (α - σ₀)| ≤ 2 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    rw [mul_comm _ (|(1 - σ₀ + 1 / L) - (α - σ₀)|)]
    exact mul_le_mul_of_nonneg_right hwidth (by positivity)

/-- Left vertical segment bound on `Re w = α - σ₀`, `y ∈ [-R_v, R_v]`, separating the near-pole
region `|t + y| < 1` from the vertical growth region `1 ≤ |t + y| ≤ 3 T^{1 + δ}`. -/
private lemma perron_left_vert_bound {M₀ M₁_bd : ℝ}
    (hM₀ : ∀ z ∈ Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-2 : ℝ) 2, ‖riemannZeta₁ z‖ ≤ M₀)
    (hM1 : M₁_bd = max 1 M₀)
    {α σ₀ : ℝ} (hα0 : 0 ≤ α) (hασ : α < σ₀) (hσ1 : σ₀ ≤ 1)
    {N M₁ M₂ : ℕ} (hN1 : 1 ≤ N) (hNM₁ : N ≤ M₁) (hM₁M₂ : M₁ ≤ M₂) (hM₂ : M₂ ≤ 2 * N)
    {T δ μ_α ε₁ C_μ t : ℝ} (hT2 : 2 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 24)
    (_hμα : 0 ≤ μ_α) (_hε₁ : 0 < ε₁) (hC_μ : 0 < C_μ) (ht_hi : |t| ≤ T)
    (hζ_left : ∀ τ : ℝ, 1 ≤ |τ| → |τ| ≤ 3 * T ^ (1 + δ) →
      ‖riemannZeta ((α : ℂ) + (τ : ℂ) * I)‖ ≤ C_μ * (3 * T ^ (1 + δ)) ^ (μ_α + ε₁)) :
    ‖∫ y : ℝ in (-(2 * T ^ (1 + δ)))..(2 * T ^ (1 + δ)),
        riemannZeta (((σ₀ : ℂ) + (t : ℂ) * I) + (((α - σ₀ : ℝ) : ℂ) + (y : ℂ) * I)) *
          logPerronKernel M₁ M₂ (((α - σ₀ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      192 * C_μ * ((σ₀ - α)⁻¹ + 1 + Real.log T) * (N : ℝ) ^ (α - σ₀) *
        (3 * T ^ (1 + δ)) ^ (μ_α + ε₁) +
      96 * M₁_bd * ((1 - α)⁻¹ * (σ₀ - α)⁻¹) * (N : ℝ) ^ (α - σ₀) := by
  have hT_pos : 0 < T := by linarith
  have hσα_pos : 0 < σ₀ - α := by linarith
  have h1α_pos : 0 < 1 - α := by linarith
  set R_v : ℝ := 2 * T ^ (1 + δ)
  have hT_le_T1d : T ≤ T ^ (1 + δ) := by
    conv_lhs => rw [← Real.rpow_one T]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hRv_pos : 0 < R_v := by dsimp only [R_v]; linarith
  set s : ℂ := (σ₀ : ℂ) + (t : ℂ) * I
  set u_left : ℝ := α - σ₀
  set f : ℂ → ℂ := fun w ↦ riemannZeta (s + w) * logPerronKernel M₁ M₂ w
  obtain ⟨K_ent, hK_diff, hK_eq⟩ :=
    exists_entire_logPerronKernel (by omega : 1 ≤ M₁) (by omega : 1 ≤ M₂)
  have hlogK_line : ∀ y : ℝ, logPerronKernel M₁ M₂ ((u_left : ℂ) + (y : ℂ) * I) =
      K_ent ((u_left : ℂ) + (y : ℂ) * I) := fun y ↦
    hK_eq _ fun h0 ↦ by
      have := congrArg Complex.re h0; simp [u_left] at this; linarith
  have hker_left : ∀ y : ℝ,
      ‖logPerronKernel M₁ M₂ ((u_left : ℂ) + (y : ℂ) * I)‖ ≤
        48 * (N : ℝ) ^ (α - σ₀) / max (σ₀ - α) |y| := by
    intro y
    set w : ℂ := (u_left : ℂ) + (y : ℂ) * I
    have hw_re : w.re = α - σ₀ := by simp [w, u_left]
    have hw_im : w.im = y := by simp [w]
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; rw [hw_re, zero_re] at this; linarith
    have hw_max : max (σ₀ - α) |y| ≤ ‖w‖ := by
      refine max_le ?_ ?_
      · calc σ₀ - α = |w.re| := by rw [hw_re, abs_of_neg (by linarith)]; ring
          _ ≤ ‖w‖ := Complex.abs_re_le_norm w
      · rw [← hw_im]; exact Complex.abs_im_le_norm w
    have hk := norm_logPerronKernel_le hN1 hNM₁ hM₁M₂ hM₂ hw_ne (by rw [hw_re]; linarith)
    rw [hw_re] at hk
    exact hk.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hw_max)
  have hcont_inv_max : Continuous (fun y : ℝ ↦ (max (σ₀ - α) y)⁻¹) :=
    (continuous_const.max continuous_id).inv₀ fun y ↦
      (lt_of_lt_of_le hσα_pos (le_max_left _ _)).ne'
  have hlog_int : ∫ y : ℝ in (-R_v)..R_v, (max (σ₀ - α) |y|)⁻¹ ≤
      4 * ((σ₀ - α)⁻¹ + 1 + Real.log T) := by
    have heven : ∫ y : ℝ in (-R_v)..R_v, (max (σ₀ - α) |y|)⁻¹ =
        2 * ∫ y : ℝ in (0 : ℝ)..R_v, (max (σ₀ - α) y)⁻¹ := by
      have hcont_abs : Continuous (fun y : ℝ ↦ (max (σ₀ - α) |y|)⁻¹) :=
        hcont_inv_max.comp continuous_abs
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hcont_abs.intervalIntegrable (μ := volume) (-R_v) 0)
        (hcont_abs.intervalIntegrable (μ := volume) 0 R_v)
      have hneg : ∫ y : ℝ in (-R_v)..0, (max (σ₀ - α) |y|)⁻¹ =
          ∫ y : ℝ in (0 : ℝ)..R_v, (max (σ₀ - α) y)⁻¹ := by
        have hcomp := intervalIntegral.integral_comp_neg (a := 0) (b := R_v)
          (f := fun y : ℝ ↦ (max (σ₀ - α) |y|)⁻¹)
        simp only [neg_zero, abs_neg] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [Set.uIcc_of_le hRv_pos.le] at hy
        rw [abs_of_nonneg hy.1]
      have hpos : ∫ y : ℝ in (0 : ℝ)..R_v, (max (σ₀ - α) |y|)⁻¹ =
          ∫ y : ℝ in (0 : ℝ)..R_v, (max (σ₀ - α) y)⁻¹ := by
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [Set.uIcc_of_le hRv_pos.le] at hy
        rw [abs_of_nonneg hy.1]
      linarith
    rw [heven]
    have h1_le_Rv : 1 ≤ R_v := by dsimp only [R_v]; linarith
    have hsplit01 : ∫ y : ℝ in (0 : ℝ)..R_v, (max (σ₀ - α) y)⁻¹ =
        (∫ y : ℝ in (0 : ℝ)..1, (max (σ₀ - α) y)⁻¹) +
        ∫ y : ℝ in (1 : ℝ)..R_v, (max (σ₀ - α) y)⁻¹ :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_inv_max.intervalIntegrable 0 1)
        (hcont_inv_max.intervalIntegrable 1 R_v)).symm
    have hi01 : ∫ y : ℝ in (0 : ℝ)..1, (max (σ₀ - α) y)⁻¹ ≤ (σ₀ - α)⁻¹ := by
      refine (intervalIntegral.integral_mono_on (g := fun _ : ℝ ↦ (σ₀ - α)⁻¹) zero_le_one
        (hcont_inv_max.intervalIntegrable 0 1)
        intervalIntegrable_const fun y _ ↦ ?_).trans_eq ?_
      · exact inv_anti₀ hσα_pos (le_max_left _ _)
      · simp
    have hi1R : ∫ y : ℝ in (1 : ℝ)..R_v, (max (σ₀ - α) y)⁻¹ ≤ Real.log R_v := by
      have hcont_inv_id : ContinuousOn (fun y : ℝ ↦ y⁻¹) (uIcc 1 R_v) := fun y hy ↦ by
        rw [uIcc_of_le h1_le_Rv, mem_Icc] at hy
        exact (continuousAt_inv₀ (by linarith)).continuousWithinAt
      refine (intervalIntegral.integral_mono_on h1_le_Rv
        (hcont_inv_max.intervalIntegrable 1 R_v)
        hcont_inv_id.intervalIntegrable fun y hy ↦ ?_).trans_eq ?_
      · exact inv_anti₀ (by linarith [hy.1]) (le_max_right _ _)
      · rw [integral_inv_of_pos zero_lt_one hRv_pos, div_one]
    have hlogRv : Real.log R_v ≤ 2 * (1 + Real.log T) := by
      dsimp only [R_v]
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hT_pos]
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
      have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
      nlinarith
    calc 2 * ∫ y : ℝ in (0 : ℝ)..R_v, (max (σ₀ - α) y)⁻¹
        = 2 * ((∫ y : ℝ in (0 : ℝ)..1, (max (σ₀ - α) y)⁻¹) +
            ∫ y : ℝ in (1 : ℝ)..R_v, (max (σ₀ - α) y)⁻¹) := by rw [hsplit01]
      _ ≤ 2 * ((σ₀ - α)⁻¹ + 2 * (1 + Real.log T)) := by gcongr; linarith
      _ ≤ 4 * ((σ₀ - α)⁻¹ + 1 + Real.log T) := by
          have : 0 ≤ (σ₀ - α)⁻¹ := inv_nonneg.mpr hσα_pos.le
          linarith
  set S_near : Set ℝ := {y : ℝ | |t + y| < 1}
  have hS_meas : MeasurableSet S_near := measurableSet_lt (by fun_prop) measurable_const
  have hf_left_cont : Continuous (fun y : ℝ ↦ f ((u_left : ℂ) + (y : ℂ) * I)) := by
    have heq : (fun y : ℝ ↦ f ((u_left : ℂ) + (y : ℂ) * I)) =
        fun y : ℝ ↦ riemannZeta (s + ((u_left : ℂ) + (y : ℂ) * I)) *
          K_ent ((u_left : ℂ) + (y : ℂ) * I) := by
      ext y; dsimp only [f]; rw [hlogK_line y]
    rw [heq]
    refine Continuous.mul ?_ (hK_diff.continuous.comp (by fun_prop))
    refine differentiableOn_riemannZeta.continuousOn.comp_continuous (by fun_prop) fun y h1 ↦ ?_
    have := congrArg Complex.re h1
    simp [s, u_left] at this
    linarith
  have hf_left_int : IntegrableOn (fun y : ℝ ↦ f ((u_left : ℂ) + (y : ℂ) * I))
      (Set.Ioc (-R_v) R_v) volume :=
    hf_left_cont.integrableOn_Ioc
  change ‖∫ y : ℝ in (-R_v)..R_v, f ((u_left : ℂ) + (y : ℂ) * I)‖ ≤ _
  rw [intervalIntegral.integral_of_le (by linarith),
    ← Set.inter_union_compl (Set.Ioc (-R_v) R_v) S_near,
    MeasureTheory.setIntegral_union
      (Set.disjoint_left.mpr fun y hy1 hy2 ↦
        absurd ((Set.mem_inter_iff _ _ _).mp hy1).2 ((Set.mem_inter_iff _ _ _).mp hy2).2)
      (measurableSet_Ioc.inter hS_meas.compl)
      (hf_left_int.mono_set Set.inter_subset_left)
      (hf_left_int.mono_set Set.inter_subset_left)]
  have hM1_ge1 : 1 ≤ M₁_bd := by rw [hM1]; exact le_max_left _ _
  have hnear_bd :
      ‖∫ y : ℝ in Set.Ioc (-R_v) R_v ∩ S_near,
        f ((u_left : ℂ) + (y : ℂ) * I)‖ ≤
        96 * M₁_bd * ((1 - α)⁻¹ * (σ₀ - α)⁻¹) * (N : ℝ) ^ (α - σ₀) := by
    have hsub : Set.Ioc (-R_v) R_v ∩ S_near ⊆ Set.Ioo (-t - 1) (-t + 1) := by
      intro y hy
      have hlt : |t + y| < 1 := hy.2
      have hlt' := abs_lt.mp hlt
      exact ⟨by linarith, by linarith⟩
    refine (norm_integral_le_integral_norm _).trans ?_
    have hconst_bd : ∀ y ∈ Set.Ioc (-R_v) R_v ∩ S_near,
        ‖f ((u_left : ℂ) + (y : ℂ) * I)‖ ≤
          48 * M₁_bd * ((1 - α)⁻¹ * (σ₀ - α)⁻¹) * (N : ℝ) ^ (α - σ₀) := by
      intro y hy
      set z : ℂ := s + ((u_left : ℂ) + (y : ℂ) * I)
      have hz_re : z.re = α := by simp [z, s, u_left]
      have hz_im : z.im = t + y := by simp [z, s]
      have hz_ne1 : z ≠ 1 := fun h1 ↦ by
        have := congrArg Complex.re h1; rw [hz_re, one_re] at this; linarith
      have hnear_lt : |t + y| < 1 := hy.2
      have hz_mem : z ∈ Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-2 : ℝ) 2 := by
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        change z.im ∈ Set.Icc (-2 : ℝ) 2
        have := abs_le.mp (le_of_lt hnear_lt)
        rw [hz_im]
        constructor <;> linarith
      have hz1_eq : riemannZeta z = riemannZeta₁ z / (z - 1) := by
        rw [riemannZeta_eq_inv_sub_mul hz_ne1]; ring
      have hz1_norm : 1 - α ≤ ‖z - 1‖ := by
        calc 1 - α = |(z - 1).re| := by
              simp only [sub_re, hz_re, one_re, abs_of_neg (by linarith : α - 1 < 0)]; ring
          _ ≤ ‖z - 1‖ := Complex.abs_re_le_norm (z - 1)
      have hζz : ‖riemannZeta z‖ ≤ M₁_bd * (1 - α)⁻¹ := by
        rw [hz1_eq, norm_div]
        calc ‖riemannZeta₁ z‖ / ‖z - 1‖ ≤ M₀ / (1 - α) :=
              div_le_div₀ ((norm_nonneg _).trans (hM₀ z hz_mem)) (hM₀ z hz_mem) h1α_pos hz1_norm
          _ ≤ M₁_bd / (1 - α) :=
              div_le_div_of_nonneg_right (by rw [hM1]; exact le_max_right _ _) h1α_pos.le
          _ = M₁_bd * (1 - α)⁻¹ := div_eq_mul_inv _ _
      have hk_y : ‖logPerronKernel M₁ M₂ ((u_left : ℂ) + (y : ℂ) * I)‖ ≤
          48 * (N : ℝ) ^ (α - σ₀) * (σ₀ - α)⁻¹ := by
        refine (hker_left y).trans ?_
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hσα_pos (le_max_left _ _)) (by positivity)
      dsimp only [f]
      rw [norm_mul]
      calc ‖riemannZeta z‖ * ‖logPerronKernel M₁ M₂ ((u_left : ℂ) + (y : ℂ) * I)‖
          ≤ (M₁_bd * (1 - α)⁻¹) * (48 * (N : ℝ) ^ (α - σ₀) * (σ₀ - α)⁻¹) :=
            mul_le_mul hζz hk_y (norm_nonneg _) (by positivity)
        _ = 48 * M₁_bd * ((1 - α)⁻¹ * (σ₀ - α)⁻¹) * (N : ℝ) ^ (α - σ₀) := by ring
    refine (setIntegral_mono_on (hf_left_int.mono_set Set.inter_subset_left).norm
      (integrableOn_const (hs := (measure_Ioo_lt_top.trans_le' (measure_mono hsub)).ne))
      (measurableSet_Ioc.inter hS_meas) hconst_bd).trans ?_
    rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
    have hvol_le : (volume (Set.Ioc (-R_v) R_v ∩ S_near)).toReal ≤ 2 := by
      calc (volume (Set.Ioc (-R_v) R_v ∩ S_near)).toReal
          ≤ (volume (Set.Ioo (-t - 1) (-t + 1))).toReal :=
            ENNReal.toReal_mono measure_Ioo_lt_top.ne (measure_mono hsub)
        _ = 2 := by
            rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
    calc 48 * M₁_bd * ((1 - α)⁻¹ * (σ₀ - α)⁻¹) * (N : ℝ) ^ (α - σ₀) *
          (volume (Set.Ioc (-R_v) R_v ∩ S_near)).toReal
        ≤ 48 * M₁_bd * ((1 - α)⁻¹ * (σ₀ - α)⁻¹) * (N : ℝ) ^ (α - σ₀) * 2 := by gcongr
      _ = 96 * M₁_bd * ((1 - α)⁻¹ * (σ₀ - α)⁻¹) * (N : ℝ) ^ (α - σ₀) := by ring
  have hfar_bd :
      ‖∫ y : ℝ in Set.Ioc (-R_v) R_v ∩ S_nearᶜ,
        f ((u_left : ℂ) + (y : ℂ) * I)‖ ≤
        192 * C_μ * ((σ₀ - α)⁻¹ + 1 + Real.log T) * (N : ℝ) ^ (α - σ₀) *
          (3 * T ^ (1 + δ)) ^ (μ_α + ε₁) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom_far : ∀ y ∈ Set.Ioc (-R_v) R_v ∩ S_nearᶜ,
        ‖f ((u_left : ℂ) + (y : ℂ) * I)‖ ≤
          (48 * C_μ * (N : ℝ) ^ (α - σ₀) * (3 * T ^ (1 + δ)) ^ (μ_α + ε₁)) *
            (max (σ₀ - α) |y|)⁻¹ := by
      intro y hy
      have hy_far : 1 ≤ |t + y| := by
        have : ¬ |t + y| < 1 := hy.2
        linarith
      have hy_range : |t + y| ≤ 3 * T ^ (1 + δ) := by
        have hy_ioc := hy.1
        have hy_abs : |y| ≤ R_v := abs_le.mpr ⟨hy_ioc.1.le, hy_ioc.2⟩
        calc |t + y| ≤ |t| + |y| := abs_add_le _ _
          _ ≤ T + 2 * T ^ (1 + δ) := by dsimp only [R_v] at hy_abs; linarith
          _ ≤ 3 * T ^ (1 + δ) := by linarith
      have hsw_eq : s + ((u_left : ℂ) + (y : ℂ) * I) = (α : ℂ) + ((t + y : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [s, u_left]
      have hζ_far : ‖riemannZeta (s + ((u_left : ℂ) + (y : ℂ) * I))‖ ≤
          C_μ * (3 * T ^ (1 + δ)) ^ (μ_α + ε₁) := by
        rw [hsw_eq]; exact hζ_left (t + y) hy_far hy_range
      have hk_far := hker_left y
      rw [div_eq_mul_inv] at hk_far
      dsimp only [f]
      rw [norm_mul]
      calc ‖riemannZeta (s + ((u_left : ℂ) + (y : ℂ) * I))‖ *
            ‖logPerronKernel M₁ M₂ ((u_left : ℂ) + (y : ℂ) * I)‖
          ≤ (C_μ * (3 * T ^ (1 + δ)) ^ (μ_α + ε₁)) *
              (48 * (N : ℝ) ^ (α - σ₀) * (max (σ₀ - α) |y|)⁻¹) :=
            mul_le_mul hζ_far hk_far (norm_nonneg _) (by positivity)
        _ = (48 * C_μ * (N : ℝ) ^ (α - σ₀) * (3 * T ^ (1 + δ)) ^ (μ_α + ε₁)) *
              (max (σ₀ - α) |y|)⁻¹ := by ring
    have hint_max_inv : IntegrableOn (fun y : ℝ ↦ (max (σ₀ - α) |y|)⁻¹)
        (Set.Ioc (-R_v) R_v) volume :=
      (hcont_inv_max.comp continuous_abs).integrableOn_Ioc
    calc ∫ y in Set.Ioc (-R_v) R_v ∩ S_nearᶜ, ‖f ((u_left : ℂ) + (y : ℂ) * I)‖
        ≤ ∫ y in Set.Ioc (-R_v) R_v ∩ S_nearᶜ,
            (48 * C_μ * (N : ℝ) ^ (α - σ₀) * (3 * T ^ (1 + δ)) ^ (μ_α + ε₁)) *
              (max (σ₀ - α) |y|)⁻¹ :=
          setIntegral_mono_on (hf_left_int.mono_set Set.inter_subset_left).norm
            ((hint_max_inv.mono_set Set.inter_subset_left).const_mul _)
            (measurableSet_Ioc.inter hS_meas.compl) hdom_far
      _ ≤ ∫ y in Set.Ioc (-R_v) R_v,
            (48 * C_μ * (N : ℝ) ^ (α - σ₀) * (3 * T ^ (1 + δ)) ^ (μ_α + ε₁)) *
              (max (σ₀ - α) |y|)⁻¹ :=
          setIntegral_mono_set (hint_max_inv.const_mul _)
            (Eventually.of_forall fun _ ↦ by positivity)
            Set.inter_subset_left.eventuallySubset
      _ = (48 * C_μ * (N : ℝ) ^ (α - σ₀) * (3 * T ^ (1 + δ)) ^ (μ_α + ε₁)) *
            ∫ y : ℝ in (-R_v)..R_v, (max (σ₀ - α) |y|)⁻¹ := by
          rw [integral_const_mul, intervalIntegral.integral_of_le (by linarith)]
      _ ≤ (48 * C_μ * (N : ℝ) ^ (α - σ₀) * (3 * T ^ (1 + δ)) ^ (μ_α + ε₁)) *
            (4 * ((σ₀ - α)⁻¹ + 1 + Real.log T)) := by gcongr
      _ = 192 * C_μ * ((σ₀ - α)⁻¹ + 1 + Real.log T) * (N : ℝ) ^ (α - σ₀) *
            (3 * T ^ (1 + δ)) ^ (μ_α + ε₁) := by ring
  rw [add_comm]
  exact (norm_add_le _ _).trans (add_le_add hfar_bd hnear_bd)

/-- Helper combining the five contour-shift error terms under
`C_tot = 800 * max 1 (max C_conv M₁_bd)`. -/
private lemma perron_combine_bounds {C_conv M₁_bd L A₁ A₂ A₃ A₄ A₅ I_rect I_tail : ℝ}
    (hL2 : 2 ≤ L) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA₃ : 0 ≤ A₃) (hA₄ : 0 ≤ A₄) (hA₅ : 0 ≤ A₅)
    (hrect : I_rect ≤ 2 * Real.pi * (48 * A₁) + (192 * A₃ + 96 * M₁_bd * A₄) +
      4 * (192 * C_conv * A₅))
    (htail : I_tail ≤ 108 * (1 + L) * A₂) :
    I_rect + I_tail ≤
      (800 * max 1 (max C_conv M₁_bd)) * ((1 + L) * A₁ + (1 + L) * A₂ + A₃ + A₄ + A₅) := by
  set M : ℝ := max 1 (max C_conv M₁_bd)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMc : C_conv ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMm : M₁_bd ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hpi : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
  have h1 : 2 * Real.pi * (48 * A₁) ≤ 800 * M * ((1 + L) * A₁) := by
    have hc : 2 * Real.pi * 48 ≤ 800 * M := by nlinarith
    have hL1 : A₁ ≤ (1 + L) * A₁ := le_mul_of_one_le_left hA₁ (by linarith)
    nlinarith
  have h2 : 108 * (1 + L) * A₂ ≤ 800 * M * ((1 + L) * A₂) := by
    have : 0 ≤ (1 + L) * A₂ := by positivity
    nlinarith
  have h3 : 192 * A₃ ≤ 800 * M * A₃ := by nlinarith
  have h4 : 96 * M₁_bd * A₄ ≤ 800 * M * A₄ := by nlinarith
  have h5 : 4 * (192 * C_conv * A₅) ≤ 800 * M * A₅ := by nlinarith
  linarith

/-- Vertical contour shift for `∑_{M₁ < n ≤ M₂} n ^ (-s)` from `Re w = 1 - σ₀ + 1 / L` to
`Re w = α - σ₀` (`\eqref{eq:3.3}`–`\eqref{eq:3.4}` and `\eqref{eq:3.17}`). -/
public theorem perron_contour_bound :
    ∃ C_perron : ℝ, 0 < C_perron ∧ ∀ {α σ₀ : ℝ}, 0 ≤ α → α < σ₀ → σ₀ ≤ 1 →
      ∀ {N M₁ M₂ : ℕ}, 1 ≤ N → N ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * N →
      ∀ {T L δ μ_α ε₁ C_μ : ℝ}, 2 ≤ T → (N : ℝ) ≤ T → 2 ≤ L →
        0 < δ → δ ≤ 1 / 24 → 0 ≤ μ_α → 0 < ε₁ → 0 < C_μ →
        ∀ {t : ℝ}, 1 ≤ |t| → |t| ≤ T →
        (∀ τ : ℝ, 1 ≤ |τ| → |τ| ≤ 3 * T ^ (1 + δ) →
          ‖riemannZeta ((α : ℂ) + (τ : ℂ) * I)‖ ≤ C_μ * (3 * T ^ (1 + δ)) ^ (μ_α + ε₁)) →
        ‖∑ n ∈ Finset.Ioc M₁ M₂, (n : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * I))‖ ≤
          C_perron *
            ((1 + L) * (N : ℝ) ^ (1 - σ₀) / |t| +
             (1 + L) * (N : ℝ) ^ (1 - σ₀ + 1 / L) * T ^ (-δ) +
             C_μ * ((σ₀ - α)⁻¹ + 1 + Real.log T) * (N : ℝ) ^ (α - σ₀) *
               (3 * T ^ (1 + δ)) ^ (μ_α + ε₁) +
             ((1 - α)⁻¹ * (σ₀ - α)⁻¹) * (N : ℝ) ^ (α - σ₀) +
             T ^ (max (-1 / 24 : ℝ) (1 / 4 - σ₀ + 1 / L))) := by
  obtain ⟨C_conv, hC_conv, hconv⟩ := exists_norm_riemannZeta_convexity_strip
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-2 : ℝ) 2) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn
    differentiable_riemannZeta₁.continuous.continuousOn
  set M₁_bd : ℝ := max 1 M₀
  set C_tot : ℝ := 800 * max 1 (max C_conv M₁_bd)
  refine ⟨C_tot, by positivity,
    fun {α σ₀} hα0 hασ hσ1 {N M₁ M₂} hN1 hNM₁ hM₁M₂ hM₂
      {T L δ μ_α ε₁ C_μ} hT2 hNT hL2 hδ0 hδ1 hμα hε₁ hC_μ {t} ht_lo ht_hi hζ_left ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have ht_pos : 0 < |t| := by linarith
  set s : ℂ := (σ₀ : ℂ) + (t : ℂ) * I
  have hs_re : s.re = σ₀ := by simp [s]
  have hs_im : s.im = t := by simp [s]
  set c : ℝ := 1 - σ₀ + 1 / L
  have hc0 : 0 < c := by dsimp only [c]; positivity
  have hc2 : c ≤ 2 := by
    dsimp only [c]
    have : 1 / L ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hL2
    linarith
  have hcs : 1 < s.re + c := by
    rw [hs_re]; dsimp only [c]; linarith [show 0 < 1 / L by positivity]
  set u_left : ℝ := α - σ₀
  have hu_neg : u_left < 0 := by dsimp only [u_left]; linarith
  set R_v : ℝ := 2 * T ^ (1 + δ)
  have hT_le_T1d : T ≤ T ^ (1 + δ) := by
    conv_lhs => rw [← Real.rpow_one T]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hRv_ge_2T : 2 * T ≤ R_v := by dsimp only [R_v]; linarith
  have hRv_pos : 0 < R_v := by linarith
  set f : ℂ → ℂ := fun w ↦ riemannZeta (s + w) * logPerronKernel M₁ M₂ w
  obtain ⟨K_ent, hK_diff, hK_eq⟩ :=
    exists_entire_logPerronKernel (by omega : 1 ≤ M₁) (by omega : 1 ≤ M₂)
  set f_ent : ℂ → ℂ := fun w ↦ riemannZeta (s + w) * K_ent w
  have hf_eq_ent : ∀ w : ℂ, w ≠ 0 → f w = f_ent w := fun w hw ↦ by
    dsimp only [f, f_ent]; rw [hK_eq w hw]
  have hperron := sum_Ioc_cpow_neg_eq_log_perron (by omega : 1 ≤ M₁) hM₁M₂ s hc0 hcs
  have htail_dom : ∀ y : ℝ, R_v ≤ |y| →
      ‖f ((c : ℂ) + (y : ℂ) * I)‖ ≤
        (1 + L) * (108 * (N : ℝ) ^ (c + 1)) * (|y| ^ (-2 : ℝ)) := by
    intro y hy
    have hy_pos : 0 < |y| := by linarith
    have hy_ne : y ≠ 0 := abs_pos.mp hy_pos
    have hre_sw : (s + ((c : ℂ) + (y : ℂ) * I)).re = 1 + 1 / L := by
      simp [s, c]; ring
    have hζ_c := RiemannZeta.norm_riemannZeta_le_one_add_inv
      (s := s + ((c : ℂ) + (y : ℂ) * I))
      (by rw [hre_sw]; linarith [show 0 < 1 / L by positivity])
    rw [hre_sw, add_sub_cancel_left, one_div_one_div] at hζ_c
    have hker_c := norm_logPerronKernel_tail_le hN1 hNM₁ hM₁M₂ hM₂
      (w := (c : ℂ) + (y : ℂ) * I)
      (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero]; exact hc0.le)
      (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero]; exact hc2)
      (by simp [hy_ne])
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add] at hker_c
    have hrpow_y : 1 / y ^ 2 = |y| ^ (-2 : ℝ) := by
      have hy_sq : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
      rw [one_div, hy_sq, ← Real.rpow_natCast |y| 2, ← Real.rpow_neg (abs_nonneg y)]
      norm_num
    dsimp only [f]
    rw [norm_mul]
    calc ‖riemannZeta (s + ((c : ℂ) + (y : ℂ) * I))‖ *
          ‖logPerronKernel M₁ M₂ ((c : ℂ) + (y : ℂ) * I)‖
        ≤ (1 + L) * (108 * (N : ℝ) ^ (c + 1) / y ^ 2) :=
          mul_le_mul hζ_c hker_c (norm_nonneg _) (by positivity)
      _ = (1 + L) * (108 * (N : ℝ) ^ (c + 1)) * (1 / y ^ 2) := by ring
      _ = (1 + L) * (108 * (N : ℝ) ^ (c + 1)) * (|y| ^ (-2 : ℝ)) := by rw [hrpow_y]
  have hf_vert_cont : Continuous (fun y : ℝ ↦ f ((c : ℂ) + (y : ℂ) * I)) := by
    have heq : (fun y : ℝ ↦ f ((c : ℂ) + (y : ℂ) * I)) =
        fun y : ℝ ↦ f_ent ((c : ℂ) + (y : ℂ) * I) := by
      ext y; exact hf_eq_ent _ fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith
    rw [heq]
    refine Continuous.mul ?_ (hK_diff.continuous.comp (by fun_prop))
    refine differentiableOn_riemannZeta.continuousOn.comp_continuous (by fun_prop) fun y h1 ↦ ?_
    have := congrArg Complex.re h1
    simp [s, c] at this
    have hL_inv : 0 < L⁻¹ := inv_pos.mpr (by linarith)
    linarith
  have hint_pos_tail : IntegrableOn (fun y : ℝ ↦ y ^ (-2 : ℝ)) (Set.Ioi R_v) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hRv_pos
  have hpre_neg : Neg.neg ⁻¹' Set.Ioi R_v = Set.Iio (-R_v) := by
    ext y; simp [lt_neg]
  have hint_neg_tail : IntegrableOn (fun y : ℝ ↦ |y| ^ (-2 : ℝ)) (Set.Iio (-R_v)) volume := by
    have hcomp_neg : IntegrableOn (fun y : ℝ ↦ (-y) ^ (-2 : ℝ)) (Set.Iio (-R_v)) volume := by
      rw [← hpre_neg]
      exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        measurableEmbedding_neg).mpr hint_pos_tail
    have hcongr : EqOn (fun y : ℝ ↦ |y| ^ (-2 : ℝ)) (fun y : ℝ ↦ (-y) ^ (-2 : ℝ))
        (Set.Iio (-R_v)) := fun y hy ↦ by
      dsimp only
      rw [abs_of_neg (by linarith [Set.mem_Iio.mp hy])]
    exact hcomp_neg.congr_fun hcongr.symm measurableSet_Iio
  have hcompl_eq : (Set.Icc (-R_v) R_v)ᶜ = Set.Iio (-R_v) ∪ Set.Ioi R_v := by
    ext y; simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, Set.mem_union,
      Set.mem_Iio, Set.mem_Ioi]
  have hf_compl_int : IntegrableOn (fun y : ℝ ↦ f ((c : ℂ) + (y : ℂ) * I))
      (Set.Icc (-R_v) R_v)ᶜ volume := by
    rw [hcompl_eq]
    refine IntegrableOn.union ?_ ?_
    · refine (hint_neg_tail.const_mul
        ((1 + L) * (108 * (N : ℝ) ^ (c + 1)))).mono' hf_vert_cont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
      have hy_neg : y < 0 := lt_trans (Set.mem_Iio.mp hy) (by linarith)
      exact htail_dom y (by rw [abs_of_neg hy_neg]; linarith [Set.mem_Iio.mp hy])
    · refine (hint_pos_tail.const_mul ((1 + L) * (108 * (N : ℝ) ^ (c + 1)))).mono'
        hf_vert_cont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy_pos : 0 < y := lt_trans hRv_pos (Set.mem_Ioi.mp hy)
      have hbd := htail_dom y (by rw [abs_of_pos hy_pos]; exact (Set.mem_Ioi.mp hy).le)
      simpa [abs_of_pos hy_pos] using hbd
  have hf_all_int : Integrable (fun y : ℝ ↦ f ((c : ℂ) + (y : ℂ) * I)) volume := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-R_v) R_v)]
    exact (hf_vert_cont.continuousOn.integrableOn_Icc).union hf_compl_int
  have hsplit_all : ∫ y : ℝ, f ((c : ℂ) + (y : ℂ) * I) =
      (∫ y : ℝ in (-R_v)..R_v, f ((c : ℂ) + (y : ℂ) * I)) +
      ∫ y : ℝ in (Set.Icc (-R_v) R_v)ᶜ, f ((c : ℂ) + (y : ℂ) * I) := by
    rw [← MeasureTheory.integral_add_compl measurableSet_Icc hf_all_int,
      intervalIntegral.integral_of_le (by linarith), setIntegral_congr_set Ioc_ae_eq_Icc]
  have htail_norm :
      ‖∫ y : ℝ in (Set.Icc (-R_v) R_v)ᶜ, f ((c : ℂ) + (y : ℂ) * I)‖ ≤
        108 * (1 + L) * (N : ℝ) ^ (1 - σ₀ + 1 / L) * T ^ (-δ) := by
    have hdisj : Disjoint (Set.Iio (-R_v)) (Set.Ioi R_v) := by
      rw [Set.disjoint_left]; intro y hy1 hy2; linarith [Set.mem_Iio.mp hy1, Set.mem_Ioi.mp hy2]
    have hf_union_int : IntegrableOn (fun y : ℝ ↦ f ((c : ℂ) + (y : ℂ) * I))
        (Set.Iio (-R_v) ∪ Set.Ioi R_v) volume := by
      rw [← hcompl_eq]; exact hf_compl_int
    rw [hcompl_eq,
      MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        (hf_union_int.mono_set Set.subset_union_left)
        (hf_union_int.mono_set Set.subset_union_right)]
    have hpos_val : ‖∫ y : ℝ in Set.Ioi R_v, f ((c : ℂ) + (y : ℂ) * I)‖ ≤
        (1 + L) * (108 * (N : ℝ) ^ (c + 1)) * (1 / R_v) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (setIntegral_mono_on
        (hf_union_int.mono_set Set.subset_union_right).norm
        (hint_pos_tail.const_mul ((1 + L) * (108 * (N : ℝ) ^ (c + 1))))
        measurableSet_Ioi fun y hy ↦ ?_).trans_eq ?_
      · have hy_pos : 0 < y := lt_trans hRv_pos hy
        simpa [abs_of_pos hy_pos] using htail_dom y (by rw [abs_of_pos hy_pos]; exact hy.le)
      · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hRv_pos]
        congr 1
        have hexp : (-2 : ℝ) + 1 = -1 := by norm_num
        rw [hexp, Real.rpow_neg_one]; ring
    have hneg_val : ‖∫ y : ℝ in Set.Iio (-R_v), f ((c : ℂ) + (y : ℂ) * I)‖ ≤
        (1 + L) * (108 * (N : ℝ) ^ (c + 1)) * (1 / R_v) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (setIntegral_mono_on
        (hf_union_int.mono_set Set.subset_union_left).norm
        (hint_neg_tail.const_mul ((1 + L) * (108 * (N : ℝ) ^ (c + 1))))
        measurableSet_Iio fun y hy ↦ ?_).trans_eq ?_
      · have hy_neg : y < 0 := lt_trans (Set.mem_Iio.mp hy) (by linarith)
        exact htail_dom y (by rw [abs_of_neg hy_neg]; linarith [Set.mem_Iio.mp hy])
      · rw [integral_const_mul]
        congr 1
        have hcongr : EqOn (fun y : ℝ ↦ |y| ^ (-2 : ℝ)) (fun y : ℝ ↦ (-y) ^ (-2 : ℝ))
            (Set.Iio (-R_v)) := fun y hy ↦ by
          dsimp only
          rw [abs_of_neg (by linarith [Set.mem_Iio.mp hy])]
        rw [setIntegral_congr_fun measurableSet_Iio hcongr, ← hpre_neg,
          (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
            measurableEmbedding_neg (fun y : ℝ ↦ y ^ (-2 : ℝ)) (Set.Ioi R_v),
          integral_Ioi_rpow_of_lt (by norm_num) hRv_pos]
        have hexp : (-2 : ℝ) + 1 = -1 := by norm_num
        rw [hexp, Real.rpow_neg_one]; ring
    have hN_pow : (N : ℝ) ^ (c + 1) * (1 / R_v) ≤
        (1 / 2) * (N : ℝ) ^ (1 - σ₀ + 1 / L) * T ^ (-δ) := by
      have hN_split : (N : ℝ) ^ (c + 1) = (N : ℝ) ^ (1 - σ₀ + 1 / L) * (N : ℝ) ^ (1 : ℝ) := by
        dsimp only [c]; rw [← Real.rpow_add hN_pos]
      have hRv_inv : 1 / R_v = (1 / 2) * (T ^ (1 + δ))⁻¹ := by
        dsimp only [R_v]; field_simp
      have hNT_rpow : (N : ℝ) * (T ^ (1 + δ))⁻¹ ≤ T ^ (-δ) := by
        have hT1d_inv : (T ^ (1 + δ))⁻¹ = T ^ (-(1 + δ)) := (Real.rpow_neg hT_pos.le _).symm
        rw [hT1d_inv]
        calc (N : ℝ) * T ^ (-(1 + δ)) ≤ T * T ^ (-(1 + δ)) := by gcongr
          _ = T ^ (1 : ℝ) * T ^ (-(1 + δ)) := by rw [Real.rpow_one]
          _ = T ^ (1 + -(1 + δ)) := (Real.rpow_add hT_pos _ _).symm
          _ = T ^ (-δ) := by congr 1; ring
      rw [hN_split, Real.rpow_one, hRv_inv]
      have hnonneg : 0 ≤ (N : ℝ) ^ (1 - σ₀ + 1 / L) := Real.rpow_nonneg hN_pos.le _
      calc (N : ℝ) ^ (1 - σ₀ + 1 / L) * (N : ℝ) * ((1 / 2) * (T ^ (1 + δ))⁻¹)
          = (1 / 2) * (N : ℝ) ^ (1 - σ₀ + 1 / L) * ((N : ℝ) * (T ^ (1 + δ))⁻¹) := by ring
        _ ≤ (1 / 2) * (N : ℝ) ^ (1 - σ₀ + 1 / L) * T ^ (-δ) := by gcongr
    calc ‖(∫ y : ℝ in Set.Iio (-R_v), f ((c : ℂ) + (y : ℂ) * I)) +
            ∫ y : ℝ in Set.Ioi R_v, f ((c : ℂ) + (y : ℂ) * I)‖
        ≤ ‖∫ y : ℝ in Set.Iio (-R_v), f ((c : ℂ) + (y : ℂ) * I)‖ +
            ‖∫ y : ℝ in Set.Ioi R_v, f ((c : ℂ) + (y : ℂ) * I)‖ := norm_add_le _ _
      _ ≤ (1 + L) * (108 * (N : ℝ) ^ (c + 1)) * (1 / R_v) +
            (1 + L) * (108 * (N : ℝ) ^ (c + 1)) * (1 / R_v) := add_le_add hneg_val hpos_val
      _ = 216 * (1 + L) * ((N : ℝ) ^ (c + 1) * (1 / R_v)) := by ring
      _ ≤ 216 * (1 + L) * ((1 / 2) * (N : ℝ) ^ (1 - σ₀ + 1 / L) * T ^ (-δ)) := by gcongr
      _ = 108 * (1 + L) * (N : ℝ) ^ (1 - σ₀ + 1 / L) * T ^ (-δ) := by ring
  let z₀ : ℂ := (u_left : ℂ) + ((-R_v : ℝ) : ℂ) * I
  let w₀ : ℂ := (c : ℂ) + (R_v : ℂ) * I
  let p₀ : ℂ := 1 - s
  have hz₀_re : z₀.re = u_left := by dsimp only [z₀]; simp
  have hz₀_im : z₀.im = -R_v := by dsimp only [z₀]; simp
  have hw₀_re : w₀.re = c := by dsimp only [w₀]; simp
  have hw₀_im : w₀.im = R_v := by dsimp only [w₀]; simp
  have hp₀_re : p₀.re = 1 - σ₀ := by dsimp only [p₀, s]; simp
  have hp₀_im : p₀.im = -t := by dsimp only [p₀, s]; simp
  have hp₀_ne : p₀ ≠ 0 := fun h0 ↦ by
    have : t = 0 := by
      have := congrArg Complex.im h0; rw [hp₀_im, zero_im] at this; linarith
    rw [this, abs_zero] at ht_lo; linarith
  have hp₀_off : ∀ w ∈ frontier (Rectangle z₀ w₀), w ≠ p₀ := by
    intro w hw h0
    have := h0 ▸ hw
    rw [frontier_rectangle, hz₀_re, hz₀_im, hw₀_re, hw₀_im] at this
    rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
    · rcases h2 with h2 | h2
      · rw [hp₀_im] at h2; have := abs_le.mp ht_hi; linarith
      · simp only [mem_singleton_iff, hp₀_im] at h2; have := abs_le.mp ht_hi; linarith
    · rcases h1 with h1 | h1
      · rw [hp₀_re] at h1; dsimp only [u_left] at h1; linarith
      · simp only [mem_singleton_iff, hp₀_re] at h1; dsimp only [c] at h1
        linarith [show 0 < 1 / L by positivity]
  have hf_diff : DifferentiableOn ℂ f_ent (univ \ ({p₀} : Finset ℂ)) := by
    intro w hw
    have hwp : w ≠ p₀ := by simpa using hw.2
    have hsw1 : s + w ≠ 1 := fun h1 ↦ hwp (sub_eq_of_eq_add' h1.symm).symm
    exact (((differentiableAt_riemannZeta hsw1).comp w
      (differentiableAt_id.const_add s)).mul (hK_diff w)).differentiableWithinAt
  have hf_mero : ∀ q ∈ ({p₀} : Finset ℂ), q ∈ (univ : Set ℂ) → MeromorphicAt f_ent q := by
    intro q hq _
    rw [Finset.mem_singleton] at hq
    subst hq
    have heq : f_ent =ᶠ[𝓝[≠] p₀] fun w ↦
        (w - p₀)⁻¹ * (riemannZeta₁ (s + w) * K_ent w) := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hwp0 : w ≠ p₀ := by simpa using hw
      have hsw1 : s + w ≠ 1 := fun h1 ↦ hwp0 (sub_eq_of_eq_add' h1.symm).symm
      have hwp : w - p₀ = (s + w) - 1 := by dsimp only [p₀]; ring
      dsimp only [f_ent]
      rw [riemannZeta_eq_inv_sub_mul hsw1, hwp]
      ring
    have hmer_inv : MeromorphicAt (fun w : ℂ ↦ (w - p₀)⁻¹) p₀ :=
      (analyticAt_id.sub analyticAt_const).meromorphicAt.inv
    have hmer_hol : MeromorphicAt
        (fun w : ℂ ↦ riemannZeta₁ (s + w) * K_ent w) p₀ :=
      (((differentiable_riemannZeta₁.comp (differentiable_id.const_add s)).mul
        hK_diff).analyticAt p₀).meromorphicAt
    exact (hmer_inv.mul hmer_hol).congr heq.symm
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous
    (f := f_ent) (S := {p₀}) (U := univ) isOpen_univ hf_diff hf_mero
    (isPiecewiseC1On_rectBoundary z₀ w₀) (fun _ _ ↦ mem_univ _)
    ((rectBoundary_zero z₀ w₀).trans (rectBoundary_four z₀ w₀).symm)
    (fun τ _ hmem ↦ hp₀_off _ (rectBoundary_mem_frontier τ) (by simpa using hmem))
    (TauCeti.Contour.isNullHomologous_rectBoundary (subset_univ _))
  have hw_p₀ : TauCeti.Contour.windingNumber (rectBoundary z₀ w₀) 0 4 p₀ = 1 := by
    refine TauCeti.Contour.windingNumber_rectBoundary_eq_one ?_
    simp only [mem_reProdIm, hz₀_re, hz₀_im, hw₀_re, hw₀_im, hp₀_re, hp₀_im, mem_Ioo]
    have habs := abs_le.mp ht_hi
    refine ⟨⟨?_, ?_⟩, ⟨by linarith, by linarith⟩⟩
    · dsimp only [u_left]; linarith
    · dsimp only [c]; linarith [show 0 < 1 / L by positivity]
  have hres_p₀ : TauCeti.Contour.residue f_ent p₀ = logPerronKernel M₁ M₂ p₀ := by
    refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul
      (hf_mero p₀ (Finset.mem_singleton_self p₀) (mem_univ p₀)) ?_
    have hev : (fun w : ℂ ↦ (w - p₀) * f_ent w) =ᶠ[𝓝[≠] p₀]
        fun w ↦ riemannZeta₁ (s + w) * K_ent w := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hwp0 : w ≠ p₀ := by simpa using hw
      have hsw1 : s + w ≠ 1 := fun h1 ↦ hwp0 (sub_eq_of_eq_add' h1.symm).symm
      have hwp : w - p₀ = (s + w) - 1 := by dsimp only [p₀]; ring
      dsimp only [f_ent]
      rw [riemannZeta_eq_inv_sub_mul hsw1, hwp]
      field_simp [sub_ne_zero.mpr hsw1]
    have htend : Tendsto (fun w : ℂ ↦ riemannZeta₁ (s + w) * K_ent w)
        (𝓝[≠] p₀) (𝓝 (riemannZeta₁ (s + p₀) * K_ent p₀)) :=
      (((differentiable_riemannZeta₁.comp (differentiable_id.const_add s)).mul
        hK_diff).continuous.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hsp : s + p₀ = 1 := by dsimp only [p₀]; ring
    rw [hsp, riemannZeta₁_one, one_mul, ← hK_eq p₀ hp₀_ne] at htend
    exact htend.congr' hev.symm
  rw [Finset.sum_singleton, hw_p₀, hres_p₀, one_mul] at hres
  have hcont_f : ContinuousOn f_ent (frontier (Rectangle z₀ w₀)) := fun w hw ↦
    (((differentiableAt_riemannZeta (fun h1 ↦
      hp₀_off w hw (sub_eq_of_eq_add' h1.symm).symm)).comp w
      (differentiableAt_id.const_add s)).mul (hK_diff w)).continuousAt.continuousWithinAt
  have hbdry := Complex.integral_rectBoundary hcont_f
  rw [hres, hz₀_re, hz₀_im, hw₀_re, hw₀_im] at hbdry
  simp only [smul_eq_mul] at hbdry
  have hbdry_f :
      (((∫ x : ℝ in u_left..c, f ((x : ℂ) + ((-R_v : ℝ) : ℂ) * I)) -
        ∫ x : ℝ in u_left..c, f ((x : ℂ) + (R_v : ℂ) * I)) +
        I * ∫ y : ℝ in (-R_v)..R_v, f ((c : ℂ) + (y : ℂ) * I)) -
      I * ∫ y : ℝ in (-R_v)..R_v, f ((u_left : ℂ) + (y : ℂ) * I) =
      2 * (Real.pi : ℂ) * I * logPerronKernel M₁ M₂ p₀ := by
    have h1 : (∫ x : ℝ in u_left..c, f ((x : ℂ) + ((-R_v : ℝ) : ℂ) * I)) =
        ∫ x : ℝ in u_left..c, f_ent ((x : ℂ) + ((-R_v : ℝ) : ℂ) * I) :=
      intervalIntegral.integral_congr fun x _ ↦ hf_eq_ent _ fun h0 ↦ by
        have := congrArg Complex.im h0; simp at this; linarith
    have h2 : (∫ x : ℝ in u_left..c, f ((x : ℂ) + (R_v : ℂ) * I)) =
        ∫ x : ℝ in u_left..c, f_ent ((x : ℂ) + (R_v : ℂ) * I) :=
      intervalIntegral.integral_congr fun x _ ↦ hf_eq_ent _ fun h0 ↦ by
        have := congrArg Complex.im h0; simp at this; linarith
    have h3 : (∫ y : ℝ in (-R_v)..R_v, f ((c : ℂ) + (y : ℂ) * I)) =
        ∫ y : ℝ in (-R_v)..R_v, f_ent ((c : ℂ) + (y : ℂ) * I) :=
      intervalIntegral.integral_congr fun y _ ↦ hf_eq_ent _ fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith
    have h4 : (∫ y : ℝ in (-R_v)..R_v, f ((u_left : ℂ) + (y : ℂ) * I)) =
        ∫ y : ℝ in (-R_v)..R_v, f_ent ((u_left : ℂ) + (y : ℂ) * I) :=
      intervalIntegral.integral_congr fun y _ ↦ hf_eq_ent _ fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith
    rw [h1, h2, h3, h4, ← hbdry]
  have hrect_vert : I * ∫ y : ℝ in (-R_v)..R_v, f ((c : ℂ) + (y : ℂ) * I) =
      2 * (Real.pi : ℂ) * I * logPerronKernel M₁ M₂ p₀ +
      (I * ∫ y : ℝ in (-R_v)..R_v, f ((u_left : ℂ) + (y : ℂ) * I)) -
      (∫ x : ℝ in u_left..c, f ((x : ℂ) + ((-R_v : ℝ) : ℂ) * I)) +
      ∫ x : ℝ in u_left..c, f ((x : ℂ) + (R_v : ℂ) * I) := by
    calc I * ∫ y : ℝ in (-R_v)..R_v, f ((c : ℂ) + (y : ℂ) * I)
        = ((((∫ x : ℝ in u_left..c, f ((x : ℂ) + ((-R_v : ℝ) : ℂ) * I)) -
              ∫ x : ℝ in u_left..c, f ((x : ℂ) + (R_v : ℂ) * I)) +
              (I * ∫ y : ℝ in (-R_v)..R_v, f ((c : ℂ) + (y : ℂ) * I))) -
            (I * ∫ y : ℝ in (-R_v)..R_v, f ((u_left : ℂ) + (y : ℂ) * I))) +
          (I * ∫ y : ℝ in (-R_v)..R_v, f ((u_left : ℂ) + (y : ℂ) * I)) -
          (∫ x : ℝ in u_left..c, f ((x : ℂ) + ((-R_v : ℝ) : ℂ) * I)) +
          ∫ x : ℝ in u_left..c, f ((x : ℂ) + (R_v : ℂ) * I) := by ring
      _ = _ := by rw [hbdry_f]
  have hp₀_norm : |t| ≤ ‖p₀‖ := by
    calc |t| = |-t| := (abs_neg t).symm
      _ = |p₀.im| := by rw [hp₀_im]
      _ ≤ ‖p₀‖ := Complex.abs_im_le_norm p₀
  have hpole_bd : ‖2 * (Real.pi : ℂ) * I * logPerronKernel M₁ M₂ p₀‖ ≤
      2 * Real.pi * (48 * (N : ℝ) ^ (1 - σ₀) / |t|) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hk := norm_logPerronKernel_le hN1 hNM₁ hM₁M₂ hM₂ hp₀_ne (by rw [hp₀_re]; linarith)
    rw [hp₀_re] at hk
    refine mul_le_mul_of_nonneg_left (hk.trans ?_) (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) ht_pos hp₀_norm
  have hbot := perron_horiz_segment_bound hC_conv hconv hα0 hασ hσ1 hN1 hNM₁ hM₁M₂ hM₂
    hT2 hNT hL2 hδ0 hδ1 ht_hi (by rw [abs_neg, abs_of_pos hRv_pos])
  have htop := perron_horiz_segment_bound hC_conv hconv hα0 hασ hσ1 hN1 hNM₁ hM₁M₂ hM₂
    hT2 hNT hL2 hδ0 hδ1 ht_hi (abs_of_pos hRv_pos)
  have hleft_bd := perron_left_vert_bound (T := T) (δ := δ) (μ_α := μ_α) (ε₁ := ε₁)
    (C_μ := C_μ) (t := t) hM₀ rfl hα0 hασ hσ1 hN1 hNM₁ hM₁M₂ hM₂
    hT2 hδ0 hδ1 hμα hε₁ hC_μ ht_hi hζ_left
  have hrect_norm :
      ‖∫ y : ℝ in (-R_v)..R_v, f ((c : ℂ) + (y : ℂ) * I)‖ ≤
        2 * Real.pi * (48 * (N : ℝ) ^ (1 - σ₀) / |t|) +
        (192 * C_μ * ((σ₀ - α)⁻¹ + 1 + Real.log T) * (N : ℝ) ^ (α - σ₀) *
          (3 * T ^ (1 + δ)) ^ (μ_α + ε₁) +
         96 * M₁_bd * ((1 - α)⁻¹ * (σ₀ - α)⁻¹) * (N : ℝ) ^ (α - σ₀)) +
        4 * (192 * C_conv * T ^ (max (-1 / 24 : ℝ) (1 / 4 - σ₀ + 1 / L))) := by
    have hmul_I := congrArg norm hrect_vert
    rw [norm_mul, Complex.norm_I, one_mul] at hmul_I
    rw [hmul_I]
    have hleft_I : ‖I * ∫ y : ℝ in (-R_v)..R_v, f ((u_left : ℂ) + (y : ℂ) * I)‖ =
        ‖∫ y : ℝ in (-R_v)..R_v, f ((u_left : ℂ) + (y : ℂ) * I)‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
    calc ‖2 * (Real.pi : ℂ) * I * logPerronKernel M₁ M₂ p₀ +
          (I * ∫ y : ℝ in (-R_v)..R_v, f ((u_left : ℂ) + (y : ℂ) * I)) -
          (∫ x : ℝ in u_left..c, f ((x : ℂ) + ((-R_v : ℝ) : ℂ) * I)) +
          ∫ x : ℝ in u_left..c, f ((x : ℂ) + (R_v : ℂ) * I)‖
        ≤ ‖2 * (Real.pi : ℂ) * I * logPerronKernel M₁ M₂ p₀‖ +
          ‖I * ∫ y : ℝ in (-R_v)..R_v, f ((u_left : ℂ) + (y : ℂ) * I)‖ +
          ‖∫ x : ℝ in u_left..c, f ((x : ℂ) + ((-R_v : ℝ) : ℂ) * I)‖ +
          ‖∫ x : ℝ in u_left..c, f ((x : ℂ) + (R_v : ℂ) * I)‖ := by
            linarith [norm_add_le
              (2 * (Real.pi : ℂ) * I * logPerronKernel M₁ M₂ p₀ +
               (I * ∫ y : ℝ in (-R_v)..R_v, f ((u_left : ℂ) + (y : ℂ) * I)) -
               (∫ x : ℝ in u_left..c, f ((x : ℂ) + ((-R_v : ℝ) : ℂ) * I)))
              (∫ x : ℝ in u_left..c, f ((x : ℂ) + (R_v : ℂ) * I)),
              norm_sub_le
              (2 * (Real.pi : ℂ) * I * logPerronKernel M₁ M₂ p₀ +
               (I * ∫ y : ℝ in (-R_v)..R_v, f ((u_left : ℂ) + (y : ℂ) * I)))
              (∫ x : ℝ in u_left..c, f ((x : ℂ) + ((-R_v : ℝ) : ℂ) * I)),
              norm_add_le
              (2 * (Real.pi : ℂ) * I * logPerronKernel M₁ M₂ p₀)
              (I * ∫ y : ℝ in (-R_v)..R_v, f ((u_left : ℂ) + (y : ℂ) * I))]
      _ ≤ _ := by rw [hleft_I]; linarith [hpole_bd, hleft_bd, hbot, htop]
  rw [hperron, hsplit_all, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hpi_inv : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have htot_norm :
      ‖(∫ y : ℝ in (-R_v)..R_v, f ((c : ℂ) + (y : ℂ) * I)) +
       ∫ y : ℝ in (Set.Icc (-R_v) R_v)ᶜ, f ((c : ℂ) + (y : ℂ) * I)‖ ≤
        C_tot *
          ((1 + L) * (N : ℝ) ^ (1 - σ₀) / |t| +
           (1 + L) * (N : ℝ) ^ (1 - σ₀ + 1 / L) * T ^ (-δ) +
           C_μ * ((σ₀ - α)⁻¹ + 1 + Real.log T) * (N : ℝ) ^ (α - σ₀) *
             (3 * T ^ (1 + δ)) ^ (μ_α + ε₁) +
           ((1 - α)⁻¹ * (σ₀ - α)⁻¹) * (N : ℝ) ^ (α - σ₀) +
           T ^ (max (-1 / 24 : ℝ) (1 / 4 - σ₀ + 1 / L))) := by
    have hA1 : 0 ≤ (N : ℝ) ^ (1 - σ₀) / |t| := by positivity
    have hA2 : 0 ≤ (N : ℝ) ^ (1 - σ₀ + 1 / L) * T ^ (-δ) := by positivity
    have hA3 : 0 ≤ C_μ * ((σ₀ - α)⁻¹ + 1 + Real.log T) * (N : ℝ) ^ (α - σ₀) *
        (3 * T ^ (1 + δ)) ^ (μ_α + ε₁) := by
      have : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
      positivity
    have hA4 : 0 ≤ ((1 - α)⁻¹ * (σ₀ - α)⁻¹) * (N : ℝ) ^ (α - σ₀) :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith)) (inv_nonneg.mpr (by linarith)))
        (Real.rpow_nonneg hN_pos.le _)
    have hA5 : 0 ≤ T ^ (max (-1 / 24 : ℝ) (1 / 4 - σ₀ + 1 / L)) := by positivity
    refine (norm_add_le _ _).trans ?_
    have hrect_norm' :
        ‖∫ y : ℝ in (-R_v)..R_v, f ((c : ℂ) + (y : ℂ) * I)‖ ≤
          2 * Real.pi * (48 * ((N : ℝ) ^ (1 - σ₀) / |t|)) +
          (192 * (C_μ * ((σ₀ - α)⁻¹ + 1 + Real.log T) * (N : ℝ) ^ (α - σ₀) *
            (3 * T ^ (1 + δ)) ^ (μ_α + ε₁)) +
           96 * M₁_bd * (((1 - α)⁻¹ * (σ₀ - α)⁻¹) * (N : ℝ) ^ (α - σ₀))) +
          4 * (192 * C_conv * T ^ (max (-1 / 24 : ℝ) (1 / 4 - σ₀ + 1 / L))) :=
      hrect_norm.trans_eq (by ring)
    simpa [C_tot, mul_div_assoc, mul_assoc] using
      perron_combine_bounds hL2 hA1 hA2 hA3 hA4 hA5 hrect_norm' (htail_norm.trans_eq (by ring))
  calc (2 * Real.pi)⁻¹ *
        ‖(∫ y : ℝ in (-R_v)..R_v, f ((c : ℂ) + (y : ℂ) * I)) +
         ∫ y : ℝ in (Set.Icc (-R_v) R_v)ᶜ, f ((c : ℂ) + (y : ℂ) * I)‖
      ≤ 1 * (C_tot *
          ((1 + L) * (N : ℝ) ^ (1 - σ₀) / |t| +
           (1 + L) * (N : ℝ) ^ (1 - σ₀ + 1 / L) * T ^ (-δ) +
           C_μ * ((σ₀ - α)⁻¹ + 1 + Real.log T) * (N : ℝ) ^ (α - σ₀) *
             (3 * T ^ (1 + δ)) ^ (μ_α + ε₁) +
           ((1 - α)⁻¹ * (σ₀ - α)⁻¹) * (N : ℝ) ^ (α - σ₀) +
           T ^ (max (-1 / 24 : ℝ) (1 / 4 - σ₀ + 1 / L)))) :=
        mul_le_mul hpi_inv htot_norm (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

end Papers.arxiv_2310_04544
