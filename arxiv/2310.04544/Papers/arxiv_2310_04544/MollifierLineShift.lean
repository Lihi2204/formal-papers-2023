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

public import Papers.arxiv_2310_04544.ZeroDetection

import Papers.arxiv_2310_04544.PerronBound
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Mollified Zeta Vertical Line Shift (`\eqref{eq:3.7}`)

Formalizes the contour shift for the mollified zeta integral `mollifierGaussIntegral X L lam ρ`
in Section 3 of János Pintz, *"A remark on density theorems for Riemann's zeta-function"*
(`arXiv:2310.04544v1`):

- `mollifier_gauss_line_eq`: shifts the vertical line `Re s = 3` in
  `mollifierGaussIntegral X L lam ρ` to `Re s = α - ρ.re`, eliminating the apparent pole at
  `s = 0` via `dslope riemannZeta ρ` (since `riemannZeta ρ = 0`) and evaluating the simple pole at
  `s = 1 - ρ`.
-/

open scoped Real Topology
open Complex Filter MeasureTheory Set

namespace Papers.arxiv_2310_04544

/-! ### Contour Deformation for `mollifierGaussIntegral` (`\eqref{eq:3.7}`) -/

/-- Vertical-line integrability of `g(u + i y)` for `u ≠ 0` avoiding the pole `u + ρ.re = 1`. -/
private lemma integrable_mollifier_line {C_z M₁_bd : ℝ} (hCz_pos : 0 < C_z)
    (hzeta_strip4 : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 4 → 1 ≤ |z.im| →
      ‖riemannZeta z‖ ≤ C_z * |z.im| ^ (3 / 4 : ℝ))
    (hzeta_near1 : ∀ z : ℂ, 0 ≤ z.re → z.re < 1 → |z.im| ≤ 1 →
      ‖riemannZeta z‖ ≤ M₁_bd * (1 - z.re)⁻¹)
    {X : ℕ} {T L lam : ℝ} (hL : 0 < L)
    {ρ : ℂ} (hρ_zero : riemannZeta ρ = 0) (hρ_im_hi : |ρ.im| ≤ T)
    {u : ℝ} (hu : u ≠ 0) (hu0 : 0 ≤ u + ρ.re) (hu_strip : u + ρ.re < 1 ∨ 2 ≤ u + ρ.re)
    (hu4 : u + ρ.re ≤ 4) :
    Integrable (fun y : ℝ ↦
      mollifierPoly X ((u : ℂ) + (y : ℂ) * I + ρ) *
        dslope riemannZeta ρ ((u : ℂ) + (y : ℂ) * I + ρ) *
        Complex.exp (((u : ℂ) + (y : ℂ) * I) ^ 2 / (L : ℂ) +
          (lam : ℂ) * ((u : ℂ) + (y : ℂ) * I))) volume := by
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  have hT_nn : 0 ≤ T := le_trans (abs_nonneg _) hρ_im_hi
  have hdslope_ne : ∀ s : ℂ, s ≠ 0 → dslope riemannZeta ρ (s + ρ) = riemannZeta (s + ρ) / s := by
    intro s hs0
    have hsp_ne : s + ρ ≠ ρ := fun h ↦ hs0 (by simpa using congrArg (· - ρ) h)
    rw [dslope_of_ne riemannZeta hsp_ne, slope_def_field, hρ_zero, sub_zero, add_sub_cancel_right]
  set K_zeta : ℝ := max (C_z * (1 + T) ^ (3 / 4 : ℝ))
    (if h : u + ρ.re < 1 then M₁_bd * (1 - (u + ρ.re))⁻¹ else 2)
  have hKz_nn : 0 ≤ K_zeta :=
    le_trans (by positivity) (le_max_left _ _)
  set C_u : ℝ := (X : ℝ) * K_zeta * Real.exp (u ^ 2 / L + lam * u) / |u|
  have hcont_u : Continuous (fun y : ℝ ↦
      mollifierPoly X ((u : ℂ) + (y : ℂ) * I + ρ) *
        dslope riemannZeta ρ ((u : ℂ) + (y : ℂ) * I + ρ) *
        Complex.exp (((u : ℂ) + (y : ℂ) * I) ^ 2 / (L : ℂ) +
          (lam : ℂ) * ((u : ℂ) + (y : ℂ) * I))) := by
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    have hsp_ne1 : (u : ℂ) + (y : ℂ) * I + ρ ≠ 1 := fun hp ↦ by
      have := congrArg Complex.re hp
      simp only [one_re, add_re, ofReal_re, mul_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, add_zero] at this
      rcases hu_strip with hlt1 | hge2
      · linarith only [hlt1, this]
      · linarith only [hge2, this]
    have hρ_ne1 : ρ ≠ 1 := fun h1 ↦ riemannZeta_ne_zero_of_one_le_re le_rfl (h1 ▸ hρ_zero)
    have h1 : DifferentiableAt ℂ (fun s : ℂ ↦ mollifierPoly X (s + ρ))
        ((u : ℂ) + (y : ℂ) * I) :=
      (differentiable_mollifierPoly_add X ρ).differentiableAt
    have hd_on : DifferentiableOn ℂ (dslope riemannZeta ρ) ({1}ᶜ) :=
      (Complex.differentiableOn_dslope (isOpen_ne.mem_nhds hρ_ne1)).mpr
        differentiableOn_riemannZeta
    have h2 : DifferentiableAt ℂ (fun s : ℂ ↦ dslope riemannZeta ρ (s + ρ))
        ((u : ℂ) + (y : ℂ) * I) :=
      (hd_on.differentiableAt (isOpen_ne.mem_nhds hsp_ne1)).comp ((u : ℂ) + (y : ℂ) * I)
        (differentiableAt_id.add_const ρ)
    have h3 : DifferentiableAt ℂ (fun s : ℂ ↦
        Complex.exp (s ^ 2 / (L : ℂ) + (lam : ℂ) * s)) ((u : ℂ) + (y : ℂ) * I) :=
      (Complex.differentiable_exp.differentiableAt.comp ((u : ℂ) + (y : ℂ) * I)
        (((differentiableAt_id.pow 2).div_const _).add
          ((differentiableAt_const _).mul differentiableAt_id)))
    have hline_cont : Continuous (fun t : ℝ ↦ (u : ℂ) + (t : ℂ) * I) := by fun_prop
    exact ContinuousAt.comp
      (g := fun s : ℂ ↦ mollifierPoly X (s + ρ) *
        dslope riemannZeta ρ (s + ρ) * Complex.exp (s ^ 2 / (L : ℂ) + (lam : ℂ) * s))
      (f := fun t : ℝ ↦ (u : ℂ) + (t : ℂ) * I)
      ((h1.mul h2).mul h3).continuousAt (hline_cont.continuousAt)
  have hdom_u : Integrable (fun y : ℝ ↦
      (C_u * ((2 * L + 1) * (L + 1) + 1)) * Real.exp (-(1 / (2 * L)) * y ^ 2)) volume := by
    convert (integrable_exp_neg_mul_sq
      (one_div_pos.mpr (by linarith only [hL] : 0 < 2 * L))).const_mul
      (C_u * ((2 * L + 1) * (L + 1) + 1)) using 1
  refine hdom_u.mono' hcont_u.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  set s : ℂ := (u : ℂ) + (y : ℂ) * I
  have hs_ne : s ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0
    simp only [s, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, zero_re] at this
    exact hu this
  have hden : |u| ≤ ‖s‖ := by simpa [s] using Complex.abs_re_le_norm s
  have hsp_re : (s + ρ).re = u + ρ.re := by simp [s]
  have hsp_re0 : 0 ≤ (s + ρ).re := by linarith only [hu0, hsp_re]
  have hsp_re4 : (s + ρ).re ≤ 4 := by linarith only [hu4, hsp_re]
  have hζ_y : ‖riemannZeta (s + ρ)‖ ≤ K_zeta * (1 + |y|) ^ (3 / 4 : ℝ) := by
    by_cases him : 1 ≤ |(s + ρ).im|
    · have him_le : |(s + ρ).im| ≤ (1 + T) * (1 + |y|) := by
        simp only [add_im, s, ofReal_re, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one,
          zero_add, add_zero]
        have htri := abs_add_le y ρ.im
        have hy_nn := abs_nonneg y
        nlinarith only [htri, hρ_im_hi, hy_nn, hT_nn]
      calc ‖riemannZeta (s + ρ)‖ ≤ C_z * |(s + ρ).im| ^ (3 / 4 : ℝ) :=
            hzeta_strip4 (s + ρ) hsp_re0 hsp_re4 him
        _ ≤ C_z * ((1 + T) * (1 + |y|)) ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by linarith only [him]) him_le (by norm_num)) hCz_pos.le
        _ = (C_z * (1 + T) ^ (3 / 4 : ℝ)) * (1 + |y|) ^ (3 / 4 : ℝ) := by
            rw [Real.mul_rpow (by linarith only [hT_nn]) (by linarith only [abs_nonneg y])]; ring
        _ ≤ K_zeta * (1 + |y|) ^ (3 / 4 : ℝ) := by
            gcongr; exact le_max_left _ _
    · push Not at him
      have hpow1 : (1 : ℝ) ≤ (1 + |y|) ^ (3 / 4 : ℝ) :=
        Real.one_le_rpow (by linarith only [abs_nonneg y]) (by norm_num)
      rcases hu_strip with hlt1 | hge2
      · have h1 := hzeta_near1 (s + ρ) hsp_re0 (by linarith only [hlt1, hsp_re]) him.le
        rw [hsp_re] at h1
        calc ‖riemannZeta (s + ρ)‖ ≤ M₁_bd * (1 - (u + ρ.re))⁻¹ := h1
          _ ≤ K_zeta * 1 := by
              rw [mul_one]
              exact (by simp [K_zeta, hlt1] : M₁_bd * (1 - (u + ρ.re))⁻¹ ≤ K_zeta)
          _ ≤ K_zeta * (1 + |y|) ^ (3 / 4 : ℝ) := by gcongr
      · have h2 := RiemannZeta.norm_riemannZeta_le_one_add_inv
          (s := s + ρ) (by linarith only [hge2, hsp_re])
        have hdiv_le : 1 / ((s + ρ).re - 1) ≤ 1 := by
          rw [div_le_one (by linarith only [hge2, hsp_re])]
          linarith only [hge2, hsp_re]
        have hle2 : ‖riemannZeta (s + ρ)‖ ≤ 2 := by linarith only [h2, hdiv_le]
        have hnot1 : ¬ u + ρ.re < 1 := by linarith only [hge2]
        calc ‖riemannZeta (s + ρ)‖ ≤ 2 := hle2
          _ ≤ K_zeta * 1 := by
              rw [mul_one]
              exact (by simp [K_zeta, hnot1] : (2 : ℝ) ≤ K_zeta)
          _ ≤ K_zeta * (1 + |y|) ^ (3 / 4 : ℝ) := by gcongr
  have hre_exp : (s ^ 2 / (L : ℂ) + (lam : ℂ) * s).re = u ^ 2 / L + lam * u - y ^ 2 / L := by
    have hsq : s ^ 2 / (L : ℂ) =
        (((u ^ 2 - y ^ 2) / L : ℝ) : ℂ) + (((2 * u * y / L : ℝ) : ℂ)) * I := by
      apply Complex.ext
      · simp [s, sq, div_ofReal_re]
      · simp [s, sq, div_ofReal_im]; ring
    rw [hsq]
    simp only [s, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    ring
  have hpow_le : (1 + |y|) ^ (3 / 4 : ℝ) ≤ 1 + |y| := by
    calc (1 + |y|) ^ (3 / 4 : ℝ) ≤ (1 + |y|) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [abs_nonneg y]) (by norm_num)
      _ = 1 + |y| := Real.rpow_one _
  have hy_exp : (1 + |y|) * Real.exp (-(y ^ 2 / L)) ≤
      ((2 * L + 1) * (L + 1) + 1) * Real.exp (-(1 / (2 * L)) * y ^ 2) := by
    have h1_le : Real.exp (-(y ^ 2 / L)) ≤ Real.exp (-(1 / (2 * L)) * y ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
      have hL_le : 1 / (2 * L) ≤ 1 / L :=
        one_div_le_one_div_of_le (by positivity) (by linarith only [hL])
      have : y ^ 2 / L = (1 / L) * y ^ 2 := by ring
      nlinarith only [hy2, hL_le, this]
    have hy_le : |y| * Real.exp (-(y ^ 2 / L)) ≤
        ((2 * L + 1) * (L + 1)) * Real.exp (-(1 / (2 * L)) * y ^ 2) := by
      have hlin : |y| ≤ ((2 * L + 1) * (L + 1)) * Real.exp ((1 / (2 * L)) * y ^ 2) := by
        have h1 := Real.add_one_le_exp ((1 / (2 * L)) * y ^ 2)
        have h2 : |y| ≤ ((2 * L + 1) * (L + 1)) * ((1 / (2 * L)) * y ^ 2 + 1) := by
          have hsq_1 : 0 ≤ (|y| - 1) ^ 2 := sq_nonneg _
          have hident : ((2 * L + 1) * (L + 1)) * ((1 / (2 * L)) * y ^ 2 + 1) =
              (L + 1) * y ^ 2 + (L + 1) * ((1 / (2 * L)) * y ^ 2) + (2 * L + 1) * (L + 1) := by
            calc ((2 * L + 1) * (L + 1)) * ((1 / (2 * L)) * y ^ 2 + 1)
                = (L + 1) * ((2 * L) * (1 / (2 * L))) * y ^ 2 +
                    (L + 1) * ((1 / (2 * L)) * y ^ 2) + (2 * L + 1) * (L + 1) := by ring
              _ = (L + 1) * y ^ 2 + (L + 1) * ((1 / (2 * L)) * y ^ 2) +
                    (2 * L + 1) * (L + 1) := by
                  rw [mul_one_div_cancel (by positivity : 2 * L ≠ 0), mul_one]
          have hterm_nn : 0 ≤ (L + 1) * ((1 / (2 * L)) * y ^ 2) := by positivity
          have hrhs : |y| ≤ (L + 1) * y ^ 2 + (2 * L + 1) * (L + 1) := by
            nlinarith only [hL, hsq_1, sq_abs y]
          linarith only [hident, hterm_nn, hrhs]
        exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      calc |y| * Real.exp (-(y ^ 2 / L))
          ≤ (((2 * L + 1) * (L + 1)) * Real.exp ((1 / (2 * L)) * y ^ 2)) *
              Real.exp (-(y ^ 2 / L)) :=
            mul_le_mul_of_nonneg_right hlin (Real.exp_nonneg _)
        _ = ((2 * L + 1) * (L + 1)) * Real.exp (-(1 / (2 * L)) * y ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    calc (1 + |y|) * Real.exp (-(y ^ 2 / L))
        = 1 * Real.exp (-(y ^ 2 / L)) + |y| * Real.exp (-(y ^ 2 / L)) := by ring
      _ ≤ 1 * Real.exp (-(1 / (2 * L)) * y ^ 2) +
            ((2 * L + 1) * (L + 1)) * Real.exp (-(1 / (2 * L)) * y ^ 2) :=
          add_le_add (by simpa only [one_mul] using h1_le) hy_le
      _ = ((2 * L + 1) * (L + 1) + 1) * Real.exp (-(1 / (2 * L)) * y ^ 2) := by ring
  rw [hdslope_ne s hs_ne, norm_mul, norm_mul, norm_div, Complex.norm_exp, hre_exp]
  calc ‖mollifierPoly X (s + ρ)‖ * (‖riemannZeta (s + ρ)‖ / ‖s‖) *
        Real.exp (u ^ 2 / L + lam * u - y ^ 2 / L)
      ≤ (X : ℝ) * (K_zeta * (1 + |y|) ^ (3 / 4 : ℝ) / |u|) *
          (Real.exp (u ^ 2 / L + lam * u) * Real.exp (-(y ^ 2 / L))) := by
        refine mul_le_mul (mul_le_mul (norm_mollifierPoly_le_nat X hsp_re0)
          (div_le_div₀ (by positivity) hζ_y hu_pos hden) (by positivity) (by positivity))
          ?_ (by positivity) (by positivity)
        rw [sub_eq_add_neg, Real.exp_add]
    _ = C_u * ((1 + |y|) ^ (3 / 4 : ℝ) * Real.exp (-(y ^ 2 / L))) := by
        dsimp only [C_u]; ring
    _ ≤ C_u * ((1 + |y|) * Real.exp (-(y ^ 2 / L))) := by gcongr
    _ ≤ C_u * (((2 * L + 1) * (L + 1) + 1) * Real.exp (-(1 / (2 * L)) * y ^ 2)) := by gcongr
    _ = (C_u * ((2 * L + 1) * (L + 1) + 1)) * Real.exp (-(1 / (2 * L)) * y ^ 2) := by ring

/-- Exact vertical-line identity for `mollifierGaussIntegral` obtained by shifting `Re s = 3` to
`Re s = α - ρ.re` across the removable singularity at `s = 0` (`dslope riemannZeta ρ`) and the
simple pole at `s = 1 - ρ`. -/
public theorem mollifier_gauss_line_eq {C_z M₁_bd : ℝ} (hCz_pos : 0 < C_z)
    (hzeta_strip4 : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 4 → 1 ≤ |z.im| →
      ‖riemannZeta z‖ ≤ C_z * |z.im| ^ (3 / 4 : ℝ))
    (hzeta_near1 : ∀ z : ℂ, 0 ≤ z.re → z.re < 1 → |z.im| ≤ 1 →
      ‖riemannZeta z‖ ≤ M₁_bd * (1 - z.re)⁻¹)
    {X : ℕ} {α : ℝ} (hα0 : 0 ≤ α)
    {T L lam : ℝ} (hL : 0 < L)
    {ρ : ℂ} (hρ_zero : riemannZeta ρ = 0) (hαρ : α < ρ.re) (hρ1 : ρ.re < 1)
    (hρ_im_lo : 4 ≤ |ρ.im|) (hρ_im_hi : |ρ.im| ≤ T) :
    let u₁ : ℝ := α - ρ.re
    let p₀ : ℂ := 1 - ρ
    let g : ℂ → ℂ := fun s ↦
      mollifierPoly X (s + ρ) * dslope riemannZeta ρ (s + ρ) *
        Complex.exp (s ^ 2 / (L : ℂ) + (lam : ℂ) * s)
    mollifierGaussIntegral X L lam ρ =
      mollifierPoly X 1 *
        Complex.exp (p₀ ^ 2 / (L : ℂ) + (lam : ℂ) * p₀) / p₀ +
      (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, g ((u₁ : ℂ) + (t : ℂ) * I) := by
  intro u₁ p₀ g
  have hu₁_neg : u₁ < 0 := by dsimp only [u₁]; linarith
  have hu₁_gt : -1 < u₁ := by dsimp only [u₁]; linarith
  have hp₀_ne : p₀ ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp [p₀] at this; linarith
  have hdslope_ne : ∀ s : ℂ, s ≠ 0 → dslope riemannZeta ρ (s + ρ) = riemannZeta (s + ρ) / s := by
    intro s hs0
    have hsp_ne : s + ρ ≠ ρ := fun h ↦ hs0 (by simpa using congrArg (· - ρ) h)
    rw [dslope_of_ne riemannZeta hsp_ne, slope_def_field, hρ_zero, sub_zero, add_sub_cancel_right]
  have hg_diff : ∀ s : ℂ, s ≠ p₀ → DifferentiableAt ℂ g s := by
    intro s hsp₀
    have hsp_ne1 : s + ρ ≠ 1 := fun h1 ↦ hsp₀ (by
      apply Complex.ext
      · have := congrArg Complex.re h1; simp [p₀] at this ⊢; linarith
      · have := congrArg Complex.im h1; simp [p₀] at this ⊢; linarith)
    have hd_dslope : DifferentiableAt ℂ (fun w : ℂ ↦ dslope riemannZeta ρ (w + ρ)) s := by
      have hd_on : DifferentiableOn ℂ (dslope riemannZeta ρ) ({1}ᶜ) :=
        (Complex.differentiableOn_dslope
          (isOpen_ne.mem_nhds (fun h1 ↦ by rw [h1] at hρ1; norm_num at hρ1))).mpr
          differentiableOn_riemannZeta
      exact (hd_on.differentiableAt (isOpen_ne.mem_nhds hsp_ne1)).comp s
        (differentiableAt_id.add_const ρ)
    exact (((differentiable_mollifierPoly_add X ρ s).mul hd_dslope).mul
      (Complex.differentiable_exp.differentiableAt.comp s
        (((differentiableAt_id.pow 2).div_const _).add
          ((differentiableAt_const _).mul differentiableAt_id))))
  set res₀ : ℂ := mollifierPoly X 1 *
    Complex.exp (p₀ ^ 2 / (L : ℂ) + (lam : ℂ) * p₀) / p₀
  have hmero_p₀ : MeromorphicAt g p₀ := by
    let hnum : ℂ → ℂ := fun s ↦
      mollifierPoly X (s + ρ) * riemannZeta₁ (s + ρ) *
        Complex.exp (s ^ 2 / (L : ℂ) + (lam : ℂ) * s) / s
    have hnum_an : AnalyticAt ℂ hnum p₀ := by
      have hd_on : DifferentiableOn ℂ hnum ({0}ᶜ) := fun w hw ↦
        ((((differentiable_mollifierPoly_add X ρ w).mul
          (differentiable_riemannZeta₁.comp (differentiable_id.add_const ρ) w)).mul
          (Complex.differentiable_exp.differentiableAt.comp w
            (((differentiableAt_id.pow 2).div_const _).add
              ((differentiableAt_const _).mul differentiableAt_id)))).div
          differentiableAt_id hw).differentiableWithinAt
      exact hd_on.analyticAt (isOpen_ne.mem_nhds hp₀_ne)
    have hdiv_mero : MeromorphicAt (fun s : ℂ ↦ hnum s / (s - p₀)) p₀ :=
      hnum_an.meromorphicAt.div (analyticAt_id.sub analyticAt_const).meromorphicAt
    refine hdiv_mero.congr ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hp₀_ne), self_mem_nhdsWithin] with
      s hs0 hsp₀
    have hsp_ne1 : s + ρ ≠ 1 := fun h1 ↦ hsp₀ (by
      apply Complex.ext
      · have := congrArg Complex.re h1; simp [p₀] at this ⊢; linarith
      · have := congrArg Complex.im h1; simp [p₀] at this ⊢; linarith)
    have hz1_eq : riemannZeta (s + ρ) = riemannZeta₁ (s + ρ) / (s - p₀) := by
      rw [riemannZeta_eq_inv_sub_mul hsp_ne1]
      have hsub_eq : s + ρ - 1 = s - p₀ := by dsimp only [p₀]; ring
      rw [hsub_eq]; ring
    dsimp only [g, hnum]
    rw [hdslope_ne s hs0, hz1_eq]
    ring
  have hres_p₀ : TauCeti.Contour.residue g p₀ = res₀ := by
    refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero_p₀ ?_
    let hnum : ℂ → ℂ := fun s ↦
      mollifierPoly X (s + ρ) * riemannZeta₁ (s + ρ) *
        Complex.exp (s ^ 2 / (L : ℂ) + (lam : ℂ) * s) / s
    have hnum_cont : ContinuousAt hnum p₀ :=
      ((((differentiable_mollifierPoly_add X ρ p₀).mul
        (differentiable_riemannZeta₁.comp (differentiable_id.add_const ρ) p₀)).mul
        (Complex.differentiable_exp.differentiableAt.comp p₀
          (((differentiableAt_id.pow 2).div_const _).add
            ((differentiableAt_const _).mul differentiableAt_id)))).div
        differentiableAt_id hp₀_ne).continuousAt
    have hval_p₀ : hnum p₀ = res₀ := by
      have hpρ : p₀ + ρ = 1 := by dsimp only [p₀]; ring
      dsimp only [hnum, res₀]
      rw [hpρ, riemannZeta₁_one, mul_one]
    have hev : (fun s : ℂ ↦ (s - p₀) * g s) =ᶠ[𝓝[≠] p₀] hnum := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hp₀_ne), self_mem_nhdsWithin] with
        s hs0 hsp₀
      have hsp_ne1 : s + ρ ≠ 1 := fun h1 ↦ hsp₀ (by
        apply Complex.ext
        · have := congrArg Complex.re h1; simp [p₀] at this ⊢; linarith
        · have := congrArg Complex.im h1; simp [p₀] at this ⊢; linarith)
      have hz1_eq : riemannZeta (s + ρ) = riemannZeta₁ (s + ρ) / (s - p₀) := by
        rw [riemannZeta_eq_inv_sub_mul hsp_ne1]
        have hsub_eq : s + ρ - 1 = s - p₀ := by dsimp only [p₀]; ring
        rw [hsub_eq]; ring
      dsimp only [g, hnum]
      rw [hdslope_ne s hs0, hz1_eq]
      field_simp [sub_ne_zero.mpr hsp₀]
    rw [← hval_p₀]
    exact (hnum_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' (EventuallyEq.symm hev)
  have hrect : ∀ R : ℝ, T + 1 ≤ R →
      (((2 * (Real.pi : ℂ))⁻¹ * ∫ y in (-R)..R, g ((3 : ℂ) + (y : ℂ) * I)) -
       ((2 * (Real.pi : ℂ))⁻¹ * ∫ y in (-R)..R, g ((u₁ : ℂ) + (y : ℂ) * I))) -
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        ((∫ x in u₁..(3 : ℝ), g ((x : ℂ) + (R : ℂ) * I)) -
          (∫ x in u₁..(3 : ℝ), g ((x : ℂ) + ((-R : ℝ) : ℂ) * I))) = res₀ := by
    intro R hR
    set z₀ : ℂ := (u₁ : ℂ) + ((-R : ℝ) : ℂ) * I
    set w₀ : ℂ := (3 : ℂ) + (R : ℂ) * I
    have hz₀_re : z₀.re = u₁ := by simp [z₀]
    have hz₀_im : z₀.im = -R := by simp [z₀]
    have hw₀_re : w₀.re = 3 := by simp [w₀]
    have hw₀_im : w₀.im = R := by simp [w₀]
    have hoff : ∀ s ∈ frontier (Rectangle z₀ w₀), s ≠ p₀ := by
      intro s hs hsp
      rw [hsp, frontier_rectangle, hz₀_re, hz₀_im, hw₀_re, hw₀_im] at hs
      rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩
      · rcases h2 with h2 | h2 <;>
          (simp only [p₀, sub_im, one_im, zero_sub, Set.mem_singleton_iff] at h2;
           have := abs_le.mp hρ_im_hi; linarith)
      · rcases h1 with h1 | h1
        · simp only [p₀, u₁, sub_re, one_re] at h1; linarith
        · simp only [p₀, sub_re, one_re, Set.mem_singleton_iff] at h1; linarith
    have hcont_g : ContinuousOn g (frontier (Rectangle z₀ w₀)) := fun s hs ↦
      (hg_diff s (hoff s hs)).continuousAt.continuousWithinAt
    have hbdry := Complex.integral_rectBoundary hcont_g
    rw [hz₀_re, hz₀_im, hw₀_re, hw₀_im] at hbdry
    simp only [smul_eq_mul] at hbdry
    have hres_box := TauCeti.Contour.classicalResidueTheorem_nullHomologous
      (f := g) (S := {p₀}) (U := univ) isOpen_univ
      (fun s hs ↦ (hg_diff s (by simpa using hs.2)).differentiableWithinAt)
      (fun s hs _ ↦ by rw [Finset.mem_singleton] at hs; subst hs; exact hmero_p₀)
      (isPiecewiseC1On_rectBoundary z₀ w₀) (fun _ _ ↦ mem_univ _)
      ((rectBoundary_zero z₀ w₀).trans (rectBoundary_four z₀ w₀).symm)
      (fun t _ hmem ↦ hoff _ (rectBoundary_mem_frontier t) (by simpa using hmem))
      (TauCeti.Contour.isNullHomologous_rectBoundary (subset_univ _))
    have hwp₀ : TauCeti.Contour.windingNumber (rectBoundary z₀ w₀) 0 4 p₀ = 1 := by
      refine TauCeti.Contour.windingNumber_rectBoundary_eq_one ?_
      rw [mem_reProdIm, hz₀_re, hz₀_im, hw₀_re, hw₀_im]
      have habs_im := abs_le.mp hρ_im_hi
      exact ⟨⟨by simp [p₀, u₁]; linarith, by simp [p₀]; linarith⟩,
        ⟨by simp [p₀]; linarith, by simp [p₀]; linarith⟩⟩
    rw [Finset.sum_singleton, hwp₀, hres_p₀, one_mul] at hres_box
    simp only [smul_eq_mul] at hres_box
    rw [hres_box] at hbdry
    have hpi_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have hdiv_pi : (2 * (Real.pi : ℂ) * I)⁻¹ * (2 * (Real.pi : ℂ) * I * res₀) = res₀ := by
      field_simp [hpi_ne]
    have h3_eq : ((3 : ℝ) : ℂ) = (3 : ℂ) := by norm_num
    have hinv_I : (2 * (Real.pi : ℂ) * I)⁻¹ * I = (2 * (Real.pi : ℂ))⁻¹ := by
      rw [mul_inv, mul_assoc, inv_mul_cancel₀ I_ne_zero, mul_one]
    have hscale := congrArg (fun z : ℂ ↦ (2 * (Real.pi : ℂ) * I)⁻¹ * z) hbdry
    rw [hdiv_pi, h3_eq] at hscale
    have hsub1 : (2 * (Real.pi : ℂ) * I)⁻¹ *
        ((((∫ x in u₁..(3 : ℝ), g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
           (∫ x in u₁..(3 : ℝ), g ((x : ℂ) + (R : ℂ) * I))) +
          (I * ∫ y in (-R)..R, g (3 + (y : ℂ) * I))) -
         (I * ∫ y in (-R)..R, g ((u₁ : ℂ) + (y : ℂ) * I))) =
        ((((2 * (Real.pi : ℂ) * I)⁻¹ * I) * ∫ y in (-R)..R, g (3 + (y : ℂ) * I)) -
         (((2 * (Real.pi : ℂ) * I)⁻¹ * I) * ∫ y in (-R)..R, g ((u₁ : ℂ) + (y : ℂ) * I))) -
        (2 * (Real.pi : ℂ) * I)⁻¹ *
          ((∫ x in u₁..(3 : ℝ), g ((x : ℂ) + (R : ℂ) * I)) -
            (∫ x in u₁..(3 : ℝ), g ((x : ℂ) + ((-R : ℝ) : ℂ) * I))) := by
      generalize (∫ x in u₁..(3 : ℝ), g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) = I1
      generalize (∫ x in u₁..(3 : ℝ), g ((x : ℂ) + (R : ℂ) * I)) = I2
      generalize (∫ y in (-R)..R, g (3 + (y : ℂ) * I)) = I3
      generalize (∫ y in (-R)..R, g ((u₁ : ℂ) + (y : ℂ) * I)) = I4
      ring
    rw [hinv_I] at hsub1
    exact hsub1.symm.trans hscale.symm
  set C_box : ℝ := (X : ℝ) * C_z * Real.exp (9 / L + 3 * |lam|)
  have hCbox_nn : 0 ≤ C_box := by dsimp only [C_box]; positivity
  have hhoriz_tendsto : ∀ y0 : ℝ → ℝ, (∀ᶠ R in atTop, |y0 R| = R) →
      Tendsto (fun R : ℝ ↦ ∫ x in u₁..(3 : ℝ), g ((x : ℂ) + (y0 R : ℂ) * I)) atTop (𝓝 0) := by
    intro y0 hy0
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (g := fun R : ℝ ↦ C_box * (2 * R) ^ (3 / 4 : ℝ) *
        Real.exp (-(1 / L) * R ^ 2) * (3 - u₁))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
    · filter_upwards [eventually_ge_atTop (T + 2), hy0] with R hR hy0R
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := C_box * (2 * R) ^ (3 / 4 : ℝ) * Real.exp (-(1 / L) * R ^ 2)) ?_).trans ?_
      · intro x hx
        rw [uIoc_of_le (by linarith : u₁ ≤ 3)] at hx
        set s : ℂ := (x : ℂ) + (y0 R : ℂ) * I
        have hs_re : s.re = x := by simp [s]
        have hs_im : s.im = y0 R := by simp [s]
        have hs_ne : s ≠ 0 := fun h0 ↦ by
          have := congrArg Complex.im h0; rw [hs_im, zero_im] at this
          rw [this, abs_zero] at hy0R; linarith
        have hs_norm1 : (1 : ℝ) ≤ ‖s‖ := by
          calc (1 : ℝ) ≤ R := by linarith
            _ = |y0 R| := hy0R.symm
            _ = |s.im| := by rw [hs_im]
            _ ≤ ‖s‖ := Complex.abs_im_le_norm s
        have hsp_re0 : 0 ≤ (s + ρ).re := by simp [s, u₁] at hx ⊢; linarith [hx.1]
        have hsp_re4 : (s + ρ).re ≤ 4 := by simp [s] at hx ⊢; linarith [hx.2]
        have hsp_im_lo : 1 ≤ |(s + ρ).im| := by
          have htri : |y0 R| - |ρ.im| ≤ |y0 R + ρ.im| := by
            have := abs_sub_abs_le_abs_sub (y0 R) (-ρ.im)
            simpa [sub_neg_eq_add] using this
          simp only [add_im, hs_im]
          linarith [hy0R]
        have hsp_im_hi : |(s + ρ).im| ≤ 2 * R := by
          simp only [add_im, hs_im]
          calc |y0 R + ρ.im| ≤ |y0 R| + |ρ.im| := abs_add_le _ _
            _ ≤ R + T := by linarith
            _ ≤ 2 * R := by linarith
        have hM_le : ‖mollifierPoly X (s + ρ)‖ ≤ (X : ℝ) :=
          norm_mollifierPoly_le_nat X hsp_re0
        have hζ_le : ‖riemannZeta (s + ρ)‖ ≤ C_z * (2 * R) ^ (3 / 4 : ℝ) :=
          (hzeta_strip4 (s + ρ) hsp_re0 hsp_re4 hsp_im_lo).trans
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by linarith) hsp_im_hi (by norm_num)) hCz_pos.le)
        have hx_abs : |x| ≤ 3 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
        have hx2_le : x ^ 2 ≤ 9 := by
          have : |x| ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
          rw [sq_abs] at this; linarith
        have hy_sq : (y0 R) ^ 2 = R ^ 2 := by rw [← sq_abs, hy0R]
        have hre_exp : (s ^ 2 / (L : ℂ) + (lam : ℂ) * s).re =
            (x ^ 2 - (y0 R) ^ 2) / L + lam * x := by
          have hsq : s ^ 2 / (L : ℂ) =
              (((x ^ 2 - (y0 R) ^ 2) / L : ℝ) : ℂ) + (((2 * x * y0 R / L : ℝ) : ℂ)) * I := by
            apply Complex.ext
            · simp [s, sq, div_ofReal_re]
            · simp [s, sq, div_ofReal_im]; ring
          rw [hsq]
          simp only [s, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero]
          ring
        have hlamx : lam * x ≤ 3 * |lam| :=
          (le_abs_self _).trans
            (by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hx_abs (abs_nonneg lam))
        have hexp_le : Real.exp ((s ^ 2 / (L : ℂ) + (lam : ℂ) * s).re) ≤
            Real.exp (9 / L + 3 * |lam|) * Real.exp (-(1 / L) * R ^ 2) := by
          rw [hre_exp, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          rw [hy_sq]
          have : (x ^ 2 - R ^ 2) / L ≤ (9 - R ^ 2) / L :=
            div_le_div_of_nonneg_right (by linarith) hL.le
          have hrhs : 9 / L + 3 * |lam| + -(1 / L) * R ^ 2 = (9 - R ^ 2) / L + 3 * |lam| := by
            ring
          linarith
        dsimp only [g]
        rw [hdslope_ne s hs_ne, norm_mul, norm_mul, norm_div, Complex.norm_exp]
        have h2R_rpow_nn : 0 ≤ C_z * (2 * R) ^ (3 / 4 : ℝ) :=
          mul_nonneg hCz_pos.le (Real.rpow_nonneg (by linarith) _)
        calc ‖mollifierPoly X (s + ρ)‖ * (‖riemannZeta (s + ρ)‖ / ‖s‖) *
              Real.exp ((s ^ 2 / (L : ℂ) + (lam : ℂ) * s).re)
            ≤ (X : ℝ) * (C_z * (2 * R) ^ (3 / 4 : ℝ) / 1) *
                (Real.exp (9 / L + 3 * |lam|) * Real.exp (-(1 / L) * R ^ 2)) := by
              refine mul_le_mul (mul_le_mul hM_le
                (div_le_div₀ h2R_rpow_nn hζ_le zero_lt_one hs_norm1)
                (div_nonneg (norm_nonneg _) (norm_nonneg _)) (Nat.cast_nonneg X))
                hexp_le (Real.exp_nonneg _)
                (mul_nonneg (Nat.cast_nonneg X) (div_nonneg h2R_rpow_nn zero_le_one))
          _ = C_box * (2 * R) ^ (3 / 4 : ℝ) * Real.exp (-(1 / L) * R ^ 2) := by
              dsimp only [C_box]; rw [div_one]; ring
      · have h3u_pos : 0 < 3 - u₁ := by dsimp only [u₁]; linarith
        rw [abs_of_pos h3u_pos]
    · have h3u_pos : 0 < 3 - u₁ := by dsimp only [u₁]; linarith
      have hpow_le : ∀ R : ℝ, 1 ≤ R →
          C_box * (2 * R) ^ (3 / 4 : ℝ) * Real.exp (-(1 / L) * R ^ 2) * (3 - u₁) ≤
            (C_box * 2 * (3 - u₁) * (2 * L)) * Real.exp (-(1 / (2 * L)) * R ^ 2) := by
        intro R hR1
        have h2R_le : (2 * R) ^ (3 / 4 : ℝ) ≤ 2 * R := by
          calc (2 * R) ^ (3 / 4 : ℝ) ≤ (2 * R) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = 2 * R := Real.rpow_one _
        have hR_exp : R * Real.exp (-(1 / L) * R ^ 2) ≤
            (2 * L) * Real.exp (-(1 / (2 * L)) * R ^ 2) := by
          have hlin_exp : R ≤ (2 * L) * Real.exp ((1 / (2 * L)) * R ^ 2) := by
            have h1 := Real.add_one_le_exp ((1 / (2 * L)) * R ^ 2)
            have hR_sq : R ≤ R ^ 2 := by nlinarith
            have h2 : R ≤ (2 * L) * ((1 / (2 * L)) * R ^ 2 + 1) := by
              have : (2 * L) * ((1 / (2 * L)) * R ^ 2 + 1) = R ^ 2 + 2 * L := by
                field_simp [hL.ne']
              linarith
            exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
          calc R * Real.exp (-(1 / L) * R ^ 2)
              ≤ ((2 * L) * Real.exp ((1 / (2 * L)) * R ^ 2)) *
                  Real.exp (-(1 / L) * R ^ 2) :=
                mul_le_mul_of_nonneg_right hlin_exp (Real.exp_nonneg _)
            _ = (2 * L) * Real.exp (-(1 / (2 * L)) * R ^ 2) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        have h1_step : C_box * (2 * R) ^ (3 / 4 : ℝ) * Real.exp (-(1 / L) * R ^ 2) * (3 - u₁) ≤
            C_box * (2 * R) * Real.exp (-(1 / L) * R ^ 2) * (3 - u₁) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2R_le hCbox_nn) (Real.exp_nonneg _)) h3u_pos.le
        have h2_step : (C_box * 2 * (3 - u₁)) * (R * Real.exp (-(1 / L) * R ^ 2)) ≤
            (C_box * 2 * (3 - u₁)) * ((2 * L) * Real.exp (-(1 / (2 * L)) * R ^ 2)) :=
          mul_le_mul_of_nonneg_left hR_exp (mul_nonneg (mul_nonneg hCbox_nn zero_le_two) h3u_pos.le)
        calc C_box * (2 * R) ^ (3 / 4 : ℝ) * Real.exp (-(1 / L) * R ^ 2) * (3 - u₁)
            ≤ C_box * (2 * R) * Real.exp (-(1 / L) * R ^ 2) * (3 - u₁) := h1_step
          _ = (C_box * 2 * (3 - u₁)) * (R * Real.exp (-(1 / L) * R ^ 2)) := by ring
          _ ≤ (C_box * 2 * (3 - u₁)) * ((2 * L) * Real.exp (-(1 / (2 * L)) * R ^ 2)) := h2_step
          _ = (C_box * 2 * (3 - u₁) * (2 * L)) * Real.exp (-(1 / (2 * L)) * R ^ 2) := by ring
      have hsq_top : Tendsto (fun R : ℝ ↦ R ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      have hneg_bot : Tendsto (fun R : ℝ ↦ -(1 / (2 * L)) * R ^ 2) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith [one_div_pos.mpr (by linarith : 0 < 2 * L)])
          hsq_top
      have hexp_0 : Tendsto (fun R : ℝ ↦ Real.exp (-(1 / (2 * L)) * R ^ 2)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hneg_bot
      refine squeeze_zero'
        (by
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
          exact mul_nonneg (mul_nonneg (mul_nonneg hCbox_nn
            (Real.rpow_nonneg (by linarith) _)) (Real.exp_nonneg _)) h3u_pos.le)
        (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1; exact hpow_le R hR1) ?_
      simpa using (hexp_0.const_mul (C_box * 2 * (3 - u₁) * (2 * L))).congr (fun R ↦ by ring_nf)
  have hline_int : ∀ u : ℝ, u ≠ 0 → 0 ≤ u + ρ.re → u + ρ.re < 1 ∨ 2 ≤ u + ρ.re →
      u + ρ.re ≤ 4 → Integrable (fun y : ℝ ↦ g ((u : ℂ) + (y : ℂ) * I)) volume :=
    fun u hu hu0 hu_strip hu4 ↦ integrable_mollifier_line hCz_pos hzeta_strip4 hzeta_near1
      hL hρ_zero hρ_im_hi hu hu0 hu_strip hu4
  have hlim_3 : Tendsto (fun R : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ *
      ∫ y in (-R)..R, g ((3 : ℂ) + (y : ℂ) * I)) atTop
      (𝓝 ((2 * (Real.pi : ℂ))⁻¹ * ∫ y : ℝ, g ((3 : ℂ) + (y : ℂ) * I))) :=
    (intervalIntegral_tendsto_integral
      (hline_int 3 (by norm_num) (by linarith) (Or.inr (by linarith)) (by linarith))
      tendsto_neg_atTop_atBot tendsto_id).const_mul _
  have hlim_u1 : Tendsto (fun R : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ *
      ∫ y in (-R)..R, g ((u₁ : ℂ) + (y : ℂ) * I)) atTop
      (𝓝 ((2 * (Real.pi : ℂ))⁻¹ * ∫ y : ℝ, g ((u₁ : ℂ) + (y : ℂ) * I))) :=
    (intervalIntegral_tendsto_integral
      (hline_int u₁ hu₁_neg.ne (by dsimp only [u₁]; linarith)
        (Or.inl (by dsimp only [u₁]; linarith)) (by dsimp only [u₁]; linarith))
      tendsto_neg_atTop_atBot tendsto_id).const_mul _
  have hhoriz_top := hhoriz_tendsto (fun R ↦ R) (by
    filter_upwards [eventually_ge_atTop (T + 1)] with R hR
    exact abs_of_pos (by linarith))
  have hhoriz_bot := hhoriz_tendsto (fun R ↦ -R) (by
    filter_upwards [eventually_ge_atTop (T + 1)] with R hR
    rw [abs_neg, abs_of_pos (by linarith)])
  have hlim_lhs :=
    (hlim_3.sub hlim_u1).sub ((hhoriz_top.sub hhoriz_bot).const_mul ((2 * (Real.pi : ℂ) * I)⁻¹))
  have hlim_const : Tendsto (fun R : ℝ ↦
      (((2 * (Real.pi : ℂ))⁻¹ * ∫ y in (-R)..R, g ((3 : ℂ) + (y : ℂ) * I)) -
       ((2 * (Real.pi : ℂ))⁻¹ * ∫ y in (-R)..R, g ((u₁ : ℂ) + (y : ℂ) * I))) -
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        ((∫ x in u₁..(3 : ℝ), g ((x : ℂ) + (R : ℂ) * I)) -
          (∫ x in u₁..(3 : ℝ), g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)))) atTop (𝓝 res₀) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [eventually_ge_atTop (T + 1)] with R hR; exact (hrect R hR).symm)
  have heq_lim := tendsto_nhds_unique hlim_lhs hlim_const
  simp only [sub_self, mul_zero, sub_zero] at heq_lim
  have hmoll_eq : mollifierGaussIntegral X L lam ρ =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ y : ℝ, g ((3 : ℂ) + (y : ℂ) * I) := by
    rw [mollifierGaussIntegral_def]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hs3 : (3 : ℂ) + (y : ℂ) * I ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this
    dsimp only [g]
    rw [hdslope_ne _ hs3]
    ring
  rw [hmoll_eq]
  exact eq_add_of_sub_eq heq_lim

end Papers.arxiv_2310_04544
