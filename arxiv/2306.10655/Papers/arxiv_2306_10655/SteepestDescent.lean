module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
N. S. Witte, "An Infinite Product of the Incomplete Beta Function-type Hypergeometric Function and
its Probabilistic Origins", arXiv:2306.10655v2, https://arxiv.org/abs/2306.10655. Original
paper copyright (c) 2023 N. S. Witte, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2306_10655.Basic

import PaperLib.Analysis.SpecialFunctions.GammaRatioAsymp
import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Papers.arxiv_2306_10655.GrowthBounds
import Papers.arxiv_2306_10655.SuperExponentialBridge

/-!
# Saddle-Point Upper Bounds and Large-Order Steepest-Descent Asymptotics (`arXiv:2306.10655v2`)

Formalization of Section 4 Propositions 4.4 and 4.5 (`\label{tUpperBounds}` through
`\label{tLargeOrder}`) from N. S. Witte, *An Infinite Product of the Incomplete Beta Function-type
Hypergeometric Function and its Probabilistic Origins*
(`2f1_products_v-4.tex`, `arXiv:2306.10655v2`, lines 1192--1270),
together with verified errata disproofs and repaired asymptotics for `\label{tSteepDescent}` and
`\label{tAsymptotic}` under standard Lean axioms.

## Main declarations

- **Proposition 4.4**:
  `r0Sup`, `r0Sup_def`, `r0Sup_add_div_eq_lambertW`, `r0Sup_pos`, `r0Sup_lt_log_inv`,
  `alpha_mul_exp_r0Sup`, `eq_r0Sup_iff`, `mul_div_lt_r0Sup`, `abs_tCoeff_le_tMinSup`,
  `r0Sup_sub_log_inv_isBigO`, `exists_exp_r0Sup_eq_div_add_isBigO`,
  `exp_r0Sup_sub_approx_isBigO`.
- **Proposition 4.5 critical point and phase derivatives**:
  `z0Critical`, `z0Critical_def`, `z0Critical_add_div_eq_lambertW`, `z0Critical_pos`,
  `z0Critical_lt_log_inv`, `z0Critical_saddle_eq`, `steepDescentPhase`, `steepDescentPhase_def`,
  `deriv_steepDescentPhase_z0Critical`, `secondDeriv_steepDescentPhase_z0Critical`.
- **Large-order asymptotics**:
  `tCoeff_isEquivalent_tLargeOrder`, `tRootGrowth_isEquivalent`,
  `tCoeff_isEquivalent_factorial_corrected`, `tCoeff_isEquivalent_steepDescent_repaired`.
- **Errata disproofs**:
  `tSteepDescentExpr`, `tSteepDescentExpr_def`, `tAsymptoticExpr`, `tAsymptoticExpr_def`,
  `tendsto_tSteepDescentExpr_div_tCoeff`, `not_tCoeff_isEquivalent_tSteepDescentExpr_of_pos`,
  `not_tCoeff_isEquivalent_tSteepDescentExpr`, `tendsto_tAsymptoticExpr_div_tCoeff`,
  `not_tCoeff_isEquivalent_tAsymptoticExpr`.

## Source correspondence

Source file: `2f1_products_v-4.tex` (`arXiv:2306.10655v2`):
- Proposition 4.4 (`\label{tUpperBounds}`, lines 1192--1226):
  `r0Sup`, `alpha_mul_exp_r0Sup`, `mul_div_lt_r0Sup`, `abs_tCoeff_le_tMinSup`,
  `exists_exp_r0Sup_eq_div_add_isBigO`, `exp_r0Sup_sub_approx_isBigO`.
- Proposition 4.5 (`\label{tSteepDescent}`, lines 1228--1270):
  `z0Critical`, `deriv_steepDescentPhase_z0Critical`,
  `secondDeriv_steepDescentPhase_z0Critical`, `tSteepDescentExpr`, `tAsymptoticExpr`,
  `tRootGrowth_isEquivalent`, `tCoeff_isEquivalent_tLargeOrder`,
  `tCoeff_isEquivalent_factorial_corrected`, `tCoeff_isEquivalent_steepDescent_repaired`.

## Formalization Notes

- `\label{tSteepDescent}` (line 1231) omits the factor `γ^(-n)` and incurs a Stirling factor
  `exp γ * Γ(γ) * γ^(1/2 - γ) / √(2π) > 1`; the ratio `γ^(-n) * tSteepDescentExpr / tCoeff`
  converges to `exp γ * Γ(γ) * γ^(1/2 - γ) / √(2π)` (`tendsto_tSteepDescentExpr_div_tCoeff`),
  refuting asymptotic equivalence for all `0 < α < 1` and `0 < γ`
  (`not_tCoeff_isEquivalent_tSteepDescentExpr_of_pos`,
  `not_tCoeff_isEquivalent_tSteepDescentExpr`).
- `\label{tAsymptotic}` (line 1243) differs from the true factorial asymptotic
  (`tCoeff_isEquivalent_factorial_corrected`) by the constant factor
  `Γ(γ) / (√(2π) * γ^(γ - 1/2))` (`tendsto_tAsymptoticExpr_div_tCoeff`), which is `1 / √(2π) ≠ 1`
  at `γ = 1` (`not_tCoeff_isEquivalent_tAsymptoticExpr`).
-/

public section

namespace Papers.arxiv_2306_10655

open Filter Asymptotics MeasureTheory Set
open scoped Topology

/-! ### 1. Saddle-point radius `r0Sup`, bracket bounds, and circle-integral upper bound -/

/-- Optimal circular-contour radius minimizing `r^(-n) * (1 - α * exp r)^(-γ)`, expressed via the
principal branch of the Lambert `W` function. -/
noncomputable def r0Sup (α γ : ℝ) (n : ℕ) : ℝ :=
  Real.lambertW ((n : ℝ) / (α * γ) * Real.exp ((n : ℝ) / γ)) - (n : ℝ) / γ

/-- Unfolding identity for `r0Sup`. -/
theorem r0Sup_def (α γ : ℝ) (n : ℕ) :
    r0Sup α γ n = Real.lambertW ((n : ℝ) / (α * γ) * Real.exp ((n : ℝ) / γ)) - (n : ℝ) / γ := by
  rfl

/-- Lambert-`W` defining equation `r0Sup α γ n + n / γ = W_0((n / (α * γ)) * exp (n / γ))`. -/
theorem r0Sup_add_div_eq_lambertW (α γ : ℝ) (n : ℕ) :
    r0Sup α γ n + (n : ℝ) / γ = Real.lambertW ((n : ℝ) / (α * γ) * Real.exp ((n : ℝ) / γ)) := by
  rw [r0Sup_def, sub_add_cancel]

/-- For `0 < α < 1`, `0 < γ`, and `1 ≤ n`, the saddle radius `r0Sup α γ n` is strictly positive. -/
theorem r0Sup_pos {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) :
    0 < r0Sup α γ n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hw0 : (0 : ℝ) < (n : ℝ) / γ := div_pos hn_pos hγ
  have harg_gt : (n : ℝ) / γ * Real.exp ((n : ℝ) / γ) <
      (n : ℝ) / (α * γ) * Real.exp ((n : ℝ) / γ) := by
    refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
    rw [div_lt_div_iff₀ hγ (mul_pos hα0 hγ)]
    nlinarith [mul_pos hn_pos hγ]
  have hge_neg : -Real.exp (-1) ≤ (n : ℝ) / γ * Real.exp ((n : ℝ) / γ) := by
    have h1 : (0 : ℝ) ≤ (n : ℝ) / γ * Real.exp ((n : ℝ) / γ) := by positivity
    linarith [Real.exp_pos (-1 : ℝ)]
  have hlt := Real.lambertW_strictMonoOn hge_neg (hge_neg.trans harg_gt.le) harg_gt
  rw [Real.lambertW_mul_exp_self (by linarith : (-1 : ℝ) ≤ (n : ℝ) / γ)] at hlt
  rw [r0Sup_def]
  linarith

/-- For `0 < α < 1`, `0 < γ`, and `1 ≤ n`, the saddle radius satisfies
`r0Sup α γ n < Real.log α⁻¹`. -/
theorem r0Sup_lt_log_inv {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) :
    r0Sup α γ n < Real.log α⁻¹ := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hL : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hα0, hα1⟩)
  set w : ℝ := Real.log α⁻¹ + (n : ℝ) / γ
  have hw_pos : 0 < w := by positivity
  have harg_lt : (n : ℝ) / (α * γ) * Real.exp ((n : ℝ) / γ) < w * Real.exp w := by
    have hexp_w : Real.exp w = α⁻¹ * Real.exp ((n : ℝ) / γ) := by
      dsimp [w]
      rw [Real.exp_add, Real.exp_log (inv_pos.mpr hα0)]
    rw [hexp_w, ← mul_assoc]
    refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
    have h1 : (n : ℝ) / (α * γ) = (n : ℝ) / γ * α⁻¹ := by field_simp [hα0.ne', hγ.ne']
    rw [h1]
    exact mul_lt_mul_of_pos_right (by dsimp [w]; linarith) (inv_pos.mpr hα0)
  have hge_neg : -Real.exp (-1) ≤ (n : ℝ) / (α * γ) * Real.exp ((n : ℝ) / γ) := by
    have h1 : (0 : ℝ) ≤ (n : ℝ) / (α * γ) * Real.exp ((n : ℝ) / γ) := by positivity
    linarith [Real.exp_pos (-1 : ℝ)]
  have hlt := Real.lambertW_strictMonoOn hge_neg (hge_neg.trans harg_lt.le) harg_lt
  rw [Real.lambertW_mul_exp_self (by linarith : (-1 : ℝ) ≤ w)] at hlt
  rw [r0Sup_def]
  dsimp [w] at hlt
  linarith

/-- Saddle-point equation `α * exp (r0Sup α γ n) = n / (n + γ * r0Sup α γ n)`. -/
theorem alpha_mul_exp_r0Sup {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) {n : ℕ}
    (hn : 1 ≤ n) :
    α * Real.exp (r0Sup α γ n) = (n : ℝ) / ((n : ℝ) + γ * r0Sup α γ n) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hr0 := r0Sup_pos hα0 hα1 hγ hn
  set X : ℝ := (n : ℝ) / (α * γ) * Real.exp ((n : ℝ) / γ)
  have hX_ge : -Real.exp (-1) ≤ X := by
    have hX0 : 0 ≤ X := by positivity
    linarith [Real.exp_pos (-1 : ℝ)]
  have hW := Real.lambertW_mul_exp hX_ge
  rw [← r0Sup_add_div_eq_lambertW α γ n, Real.exp_add] at hW
  have hmul : (r0Sup α γ n + (n : ℝ) / γ) * Real.exp (r0Sup α γ n) = (n : ℝ) / (α * γ) := by
    apply mul_right_cancel₀ (Real.exp_pos ((n : ℝ) / γ)).ne'
    dsimp [X] at hW
    linarith [show (r0Sup α γ n + (n : ℝ) / γ) * Real.exp (r0Sup α γ n) * Real.exp ((n : ℝ) / γ) =
      (r0Sup α γ n + (n : ℝ) / γ) * (Real.exp (r0Sup α γ n) * Real.exp ((n : ℝ) / γ)) by ring]
  have hden : (n : ℝ) + γ * r0Sup α γ n ≠ 0 := by positivity
  rw [eq_div_iff hden]
  have h1 : α * γ * ((r0Sup α γ n + (n : ℝ) / γ) * Real.exp (r0Sup α γ n)) = (n : ℝ) := by
    rw [hmul]; field_simp [hα0.ne', hγ.ne']
  have h2 : α * γ * ((r0Sup α γ n + (n : ℝ) / γ) * Real.exp (r0Sup α γ n)) =
      α * Real.exp (r0Sup α γ n) * ((n : ℝ) + γ * r0Sup α γ n) := by
    field_simp [hγ.ne']; ring
  linarith

/-- Uniqueness characterization of `r0Sup α γ n` among positive radii solving the saddle equation.
-/
theorem eq_r0Sup_iff {α γ r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n)
    (hr : 0 < r) :
    α * Real.exp r = (n : ℝ) / ((n : ℝ) + γ * r) ↔ r = r0Sup α γ n := by
  constructor
  · intro h
    have hn_pos : (0 : ℝ) < n := by positivity
    have hden : (n : ℝ) + γ * r ≠ 0 := by positivity
    have hmul : α * Real.exp r * ((n : ℝ) + γ * r) = (n : ℝ) := (eq_div_iff hden).mp h
    set X : ℝ := (n : ℝ) / (α * γ) * Real.exp ((n : ℝ) / γ)
    have hX_ge : -Real.exp (-1) ≤ X := by
      have hX0 : 0 ≤ X := by positivity
      linarith [Real.exp_pos (-1 : ℝ)]
    have hw_ge : (-1 : ℝ) ≤ r + (n : ℝ) / γ := by
      have : 0 < r + (n : ℝ) / γ := by positivity
      linarith
    have hW_eq : (r + (n : ℝ) / γ) * Real.exp (r + (n : ℝ) / γ) = X := by
      dsimp [X]
      rw [Real.exp_add]
      have hstep : (r + (n : ℝ) / γ) * Real.exp r = (n : ℝ) / (α * γ) := by
        rw [eq_div_iff (mul_pos hα0 hγ).ne']
        have halg : (r + (n : ℝ) / γ) * Real.exp r * (α * γ) =
            α * Real.exp r * ((n : ℝ) + γ * r) := by field_simp [hγ.ne']; ring
        rw [halg, hmul]
      calc
        (r + (n : ℝ) / γ) * (Real.exp r * Real.exp ((n : ℝ) / γ))
            = ((r + (n : ℝ) / γ) * Real.exp r) * Real.exp ((n : ℝ) / γ) := by ring
        _ = (n : ℝ) / (α * γ) * Real.exp ((n : ℝ) / γ) := by rw [hstep]
    have hlam := (Real.lambertW_eq_iff hX_ge hw_ge).mpr hW_eq
    rw [r0Sup_def]
    dsimp [X] at hlam
    linarith
  · rintro rfl
    exact alpha_mul_exp_r0Sup hα0 hα1 hγ hn

/-- Elementary lower bracket bound `(n / (n + γ)) * log α⁻¹ < r0Sup α γ n` for `0 < α < 1`,
`0 < γ`, and `1 ≤ n`. -/
theorem mul_div_lt_r0Sup {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) / ((n : ℝ) + γ)) * Real.log α⁻¹ < r0Sup α γ n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hr0 := r0Sup_pos hα0 hα1 hγ hn
  set u : ℝ := γ * r0Sup α γ n / (n : ℝ)
  have hu_pos : 0 < u := by positivity
  have h1u_lt : 1 + u < Real.exp u := by linarith [Real.add_one_lt_exp hu_pos.ne']
  have hinv_gt : Real.exp (-u) < (1 + u)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_strictAnti₀ (by positivity) h1u_lt
  have hsaddle : α * Real.exp (r0Sup α γ n) = (1 + u)⁻¹ := by
    rw [alpha_mul_exp_r0Sup hα0 hα1 hγ hn]
    dsimp [u]
    field_simp [hn_pos.ne', (by positivity : (n : ℝ) + γ * r0Sup α γ n ≠ 0)]
  have hexp_gt : α⁻¹ < Real.exp (r0Sup α γ n + u) := by
    rw [Real.exp_add]
    have h1 : Real.exp (-u) < α * Real.exp (r0Sup α γ n) := hsaddle ▸ hinv_gt
    have h2 : 1 < α * (Real.exp (r0Sup α γ n) * Real.exp u) := by
      have hmul := mul_lt_mul_of_pos_right h1 (Real.exp_pos u)
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      linarith
    have h3 := mul_lt_mul_of_pos_left h2 (inv_pos.mpr hα0)
    rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ hα0.ne', one_mul] at h3
  have hlog_lt : Real.log α⁻¹ < r0Sup α γ n + u := by
    rw [Real.log_lt_iff_lt_exp (inv_pos.mpr hα0)]
    exact hexp_gt
  have hfactor : r0Sup α γ n + u = (((n : ℝ) + γ) / (n : ℝ)) * r0Sup α γ n := by
    dsimp [u]; field_simp [hn_pos.ne']
  rw [hfactor] at hlog_lt
  have hmul := mul_lt_mul_of_pos_left hlog_lt (div_pos hn_pos (by positivity : 0 < (n : ℝ) + γ))
  have hcancel : (n : ℝ) / ((n : ℝ) + γ) * (((n : ℝ) + γ) / (n : ℝ) * r0Sup α γ n) =
      r0Sup α γ n := by
    field_simp [hn_pos.ne', (by positivity : (n : ℝ) + γ ≠ 0)]
  rwa [hcancel] at hmul

/-- Circle-integral saddle-point upper bound on `|tCoeff α γ n|` for `0 < α < 1`, `0 < γ`, and
`1 ≤ n`. -/
theorem abs_tCoeff_le_tMinSup {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) {n : ℕ}
    (hn : 1 ≤ n) :
    |tCoeff α γ n| ≤
      (1 - α) ^ γ * (n.factorial : ℝ) * (γ * r0Sup α γ n) ^ (-(n : ℝ) - γ) *
        ((n : ℝ) + γ * r0Sup α γ n) ^ γ := by
  set r : ℝ := r0Sup α γ n
  have hr0 : 0 < r := r0Sup_pos hα0 hα1 hγ hn
  have hr_lt : r < Real.log α⁻¹ := r0Sup_lt_log_inv hα0 hα1 hγ hn
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hαer_lt : α * Real.exp r < 1 := by
    calc
      α * Real.exp r < α * Real.exp (Real.log α⁻¹) :=
        mul_lt_mul_of_pos_left (Real.exp_strictMono hr_lt) hα0
      _ = 1 := by rw [Real.exp_log (inv_pos.mpr hα0), mul_inv_cancel₀ hα0.ne']
  have h1αer : 0 < 1 - α * Real.exp r := sub_pos.mpr hαer_lt
  have hcirc := tCoeff_eq_circleIntegral hα0 hα1 hγ hr0 hr_lt n
  have hnorm_eq : |tCoeff α γ n| =
      (1 - α) ^ γ * (γ ^ n)⁻¹ * ((n.factorial : ℝ) / (2 * Real.pi)) *
        ‖∮ z in C(0, r), (1 / z ^ (n + 1)) • tAuxGenFun α γ z‖ := by
    have hnorm := congrArg norm hcirc
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_pow, norm_neg, norm_one, one_pow, one_mul, ← Complex.ofReal_cpow h1α.le,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos h1α γ).le,
      norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hγ.le,
      norm_div, Complex.norm_natCast, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one] at hnorm
    exact hnorm
  have hbound_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) r,
      ‖(1 / z ^ (n + 1)) • tAuxGenFun α γ z‖ ≤
        (r ^ (n + 1))⁻¹ * (1 - α * Real.exp r) ^ (-γ) := by
    intro z hz
    have hznorm : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hαexp_le : ‖(α : ℂ) * Complex.exp z‖ ≤ α * Real.exp r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0.le, Complex.norm_exp]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans_eq hznorm)) hα0.le
    have h1sub_ge : 1 - α * Real.exp r ≤ ‖1 - (α : ℂ) * Complex.exp z‖ := by
      have htri : ‖(1 : ℂ)‖ - ‖(α : ℂ) * Complex.exp z‖ ≤ ‖1 - (α : ℂ) * Complex.exp z‖ :=
        norm_sub_norm_le 1 ((α : ℂ) * Complex.exp z)
      rw [norm_one] at htri
      linarith
    have haux_le : ‖tAuxGenFun α γ z‖ ≤ (1 - α * Real.exp r) ^ (-γ) := by
      rw [tAuxGenFun_def, show -(γ : ℂ) = ((-γ : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real]
      exact Real.rpow_le_rpow_of_nonpos h1αer h1sub_ge (by linarith)
    rw [smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, hznorm, one_div]
    exact mul_le_mul_of_nonneg_left haux_le (inv_nonneg.mpr (pow_nonneg hr0.le _))
  have hint_le : ‖∮ z in C(0, r), (1 / z ^ (n + 1)) • tAuxGenFun α γ z‖ ≤
      2 * Real.pi * r * ((r ^ (n + 1))⁻¹ * (1 - α * Real.exp r) ^ (-γ)) :=
    circleIntegral.norm_integral_le_of_norm_le_const hr0.le hbound_sphere
  have hsaddle : 1 - α * Real.exp r = (γ * r) / ((n : ℝ) + γ * r) := by
    have hs : α * Real.exp r = (n : ℝ) / ((n : ℝ) + γ * r) := alpha_mul_exp_r0Sup hα0 hα1 hγ hn
    rw [hs]
    have hden : (n : ℝ) + γ * r ≠ 0 := by positivity
    field_simp [hden]; ring
  have hrpow_eq : (1 - α * Real.exp r) ^ (-γ) = (γ * r) ^ (-γ) * ((n : ℝ) + γ * r) ^ γ := by
    rw [hsaddle, Real.div_rpow (by positivity) (by positivity),
      div_eq_mul_inv, ← Real.rpow_neg (by positivity), neg_neg]
  have hcomb : (γ ^ n)⁻¹ * (r ^ n)⁻¹ * (γ * r) ^ (-γ) = (γ * r) ^ (-(n : ℝ) - γ) := by
    rw [show -(n : ℝ) - γ = -(n : ℝ) + (-γ) by ring, Real.rpow_add (mul_pos hγ hr0),
      Real.rpow_neg (mul_pos hγ hr0).le (n : ℝ), Real.rpow_natCast, mul_pow, mul_inv]
  have hpi_ne : 2 * Real.pi ≠ 0 := by positivity
  calc
    |tCoeff α γ n|
        = (1 - α) ^ γ * (γ ^ n)⁻¹ * ((n.factorial : ℝ) / (2 * Real.pi)) *
            ‖∮ z in C(0, r), (1 / z ^ (n + 1)) • tAuxGenFun α γ z‖ := hnorm_eq
    _ ≤ (1 - α) ^ γ * (γ ^ n)⁻¹ * ((n.factorial : ℝ) / (2 * Real.pi)) *
          (2 * Real.pi * r * ((r ^ (n + 1))⁻¹ * (1 - α * Real.exp r) ^ (-γ))) := by gcongr
    _ = (1 - α) ^ γ * (n.factorial : ℝ) * ((γ ^ n)⁻¹ * (r ^ n)⁻¹ * (γ * r) ^ (-γ)) *
          ((n : ℝ) + γ * r) ^ γ := by
        rw [hrpow_eq, pow_succ, mul_inv]
        field_simp [hpi_ne, hr0.ne', hγ.ne']
    _ = (1 - α) ^ γ * (n.factorial : ℝ) * (γ * r) ^ (-(n : ℝ) - γ) *
          ((n : ℝ) + γ * r) ^ γ := by rw [hcomb]

/-! ### 2. Third-order asymptotic expansion of `r0Sup` and `α * exp (r0Sup)` -/

private lemma log_one_add_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u - Real.log (1 + u) ∧ u - Real.log (1 + u) ≤ u ^ 2 := by
  have h1u : 0 < 1 + u := by linarith
  have hle : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos h1u]
  have hge : u / (1 + u) ≤ Real.log (1 + u) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
    rw [Real.log_inv] at h1
    have halg : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by field_simp [h1u.ne']; ring
    linarith
  refine ⟨by linarith, ?_⟩
  have hdiff : u - u / (1 + u) = u ^ 2 / (1 + u) := by field_simp [h1u.ne']; ring
  have hsq : u ^ 2 / (1 + u) ≤ u ^ 2 :=
    div_le_self (sq_nonneg u) (by linarith)
  linarith

private lemma log_inv_sub_r0Sup_eq {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ)
    {n : ℕ} (hn : 1 ≤ n) :
    Real.log α⁻¹ - r0Sup α γ n = Real.log (1 + γ * r0Sup α γ n / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hr0 := r0Sup_pos hα0 hα1 hγ hn
  have hsaddle := alpha_mul_exp_r0Sup hα0 hα1 hγ hn
  have hexp : Real.exp (Real.log α⁻¹ - r0Sup α γ n) = 1 + γ * r0Sup α γ n / (n : ℝ) := by
    rw [Real.exp_sub, Real.exp_log (inv_pos.mpr hα0)]
    have hinv : (α * Real.exp (r0Sup α γ n))⁻¹ = ((n : ℝ) + γ * r0Sup α γ n) / (n : ℝ) := by
      rw [hsaddle, inv_div]
    calc
      α⁻¹ / Real.exp (r0Sup α γ n) = (α * Real.exp (r0Sup α γ n))⁻¹ := by
        rw [div_eq_mul_inv, mul_inv]
      _ = ((n : ℝ) + γ * r0Sup α γ n) / (n : ℝ) := hinv
      _ = 1 + γ * r0Sup α γ n / (n : ℝ) := by field_simp [hn_pos.ne']
  rw [← hexp, Real.log_exp]

private lemma r0Sup_second_order_bounds {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ)
    {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ r0Sup α γ n - Real.log α⁻¹ * (1 - γ / (n : ℝ)) ∧
      r0Sup α γ n - Real.log α⁻¹ * (1 - γ / (n : ℝ)) ≤
        γ ^ 2 * Real.log α⁻¹ * (1 + Real.log α⁻¹) * ((n : ℝ)⁻¹ ^ 2) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hr0 := r0Sup_pos hα0 hα1 hγ hn
  have hr_lt := r0Sup_lt_log_inv hα0 hα1 hγ hn
  have hL : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hα0, hα1⟩)
  set L : ℝ := Real.log α⁻¹
  set u : ℝ := γ * r0Sup α γ n / (n : ℝ)
  have hu_pos : 0 < u := by positivity
  have hlog_eq := log_inv_sub_r0Sup_eq hα0 hα1 hγ hn
  obtain ⟨hlog0, hlog2⟩ := log_one_add_bounds hu_pos.le
  have hsplit : r0Sup α γ n - L * (1 - γ / (n : ℝ)) =
      γ * (L - r0Sup α γ n) / (n : ℝ) + (u - Real.log (1 + u)) := by
    have h1 : L - r0Sup α γ n = Real.log (1 + u) := hlog_eq
    dsimp [u]
    linear_combination -h1
  have hdiff_le : L - r0Sup α γ n ≤ γ * L / (n : ℝ) := by
    have h1 : L - r0Sup α γ n ≤ u := by linarith [hlog_eq, hlog0]
    exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr_lt.le hγ.le) hn_pos.le)
  have hu_le : u ≤ γ * L / (n : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr_lt.le hγ.le) hn_pos.le
  rw [hsplit]
  refine ⟨add_nonneg (div_nonneg (mul_nonneg hγ.le (sub_nonneg.mpr hr_lt.le)) hn_pos.le) hlog0, ?_⟩
  have hterm1 : γ * (L - r0Sup α γ n) / (n : ℝ) ≤ γ ^ 2 * L * ((n : ℝ)⁻¹ ^ 2) := by
    calc
      γ * (L - r0Sup α γ n) / (n : ℝ)
          ≤ γ * (γ * L / (n : ℝ)) / (n : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_le hγ.le) hn_pos.le
      _ = γ ^ 2 * L * ((n : ℝ)⁻¹ ^ 2) := by field_simp [hn_pos.ne']
  have hterm2 : u - Real.log (1 + u) ≤ γ ^ 2 * L ^ 2 * ((n : ℝ)⁻¹ ^ 2) := by
    calc
      u - Real.log (1 + u) ≤ u ^ 2 := hlog2
      _ ≤ (γ * L / (n : ℝ)) ^ 2 := sq_le_sq' (by linarith) hu_le
      _ = γ ^ 2 * L ^ 2 * ((n : ℝ)⁻¹ ^ 2) := by field_simp [hn_pos.ne']
  linarith

/-- Second-order expansion of `r0Sup α γ n`: `r0Sup α γ n = log α⁻¹ * (1 - γ / n) + O(n⁻²)`. -/
theorem r0Sup_sub_log_inv_isBigO {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) :
    (fun n : ℕ ↦ r0Sup α γ n - Real.log α⁻¹ * (1 - γ / (n : ℝ))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 2) := by
  have hL : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hα0, hα1⟩)
  refine Asymptotics.IsBigO.of_bound (γ ^ 2 * Real.log α⁻¹ * (1 + Real.log α⁻¹)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨h0, hhi⟩ := r0Sup_second_order_bounds hα0 hα1 hγ hn
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (sq_nonneg _)]
  exact hhi

/-- Third-order rational representation of `α * exp (r0Sup α γ n)` with an `O(n⁻²)` error term
inside the denominator. -/
theorem exists_exp_r0Sup_eq_div_add_isBigO {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) :
    ∃ δ : ℕ → ℝ, δ =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 2) ∧
      ∀ᶠ n in atTop,
        α * Real.exp (r0Sup α γ n) =
          (n : ℝ) / ((n : ℝ) - γ * Real.log α * (1 - γ / (n : ℝ) + δ n)) := by
  have hL : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hα0, hα1⟩)
  refine ⟨fun n ↦ r0Sup α γ n / Real.log α⁻¹ - (1 - γ / (n : ℝ)), ?_, ?_⟩
  · have hO := (r0Sup_sub_log_inv_isBigO hα0 hα1 hγ).const_mul_left (Real.log α⁻¹)⁻¹
    refine hO.congr' ?_ EventuallyEq.rfl
    filter_upwards with n
    rw [mul_sub, ← div_eq_inv_mul, inv_mul_cancel_left₀ hL.ne']
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [alpha_mul_exp_r0Sup hα0 hα1 hγ hn]
    congr 1
    have hlog : -Real.log α = Real.log α⁻¹ := by rw [Real.log_inv]
    have hcancel : Real.log α⁻¹ * (1 - γ / (n : ℝ) +
        (r0Sup α γ n / Real.log α⁻¹ - (1 - γ / (n : ℝ)))) = r0Sup α γ n := by
      rw [add_sub_cancel, mul_div_cancel₀ _ hL.ne']
    calc
      (n : ℝ) + γ * r0Sup α γ n
          = (n : ℝ) + γ * (Real.log α⁻¹ * (1 - γ / (n : ℝ) +
              (r0Sup α γ n / Real.log α⁻¹ - (1 - γ / (n : ℝ))))) := by rw [hcancel]
      _ = (n : ℝ) - γ * Real.log α * (1 - γ / (n : ℝ) +
            (r0Sup α γ n / Real.log α⁻¹ - (1 - γ / (n : ℝ)))) := by rw [← hlog]; ring

/-- Explicit `O(n⁻³)` approximation error between `α * exp (r0Sup α γ n)` and its truncated
third-order rational approximant. -/
theorem exp_r0Sup_sub_approx_isBigO {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) :
    (fun n : ℕ ↦ α * Real.exp (r0Sup α γ n) -
        (n : ℝ) / ((n : ℝ) - γ * Real.log α * (1 - γ / (n : ℝ)))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 3) := by
  have hL : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hα0, hα1⟩)
  set L : ℝ := Real.log α⁻¹
  refine Asymptotics.IsBigO.of_bound (γ ^ 3 * L * (1 + L)) ?_
  filter_upwards [eventually_ge_atTop (⌈γ⌉₊ + 1)] with n hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hγ_le_n : γ ≤ (n : ℝ) := by
    have h1 : (⌈γ⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
    linarith [Nat.le_ceil γ]
  have hr0 := r0Sup_pos hα0 hα1 hγ hn1
  obtain ⟨h0, hhi⟩ := r0Sup_second_order_bounds hα0 hα1 hγ hn1
  have h1sub_nn : 0 ≤ 1 - γ / (n : ℝ) := sub_nonneg.mpr ((div_le_one hn_pos).mpr hγ_le_n)
  have hlog : -Real.log α = L := by dsimp [L]; rw [Real.log_inv]
  have hden2_eq : (n : ℝ) - γ * Real.log α * (1 - γ / (n : ℝ)) =
      (n : ℝ) + γ * L * (1 - γ / (n : ℝ)) := by rw [← hlog]; ring
  have hden1_ge : (n : ℝ) ≤ (n : ℝ) + γ * r0Sup α γ n := by linarith [mul_pos hγ hr0]
  have hden2_ge : (n : ℝ) ≤ (n : ℝ) + γ * L * (1 - γ / (n : ℝ)) := by
    linarith [mul_nonneg (mul_nonneg hγ.le hL.le) h1sub_nn]
  have hden1_pos : 0 < (n : ℝ) + γ * r0Sup α γ n := hn_pos.trans_le hden1_ge
  have hden2_pos : 0 < (n : ℝ) + γ * L * (1 - γ / (n : ℝ)) := hn_pos.trans_le hden2_ge
  rw [alpha_mul_exp_r0Sup hα0 hα1 hγ hn1, hden2_eq]
  have hsub : (n : ℝ) / ((n : ℝ) + γ * r0Sup α γ n) -
      (n : ℝ) / ((n : ℝ) + γ * L * (1 - γ / (n : ℝ))) =
      -((n : ℝ) * γ * (r0Sup α γ n - L * (1 - γ / (n : ℝ))) /
        (((n : ℝ) + γ * r0Sup α γ n) * ((n : ℝ) + γ * L * (1 - γ / (n : ℝ))))) := by
    field_simp [hden1_pos.ne', hden2_pos.ne']; ring
  rw [hsub, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg hn_pos.le hγ.le) h0)
      (mul_pos hden1_pos hden2_pos).le),
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hn_pos.le) 3)]
  have hden_prod : (n : ℝ) ^ 2 ≤
      ((n : ℝ) + γ * r0Sup α γ n) * ((n : ℝ) + γ * L * (1 - γ / (n : ℝ))) := by
    nlinarith
  calc
    (n : ℝ) * γ * (r0Sup α γ n - L * (1 - γ / (n : ℝ))) /
        (((n : ℝ) + γ * r0Sup α γ n) * ((n : ℝ) + γ * L * (1 - γ / (n : ℝ))))
        ≤ (n : ℝ) * γ * (γ ^ 2 * L * (1 + L) * (n : ℝ)⁻¹ ^ 2) / (n : ℝ) ^ 2 := by
          refine div_le_div₀ (by positivity) ?_ (sq_pos_of_pos hn_pos) hden_prod
          exact mul_le_mul_of_nonneg_left hhi (mul_nonneg hn_pos.le hγ.le)
    _ = γ ^ 3 * L * (1 + L) * (n : ℝ)⁻¹ ^ 3 := by field_simp [hn_pos.ne']

/-! ### 3. Steepest-descent critical point and phase-function derivatives -/

/-- Steepest-descent critical point `z_0(α, γ, n) = r0Sup α γ (n + 1)` solving
`z_0 + (n + 1) / γ = W_0(((n + 1) / (α * γ)) * exp ((n + 1) / γ))`. -/
noncomputable def z0Critical (α γ : ℝ) (n : ℕ) : ℝ :=
  r0Sup α γ (n + 1)

/-- Unfolding identity for `z0Critical`. -/
theorem z0Critical_def (α γ : ℝ) (n : ℕ) :
    z0Critical α γ n = r0Sup α γ (n + 1) := by
  rfl

/-- Lambert-`W` equation characterizing `z0Critical`. -/
theorem z0Critical_add_div_eq_lambertW (α γ : ℝ) (n : ℕ) :
    z0Critical α γ n + ((n : ℝ) + 1) / γ =
      Real.lambertW (((n : ℝ) + 1) / (α * γ) * Real.exp (((n : ℝ) + 1) / γ)) := by
  simpa [z0Critical_def, Nat.cast_succ] using r0Sup_add_div_eq_lambertW α γ (n + 1)

/-- Positivity of `z0Critical α γ n` for `0 < α < 1` and `0 < γ`. -/
theorem z0Critical_pos {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (n : ℕ) :
    0 < z0Critical α γ n :=
  r0Sup_pos hα0 hα1 hγ (Nat.succ_pos n)

/-- Upper bound `z0Critical α γ n < log α⁻¹` for `0 < α < 1` and `0 < γ`. -/
theorem z0Critical_lt_log_inv {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (n : ℕ) :
    z0Critical α γ n < Real.log α⁻¹ :=
  r0Sup_lt_log_inv hα0 hα1 hγ (Nat.succ_pos n)

/-- Critical-point saddle equation `(n + 1) / z_0 = α * γ * exp z_0 / (1 - α * exp z_0)`. -/
theorem z0Critical_saddle_eq {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (n : ℕ) :
    ((n : ℝ) + 1) / z0Critical α γ n =
      α * γ * (Real.exp (z0Critical α γ n) / (1 - α * Real.exp (z0Critical α γ n))) := by
  have hz0 := z0Critical_pos hα0 hα1 hγ n
  have hs := alpha_mul_exp_r0Sup hα0 hα1 hγ (Nat.succ_pos n)
  rw [← z0Critical_def, Nat.cast_succ] at hs
  have hden : ((n : ℝ) + 1) + γ * z0Critical α γ n ≠ 0 := by positivity
  have h1sub : 1 - α * Real.exp (z0Critical α γ n) =
      γ * z0Critical α γ n / (((n : ℝ) + 1) + γ * z0Critical α γ n) := by
    rw [hs]; field_simp [hden]; ring
  rw [div_eq_iff hz0.ne']
  have hrhs : α * γ * (Real.exp (z0Critical α γ n) / (1 - α * Real.exp (z0Critical α γ n))) *
      z0Critical α γ n =
      γ * z0Critical α γ n * (α * Real.exp (z0Critical α γ n)) /
        (1 - α * Real.exp (z0Critical α γ n)) := by ring
  rw [hrhs, h1sub, hs]
  field_simp [hden, hγ.ne', hz0.ne']

/-- Steepest-descent phase function `z ↦ -(n + 1) * log z - γ * log (1 - α * exp z)`. -/
noncomputable def steepDescentPhase (α γ : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  -((n : ℝ) + 1) * Real.log z - γ * Real.log (1 - α * Real.exp z)

/-- Unfolding identity for `steepDescentPhase`. -/
theorem steepDescentPhase_def (α γ : ℝ) (n : ℕ) (z : ℝ) :
    steepDescentPhase α γ n z =
      -((n : ℝ) + 1) * Real.log z - γ * Real.log (1 - α * Real.exp z) := by
  rfl

private lemma hasDerivAt_steepDescentPhase {α γ z : ℝ} (hα0 : 0 < α) (hz0 : 0 < z)
    (hz1 : z < Real.log α⁻¹) (n : ℕ) :
    HasDerivAt (steepDescentPhase α γ n)
      (-((n : ℝ) + 1) / z + α * γ * Real.exp z / (1 - α * Real.exp z)) z := by
  have h1sub : 0 < 1 - α * Real.exp z := by
    have hlt : α * Real.exp z < 1 := by
      calc
        α * Real.exp z < α * Real.exp (Real.log α⁻¹) :=
          mul_lt_mul_of_pos_left (Real.exp_strictMono hz1) hα0
        _ = 1 := by rw [Real.exp_log (inv_pos.mpr hα0), mul_inv_cancel₀ hα0.ne']
    linarith
  have hd1 : HasDerivAt (fun w : ℝ ↦ -((n : ℝ) + 1) * Real.log w) (-((n : ℝ) + 1) * z⁻¹) z :=
    (Real.hasDerivAt_log hz0.ne').const_mul (-((n : ℝ) + 1))
  have hd_in : HasDerivAt (fun w : ℝ ↦ 1 - α * Real.exp w) (-(α * Real.exp z)) z := by
    have h := (hasDerivAt_const z (1 : ℝ)).sub ((Real.hasDerivAt_exp z).const_mul α)
    simpa [Pi.sub_def] using h
  have hd2 : HasDerivAt (fun w : ℝ ↦ γ * Real.log (1 - α * Real.exp w))
      (γ * (-(α * Real.exp z) / (1 - α * Real.exp z))) z :=
    (hd_in.log h1sub.ne').const_mul γ
  have hfun : steepDescentPhase α γ n =
      fun w : ℝ ↦ -((n : ℝ) + 1) * Real.log w - γ * Real.log (1 - α * Real.exp w) := by
    funext w; exact steepDescentPhase_def α γ n w
  rw [hfun]
  have hsub := hd1.sub hd2
  change HasDerivAt (fun w : ℝ ↦ -((n : ℝ) + 1) * Real.log w -
    γ * Real.log (1 - α * Real.exp w)) _ z at hsub
  convert hsub using 1
  field_simp [hz0.ne', h1sub.ne']
  ring

/-- The steepest-descent phase function has zero first derivative at `z0Critical α γ n`. -/
theorem deriv_steepDescentPhase_z0Critical {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ)
    (n : ℕ) :
    deriv (steepDescentPhase α γ n) (z0Critical α γ n) = 0 := by
  have hd := hasDerivAt_steepDescentPhase (γ := γ) hα0 (z0Critical_pos hα0 hα1 hγ n)
    (z0Critical_lt_log_inv hα0 hα1 hγ n) n
  rw [hd.deriv]
  have hs := z0Critical_saddle_eq hα0 hα1 hγ n
  linarith [show α * γ * Real.exp (z0Critical α γ n) / (1 - α * Real.exp (z0Critical α γ n)) =
    α * γ * (Real.exp (z0Critical α γ n) / (1 - α * Real.exp (z0Critical α γ n))) by ring,
    show -((n : ℝ) + 1) / z0Critical α γ n = -(((n : ℝ) + 1) / z0Critical α γ n) by ring]

/-- Second derivative of the steepest-descent phase function at `z0Critical α γ n`:
`f''(z_0) = ((n + 1) / z_0^2) * (1 + (n + 1) / γ + z_0)`. -/
theorem secondDeriv_steepDescentPhase_z0Critical {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) (n : ℕ) :
    deriv (deriv (steepDescentPhase α γ n)) (z0Critical α γ n) =
      ((n : ℝ) + 1) / (z0Critical α γ n) ^ 2 * (1 + ((n : ℝ) + 1) / γ + z0Critical α γ n) := by
  set z0 : ℝ := z0Critical α γ n
  have hz0 : 0 < z0 := z0Critical_pos hα0 hα1 hγ n
  have hz1 : z0 < Real.log α⁻¹ := z0Critical_lt_log_inv hα0 hα1 hγ n
  have h1sub : 0 < 1 - α * Real.exp z0 := by
    have hlt : α * Real.exp z0 < 1 := by
      calc
        α * Real.exp z0 < α * Real.exp (Real.log α⁻¹) :=
          mul_lt_mul_of_pos_left (Real.exp_strictMono hz1) hα0
        _ = 1 := by rw [Real.exp_log (inv_pos.mpr hα0), mul_inv_cancel₀ hα0.ne']
    linarith
  have hev : deriv (steepDescentPhase α γ n) =ᶠ[𝓝 z0]
      fun w : ℝ ↦ -((n : ℝ) + 1) / w + α * γ * Real.exp w / (1 - α * Real.exp w) := by
    filter_upwards [Ioo_mem_nhds hz0 hz1] with w hw
    exact (hasDerivAt_steepDescentPhase (γ := γ) hα0 hw.1 hw.2 n).deriv
  have hd1 : HasDerivAt (fun w : ℝ ↦ -((n : ℝ) + 1) / w) (((n : ℝ) + 1) / z0 ^ 2) z0 := by
    convert (hasDerivAt_inv hz0.ne').const_mul (-((n : ℝ) + 1)) using 1
    · funext w; ring
    · ring
  have hd2 : HasDerivAt (fun w : ℝ ↦ α * γ * Real.exp w / (1 - α * Real.exp w))
      (α * γ * Real.exp z0 / (1 - α * Real.exp z0) ^ 2) z0 := by
    have hnum : HasDerivAt (fun w : ℝ ↦ α * γ * Real.exp w) (α * γ * Real.exp z0) z0 :=
      (Real.hasDerivAt_exp z0).const_mul (α * γ)
    have hden : HasDerivAt (fun w : ℝ ↦ 1 - α * Real.exp w) (-(α * Real.exp z0)) z0 := by
      have h := (hasDerivAt_const z0 (1 : ℝ)).sub ((Real.hasDerivAt_exp z0).const_mul α)
      simpa [Pi.sub_def] using h
    have hq := hnum.div hden h1sub.ne'
    change HasDerivAt (fun w : ℝ ↦ α * γ * Real.exp w / (1 - α * Real.exp w)) _ z0 at hq
    convert hq using 1; ring
  have hd12 : HasDerivAt (fun w : ℝ ↦ -((n : ℝ) + 1) / w +
      α * γ * Real.exp w / (1 - α * Real.exp w))
      (((n : ℝ) + 1) / z0 ^ 2 + α * γ * Real.exp z0 / (1 - α * Real.exp z0) ^ 2) z0 :=
    hd1.add hd2
  rw [hev.deriv_eq, hd12.deriv]
  have hs := alpha_mul_exp_r0Sup hα0 hα1 hγ (Nat.succ_pos n)
  change α * Real.exp z0 = (((n + 1 : ℕ) : ℝ)) / ((((n + 1 : ℕ) : ℝ)) + γ * z0) at hs
  rw [Nat.cast_succ] at hs
  have hden : ((n : ℝ) + 1) + γ * z0 ≠ 0 := by positivity
  have h1sub_eq : 1 - α * Real.exp z0 = γ * z0 / (((n : ℝ) + 1) + γ * z0) := by
    rw [hs]; field_simp [hden]; ring
  have hterm2 : α * γ * Real.exp z0 / (1 - α * Real.exp z0) ^ 2 =
      ((n : ℝ) + 1) / z0 ^ 2 * (((n : ℝ) + 1) / γ + z0) := by
    have hnum : α * γ * Real.exp z0 = γ * (α * Real.exp z0) := by ring
    rw [hnum, h1sub_eq, hs]
    field_simp [hden, hγ.ne', hz0.ne']
  rw [hterm2]; ring

/-! ### 4. Exact large-order asymptotic and root-growth equivalence -/

private lemma ascPochhammer_eval_mul_Gamma {γ : ℝ} (hγ : 0 < γ) (l : ℕ) :
    (ascPochhammer ℝ l).eval γ * Real.Gamma γ = Real.Gamma ((l : ℝ) + γ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [ascPochhammer_succ_eval, Nat.cast_succ,
      show (l : ℝ) + 1 + γ = ((l : ℝ) + γ) + 1 by ring,
      Real.Gamma_add_one (by positivity), ← ih]
    ring

private lemma ascPochhammer_div_factorial_eq_Gamma {γ : ℝ} (hγ : 0 < γ) (l : ℕ) :
    (ascPochhammer ℝ l).eval γ / (l.factorial : ℝ) =
      (Real.Gamma γ)⁻¹ * (Real.Gamma ((l : ℝ) + γ) / Real.Gamma ((l : ℝ) + 1)) := by
  have hGγ : Real.Gamma γ ≠ 0 := (Real.Gamma_pos_of_pos hγ).ne'
  rw [← Real.Gamma_nat_eq_factorial l, ← ascPochhammer_eval_mul_Gamma hγ l]
  field_simp [hGγ]

private lemma tendsto_Gamma_add_div_Gamma_succ_div_rpow {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦
        Real.Gamma ((n : ℝ) + γ) / Real.Gamma ((n : ℝ) + 1) / ((n : ℝ) ^ (γ - 1)))
      atTop (𝓝 1) := by
  set R : ℝ := max γ 1
  have hR : 0 ≤ R := by positivity
  have ha : ‖(γ : ℂ)‖ ≤ R := by
    rw [Complex.norm_real, Real.norm_of_nonneg hγ.le]; exact le_max_left _ _
  have hb : ‖(1 : ℂ)‖ ≤ R := by rw [norm_one]; exact le_max_right _ _
  set C : ℝ := 16 + 12 * R ^ 2 + 4 * R
  have hlim : Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
  filter_upwards [eventually_ge_atTop (⌈8 + 6 * R ^ 2 + 2 * R⌉₊ + 1)] with n hn
  have hn_ge : 8 + 6 * R ^ 2 + 2 * R ≤ (n : ℝ) := by
    have h1 : (⌈8 + 6 * R ^ 2 + 2 * R⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
    linarith [Nat.le_ceil (8 + 6 * R ^ 2 + 2 * R)]
  have hc := PaperLib.Complex.norm_gamma_ratio_div_cpow_sub_one_le hR hn_ge ha hb
  have hcast : Complex.Gamma ((n : ℂ) + (γ : ℂ)) / Complex.Gamma ((n : ℂ) + 1) /
      ((n : ℂ) ^ ((γ : ℂ) - 1)) - 1 =
      (((Real.Gamma ((n : ℝ) + γ) / Real.Gamma ((n : ℝ) + 1) /
        ((n : ℝ) ^ (γ - 1)) - 1 : ℝ) : ℂ)) := by
    have h1 : (n : ℂ) + (γ : ℂ) = (((n : ℝ) + γ : ℝ) : ℂ) := by push_cast; rfl
    have h2 : (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    have h3 : (γ : ℂ) - 1 = ((γ - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, h2, h3, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast; rfl
  rw [hcast, Complex.norm_real] at hc
  exact hc

private lemma abs_tCoeff_eq_tsum_gamma {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ)
    {n : ℕ} (hn : 1 ≤ n) :
    |tCoeff α γ n| = (1 - α) ^ γ * ((γ ^ n)⁻¹ / Real.Gamma γ) *
      ∑' k : ℕ, ((k + 1 : ℝ) ^ n * (Real.Gamma ((k + 1 : ℝ) + γ) /
        Real.Gamma ((k + 1 : ℝ) + 1)) * α ^ (k + 1)) := by
  have hαabs : |α| < 1 := abs_lt.mpr ⟨by linarith, hα1⟩
  rw [abs_tCoeff_eq hα0 hα1 hγ n, tCoeff_eq_tsum hαabs n]
  have hsign : (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * (γ ^ n)⁻¹ * (1 - α) ^ γ *
      ∑' l : ℕ, (l : ℝ) ^ n * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) * α ^ l) =
      (1 - α) ^ γ * (γ ^ n)⁻¹ *
        ∑' l : ℕ, (l : ℝ) ^ n * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) * α ^ l := by
    have h1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; simp
    calc
      _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ((1 - α) ^ γ * (γ ^ n)⁻¹ *
          ∑' l : ℕ, (l : ℝ) ^ n * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) * α ^ l) := by
            ring
      _ = _ := by rw [h1, one_mul]
  rw [hsign]
  have hsum := (hasSum_power_mul_ascPochhammer (γ := γ) hαabs n).summable.congr fun l ↦
    show α ^ l * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) * (l : ℝ) ^ n =
      (l : ℝ) ^ n * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) * α ^ l by ring
  rw [hsum.tsum_eq_zero_add, Nat.cast_zero, zero_pow (by omega : n ≠ 0), zero_mul, zero_mul,
    zero_add]
  have hcongr : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ n *
        ((ascPochhammer ℝ (k + 1)).eval γ / ((k + 1).factorial : ℝ)) * α ^ (k + 1)) =
      (Real.Gamma γ)⁻¹ * ∑' k : ℕ, ((k + 1 : ℝ) ^ n *
        (Real.Gamma ((k + 1 : ℝ) + γ) / Real.Gamma ((k + 1 : ℝ) + 1)) * α ^ (k + 1)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [ascPochhammer_div_factorial_eq_Gamma hγ (k + 1), Nat.cast_succ]
    ring
  rw [hcongr, div_eq_mul_inv]; ring

private lemma summable_gamma_ratio_series {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ)
    (n : ℕ) :
    Summable fun k : ℕ ↦ (k + 1 : ℝ) ^ n *
      (Real.Gamma ((k + 1 : ℝ) + γ) / Real.Gamma ((k + 1 : ℝ) + 1)) * α ^ (k + 1) := by
  have hαabs : |α| < 1 := abs_lt.mpr ⟨by linarith, hα1⟩
  have hsum := (hasSum_power_mul_ascPochhammer (γ := γ) hαabs n).summable.congr fun l ↦
    show α ^ l * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) * (l : ℝ) ^ n =
      (l : ℝ) ^ n * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) * α ^ l by ring
  have hshift := ((summable_nat_add_iff 1).mpr hsum).mul_left (Real.Gamma γ)
  refine hshift.congr fun k ↦ ?_
  rw [ascPochhammer_div_factorial_eq_Gamma hγ (k + 1), Nat.cast_succ]
  have hGne : Real.Gamma γ ≠ 0 := (Real.Gamma_pos_of_pos hγ).ne'
  field_simp [hGne]

private lemma tendsto_abs_tCoeff_div_polylog {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ |tCoeff α γ n| /
        ((1 - α) ^ γ * ((γ ^ n)⁻¹ / Real.Gamma γ) * realPolylog (-(n : ℝ) - γ + 1) α))
      atTop (𝓝 1) := by
  have hαabs : |α| < 1 := abs_lt.mpr ⟨by linarith, hα1⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  set g : ℕ → ℝ := fun k ↦
    Real.Gamma ((k + 1 : ℝ) + γ) / Real.Gamma ((k + 1 : ℝ) + 1) / ((k + 1 : ℝ) ^ (γ - 1))
  have hg_lim : Tendsto g atTop (𝓝 1) := by
    have h0 := (tendsto_Gamma_add_div_Gamma_succ_div_rpow hγ).comp (tendsto_add_atTop_nat 1)
    refine h0.congr fun k ↦ ?_
    simp only [Function.comp_apply, Nat.cast_succ, g]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hg_lim (ε / 2) (half_pos hε)
  set M1 : ℕ := M + 1
  have hM1_pos : 0 < (M1 : ℝ) := by positivity
  set C : ℝ := ∑ k ∈ Finset.range M1, |g k - 1| * (k + 1 : ℝ) ^ (γ - 1) * α ^ (k + 1)
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun k _ ↦ by positivity
  have hpow_lim : Tendsto (fun n : ℕ ↦
      C / ((2 * (M1 : ℝ)) ^ (γ - 1) * α ^ (2 * M1)) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (C / ((2 * (M1 : ℝ)) ^ (γ - 1) * α ^ (2 * M1)))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow_lim (ε / 2) (half_pos hε)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hpoly := hasSum_realPolylog (-(n : ℝ) - γ + 1) hαabs
  have hterm_eq : ∀ k : ℕ, α ^ (k + 1) / ((k + 1 : ℝ) ^ (-(n : ℝ) - γ + 1)) =
      (k + 1 : ℝ) ^ n * (k + 1 : ℝ) ^ (γ - 1) * α ^ (k + 1) := fun k ↦ by
    have hk : 0 < (k + 1 : ℝ) := by positivity
    rw [div_eq_mul_inv, ← Real.rpow_neg hk.le,
      show -(-(n : ℝ) - γ + 1) = (n : ℝ) + (γ - 1) by ring,
      Real.rpow_add hk, Real.rpow_natCast]
    ring
  have hsum_poly : HasSum (fun k : ℕ ↦ (k + 1 : ℝ) ^ n * (k + 1 : ℝ) ^ (γ - 1) * α ^ (k + 1))
      (realPolylog (-(n : ℝ) - γ + 1) α) := hpoly.congr_fun fun k ↦ (hterm_eq k).symm
  have hpoly_lb : (2 * (M1 : ℝ)) ^ n * (2 * (M1 : ℝ)) ^ (γ - 1) * α ^ (2 * M1) ≤
      realPolylog (-(n : ℝ) - γ + 1) α := by
    have hle := hsum_poly.summable.le_tsum (2 * M1 - 1) (fun k _ ↦ by positivity)
    rw [hsum_poly.tsum_eq] at hle
    have hcast : ((2 * M1 - 1 : ℕ) : ℝ) + 1 = 2 * (M1 : ℝ) := by
      have : 2 * M1 - 1 + 1 = 2 * M1 := by omega
      exact_mod_cast this
    have hidx : 2 * M1 - 1 + 1 = 2 * M1 := by omega
    rwa [hcast, hidx] at hle
  have hpoly_pos : 0 < realPolylog (-(n : ℝ) - γ + 1) α :=
    lt_of_lt_of_le (by positivity) hpoly_lb
  have hpref_ne : (1 - α) ^ γ * ((γ ^ n)⁻¹ / Real.Gamma γ) ≠ 0 := by
    have := Real.Gamma_pos_of_pos hγ
    positivity
  have hsum_lhs := summable_gamma_ratio_series hα0 hα1 hγ n
  have hratio_eq : |tCoeff α γ n| /
      ((1 - α) ^ γ * ((γ ^ n)⁻¹ / Real.Gamma γ) * realPolylog (-(n : ℝ) - γ + 1) α) - 1 =
      (∑' k : ℕ, (g k - 1) * ((k + 1 : ℝ) ^ n * (k + 1 : ℝ) ^ (γ - 1) * α ^ (k + 1))) /
        realPolylog (-(n : ℝ) - γ + 1) α := by
    rw [abs_tCoeff_eq_tsum_gamma hα0 hα1 hγ hn1, mul_div_mul_left _ _ hpref_ne,
      div_sub_one hpoly_pos.ne', ← hsum_poly.tsum_eq, ← hsum_lhs.tsum_sub hsum_poly.summable]
    congr 1
    refine tsum_congr fun k ↦ ?_
    have hk_ne : (k + 1 : ℝ) ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    dsimp [g]
    field_simp [hk_ne]
  have hsum_diff : Summable fun k : ℕ ↦
      (g k - 1) * ((k + 1 : ℝ) ^ n * (k + 1 : ℝ) ^ (γ - 1) * α ^ (k + 1)) := by
    refine (hsum_lhs.sub hsum_poly.summable).congr fun k ↦ ?_
    have hk_ne : (k + 1 : ℝ) ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    dsimp [g]; field_simp [hk_ne]
  have hterm_nn : ∀ k : ℕ, 0 ≤ (k + 1 : ℝ) ^ n * (k + 1 : ℝ) ^ (γ - 1) * α ^ (k + 1) :=
    fun k ↦ mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
      (pow_nonneg hα0.le _)
  have hsum_abs : Summable fun k : ℕ ↦
      |g k - 1| * ((k + 1 : ℝ) ^ n * (k + 1 : ℝ) ^ (γ - 1) * α ^ (k + 1)) := by
    refine hsum_diff.abs.congr fun k ↦ ?_
    rw [abs_mul, abs_of_nonneg (hterm_nn k)]
  have htsum_le : |∑' k : ℕ, (g k - 1) * ((k + 1 : ℝ) ^ n * (k + 1 : ℝ) ^ (γ - 1) * α ^ (k + 1))| ≤
      C * (M1 : ℝ) ^ n + (ε / 2) * realPolylog (-(n : ℝ) - γ + 1) α := by
    have h1 : |∑' k : ℕ, (g k - 1) * ((k + 1 : ℝ) ^ n * (k + 1 : ℝ) ^ (γ - 1) * α ^ (k + 1))| ≤
        ∑' k : ℕ, |g k - 1| * ((k + 1 : ℝ) ^ n * (k + 1 : ℝ) ^ (γ - 1) * α ^ (k + 1)) := by
      refine (norm_tsum_le_tsum_norm hsum_diff.norm).trans_eq ?_
      refine tsum_congr fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hterm_nn k)]
    rw [← hsum_abs.sum_add_tsum_nat_add M1] at h1
    have hhead : ∑ k ∈ Finset.range M1,
        |g k - 1| * ((k + 1 : ℝ) ^ n * (k + 1 : ℝ) ^ (γ - 1) * α ^ (k + 1)) ≤ C * (M1 : ℝ) ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_le : (k + 1 : ℝ) ≤ (M1 : ℝ) := by
        have := Finset.mem_range.mp hk; exact_mod_cast (by omega : k + 1 ≤ M1)
      have hpow_le : (k + 1 : ℝ) ^ n ≤ (M1 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hk_le n
      calc
        |g k - 1| * ((k + 1 : ℝ) ^ n * (k + 1 : ℝ) ^ (γ - 1) * α ^ (k + 1))
            = |g k - 1| * (k + 1 : ℝ) ^ (γ - 1) * α ^ (k + 1) * (k + 1 : ℝ) ^ n := by ring
        _ ≤ |g k - 1| * (k + 1 : ℝ) ^ (γ - 1) * α ^ (k + 1) * (M1 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have htail : ∑' k : ℕ, |g (k + M1) - 1| *
          (((k + M1 : ℕ) + 1 : ℝ) ^ n * ((k + M1 : ℕ) + 1 : ℝ) ^ (γ - 1) *
            α ^ ((k + M1) + 1)) ≤ (ε / 2) * realPolylog (-(n : ℝ) - γ + 1) α := by
      have hpoly_shift : Summable fun k : ℕ ↦
          (((k + M1 : ℕ) + 1 : ℝ) ^ n * ((k + M1 : ℕ) + 1 : ℝ) ^ (γ - 1) * α ^ ((k + M1) + 1)) :=
        (summable_nat_add_iff M1).mpr hsum_poly.summable
      have hstep1 : ∑' k : ℕ, |g (k + M1) - 1| *
            (((k + M1 : ℕ) + 1 : ℝ) ^ n * ((k + M1 : ℕ) + 1 : ℝ) ^ (γ - 1) *
              α ^ ((k + M1) + 1)) ≤
          ∑' k : ℕ, (ε / 2) *
            (((k + M1 : ℕ) + 1 : ℝ) ^ n * ((k + M1 : ℕ) + 1 : ℝ) ^ (γ - 1) *
              α ^ ((k + M1) + 1)) := by
        refine ((summable_nat_add_iff M1).mpr hsum_abs).tsum_le_tsum (fun k ↦ ?_)
          (hpoly_shift.mul_left (ε / 2))
        have hgk : |g (k + M1) - 1| < ε / 2 := by
          simpa [Real.dist_eq] using hM (k + M1) (by omega)
        exact mul_le_mul_of_nonneg_right hgk.le (by positivity)
      rw [tsum_mul_left] at hstep1
      have htail_le : ∑' k : ℕ, (((k + M1 : ℕ) + 1 : ℝ) ^ n *
            ((k + M1 : ℕ) + 1 : ℝ) ^ (γ - 1) * α ^ ((k + M1) + 1)) ≤
          realPolylog (-(n : ℝ) - γ + 1) α := by
        rw [← hsum_poly.tsum_eq, ← hsum_poly.summable.sum_add_tsum_nat_add M1]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ ↦ by positivity)
      exact hstep1.trans (mul_le_mul_of_nonneg_left htail_le (half_pos hε).le)
    linarith
  have hhead_div : C * (M1 : ℝ) ^ n / realPolylog (-(n : ℝ) - γ + 1) α < ε / 2 := by
    have hle : C * (M1 : ℝ) ^ n / realPolylog (-(n : ℝ) - γ + 1) α ≤
        C / ((2 * (M1 : ℝ)) ^ (γ - 1) * α ^ (2 * M1)) * (1 / 2 : ℝ) ^ n := by
      calc
        C * (M1 : ℝ) ^ n / realPolylog (-(n : ℝ) - γ + 1) α
            ≤ C * (M1 : ℝ) ^ n /
                ((2 * (M1 : ℝ)) ^ n * (2 * (M1 : ℝ)) ^ (γ - 1) * α ^ (2 * M1)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hpoly_lb
        _ = C / ((2 * (M1 : ℝ)) ^ (γ - 1) * α ^ (2 * M1)) * (1 / 2 : ℝ) ^ n := by
              rw [mul_pow, one_div, inv_pow]
              field_simp [hM1_pos.ne', (Real.rpow_pos_of_pos (by positivity) (γ - 1)).ne',
                (pow_pos hα0 (2 * M1)).ne']
    have hlt := hN n ((le_max_left N 1).trans hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact hle.trans_lt hlt
  rw [Real.dist_eq, hratio_eq, abs_div, abs_of_pos hpoly_pos]
  have hdiv := (div_le_div_of_nonneg_right htsum_le hpoly_pos.le).trans_eq
    (by rw [add_div, mul_div_cancel_right₀ _ hpoly_pos.ne'])
  linarith

/-- Large-order asymptotic formula for `tCoeff α γ n` valid for all `0 < α < 1` and all `0 < γ`:
`tCoeff α γ n ~ (-1)^n * (1 - α)^γ * ((γ)_n / γ^n) * (log α⁻¹)^(-n - γ)`. -/
theorem tCoeff_isEquivalent_tLargeOrder {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) :
    (fun n : ℕ ↦ tCoeff α γ n) ~[atTop]
      (fun n : ℕ ↦ (-1 : ℝ) ^ n * (1 - α) ^ γ * ((ascPochhammer ℝ n).eval γ / γ ^ n) *
        (Real.log α⁻¹) ^ (-(n : ℝ) - γ)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hL : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hα0, hα1⟩)
  have habs_poly : (fun n : ℕ ↦ |tCoeff α γ n|) ~[atTop]
      (fun n : ℕ ↦ (1 - α) ^ γ * ((γ ^ n)⁻¹ / Real.Gamma γ) *
        realPolylog (-(n : ℝ) - γ + 1) α) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one]
    · exact tendsto_abs_tCoeff_div_polylog hα0 hα1 hγ
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hpoly_pos : 0 < realPolylog (-(n : ℝ) - γ + 1) α := by
        have hsum := hasSum_realPolylog (-(n : ℝ) - γ + 1) (abs_lt.mpr ⟨by linarith, hα1⟩)
        have h0 := hsum.summable.le_tsum 0 (fun k _ ↦ by positivity)
        rw [hsum.tsum_eq] at h0
        exact lt_of_lt_of_le (by positivity) h0
      have hG := Real.Gamma_pos_of_pos hγ
      positivity
  have habs_eqv := habs_poly.trans (polylog_upperBound_isEquivalent hα0 hα1 hγ)
  have hsigned := (IsEquivalent.refl (u := fun n : ℕ ↦ (-1 : ℝ) ^ n)).mul habs_eqv
  refine hsigned.congr_left (Eventually.of_forall fun n ↦ ?_) |>.congr_right
    (Eventually.of_forall fun n ↦ ?_)
  · dsimp only [Pi.mul_apply]
    rw [abs_tCoeff_eq hα0 hα1 hγ n, ← mul_assoc, ← mul_pow]; simp
  · dsimp only [Pi.mul_apply]; ring

/-- Root-growth asymptotic `|tCoeff α γ n|^(1/n) ~ n / (e * γ * log α⁻¹)` for `0 < α < 1` and
`0 < γ`. -/
theorem tRootGrowth_isEquivalent {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) :
    (fun n : ℕ ↦ |tCoeff α γ n| ^ ((n : ℝ)⁻¹)) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) / (Real.exp 1 * γ * Real.log α⁻¹)) := by
  have hL : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hα0, hα1⟩)
  have hc : 0 < Real.exp 1 * γ * Real.log α⁻¹ := by positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hlim := (tendsto_inv_mul_abs_tCoeff_rpow_inv hα0 hα1 hγ).const_mul
      (Real.exp 1 * γ * Real.log α⁻¹)
    rw [mul_one_div_cancel hc.ne'] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    dsimp only [Pi.div_apply]
    field_simp [hn_pos.ne', hc.ne']
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    exact (div_pos hn_pos hc).ne'

/-- Repaired factorial asymptotic for `tCoeff α γ n` for all `0 < α < 1` and `0 < γ`:
`tCoeff α γ n ~ (-1)^n * ((1 - α)^γ / Γ(γ)) * n! * (n + 1)^(γ - 1) * γ^(-n) * (log α⁻¹)^(-n-γ)`.
-/
theorem tCoeff_isEquivalent_factorial_corrected {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) :
    (fun n : ℕ ↦ tCoeff α γ n) ~[atTop]
      (fun n : ℕ ↦ (-1 : ℝ) ^ n * ((1 - α) ^ γ / Real.Gamma γ) * (n.factorial : ℝ) *
        ((n : ℝ) + 1) ^ (γ - 1) * γ ^ (-(n : ℝ)) * (Real.log α⁻¹) ^ (-(n : ℝ) - γ)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hL : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hα0, hα1⟩)
  have hG : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  have hpoch_eqv : (fun n : ℕ ↦ (ascPochhammer ℝ n).eval γ) ~[atTop]
      (fun n : ℕ ↦ (n.factorial : ℝ) * ((n : ℝ) + 1) ^ (γ - 1) / Real.Gamma γ) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one]
    · have hratio1 := tendsto_Gamma_add_div_Gamma_succ_div_rpow hγ
      have hratio2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) ^ (γ - 1)) atTop (𝓝 1) := by
        have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
          have h1 : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ)⁻¹)⁻¹) atTop (𝓝 1) := by
            simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
              (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).inv₀ (by norm_num)
          refine h1.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn_pos : (0 : ℝ) < n := by positivity
          field_simp [hn_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]
        simpa [Function.comp_def] using
          (Real.continuousAt_rpow_const 1 (γ - 1) (Or.inl one_ne_zero)).tendsto.comp hbase
      have hmul : Tendsto (fun n : ℕ ↦
          (Real.Gamma ((n : ℝ) + γ) / Real.Gamma ((n : ℝ) + 1) / ((n : ℝ) ^ (γ - 1))) *
            ((n : ℝ) / ((n : ℝ) + 1)) ^ (γ - 1)) atTop (𝓝 1) := by
        simpa using hratio1.mul hratio2
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hfac_eq : (n.factorial : ℝ) = Real.Gamma ((n : ℝ) + 1) :=
        (Real.Gamma_nat_eq_factorial n).symm
      dsimp only [Pi.div_apply]
      rw [Real.div_rpow hn_pos.le (by positivity), ← ascPochhammer_eval_mul_Gamma hγ n, hfac_eq]
      field_simp [hG.ne', (Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) + 1)).ne',
        (Real.rpow_pos_of_pos hn_pos (γ - 1)).ne',
        (Real.rpow_pos_of_pos (by positivity : 0 < (n : ℝ) + 1) (γ - 1)).ne']
    · filter_upwards [eventually_ge_atTop 1] with n _
      have : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
      positivity
  have hscale : (fun n : ℕ ↦ (-1 : ℝ) ^ n * (1 - α) ^ γ *
        ((ascPochhammer ℝ n).eval γ / γ ^ n) * (Real.log α⁻¹) ^ (-(n : ℝ) - γ)) ~[atTop]
      (fun n : ℕ ↦ (-1 : ℝ) ^ n * ((1 - α) ^ γ / Real.Gamma γ) * (n.factorial : ℝ) *
        ((n : ℝ) + 1) ^ (γ - 1) * γ ^ (-(n : ℝ)) * (Real.log α⁻¹) ^ (-(n : ℝ) - γ)) := by
    have hmul := (IsEquivalent.refl (u := fun n : ℕ ↦
      (-1 : ℝ) ^ n * (1 - α) ^ γ * (γ ^ n)⁻¹ * (Real.log α⁻¹) ^ (-(n : ℝ) - γ))).mul hpoch_eqv
    refine hmul.congr_left (Eventually.of_forall fun n ↦ ?_) |>.congr_right
      (Eventually.of_forall fun n ↦ ?_)
    · dsimp only [Pi.mul_apply]; ring
    · dsimp only [Pi.mul_apply]
      rw [Real.rpow_neg hγ.le, Real.rpow_natCast]; ring
  exact (tCoeff_isEquivalent_tLargeOrder hα0 hα1 hγ).trans hscale

/-! ### 5. Steepest-descent and asymptotic expressions, repairs, and errata disproofs -/

/-- Expression appearing on the right-hand side of the source steepest-descent asymptotic formula.
-/
noncomputable def tSteepDescentExpr (α γ : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * ((1 - α) ^ γ / Real.sqrt (2 * Real.pi)) * (n.factorial : ℝ) *
    ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * z0Critical α γ n ^ (-(n : ℝ) - γ) *
    (z0Critical α γ n + ((n : ℝ) + 1) / γ) ^ γ *
    (z0Critical α γ n + ((n : ℝ) + 1) / γ + 1) ^ (-(1 / 2 : ℝ))

/-- Unfolding identity for `tSteepDescentExpr`. -/
theorem tSteepDescentExpr_def (α γ : ℝ) (n : ℕ) :
    tSteepDescentExpr α γ n =
      (-1 : ℝ) ^ n * ((1 - α) ^ γ / Real.sqrt (2 * Real.pi)) * (n.factorial : ℝ) *
        ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * z0Critical α γ n ^ (-(n : ℝ) - γ) *
        (z0Critical α γ n + ((n : ℝ) + 1) / γ) ^ γ *
        (z0Critical α γ n + ((n : ℝ) + 1) / γ + 1) ^ (-(1 / 2 : ℝ)) := by
  rfl

/-- Expression appearing on the right-hand side of the source Lambert-`W`-substituted asymptotic
formula. -/
noncomputable def tAsymptoticExpr (α γ : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * (1 / Real.sqrt (2 * Real.pi)) * (1 - α) ^ γ * γ ^ (1 / 2 : ℝ) *
    (n.factorial : ℝ) * ((n : ℝ) + 1) ^ (γ - 1) * (γ * Real.log α⁻¹) ^ (-(n : ℝ) - γ)

/-- Unfolding identity for `tAsymptoticExpr`. -/
theorem tAsymptoticExpr_def (α γ : ℝ) (n : ℕ) :
    tAsymptoticExpr α γ n =
      (-1 : ℝ) ^ n * (1 / Real.sqrt (2 * Real.pi)) * (1 - α) ^ γ * γ ^ (1 / 2 : ℝ) *
        (n.factorial : ℝ) * ((n : ℝ) + 1) ^ (γ - 1) * (γ * Real.log α⁻¹) ^ (-(n : ℝ) - γ) := by
  rfl

/-- Exact limit of `tAsymptoticExpr α γ n / tCoeff α γ n` for `0 < α < 1` and `0 < γ`:
the ratio tends to `Γ(γ) / (√(2π) * γ^(γ - 1/2))`. -/
theorem tendsto_tAsymptoticExpr_div_tCoeff {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ tAsymptoticExpr α γ n / tCoeff α γ n) atTop
      (𝓝 (Real.Gamma γ / (Real.sqrt (2 * Real.pi) * γ ^ (γ - 1 / 2)))) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hL : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hα0, hα1⟩)
  have hG : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  set F : ℕ → ℝ := fun n ↦
    (-1 : ℝ) ^ n * ((1 - α) ^ γ / Real.Gamma γ) * (n.factorial : ℝ) *
      ((n : ℝ) + 1) ^ (γ - 1) * γ ^ (-(n : ℝ)) * (Real.log α⁻¹) ^ (-(n : ℝ) - γ)
  have hF_ratio : ∀ n : ℕ, tAsymptoticExpr α γ n =
      (Real.Gamma γ / (Real.sqrt (2 * Real.pi) * γ ^ (γ - 1 / 2))) * F n := fun n ↦ by
    rw [tAsymptoticExpr_def]
    dsimp [F]
    rw [Real.mul_rpow hγ.le hL.le, show -(n : ℝ) - γ = -(n : ℝ) + (-γ) by ring,
      Real.rpow_add hγ, Real.rpow_neg hγ.le γ]
    have hγ_pow : γ ^ (1 / 2 : ℝ) * (γ ^ γ)⁻¹ = (γ ^ (γ - 1 / 2))⁻¹ := by
      rw [← Real.rpow_neg hγ.le, ← Real.rpow_neg hγ.le, ← Real.rpow_add hγ]
      congr 1; ring
    have hGne : Real.Gamma γ ≠ 0 := hG.ne'
    have hγne : γ ^ (γ - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hγ _).ne'
    calc
      (-1 : ℝ) ^ n * (1 / Real.sqrt (2 * Real.pi)) * (1 - α) ^ γ * γ ^ (1 / 2 : ℝ) *
          (n.factorial : ℝ) * ((n : ℝ) + 1) ^ (γ - 1) *
          (γ ^ (-(n : ℝ)) * (γ ^ γ)⁻¹ * Real.log α⁻¹ ^ (-(n : ℝ) + -γ))
          = (1 / Real.sqrt (2 * Real.pi) * (γ ^ (1 / 2 : ℝ) * (γ ^ γ)⁻¹)) *
              ((-1 : ℝ) ^ n * (1 - α) ^ γ * (n.factorial : ℝ) * ((n : ℝ) + 1) ^ (γ - 1) *
                γ ^ (-(n : ℝ)) * Real.log α⁻¹ ^ (-(n : ℝ) + -γ)) := by ring
      _ = (Real.Gamma γ / (Real.sqrt (2 * Real.pi) * γ ^ (γ - 1 / 2))) *
            ((-1 : ℝ) ^ n * ((1 - α) ^ γ / Real.Gamma γ) * (n.factorial : ℝ) *
              ((n : ℝ) + 1) ^ (γ - 1) * γ ^ (-(n : ℝ)) * Real.log α⁻¹ ^ (-(n : ℝ) + -γ)) := by
            rw [hγ_pow]; field_simp [hGne, hsq.ne', hγne]
  have hF_div : Tendsto (fun n : ℕ ↦ F n / tCoeff α γ n) atTop (𝓝 1) := by
    have heqv := (tCoeff_isEquivalent_factorial_corrected hα0 hα1 hγ).symm
    exact (Asymptotics.isEquivalent_iff_tendsto_one
      (Eventually.of_forall fun n ↦ tCoeff_ne_zero hα0 hα1 hγ n)).mp heqv
  have hlim := hF_div.const_mul (Real.Gamma γ / (Real.sqrt (2 * Real.pi) * γ ^ (γ - 1 / 2)))
  rw [mul_one] at hlim
  exact hlim.congr fun n ↦ by rw [hF_ratio n, ← mul_div_assoc]

/-- Disproof of the uncorrected source asymptotic formula: for `α = 1 / 2` and `γ = 1`, the ratio
converges to `1 / √(2π) ≠ 1`. -/
theorem not_tCoeff_isEquivalent_tAsymptoticExpr :
    ¬ (∀ α γ, 0 < α → α < 1 → 0 < γ →
        (fun n : ℕ ↦ tCoeff α γ n) ~[atTop] (fun n : ℕ ↦ tAsymptoticExpr α γ n)) := by
  intro hall
  have heqv := (hall (1 / 2) 1 (by norm_num) (by norm_num) one_pos).symm
  have h1 : Tendsto (fun n : ℕ ↦ tAsymptoticExpr (1 / 2) 1 n / tCoeff (1 / 2) 1 n) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one
      (Eventually.of_forall fun n ↦ tCoeff_ne_zero (by norm_num) (by norm_num) one_pos n)).mp heqv
  have h2 := tendsto_tAsymptoticExpr_div_tCoeff (α := 1 / 2) (γ := 1)
    (by norm_num) (by norm_num) one_pos
  have heq : (1 : ℝ) = Real.Gamma 1 / (Real.sqrt (2 * Real.pi) * (1 : ℝ) ^ ((1 : ℝ) - 1 / 2)) :=
    tendsto_nhds_unique h1 h2
  simp only [Real.Gamma_one, Real.one_rpow, mul_one] at heq
  have hsq_gt : 1 < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt zero_le_one]; nlinarith [Real.two_le_pi]
  have hdiv_lt : 1 / Real.sqrt (2 * Real.pi) < 1 := (div_lt_one (by positivity)).mpr hsq_gt
  linarith

private lemma tendsto_z0Critical {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ z0Critical α γ n) atTop (𝓝 (Real.log α⁻¹)) := by
  have hL : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hα0, hα1⟩)
  have hlo : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) / (((n : ℝ) + 1) + γ)) * Real.log α⁻¹)
      atTop (𝓝 (Real.log α⁻¹)) := by
    have hfrac : Tendsto (fun n : ℕ ↦ (1 + γ / ((n : ℝ) + 1))⁻¹) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := γ)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).inv₀ (by norm_num)
    have hmul := hfrac.mul_const (Real.log α⁻¹)
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards with n
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp [h1.ne', (by positivity : (n : ℝ) + 1 + γ ≠ 0)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards with n
    simpa [z0Critical_def, Nat.cast_succ] using
      (mul_div_lt_r0Sup hα0 hα1 hγ (Nat.succ_pos n)).le
  · filter_upwards with n
    exact (z0Critical_lt_log_inv hα0 hα1 hγ n).le

private lemma tendsto_z0Critical_div_log_rpow {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ (z0Critical α γ n / Real.log α⁻¹) ^ (-(n : ℝ) - γ))
      atTop (𝓝 (Real.exp γ)) := by
  have hL : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hα0, hα1⟩)
  set L : ℝ := Real.log α⁻¹
  set y : ℕ → ℝ := fun n ↦ (L - z0Critical α γ n) / L
  have hy_pos : ∀ n : ℕ, 0 < y n := fun n ↦
    div_pos (sub_pos.mpr (z0Critical_lt_log_inv hα0 hα1 hγ n)) hL
  have hy_lt_one : ∀ n : ℕ, y n < 1 := fun n ↦ by
    dsimp [y]
    rw [div_lt_one hL]
    linarith [z0Critical_pos hα0 hα1 hγ n]
  have hy_lim0 : Tendsto y atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := L)).sub (tendsto_z0Critical hα0 hα1 hγ)).div_const L
    change Tendsto y atTop (𝓝 ((L - L) / L)) at h
    rwa [sub_self, zero_div] at h
  have hny_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * y n) atTop (𝓝 γ) := by
    have hhi : Tendsto (fun n : ℕ ↦ γ * z0Critical α γ n / L) atTop (𝓝 γ) := by
      have h := ((tendsto_z0Critical hα0 hα1 hγ).const_mul γ).div_const L
      rwa [mul_div_cancel_right₀ _ hL.ne'] at h
    have hlo : Tendsto (fun n : ℕ ↦
        γ * z0Critical α γ n / L - γ ^ 2 * z0Critical α γ n ^ 2 / (L * ((n : ℝ) + 1)))
        atTop (𝓝 γ) := by
      have hrem : Tendsto (fun n : ℕ ↦
          γ ^ 2 * z0Critical α γ n ^ 2 / (L * ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have hnum : Tendsto (fun n : ℕ ↦ γ ^ 2 * z0Critical α γ n ^ 2) atTop (𝓝 (γ ^ 2 * L ^ 2)) :=
          ((tendsto_z0Critical hα0 hα1 hγ).pow 2).const_mul (γ ^ 2)
        have hden : Tendsto (fun n : ℕ ↦ L * ((n : ℝ) + 1)) atTop atTop :=
          Tendsto.const_mul_atTop hL (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact hnum.div_atTop hden
      simpa using hhi.sub hrem
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards with n
      have hlog := log_inv_sub_r0Sup_eq hα0 hα1 hγ (Nat.succ_pos n)
      rw [← z0Critical_def, Nat.cast_succ] at hlog
      set u : ℝ := γ * z0Critical α γ n / ((n : ℝ) + 1)
      have hu_pos : 0 < u := div_pos (mul_pos hγ (z0Critical_pos hα0 hα1 hγ n)) (by positivity)
      obtain ⟨_, hlog2⟩ := log_one_add_bounds hu_pos.le
      have hsub : u - u ^ 2 ≤ L - z0Critical α γ n := by linarith
      have hmul := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsub hL.le)
        (by positivity : 0 ≤ (n : ℝ) + 1)
      refine le_trans ?_ hmul
      dsimp [u]
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have halg : ((n : ℝ) + 1) * ((γ * z0Critical α γ n / ((n : ℝ) + 1) -
            (γ * z0Critical α γ n / ((n : ℝ) + 1)) ^ 2) / L) =
          γ * z0Critical α γ n / L - γ ^ 2 * z0Critical α γ n ^ 2 / (L * ((n : ℝ) + 1)) := by
        field_simp [h1, hL.ne']
      linarith
    · filter_upwards with n
      have hlog := log_inv_sub_r0Sup_eq hα0 hα1 hγ (Nat.succ_pos n)
      rw [← z0Critical_def, Nat.cast_succ] at hlog
      set u : ℝ := γ * z0Critical α γ n / ((n : ℝ) + 1)
      have hu_pos : 0 < u := div_pos (mul_pos hγ (z0Critical_pos hα0 hα1 hγ n)) (by positivity)
      obtain ⟨hlog0, _⟩ := log_one_add_bounds hu_pos.le
      have hle : L - z0Critical α γ n ≤ u := by linarith
      have hmul := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle hL.le)
        (by positivity : 0 ≤ (n : ℝ) + 1)
      refine hmul.trans_eq ?_
      dsimp [u]
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h1, hL.ne']
  have hfrac_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + γ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + (γ - 1) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := γ - 1)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine h1.congr' ?_
    filter_upwards with n
    have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpos]; ring
  have hexp_lim : Tendsto (fun n : ℕ ↦ (-(n : ℝ) - γ) * Real.log (z0Critical α γ n / L))
      atTop (𝓝 γ) := by
    have hlo : Tendsto (fun n : ℕ ↦ (((n : ℝ) + γ) / ((n : ℝ) + 1)) * (((n : ℝ) + 1) * y n))
        atTop (𝓝 γ) := by simpa using hfrac_lim.mul hny_lim
    have hhi : Tendsto (fun n : ℕ ↦
        (((n : ℝ) + γ) / ((n : ℝ) + 1)) * (((n : ℝ) + 1) * y n) / (1 - y n)) atTop (𝓝 γ) := by
      have h1my : Tendsto (fun n : ℕ ↦ 1 - y n) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hy_lim0
      simpa [Pi.div_def] using hlo.div h1my one_ne_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards with n
      have h1my : 0 < 1 - y n := sub_pos.mpr (hy_lt_one n)
      have hz_eq : z0Critical α γ n / L = 1 - y n := by dsimp [y]; field_simp [hL.ne']; ring
      have hlog_ge : y n ≤ -Real.log (1 - y n) := by
        linarith [Real.log_le_sub_one_of_pos h1my]
      have hstep := mul_le_mul_of_nonneg_left hlog_ge (by positivity : 0 ≤ (n : ℝ) + γ)
      rw [hz_eq]
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      calc
        ((n : ℝ) + γ) / ((n : ℝ) + 1) * (((n : ℝ) + 1) * y n) = ((n : ℝ) + γ) * y n := by
          field_simp [h1]
        _ ≤ ((n : ℝ) + γ) * (-Real.log (1 - y n)) := hstep
        _ = (-(n : ℝ) - γ) * Real.log (1 - y n) := by ring
    · filter_upwards with n
      have h1my : 0 < 1 - y n := sub_pos.mpr (hy_lt_one n)
      have hz_eq : z0Critical α γ n / L = 1 - y n := by dsimp [y]; field_simp [hL.ne']; ring
      have hlog_le : -Real.log (1 - y n) ≤ y n / (1 - y n) := by
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1my)
        rw [Real.log_inv] at h1
        have halg : (1 - y n)⁻¹ - 1 = y n / (1 - y n) := by field_simp [h1my.ne']; ring
        linarith
      have hstep := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ (n : ℝ) + γ)
      rw [hz_eq]
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      calc
        (-(n : ℝ) - γ) * Real.log (1 - y n) = ((n : ℝ) + γ) * (-Real.log (1 - y n)) := by ring
        _ ≤ ((n : ℝ) + γ) * (y n / (1 - y n)) := hstep
        _ = ((n : ℝ) + γ) / ((n : ℝ) + 1) * (((n : ℝ) + 1) * y n) / (1 - y n) := by
            field_simp [h1, h1my.ne']
  have hcomp := Real.continuous_exp.continuousAt.tendsto.comp hexp_lim
  refine hcomp.congr fun n ↦ ?_
  have hpos : 0 < z0Critical α γ n / L := div_pos (z0Critical_pos hα0 hα1 hγ n) hL
  simp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos hpos, mul_comm]

/-- Exact limit of `γ^(-n) * (tSteepDescentExpr α γ n / tCoeff α γ n)` for `0 < α < 1` and
`0 < γ`: the rescaled ratio converges to `exp γ * Γ(γ) * γ^(1/2 - γ) / √(2π)`. -/
theorem tendsto_tSteepDescentExpr_div_tCoeff {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ γ ^ (-(n : ℝ)) * (tSteepDescentExpr α γ n / tCoeff α γ n)) atTop
      (𝓝 ((Real.exp γ * Real.Gamma γ * γ ^ (1 / 2 - γ)) / Real.sqrt (2 * Real.pi))) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hL : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hα0, hα1⟩)
  set L : ℝ := Real.log α⁻¹
  have hG : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  set F : ℕ → ℝ := fun n ↦
    (-1 : ℝ) ^ n * ((1 - α) ^ γ / Real.Gamma γ) * (n.factorial : ℝ) *
      ((n : ℝ) + 1) ^ (γ - 1) * γ ^ (-(n : ℝ)) * L ^ (-(n : ℝ) - γ)
  have hF_div : Tendsto (fun n : ℕ ↦ F n / tCoeff α γ n) atTop (𝓝 1) := by
    have heqv := (tCoeff_isEquivalent_factorial_corrected hα0 hα1 hγ).symm
    exact (Asymptotics.isEquivalent_iff_tendsto_one
      (Eventually.of_forall fun n ↦ tCoeff_ne_zero hα0 hα1 hγ n)).mp heqv
  have h1 : Tendsto (fun n : ℕ ↦ (1 + γ * z0Critical α γ n / ((n : ℝ) + 1)) ^ γ)
      atTop (𝓝 1) := by
    have hin : Tendsto (fun n : ℕ ↦ 1 + γ * z0Critical α γ n / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ γ * z0Critical α γ n / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        ((tendsto_z0Critical hα0 hα1 hγ).const_mul γ).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h0
    simpa [Function.comp_def] using
      (Real.continuousAt_rpow_const 1 γ (Or.inl one_ne_zero)).tendsto.comp hin
  have h2 : Tendsto (fun n : ℕ ↦ (1 + γ * (z0Critical α γ n + 1) / ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 1) := by
    have hin : Tendsto (fun n : ℕ ↦ 1 + γ * (z0Critical α γ n + 1) / ((n : ℝ) + 1))
        atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ γ * (z0Critical α γ n + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        (((tendsto_z0Critical hα0 hα1 hγ).add tendsto_const_nhds).const_mul γ).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h0
    simpa [Function.comp_def] using
      (Real.continuousAt_rpow_const 1 (-(1 / 2 : ℝ)) (Or.inl one_ne_zero)).tendsto.comp hin
  have h3 := tendsto_z0Critical_div_log_rpow hα0 hα1 hγ
  have hprod : Tendsto (fun n : ℕ ↦
      (Real.Gamma γ * γ ^ (1 / 2 - γ) / Real.sqrt (2 * Real.pi)) *
        (z0Critical α γ n / L) ^ (-(n : ℝ) - γ) *
        (1 + γ * z0Critical α γ n / ((n : ℝ) + 1)) ^ γ *
        (1 + γ * (z0Critical α γ n + 1) / ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
        (F n / tCoeff α γ n)) atTop
      (𝓝 ((Real.exp γ * Real.Gamma γ * γ ^ (1 / 2 - γ)) / Real.sqrt (2 * Real.pi))) := by
    have hlim := (((h3.const_mul (Real.Gamma γ * γ ^ (1 / 2 - γ) / Real.sqrt (2 * Real.pi))).mul
      h1).mul h2).mul hF_div
    convert hlim using 2
    ring
  refine hprod.congr fun n ↦ ?_
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hz0 : 0 < z0Critical α γ n := z0Critical_pos hα0 hα1 hγ n
  have hA : z0Critical α γ n + ((n : ℝ) + 1) / γ =
      (((n : ℝ) + 1) / γ) * (1 + γ * z0Critical α γ n / ((n : ℝ) + 1)) := by
    field_simp [hγ.ne', hn1.ne']; ring
  have hB : z0Critical α γ n + ((n : ℝ) + 1) / γ + 1 =
      (((n : ℝ) + 1) / γ) * (1 + γ * (z0Critical α γ n + 1) / ((n : ℝ) + 1)) := by
    field_simp [hγ.ne', hn1.ne']; ring
  have hrA : (z0Critical α γ n + ((n : ℝ) + 1) / γ) ^ γ =
      ((n : ℝ) + 1) ^ γ * γ ^ (-γ) * (1 + γ * z0Critical α γ n / ((n : ℝ) + 1)) ^ γ := by
    rw [hA, Real.mul_rpow (by positivity) (by positivity),
      Real.div_rpow hn1.le hγ.le, div_eq_mul_inv, ← Real.rpow_neg hγ.le]
  have hrB : (z0Critical α γ n + ((n : ℝ) + 1) / γ + 1) ^ (-(1 / 2 : ℝ)) =
      ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * γ ^ (1 / 2 : ℝ) *
        (1 + γ * (z0Critical α γ n + 1) / ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) := by
    rw [hB, Real.mul_rpow (by positivity) (by positivity),
      Real.div_rpow hn1.le hγ.le, div_eq_mul_inv, ← Real.rpow_neg hγ.le, neg_neg]
  have hrZ : z0Critical α γ n ^ (-(n : ℝ) - γ) =
      (z0Critical α γ n / L) ^ (-(n : ℝ) - γ) * L ^ (-(n : ℝ) - γ) := by
    rw [Real.div_rpow hz0.le hL.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hL _).ne']
  have hn_comb : ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1) ^ γ *
      ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) = ((n : ℝ) + 1) ^ (γ - 1) := by
    rw [← Real.rpow_add hn1, ← Real.rpow_add hn1]; congr 1; ring
  have hγ_comb : γ ^ (-γ) * γ ^ (1 / 2 : ℝ) = γ ^ (1 / 2 - γ) := by
    rw [← Real.rpow_add hγ]; congr 1; ring
  have hmain : γ ^ (-(n : ℝ)) * tSteepDescentExpr α γ n =
      (Real.Gamma γ * γ ^ (1 / 2 - γ) / Real.sqrt (2 * Real.pi)) *
        (z0Critical α γ n / L) ^ (-(n : ℝ) - γ) *
        (1 + γ * z0Critical α γ n / ((n : ℝ) + 1)) ^ γ *
        (1 + γ * (z0Critical α γ n + 1) / ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) * F n := by
    rw [tSteepDescentExpr_def, hrA, hrB, hrZ]
    dsimp [F]
    have h1 : ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1) ^ γ *
        ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) = ((n : ℝ) + 1) ^ (γ - 1) := hn_comb
    have h2 : γ ^ (-γ) * γ ^ (1 / 2 : ℝ) = γ ^ (1 / 2 - γ) := hγ_comb
    have hGne : Real.Gamma γ ≠ 0 := hG.ne'
    have hsqne : Real.sqrt (2 * Real.pi) ≠ 0 := hsq.ne'
    calc
      γ ^ (-(n : ℝ)) * ((-1 : ℝ) ^ n * ((1 - α) ^ γ / Real.sqrt (2 * Real.pi)) *
          (n.factorial : ℝ) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
          ((z0Critical α γ n / L) ^ (-(n : ℝ) - γ) * L ^ (-(n : ℝ) - γ)) *
          (((n : ℝ) + 1) ^ γ * γ ^ (-γ) * (1 + γ * z0Critical α γ n / ((n : ℝ) + 1)) ^ γ) *
          (((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * γ ^ (1 / 2 : ℝ) *
            (1 + γ * (z0Critical α γ n + 1) / ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ))))
          = (1 / Real.sqrt (2 * Real.pi)) * (γ ^ (-γ) * γ ^ (1 / 2 : ℝ)) *
              (((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1) ^ γ *
                ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) *
              (z0Critical α γ n / L) ^ (-(n : ℝ) - γ) *
              (1 + γ * z0Critical α γ n / ((n : ℝ) + 1)) ^ γ *
              (1 + γ * (z0Critical α γ n + 1) / ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
              ((-1 : ℝ) ^ n * (1 - α) ^ γ * (n.factorial : ℝ) * γ ^ (-(n : ℝ)) *
                L ^ (-(n : ℝ) - γ)) := by ring
      _ = (Real.Gamma γ * γ ^ (1 / 2 - γ) / Real.sqrt (2 * Real.pi)) *
            (z0Critical α γ n / L) ^ (-(n : ℝ) - γ) *
            (1 + γ * z0Critical α γ n / ((n : ℝ) + 1)) ^ γ *
            (1 + γ * (z0Critical α γ n + 1) / ((n : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
            ((-1 : ℝ) ^ n * ((1 - α) ^ γ / Real.Gamma γ) * (n.factorial : ℝ) *
              ((n : ℝ) + 1) ^ (γ - 1) * γ ^ (-(n : ℝ)) * L ^ (-(n : ℝ) - γ)) := by
            rw [h1, h2]; field_simp [hGne, hsqne]
  rw [← mul_div_assoc, ← hmain, mul_div_assoc]

/-- Repaired steepest-descent asymptotic formula for `tCoeff α γ n` including both the missing
`γ^(-n)` scaling and the exact Stirling normalization factor
`√(2π) / (exp γ * Γ(γ) * γ^(1/2 - γ))`. -/
theorem tCoeff_isEquivalent_steepDescent_repaired {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) :
    (fun n : ℕ ↦ tCoeff α γ n) ~[atTop]
      (fun n : ℕ ↦ (Real.sqrt (2 * Real.pi) /
        (Real.exp γ * Real.Gamma γ * γ ^ (1 / 2 - γ))) * γ ^ (-(n : ℝ)) *
        tSteepDescentExpr α γ n) := by
  have hG : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hc_pos : 0 < (Real.exp γ * Real.Gamma γ * γ ^ (1 / 2 - γ)) / Real.sqrt (2 * Real.pi) := by
    positivity
  refine IsEquivalent.symm ((Asymptotics.isEquivalent_iff_tendsto_one
    (Eventually.of_forall fun n ↦ tCoeff_ne_zero hα0 hα1 hγ n)).mpr ?_)
  have hlim := (tendsto_tSteepDescentExpr_div_tCoeff hα0 hα1 hγ).const_mul
    (Real.sqrt (2 * Real.pi) / (Real.exp γ * Real.Gamma γ * γ ^ (1 / 2 - γ)))
  have hmul_one : Real.sqrt (2 * Real.pi) / (Real.exp γ * Real.Gamma γ * γ ^ (1 / 2 - γ)) *
      ((Real.exp γ * Real.Gamma γ * γ ^ (1 / 2 - γ)) / Real.sqrt (2 * Real.pi)) = 1 := by
    field_simp [hsq.ne', (Real.exp_pos γ).ne', hG.ne', (Real.rpow_pos_of_pos hγ _).ne']
  rw [hmul_one] at hlim
  exact hlim.congr fun n ↦ by dsimp only [Pi.div_apply]; ring

/-- For every `0 < α < 1` and every `0 < γ`, the uncorrected source steepest-descent expression is
not asymptotically equivalent to `tCoeff α γ n`. -/
theorem not_tCoeff_isEquivalent_tSteepDescentExpr_of_pos {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) :
    ¬ ((fun n : ℕ ↦ tCoeff α γ n) ~[atTop] (fun n : ℕ ↦ tSteepDescentExpr α γ n)) := by
  intro heqv
  have h1 : Tendsto (fun n : ℕ ↦ tSteepDescentExpr α γ n / tCoeff α γ n) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one
      (Eventually.of_forall fun n ↦ tCoeff_ne_zero hα0 hα1 hγ n)).mp heqv.symm
  have h2 := tendsto_tSteepDescentExpr_div_tCoeff hα0 hα1 hγ
  set c : ℝ := (Real.exp γ * Real.Gamma γ * γ ^ (1 / 2 - γ)) / Real.sqrt (2 * Real.pi)
  have hc_gt : 1 < c := by
    have hst := Real.sqrt_two_pi_mul_rpow_lt_Gamma hγ
    have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    dsimp [c]
    rw [one_lt_div hsq]
    have hprod := mul_lt_mul_of_pos_left hst
      (mul_pos (Real.exp_pos γ) (Real.rpow_pos_of_pos hγ (1 / 2 - γ)))
    have hlhs : Real.exp γ * γ ^ (1 / 2 - γ) *
        (Real.sqrt (2 * Real.pi) * γ ^ (γ - 1 / 2) * Real.exp (-γ)) = Real.sqrt (2 * Real.pi) := by
      have hexp : Real.exp γ * Real.exp (-γ) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hrp : γ ^ (1 / 2 - γ) * γ ^ (γ - 1 / 2) = 1 := by
        rw [← Real.rpow_add hγ, show (1 / 2 : ℝ) - γ + (γ - 1 / 2) = 0 by ring, Real.rpow_zero]
      calc
        Real.exp γ * γ ^ (1 / 2 - γ) *
            (Real.sqrt (2 * Real.pi) * γ ^ (γ - 1 / 2) * Real.exp (-γ))
            = Real.sqrt (2 * Real.pi) * (Real.exp γ * Real.exp (-γ)) *
                (γ ^ (1 / 2 - γ) * γ ^ (γ - 1 / 2)) := by ring
        _ = Real.sqrt (2 * Real.pi) := by rw [hexp, hrp, mul_one, mul_one]
    linarith
  have hpow : Tendsto (fun n : ℕ ↦ (γ⁻¹) ^ n) atTop (𝓝 c) := by
    have hdiv := h2.div h1 one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [h1.eventually_ne one_ne_zero] with n hn
    dsimp only [Pi.div_apply]
    rw [Real.rpow_neg hγ.le, Real.rpow_natCast, inv_pow, mul_div_cancel_right₀ _ hn]
  rcases lt_trichotomy γ 1 with hlt | rfl | hgt
  · have hgt1 : 1 < γ⁻¹ := (one_lt_inv_iff₀.mpr ⟨hγ, hlt⟩)
    have hinf := tendsto_pow_atTop_atTop_of_one_lt hgt1
    exact not_tendsto_nhds_of_tendsto_atTop hinf c hpow
  · have hconst : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 c) := by simpa using hpow
    have heq : (1 : ℝ) = c := tendsto_nhds_unique tendsto_const_nhds hconst
    linarith
  · have hlt1 : γ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hγ.le) hlt1
    have heq : (0 : ℝ) = c := tendsto_nhds_unique h0 hpow
    linarith

/-- Disproof of the uncorrected universally-quantified steepest-descent asymptotic formula. -/
theorem not_tCoeff_isEquivalent_tSteepDescentExpr :
    ¬ (∀ α γ, 0 < α → α < 1 → 0 < γ →
        (fun n : ℕ ↦ tCoeff α γ n) ~[atTop] (fun n : ℕ ↦ tSteepDescentExpr α γ n)) :=
  fun hall ↦ not_tCoeff_isEquivalent_tSteepDescentExpr_of_pos (α := 1 / 2) (γ := 1)
    (by norm_num) (by norm_num) one_pos (hall (1 / 2) 1 (by norm_num) (by norm_num) one_pos)

end Papers.arxiv_2306_10655
