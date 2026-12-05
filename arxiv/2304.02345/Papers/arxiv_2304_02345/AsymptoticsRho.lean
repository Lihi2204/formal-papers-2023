module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lars Becker, "Sharp Fourier extension for functions with localized support on the circle",
arXiv:2304.02345, https://arxiv.org/abs/2304.02345 (DOI: https://doi.org/10.4171/rmi/1532).
Original paper copyright (c) 2023-2024 Lars Becker, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Asymptotics of the Radial Three-Fold Convolution Density `ρ`

Self-contained Lean 4 formalization of the explicit radial density formula `ρ(r)` and all
technical asymptotic estimates from Section 5 of Lars Becker, *Sharp Fourier extension for
functions with localized support on the circle* (`main.tex`).

## Main declarations

- **Explicit radial formula**:
  - `Papers.arxiv_2304_02345.rhoLower`, `Papers.arxiv_2304_02345.rhoIntegrand`,
    `Papers.arxiv_2304_02345.rhoFormula`
  - `Papers.arxiv_2304_02345.rhoLower_def`, `Papers.arxiv_2304_02345.rhoIntegrand_def`,
    `Papers.arxiv_2304_02345.rhoFormula_def`, `Papers.arxiv_2304_02345.rhoFormula_nonneg`,
    `Papers.arxiv_2304_02345.rhoLower_of_lt_one`, `Papers.arxiv_2304_02345.rhoLower_of_gt_one`,
    `Papers.arxiv_2304_02345.rhoLower_lt_one`,
    `Papers.arxiv_2304_02345.rhoFormula_eq_setIntegral_Ioo`
- **Auxiliary integral estimates**:
  - `Papers.arxiv_2304_02345.integrableOn_inv_sqrt_mul_sqrt_add`,
    `Papers.arxiv_2304_02345.integral_inv_sqrt_mul_sqrt_add`,
    `Papers.arxiv_2304_02345.auxilliary1`
  - `Papers.arxiv_2304_02345.auxilliary5`
  - `Papers.arxiv_2304_02345.auxilliary6`
  - `Papers.arxiv_2304_02345.symmetric_rho_kernel_approx`
- **Asymptotics near `r = 1` and global bounds on `(0, 3) \ {1}`**:
  - `Papers.arxiv_2304_02345.asymptotics_rhoFormula_gt_one`
  - `Papers.arxiv_2304_02345.asymptotics_rhoFormula_lt_one`
  - `Papers.arxiv_2304_02345.asymptotics_rhoFormula`
  - `Papers.arxiv_2304_02345.rhoFormula_le_of_lt_one`,
    `Papers.arxiv_2304_02345.rhoFormula_le_of_gt_one`,
    `Papers.arxiv_2304_02345.abs_sq_sub_one_mul_rhoFormula_le`

## Source correspondence

`main.tex` (Section 5, lines 471–653):
- `\eqref{rhoformula}`: `Papers.arxiv_2304_02345.rhoLower`,
  `Papers.arxiv_2304_02345.rhoIntegrand`,
  `Papers.arxiv_2304_02345.rhoFormula`.
- `\label{Auxilliary1}`: `Papers.arxiv_2304_02345.integrableOn_inv_sqrt_mul_sqrt_add`,
  `Papers.arxiv_2304_02345.integral_inv_sqrt_mul_sqrt_add`,
  `Papers.arxiv_2304_02345.auxilliary1`.
- `\label{auxilliary5}`: `Papers.arxiv_2304_02345.auxilliary5`.
- `\label{auxilliary6}`: `Papers.arxiv_2304_02345.auxilliary6`.
- `\label{AsymptoticsRho}`: `Papers.arxiv_2304_02345.symmetric_rho_kernel_approx`,
  `Papers.arxiv_2304_02345.asymptotics_rhoFormula_lt_one`,
  `Papers.arxiv_2304_02345.asymptotics_rhoFormula_gt_one`,
  `Papers.arxiv_2304_02345.asymptotics_rhoFormula`, along with global upper bounds
  `Papers.arxiv_2304_02345.rhoFormula_le_of_lt_one`,
  `Papers.arxiv_2304_02345.rhoFormula_le_of_gt_one`, and
  `Papers.arxiv_2304_02345.abs_sq_sub_one_mul_rhoFormula_le`.

## Formalization Notes

In `main.tex` Section 5, three intermediate proof estimates have
minor numerical discrepancies that leave all lemma statements valid:
1. In the `r = 1 - ε` case (line 596), `|(1 / 2) * log (4 - ε) - log (2 - 2 * ε)| ≤ ε` holds
   for `0 < ε ≤ 1 / 10` (the stated `ε / 2` bound fails near `ε = 1 / 10`).
2. In the `r = 1 - ε` case (line 600), `b = (4 - ε) * ε / (2 - 2 * ε)` satisfies
   `b ≤ (13 / 6) * ε` on `(0, 1 / 10]` rather than `(19 / 9) * ε`; combining this with
   `log (1 + 1 / b) ≤ -(1 / 2) - log ε` yields the stated bound in `asymptotics_rhoFormula_lt_one`.
3. In the `r = 1 + ε` case (line 625), the affine substitution
   `u = 1 - ((4 - ε ^ 2) / (4 * (1 + ε))) * (1 - v)` gives `b = 2 * (4 + ε) * ε / (4 - ε ^ 2)`
   rather than `8 * ε / (4 - ε ^ 2)` (shifting the main term by
   `log (1 - ε ^ 2 / 4) - (1 / 2) * log (1 + ε / 4)`), and the stated bound in
   `asymptotics_rhoFormula_gt_one` remains true.
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace Papers.arxiv_2304_02345

/-! ### Explicit radial density formula -/

/-- Lower integration endpoint `A(r) = -1 + max 0 ((3 + r) * (r - 1) / (2 * r))` in the
explicit formula for the radial three-fold convolution density. -/
noncomputable def rhoLower (r : ℝ) : ℝ :=
  -1 + max 0 ((3 + r) * (r - 1) / (2 * r))

/-- Integrand of the explicit radial three-fold convolution density at radius `r` and variable
`u`. -/
noncomputable def rhoIntegrand (r u : ℝ) : ℝ :=
  (Real.sqrt (1 - u ^ 2) * Real.sqrt ((1 - r) ^ 2 / (2 * r) + 1 - u) *
    Real.sqrt ((3 + r) * (1 - r) / (2 * r) + 1 + u))⁻¹

/-- Explicit formula for the radial three-fold convolution density `ρ(r)` on `(0, 3) \ {1}`,
extended by `0` outside `(0, 3) \ {1}`. -/
noncomputable def rhoFormula (r : ℝ) : ℝ :=
  if 0 < r ∧ r < 3 ∧ r ≠ 1 then
    (4 / r) * ∫ u in rhoLower r..1, rhoIntegrand r u
  else 0

/-- Unfolding identity for `rhoLower`. -/
theorem rhoLower_def (r : ℝ) :
    rhoLower r = -1 + max 0 ((3 + r) * (r - 1) / (2 * r)) :=
  rfl

/-- Unfolding identity for `rhoIntegrand`. -/
theorem rhoIntegrand_def (r u : ℝ) :
    rhoIntegrand r u =
      (Real.sqrt (1 - u ^ 2) * Real.sqrt ((1 - r) ^ 2 / (2 * r) + 1 - u) *
        Real.sqrt ((3 + r) * (1 - r) / (2 * r) + 1 + u))⁻¹ :=
  rfl

/-- Unfolding identity for `rhoFormula`. -/
theorem rhoFormula_def (r : ℝ) :
    rhoFormula r =
      if 0 < r ∧ r < 3 ∧ r ≠ 1 then
        (4 / r) * ∫ u in rhoLower r..1, rhoIntegrand r u
      else 0 :=
  rfl

/-- For `0 < r < 1`, the lower endpoint `rhoLower r` equals `-1`. -/
theorem rhoLower_of_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    rhoLower r = -1 := by
  rw [rhoLower, max_eq_left]
  · ring
  · exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (by linarith)

/-- For `1 < r`, the lower endpoint `rhoLower r` equals `-1 + (3 + r) * (r - 1) / (2 * r)`. -/
theorem rhoLower_of_gt_one {r : ℝ} (hr1 : 1 < r) :
    rhoLower r = -1 + (3 + r) * (r - 1) / (2 * r) := by
  rw [rhoLower, max_eq_right]
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

/-- For `0 < r < 3`, the lower endpoint `rhoLower r` satisfies `rhoLower r < 1`. -/
theorem rhoLower_lt_one {r : ℝ} (hr0 : 0 < r) (hr3 : r < 3) :
    rhoLower r < 1 := by
  rcases le_or_gt r 1 with hr1 | hr1
  · have hle : (3 + r) * (r - 1) / (2 * r) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (by linarith)
    rw [rhoLower, max_eq_left hle]
    norm_num
  · rw [rhoLower_of_gt_one hr1]
    have hdiv : (3 + r) * (r - 1) / (2 * r) < 2 :=
      (div_lt_iff₀ (by linarith : 0 < 2 * r)).mpr (by nlinarith)
    linarith

private lemma rhoFormula_of_mem {r : ℝ} (hr0 : 0 < r) (hr3 : r < 3) (hr1 : r ≠ 1) :
    rhoFormula r = (4 / r) * ∫ u in rhoLower r..1, rhoIntegrand r u := by
  rw [rhoFormula]
  split_ifs with h
  · rfl
  · exact absurd ⟨hr0, hr3, hr1⟩ h

/-- The radial density `rhoFormula r` is everywhere nonnegative. -/
theorem rhoFormula_nonneg (r : ℝ) : 0 ≤ rhoFormula r := by
  rw [rhoFormula]
  split_ifs with hr
  · refine mul_nonneg (div_nonneg (by norm_num) hr.1.le) ?_
    refine intervalIntegral.integral_nonneg (rhoLower_lt_one hr.1 hr.2.1).le fun u _ ↦ ?_
    rw [rhoIntegrand]
    exact inv_nonneg.mpr (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))
  · exact le_rfl

/-- On `(0, 3) \ {1}`, `rhoFormula r` equals `(4 / r)` times the set integral of
`rhoIntegrand r` over `Set.Ioo (rhoLower r) 1`. -/
theorem rhoFormula_eq_setIntegral_Ioo {r : ℝ} (hr0 : 0 < r) (hr3 : r < 3) (hr1 : r ≠ 1) :
    rhoFormula r = (4 / r) * ∫ u in Set.Ioo (rhoLower r) 1, rhoIntegrand r u := by
  rw [rhoFormula_of_mem hr0 hr3 hr1,
    intervalIntegral.integral_of_le (rhoLower_lt_one hr0 hr3).le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-! ### Auxiliary integral estimates (`Auxilliary1`, `auxilliary5`, `auxilliary6`) -/

/-- For `δ > 0`, the function `u ↦ (√u * √(u + δ))⁻¹` is integrable on `(0, 1)`. -/
theorem integrableOn_inv_sqrt_mul_sqrt_add {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun u ↦ (Real.sqrt u * Real.sqrt (u + δ))⁻¹) (Ioo 0 1) := by
  have hint : IntegrableOn (fun u : ℝ ↦ (Real.sqrt δ)⁻¹ * u ^ (-(1 / 2 : ℝ))) (Ioo 0 1) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)).const_mul _
  refine hint.mono' ?_ ?_
  · exact (by fun_prop : Measurable fun u : ℝ ↦
      (Real.sqrt u * Real.sqrt (u + δ))⁻¹).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu0 : 0 < u := hu.1
    have hsqrt_u : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
    have hsqrt_d : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
    have hsqrt_le : Real.sqrt δ ≤ Real.sqrt (u + δ) := Real.sqrt_le_sqrt (by linarith)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg hsqrt_u.le (Real.sqrt_nonneg _))),
      Real.rpow_neg hu0.le, ← Real.sqrt_eq_rpow,
      mul_inv, mul_comm (Real.sqrt δ)⁻¹ (Real.sqrt u)⁻¹]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hsqrt_d hsqrt_le) (inv_nonneg.mpr hsqrt_u.le)

/-- Exact evaluation of `∫ u in 0..1, (√u * √(u + δ))⁻¹` for `δ > 0`. -/
theorem integral_inv_sqrt_mul_sqrt_add {δ : ℝ} (hδ : 0 < δ) :
    ∫ u in (0 : ℝ)..1, (Real.sqrt u * Real.sqrt (u + δ))⁻¹ =
      -Real.log δ + 2 * Real.log (1 + Real.sqrt (1 + δ)) := by
  have hint : IntervalIntegrable (fun u ↦ (Real.sqrt u * Real.sqrt (u + δ))⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (integrableOn_inv_sqrt_mul_sqrt_add hδ)
  let F : ℝ → ℝ := fun u ↦ 2 * Real.log (Real.sqrt u + Real.sqrt (u + δ))
  have hpos_sum : ∀ u ∈ Icc (0 : ℝ) 1, 0 < Real.sqrt u + Real.sqrt (u + δ) := fun u hu ↦
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg u) (Real.sqrt_pos.mpr (by linarith [hu.1]))
  have hcont : ContinuousOn F (Icc 0 1) :=
    ((Real.continuous_sqrt.continuousOn.add
      ((continuous_id.add continuous_const).sqrt.continuousOn)).log
      fun u hu ↦ (hpos_sum u hu).ne').const_mul 2
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivAt F (Real.sqrt u * Real.sqrt (u + δ))⁻¹ u := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hud0 : 0 < u + δ := by linarith
    have hs1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := Real.hasDerivAt_sqrt hu0.ne'
    have hs2 : HasDerivAt (fun t ↦ Real.sqrt (t + δ)) (1 / (2 * Real.sqrt (u + δ))) u :=
      ((hasDerivAt_id u).add_const δ).sqrt hud0.ne'
    have hlog := ((hs1.add hs2).log (hpos_sum u (Ioo_subset_Icc_self hu)).ne').const_mul 2
    dsimp only [Pi.add_apply] at hlog
    convert hlog using 1
    have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
    have hsud : 0 < Real.sqrt (u + δ) := Real.sqrt_pos.mpr hud0
    have hadd : Real.sqrt u + Real.sqrt (u + δ) ≠ 0 := (add_pos hsu hsud).ne'
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint]
  simp only [F, Real.sqrt_zero, zero_add, Real.sqrt_one]
  have hsq : 2 * Real.log (Real.sqrt δ) = Real.log δ := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt hδ.le]
  linarith

/-- Quantitative approximation `0 ≤ ∫ u in 0..1, (√u * √(u + δ))⁻¹ - log (4 / δ) ≤ δ / 2`
for `δ > 0`. -/
theorem auxilliary1 {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ (∫ u in (0 : ℝ)..1, (Real.sqrt u * Real.sqrt (u + δ))⁻¹) - Real.log (4 / δ) ∧
      (∫ u in (0 : ℝ)..1, (Real.sqrt u * Real.sqrt (u + δ))⁻¹) - Real.log (4 / δ) ≤ δ / 2 := by
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have h1d : 1 < Real.sqrt (1 + δ) := by
    have hlt : Real.sqrt 1 < Real.sqrt (1 + δ) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
    rwa [Real.sqrt_one] at hlt
  have hdiff : -Real.log δ + 2 * Real.log (1 + Real.sqrt (1 + δ)) -
      (2 * Real.log 2 - Real.log δ) =
      2 * Real.log ((1 + Real.sqrt (1 + δ)) / 2) := by
    rw [Real.log_div (by linarith) (by norm_num)]; ring
  rw [integral_inv_sqrt_mul_sqrt_add hδ, Real.log_div (by norm_num) hδ.ne', hlog4, hdiff]
  constructor
  · exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  · have hlog_le : Real.log ((1 + Real.sqrt (1 + δ)) / 2) ≤
        (1 + Real.sqrt (1 + δ)) / 2 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    have hsqrt_sub : Real.sqrt (1 + δ) - 1 ≤ δ / 2 := by
      have hprod : (Real.sqrt (1 + δ) - 1) * (Real.sqrt (1 + δ) + 1) = δ := by
        have hsq : Real.sqrt (1 + δ) ^ 2 = 1 + δ := Real.sq_sqrt (by linarith)
        linarith [show (Real.sqrt (1 + δ) - 1) * (Real.sqrt (1 + δ) + 1) =
          Real.sqrt (1 + δ) ^ 2 - 1 by ring]
      have h2 : 2 ≤ Real.sqrt (1 + δ) + 1 := by linarith
      nlinarith
    linarith

private lemma intervalIntegrable_inv_sqrt_one_sub {a : ℝ} (ha : 0 < a) :
    IntervalIntegrable (fun x ↦ (Real.sqrt (1 - x) * Real.sqrt (a + 1 - x))⁻¹) volume 0 1 := by
  have h0 : IntervalIntegrable (fun u ↦ (Real.sqrt u * Real.sqrt (u + a))⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (integrableOn_inv_sqrt_mul_sqrt_add ha)
  have h1 : IntervalIntegrable (fun x ↦ (Real.sqrt (1 - x) * Real.sqrt ((1 - x) + a))⁻¹)
      volume 0 1 := by
    simpa only [sub_self, sub_zero] using (h0.comp_sub_left 1).symm
  rwa [show (fun x ↦ (Real.sqrt (1 - x) * Real.sqrt ((1 - x) + a))⁻¹) =
      (fun x ↦ (Real.sqrt (1 - x) * Real.sqrt (a + 1 - x))⁻¹) by ext x; ring_nf] at h1

private lemma intervalIntegrable_rhoKernel_zero_one {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    IntervalIntegrable
      (fun x ↦ (Real.sqrt (1 - x ^ 2) * Real.sqrt (a + 1 - x) * Real.sqrt (b + 1 + x))⁻¹)
      volume 0 1 := by
  refine (intervalIntegrable_inv_sqrt_one_sub ha).mono_fun' ?_ ?_
  · exact (by fun_prop : Measurable fun x : ℝ ↦
      (Real.sqrt (1 - x ^ 2) * Real.sqrt (a + 1 - x) *
        Real.sqrt (b + 1 + x))⁻¹).aestronglyMeasurable
  · refine (ae_restrict_mem measurableSet_uIoc).mono fun x hx ↦ ?_
    dsimp only
    rw [uIoc_of_le zero_le_one] at hx
    rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · simp
    · have hx0 : 0 < x := hx.1
      have h1x_pos : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr (by linarith)
      have h1x2_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
      have hax_pos : 0 < Real.sqrt (a + 1 - x) := Real.sqrt_pos.mpr (by linarith)
      have hbx_ge : 1 ≤ Real.sqrt (b + 1 + x) := Real.one_le_sqrt.mpr (by linarith)
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg (mul_nonneg h1x2_pos.le hax_pos.le)
        (by linarith)))]
      refine inv_anti₀ (mul_pos h1x_pos hax_pos) ?_
      calc
        Real.sqrt (1 - x) * Real.sqrt (a + 1 - x)
            ≤ Real.sqrt (1 - x ^ 2) * Real.sqrt (a + 1 - x) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith)) hax_pos.le
        _ = Real.sqrt (1 - x ^ 2) * Real.sqrt (a + 1 - x) * 1 := (mul_one _).symm
        _ ≤ Real.sqrt (1 - x ^ 2) * Real.sqrt (a + 1 - x) * Real.sqrt (b + 1 + x) :=
          mul_le_mul_of_nonneg_left hbx_ge (mul_nonneg h1x2_pos.le hax_pos.le)

private lemma intervalIntegrable_rhoKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable
      (fun u ↦ (Real.sqrt (1 - u ^ 2) * Real.sqrt (a + 1 - u) * Real.sqrt (b + 1 + u))⁻¹)
      volume (-1) 1 := by
  have h01 := intervalIntegrable_rhoKernel_zero_one hb ha.le
  have hneg : IntervalIntegrable
      (fun u ↦ (Real.sqrt (1 - u ^ 2) * Real.sqrt (a + 1 - u) * Real.sqrt (b + 1 + u))⁻¹)
      volume (-1) 0 := by
    have hcomp := (IntervalIntegrable.iff_comp_neg (a := 0) (b := 1)).mp h01
    rw [neg_zero] at hcomp
    have heq : (fun x : ℝ ↦ (Real.sqrt (1 - (-x) ^ 2) * Real.sqrt (b + 1 - (-x)) *
        Real.sqrt (a + 1 + (-x)))⁻¹) =
        (fun u ↦ (Real.sqrt (1 - u ^ 2) * Real.sqrt (a + 1 - u) *
          Real.sqrt (b + 1 + u))⁻¹) := by
      ext u; rw [neg_sq, sub_neg_eq_add]; ring_nf
    rw [heq] at hcomp
    exact hcomp.symm
  exact hneg.trans (intervalIntegrable_rhoKernel_zero_one ha hb.le)

/-- Perturbation estimate removing the `b` shift in the symmetric radial kernel on `(0, 1)`. -/
theorem auxilliary5 {a b : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) :
    |(∫ x in (0 : ℝ)..1,
        (Real.sqrt (1 - x ^ 2) * Real.sqrt (a + 1 - x) * Real.sqrt (b + 1 + x))⁻¹) -
      (∫ x in (0 : ℝ)..1,
        (Real.sqrt (1 - x ^ 2) * Real.sqrt (a + 1 - x) * Real.sqrt (1 + x))⁻¹)| ≤
      b / 2 * (Real.log (4 / a) + a / 2) := by
  let f : ℝ → ℝ := fun x ↦
    (Real.sqrt (1 - x ^ 2) * Real.sqrt (a + 1 - x) * Real.sqrt (b + 1 + x))⁻¹
  let g : ℝ → ℝ := fun x ↦
    (Real.sqrt (1 - x ^ 2) * Real.sqrt (a + 1 - x) * Real.sqrt (1 + x))⁻¹
  let h : ℝ → ℝ := fun x ↦ (b / 2) * (Real.sqrt (1 - x) * Real.sqrt (a + 1 - x))⁻¹
  have hf : IntervalIntegrable f volume 0 1 := intervalIntegrable_rhoKernel_zero_one ha0 hb0.le
  have hg : IntervalIntegrable g volume 0 1 := by
    simpa only [g, zero_add] using intervalIntegrable_rhoKernel_zero_one ha0 le_rfl
  have hh : IntervalIntegrable h volume 0 1 :=
    (intervalIntegrable_inv_sqrt_one_sub ha0).const_mul (b / 2)
  have hbound : ∀ x ∈ Ioo (0 : ℝ) 1, |f x - g x| ≤ h x := by
    intro x hx
    have hx0 : 0 < x := hx.1; have hx1 : x < 1 := hx.2
    have h1x : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr (by linarith)
    have h1x2 : Real.sqrt (1 - x) ≤ Real.sqrt (1 - x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have hax : 0 < Real.sqrt (a + 1 - x) := Real.sqrt_pos.mpr (by linarith)
    have h1px : 1 ≤ Real.sqrt (1 + x) := Real.one_le_sqrt.mpr (by linarith)
    have hbpx : 1 ≤ Real.sqrt (b + 1 + x) := Real.one_le_sqrt.mpr (by linarith)
    have hdiff_inv : |(Real.sqrt (b + 1 + x))⁻¹ - (Real.sqrt (1 + x))⁻¹| ≤ b / 2 := by
      have hlt : Real.sqrt (1 + x) < Real.sqrt (b + 1 + x) :=
        Real.sqrt_lt_sqrt (by linarith) (by linarith)
      rw [abs_of_neg (sub_neg.mpr (inv_strictAnti₀ (by linarith) hlt)), neg_sub]
      have hrat : (Real.sqrt (b + 1 + x) - Real.sqrt (1 + x)) *
          (Real.sqrt (b + 1 + x) + Real.sqrt (1 + x)) = b := by
        have h1 : Real.sqrt (b + 1 + x) ^ 2 = b + 1 + x := Real.sq_sqrt (by linarith)
        have h2 : Real.sqrt (1 + x) ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
        nlinarith
      have hnum : (Real.sqrt (1 + x))⁻¹ - (Real.sqrt (b + 1 + x))⁻¹ =
          b / (Real.sqrt (1 + x) * Real.sqrt (b + 1 + x) *
            (Real.sqrt (b + 1 + x) + Real.sqrt (1 + x))) := by
        have hne : Real.sqrt (1 + x) ≠ 0 ∧ Real.sqrt (b + 1 + x) ≠ 0 ∧
            Real.sqrt (b + 1 + x) + Real.sqrt (1 + x) ≠ 0 := ⟨by linarith, by linarith, by linarith⟩
        field_simp [hne.1, hne.2.1, hne.2.2]; linarith [hrat]
      rw [hnum]
      have hprod1 : 1 ≤ Real.sqrt (1 + x) * Real.sqrt (b + 1 + x) := by nlinarith
      exact div_le_div_of_nonneg_left hb0.le (by positivity) (by nlinarith)
    rw [show f x - g x = (Real.sqrt (1 - x ^ 2) * Real.sqrt (a + 1 - x))⁻¹ *
        ((Real.sqrt (b + 1 + x))⁻¹ - (Real.sqrt (1 + x))⁻¹) by simp only [f, g, mul_inv]; ring,
      abs_mul, abs_of_nonneg (inv_nonneg.mpr (mul_nonneg (by linarith) hax.le))]
    exact (mul_le_mul (inv_anti₀ (mul_pos h1x hax) (mul_le_mul_of_nonneg_right h1x2 hax.le))
      hdiff_inv (abs_nonneg _) (inv_nonneg.mpr (mul_nonneg h1x.le hax.le))).trans_eq
      (by simp only [h]; ring)
  calc
    |(∫ x in (0 : ℝ)..1, f x) - ∫ x in (0 : ℝ)..1, g x|
        = |∫ x in (0 : ℝ)..1, (f x - g x)| := by rw [intervalIntegral.integral_sub hf hg]
    _ ≤ ∫ x in (0 : ℝ)..1, |f x - g x| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ x in (0 : ℝ)..1, h x :=
      intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (hf.sub hg).abs hh hbound
    _ = (b / 2) * ∫ x in (0 : ℝ)..1, (Real.sqrt (1 - x) * Real.sqrt (a + 1 - x))⁻¹ := by
      simp only [h, intervalIntegral.integral_const_mul]
    _ = (b / 2) * ∫ u in (0 : ℝ)..1, (Real.sqrt u * Real.sqrt (u + a))⁻¹ := by
      congr 1
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun u ↦ (Real.sqrt u * Real.sqrt (u + a))⁻¹) 1 (a := 0) (b := 1)
      simp only [sub_self, sub_zero] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      ring_nf
    _ ≤ b / 2 * (Real.log (4 / a) + a / 2) :=
      mul_le_mul_of_nonneg_left (by linarith [(auxilliary1 ha0).2]) (by linarith)

/-- Asymptotic evaluation of the half-interval radial kernel with one shift parameter
`a ∈ (0, 1)`. -/
theorem auxilliary6 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    |(∫ x in (0 : ℝ)..1,
        ((1 + x) * Real.sqrt (1 - x) * Real.sqrt (a + 1 - x))⁻¹) -
      (1 / 2) * Real.log (8 / a)| ≤ (1 / 2) * a * Real.log (1 + 1 / a) := by
  have hsub : ∫ x in (0 : ℝ)..1, ((1 + x) * Real.sqrt (1 - x) * Real.sqrt (a + 1 - x))⁻¹ =
      ∫ v in (0 : ℝ)..1, ((2 - v) * Real.sqrt v * Real.sqrt (a + v))⁻¹ := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun v ↦ ((2 - v) * Real.sqrt v * Real.sqrt (a + v))⁻¹) 1 (a := 0) (b := 1)
    simp only [sub_self, sub_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring_nf
  rw [hsub]
  let f₁ : ℝ → ℝ := fun v ↦ (1 / 2) * (Real.sqrt v * Real.sqrt (v + a))⁻¹
  let f₂ : ℝ → ℝ := fun v ↦ (1 / 2) * (2 - v)⁻¹
  let f₃ : ℝ → ℝ := fun v ↦
    (a / 2) * ((2 - v) * Real.sqrt (a + v) * (Real.sqrt v + Real.sqrt (a + v)))⁻¹
  have hf₁ : IntervalIntegrable f₁ volume 0 1 :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (integrableOn_inv_sqrt_mul_sqrt_add ha0)).const_mul (1 / 2)
  have hf₂ : IntervalIntegrable f₂ volume 0 1 :=
    (ContinuousOn.const_mul (ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id)
      fun v hv ↦ by dsimp; linarith [hv.2]) _).intervalIntegrable_of_Icc zero_le_one
  have hf₃ : IntervalIntegrable f₃ volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one (ContinuousOn.const_mul ?_ _)
    refine ContinuousOn.inv₀ (((continuousOn_const.sub continuousOn_id).mul
      ((continuousOn_const.add continuousOn_id).sqrt)).mul
      (continuousOn_id.sqrt.add (continuousOn_const.add continuousOn_id).sqrt)) fun v hv ↦ ?_
    have h2 : 0 < Real.sqrt (a + v) := Real.sqrt_pos.mpr (by linarith [hv.1])
    exact (mul_pos (mul_pos (by linarith [hv.2]) h2)
      (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg v) h2)).ne'
  have hdecomp : ∫ v in (0 : ℝ)..1, ((2 - v) * Real.sqrt v * Real.sqrt (a + v))⁻¹ =
      (∫ v in (0 : ℝ)..1, f₁ v) + (∫ v in (0 : ℝ)..1, f₂ v) - ∫ v in (0 : ℝ)..1, f₃ v := by
    rw [← intervalIntegral.integral_add hf₁ hf₂, ← intervalIntegral.integral_sub (hf₁.add hf₂) hf₃]
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun v hv ↦ ?_
    have hv0 : 0 < v := hv.1
    have hsu : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv0
    have hsav : 0 < Real.sqrt (a + v) := Real.sqrt_pos.mpr (by linarith)
    have h2v : 2 - v ≠ 0 := by linarith [hv.2]
    have hsum_ne : Real.sqrt v + Real.sqrt (a + v) ≠ 0 := (add_pos hsu hsav).ne'
    simp only [f₁, f₂, f₃]; rw [add_comm v a]; field_simp
    nlinarith [Real.sq_sqrt hv0.le, Real.sq_sqrt (by linarith : 0 ≤ a + v)]
  have hI₂ : ∫ v in (0 : ℝ)..1, f₂ v = (1 / 2) * Real.log 2 := by
    simp only [f₂, intervalIntegral.integral_const_mul]
    congr 1
    have hc := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u⁻¹) 2 (a := 0) (b := 1)
    rw [show (2 - 1 : ℝ) = 1 by norm_num, show (2 - 0 : ℝ) = 2 by norm_num] at hc
    rw [hc, integral_inv_of_pos zero_lt_one (by norm_num)]
    norm_num
  have hlog8 : (1 / 2) * Real.log (4 / a) + (1 / 2) * Real.log 2 = (1 / 2) * Real.log (8 / a) := by
    rw [← mul_add, ← Real.log_mul (by positivity) (by norm_num)]; ring_nf
  have hE₃_bounds : 0 ≤ ∫ v in (0 : ℝ)..1, f₃ v ∧
      ∫ v in (0 : ℝ)..1, f₃ v ≤ (1 / 2) * a * Real.log (1 + 1 / a) := by
    constructor
    · refine intervalIntegral.integral_nonneg zero_le_one fun v hv ↦ ?_
      have h2v : 0 ≤ 2 - v := by linarith [hv.2]
      simp only [f₃]; positivity
    · have hint_inv : IntervalIntegrable (fun v ↦ (a / 2) * (v + a)⁻¹) volume 0 1 :=
        (ContinuousOn.intervalIntegrable_of_Icc zero_le_one
          (ContinuousOn.inv₀ (continuousOn_id.add continuousOn_const)
            fun v hv ↦ by dsimp; linarith [hv.1])).const_mul _
      have hle : ∫ v in (0 : ℝ)..1, f₃ v ≤ (a / 2) * ∫ v in (0 : ℝ)..1, (v + a)⁻¹ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on zero_le_one hf₃ hint_inv fun v hv ↦ ?_
        refine mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith [hv.1]) ?_) (by linarith)
        have hsq : Real.sqrt (a + v) * Real.sqrt (a + v) = v + a := by
          rw [Real.mul_self_sqrt (by linarith [hv.1])]; ring
        have hsav : 0 ≤ Real.sqrt (a + v) := Real.sqrt_nonneg _
        calc
          v + a = 1 * (Real.sqrt (a + v) * Real.sqrt (a + v)) := by rw [one_mul, hsq]
          _ ≤ (2 - v) * (Real.sqrt (a + v) * (Real.sqrt v + Real.sqrt (a + v))) :=
            mul_le_mul (by linarith [hv.2])
              (mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg v]) hsav)
              (mul_nonneg hsav hsav) (by linarith [hv.2])
          _ = (2 - v) * Real.sqrt (a + v) * (Real.sqrt v + Real.sqrt (a + v)) := by ring
      have hint_eval : ∫ v in (0 : ℝ)..1, (v + a)⁻¹ = Real.log (1 + 1 / a) := by
        rw [intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ u⁻¹) a, zero_add,
          integral_inv_of_pos ha0 (by linarith)]
        congr 1; field_simp; ring
      rw [hint_eval] at hle
      linarith
  let E₁ := (∫ v in (0 : ℝ)..1, f₁ v) - (1 / 2) * Real.log (4 / a)
  let E₃ := ∫ v in (0 : ℝ)..1, f₃ v
  have hE₁_bounds : 0 ≤ E₁ ∧ E₁ ≤ a / 4 := by
    have haux := auxilliary1 ha0
    have hE₁_eq : E₁ = (1 / 2) *
        ((∫ v in (0 : ℝ)..1, (Real.sqrt v * Real.sqrt (v + a))⁻¹) - Real.log (4 / a)) := by
      simp only [E₁, f₁, intervalIntegral.integral_const_mul]; ring
    rw [hE₁_eq]
    exact ⟨mul_nonneg (by norm_num) haux.1, by linarith [haux.2]⟩
  have hE₁_le_E₃bound : a / 4 ≤ (1 / 2) * a * Real.log (1 + 1 / a) := by
    have h2 : (1 / 2 : ℝ) < Real.log (1 + 1 / a) :=
      lt_trans (lt_trans (by norm_num) Real.log_two_gt_d9)
        (Real.log_lt_log (by norm_num) (by linarith [one_lt_one_div ha0 ha1]))
    nlinarith
  rw [hdecomp, show (∫ v in (0 : ℝ)..1, f₁ v) + (∫ v in (0 : ℝ)..1, f₂ v) -
      (∫ v in (0 : ℝ)..1, f₃ v) - (1 / 2) * Real.log (8 / a) = E₁ - E₃ by
    rw [hI₂, ← hlog8]; simp only [E₁, E₃]; ring, abs_le]
  constructor <;> linarith [hE₁_bounds.1, hE₁_bounds.2, hE₃_bounds.1, hE₃_bounds.2, hE₁_le_E₃bound]

/-- Combined approximation of the symmetric radial kernel integral on `[-1, 1]` for
`0 < a, b < 1`. -/
theorem symmetric_rho_kernel_approx {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    |(∫ u in (-1 : ℝ)..1,
        (Real.sqrt (1 - u ^ 2) * Real.sqrt (a + 1 - u) * Real.sqrt (b + 1 + u))⁻¹) -
      (1 / 2) * (Real.log (8 / a) + Real.log (8 / b))| ≤
      (1 / 2) * (b * Real.log (4 / a) + a * Real.log (4 / b) + a * b +
        a * Real.log (1 + 1 / a) + b * Real.log (1 + 1 / b)) := by
  let K : ℝ → ℝ → ℝ → ℝ := fun c d u ↦
    (Real.sqrt (1 - u ^ 2) * Real.sqrt (c + 1 - u) * Real.sqrt (d + 1 + u))⁻¹
  let M : ℝ → ℝ := fun c ↦
    ∫ x in (0 : ℝ)..1, (Real.sqrt (1 - x ^ 2) * Real.sqrt (c + 1 - x) * Real.sqrt (1 + x))⁻¹
  have hsplit : ∫ u in (-1 : ℝ)..1, K a b u =
      (∫ x in (0 : ℝ)..1, K a b x) + ∫ x in (0 : ℝ)..1, K b a x := by
    have hneg_int : IntervalIntegrable (K a b) volume (-1) 0 :=
      (intervalIntegrable_rhoKernel ha0 hb0).mono_set
        (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
            exact Icc_subset_Icc_right (by norm_num))
    rw [← intervalIntegral.integral_add_adjacent_intervals hneg_int
      (intervalIntegrable_rhoKernel_zero_one ha0 hb0.le), add_comm]
    congr 1
    have hcomp := intervalIntegral.integral_comp_neg (K a b) (a := 0) (b := 1)
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      simp only [K, neg_sq, sub_neg_eq_add]; ring_nf
  have hM_eq : ∀ c : ℝ, M c =
      ∫ x in (0 : ℝ)..1, ((1 + x) * Real.sqrt (1 - x) * Real.sqrt (c + 1 - x))⁻¹ := fun c ↦ by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    have hsq : Real.sqrt (1 - x ^ 2) = Real.sqrt (1 - x) * Real.sqrt (1 + x) := by
      rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring, Real.sqrt_mul (by linarith [hx.2])]
    rw [hsq]
    congr 1
    calc Real.sqrt (1 - x) * Real.sqrt (1 + x) * Real.sqrt (c + 1 - x) * Real.sqrt (1 + x)
        = (Real.sqrt (1 + x) * Real.sqrt (1 + x)) * Real.sqrt (1 - x) * Real.sqrt (c + 1 - x) := by
          ring
      _ = (1 + x) * Real.sqrt (1 - x) * Real.sqrt (c + 1 - x) := by
        rw [Real.mul_self_sqrt (by linarith [hx.1])]
  have h5a := auxilliary5 ha0 hb0
  have h5b := auxilliary5 hb0 ha0
  have h6a := auxilliary6 ha0 ha1
  have h6b := auxilliary6 hb0 hb1
  rw [← hM_eq a] at h6a; rw [← hM_eq b] at h6b
  change |(∫ x in (0 : ℝ)..1, K a b x) - M a| ≤ b / 2 * (Real.log (4 / a) + a / 2) at h5a
  change |(∫ x in (0 : ℝ)..1, K b a x) - M b| ≤ a / 2 * (Real.log (4 / b) + b / 2) at h5b
  change |(∫ u in (-1 : ℝ)..1, K a b u) - (1 / 2) * (Real.log (8 / a) + Real.log (8 / b))| ≤ _
  rw [hsplit, show (∫ x in (0 : ℝ)..1, K a b x) + (∫ x in (0 : ℝ)..1, K b a x) -
      (1 / 2) * (Real.log (8 / a) + Real.log (8 / b)) =
      ((∫ x in (0 : ℝ)..1, K a b x) - M a) + (M a - (1 / 2) * Real.log (8 / a)) +
        (((∫ x in (0 : ℝ)..1, K b a x) - M b) + (M b - (1 / 2) * Real.log (8 / b))) by ring]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))).trans ?_
  linarith [h5a, h5b, h6a, h6b]

/-! ### Asymptotics near `r = 1` and global bounds (`AsymptoticsRho`) -/

private lemma exp_half_lt : Real.exp (1 / 2) < 165 / 100 := by
  have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
  have hlt : Real.exp (1 / 2) ^ 2 < (165 / 100 : ℝ) ^ 2 := by
    rw [hsq]; exact Real.exp_one_lt_d9.trans (by norm_num)
  nlinarith [Real.exp_pos (1 / 2)]

private lemma log_one_add_inv_le_neg_half {b ε : ℝ} (hb0 : 0 < b) (hε0 : 0 < ε)
    (hle : 1 + 1 / b ≤ (481 / 800) / ε) :
    Real.log (1 + 1 / b) ≤ -(1 / 2) - Real.log ε := by
  have hexp : (481 / 800 : ℝ) < Real.exp (-(1 / 2)) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    exact exp_half_lt.trans (by norm_num)
  calc
    Real.log (1 + 1 / b) ≤ Real.log (Real.exp (-(1 / 2)) / ε) :=
      Real.log_le_log (by positivity) (hle.trans (div_le_div_of_nonneg_right hexp.le hε0.le))
    _ = -(1 / 2) - Real.log ε := by
      rw [Real.log_div (Real.exp_pos _).ne' hε0.ne', Real.log_exp]

private lemma log_four_div_sq_le {a ε : ℝ} (ha0 : 0 < a) (hε0 : 0 < ε) (hle : 4 / a ≤ 8 / ε ^ 2) :
    Real.log (4 / a) ≤ 3 * Real.log 2 - 2 * Real.log ε := by
  calc
    Real.log (4 / a) ≤ Real.log (8 / ε ^ 2) := Real.log_le_log (by positivity) hle
    _ = 3 * Real.log 2 - 2 * Real.log ε := by
      rw [Real.log_div (by norm_num) (by positivity),
        show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow, Real.log_pow]; norm_num

private lemma log_four_div_le {b ε : ℝ} (hb0 : 0 < b) (hε0 : 0 < ε) (hle : 4 / b ≤ 2 / ε) :
    Real.log (4 / b) ≤ Real.log 2 - Real.log ε := by
  calc
    Real.log (4 / b) ≤ Real.log (2 / ε) := Real.log_le_log (by positivity) hle
    _ = Real.log 2 - Real.log ε := Real.log_div (by norm_num) hε0.ne'

private lemma symmetric_rho_error_linear {a b ε A B La La_max : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (ha_le : a ≤ A * ε) (hb_le : b ≤ B * ε)
    (h4a : Real.log (4 / a) ≤ 3 * Real.log 2 - 2 * Real.log ε)
    (h4b : Real.log (4 / b) ≤ Real.log 2 - Real.log ε)
    (h1a : Real.log (1 + 1 / a) ≤ La - 2 * Real.log ε)
    (h1b : Real.log (1 + 1 / b) ≤ -(1 / 2) - Real.log ε)
    (hLa : La ≤ La_max) :
    (1 / 2) * (b * Real.log (4 / a) + a * Real.log (4 / b) + a * b +
      a * Real.log (1 + 1 / a) + b * Real.log (1 + 1 / b)) ≤
      ((3 / 2) * (A + B)) * (-ε * Real.log ε) +
        ((1 / 2) * (B * (3 * 0.6931471808 - 1 / 2) +
          A * (0.6931471808 + La_max + B * (1 / 10)))) * ε := by
  have hb_sum : b * Real.log (4 / a) + b * Real.log (1 + 1 / b) ≤
      B * ε * ((3 * Real.log 2 - 1 / 2) - 3 * Real.log ε) := by
    rw [← mul_add]
    have hpos : 0 ≤ Real.log (4 / a) + Real.log (1 + 1 / b) :=
      add_nonneg (Real.log_nonneg ((one_le_div ha0).mpr (by linarith)))
        (Real.log_nonneg (by linarith [div_pos one_pos hb0]))
    exact mul_le_mul hb_le (by linarith) hpos (by positivity)
  have ha_4b : a * Real.log (4 / b) ≤ A * ε * (Real.log 2 - Real.log ε) :=
    mul_le_mul ha_le h4b (Real.log_nonneg ((one_le_div hb0).mpr (by linarith))) (by positivity)
  have ha_b : a * b ≤ A * ε * (B * (1 / 10)) :=
    mul_le_mul ha_le (hb_le.trans (mul_le_mul_of_nonneg_left hε1 hB0)) hb0.le (by positivity)
  have ha_1a : a * Real.log (1 + 1 / a) ≤ A * ε * (La - 2 * Real.log ε) :=
    mul_le_mul ha_le h1a (Real.log_nonneg (by linarith [div_pos one_pos ha0])) (by positivity)
  have hlog2 : Real.log 2 ≤ 0.6931471808 := Real.log_two_lt_d9.le
  have hlin_coef : (1 / 2) * (B * (3 * Real.log 2 - 1 / 2) +
      A * (Real.log 2 + La + B * (1 / 10))) ≤
      (1 / 2) * (B * (3 * 0.6931471808 - 1 / 2) +
        A * (0.6931471808 + La_max + B * (1 / 10))) := by
    have hB_part := mul_le_mul_of_nonneg_left (by linarith :
      3 * Real.log 2 - 1 / 2 ≤ 3 * 0.6931471808 - 1 / 2) hB0
    have hA_part := mul_le_mul_of_nonneg_left (by linarith :
      Real.log 2 + La + B * (1 / 10) ≤ 0.6931471808 + La_max + B * (1 / 10)) hA0
    linarith
  have hstep2 := mul_le_mul_of_nonneg_right hlin_coef hε0.le
  linarith [hb_sum, ha_4b, ha_b, ha_1a, hstep2]

private lemma rho_scale_combine {C I ε K₁ K₂ c₁ c₂ C_max D_max : ℝ}
    (hC0 : 0 ≤ C) (hC_le : C ≤ C_max) (hCD : |C - 4| ≤ D_max * ε)
    (hI_err : |I - (3 * Real.log 2 - (3 / 2) * Real.log ε)| ≤
      K₁ * (-ε * Real.log ε) + K₂ * ε)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) (hK1 : 0 ≤ K₁) (hK2 : 0 ≤ K₂)
    (hlog : C_max * K₁ + (3 / 2) * D_max ≤ c₁)
    (hlin : C_max * K₂ + 3 * D_max * 0.6931471808 ≤ c₂) :
    |C * I + 6 * Real.log ε - 12 * Real.log 2| ≤ -c₁ * ε * Real.log ε + c₂ * ε := by
  set M₀ := 3 * Real.log 2 - (3 / 2) * Real.log ε
  have hlogε_neg : Real.log ε < 0 := Real.log_neg hε0 (by linarith)
  have hu : 0 ≤ -ε * Real.log ε := by nlinarith
  have hM₀_nn : 0 ≤ M₀ := by dsimp only [M₀]; linarith [Real.log_two_gt_d9, hlogε_neg]
  have hmain : |C * I - 4 * M₀| ≤ C * (K₁ * (-ε * Real.log ε) + K₂ * ε) + D_max * ε * M₀ := by
    rw [show C * I - 4 * M₀ = C * (I - M₀) + (C - 4) * M₀ by ring]
    calc
      |C * (I - M₀) + (C - 4) * M₀| ≤ |C * (I - M₀)| + |(C - 4) * M₀| := abs_add_le _ _
      _ = C * |I - M₀| + |C - 4| * M₀ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hC0, abs_of_nonneg hM₀_nn]
      _ ≤ C * (K₁ * (-ε * Real.log ε) + K₂ * ε) + D_max * ε * M₀ :=
        add_le_add (mul_le_mul_of_nonneg_left hI_err hC0) (mul_le_mul_of_nonneg_right hCD hM₀_nn)
  rw [show C * I + 6 * Real.log ε - 12 * Real.log 2 = C * I - 4 * M₀ by simp only [M₀]; ring]
  refine hmain.trans ?_
  have hC_step := mul_le_mul_of_nonneg_right hC_le
    (add_nonneg (mul_nonneg hK1 hu) (mul_nonneg hK2 hε0.le))
  have hD_nn : 0 ≤ D_max := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hCD) hε0
  have hlog2_step := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by linarith : 0 ≤ 3 * D_max)) hε0.le
  have hcomb : (C_max * K₁ + (3 / 2) * D_max) * (-ε * Real.log ε) +
      (C_max * K₂) * ε + (3 * D_max * 0.6931471808) * ε ≤
      c₁ * (-ε * Real.log ε) + c₂ * ε := by
    have h1 := mul_le_mul_of_nonneg_right hlog hu
    have h2 := mul_le_mul_of_nonneg_right hlin hε0.le
    linarith
  have hid : C_max * (K₁ * (-ε * Real.log ε) + K₂ * ε) + D_max * ε * M₀ =
      (C_max * K₁ + (3 / 2) * D_max) * (-ε * Real.log ε) +
        (C_max * K₂) * ε + (3 * D_max * Real.log 2) * ε := by simp only [M₀]; ring
  linarith

private lemma sixteen_div_four_sub_sq_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) :
    0 ≤ 16 / (4 - ε ^ 2) ∧ 16 / (4 - ε ^ 2) ≤ 1600 / 399 ∧
      |16 / (4 - ε ^ 2) - 4| ≤ (40 / 399) * ε := by
  have h4ε2_pos : 0 < 4 - ε ^ 2 := by nlinarith
  have h4ε2_ge : 399 / 100 ≤ 4 - ε ^ 2 := by nlinarith
  refine ⟨by positivity, (div_le_div_iff₀ h4ε2_pos (by norm_num)).mpr (by linarith), ?_⟩
  have hdiff : 16 / (4 - ε ^ 2) - 4 = 4 * ε ^ 2 / (4 - ε ^ 2) := by field_simp; ring
  rw [hdiff, abs_of_nonneg (div_nonneg (by positivity) h4ε2_pos.le), div_le_iff₀ h4ε2_pos]
  nlinarith

private lemma four_div_one_sub_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) :
    0 ≤ 4 / (1 - ε) ∧ 4 / (1 - ε) ≤ 40 / 9 ∧ |4 / (1 - ε) - 4| ≤ (40 / 9) * ε := by
  have h1ε : 0 < 1 - ε := by linarith
  refine ⟨by positivity, (div_le_div_iff₀ h1ε (by norm_num)).mpr (by linarith), ?_⟩
  have hne : 1 - ε ≠ 0 := h1ε.ne'
  have hdiff : 4 / (1 - ε) - 4 = 4 * ε / (1 - ε) := by field_simp; ring
  rw [hdiff, abs_of_nonneg (div_nonneg (by positivity) h1ε.le), div_le_iff₀ h1ε]
  nlinarith

private lemma rhoFormula_gt_one_eq_symmetric {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 11 / 10) :
    rhoFormula r = (16 / (4 - (r - 1) ^ 2)) * ∫ v in (-1 : ℝ)..1,
      (Real.sqrt (1 - v ^ 2) *
        Real.sqrt (2 * (r - 1) ^ 2 / (4 - (r - 1) ^ 2) + 1 - v) *
        Real.sqrt (2 * (4 + (r - 1)) * (r - 1) / (4 - (r - 1) ^ 2) + 1 + v))⁻¹ := by
  set ε := r - 1
  have hε0 : 0 < ε := sub_pos.mpr hr1
  have hε1 : ε ≤ 1 / 10 := by linarith
  have hr_eq : r = 1 + ε := by ring
  have h4ε2_pos : 0 < 4 - ε ^ 2 := by nlinarith
  let a := 2 * ε ^ 2 / (4 - ε ^ 2)
  let b := 2 * (4 + ε) * ε / (4 - ε ^ 2)
  rw [rhoFormula_of_mem (by linarith) (by linarith) hr1.ne', rhoLower_of_gt_one hr1]
  have hL_eq : -1 + (3 + r) * (r - 1) / (2 * r) = 1 - (4 - ε ^ 2) / (2 * (1 + ε)) := by
    rw [hr_eq]; field_simp; ring
  rw [hL_eq]
  set s := (4 - ε ^ 2) / (4 * (1 + ε))
  have hs_pos : 0 < s := by positivity
  have hcomp := intervalIntegral.smul_integral_comp_add_mul
    (fun u ↦ rhoIntegrand r u) s (1 - s) (a := -1) (b := 1)
  simp only [smul_eq_mul] at hcomp
  rw [show 1 - s + s * (-1) = 1 - (4 - ε ^ 2) / (2 * (1 + ε)) by
      simp only [s]; field_simp; ring,
    show 1 - s + s * 1 = 1 by ring] at hcomp
  rw [← hcomp]
  have hpref : (4 / r) * s = (16 / (4 - ε ^ 2)) * s ^ 2 := by
    rw [hr_eq]; simp only [s]; field_simp; ring
  rw [← mul_assoc, hpref, mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun v hv ↦ ?_
  have hv1 : 0 < 1 - v := by linarith [hv.2]
  have hu_sq : 1 - (1 - s + s * v) ^ 2 = s ^ 2 * (1 - v) * (b + 1 + v) := by
    rw [show 1 - (1 - s + s * v) ^ 2 =
      (1 - (1 - s + s * v)) * (1 + (1 - s + s * v)) by ring,
      show 1 - (1 - s + s * v) = s * (1 - v) by ring,
      show 1 + (1 - s + s * v) = s * (b + 1 + v) by simp only [b, s]; field_simp; ring]
    ring
  have hf1 : (1 - r) ^ 2 / (2 * r) + 1 - (1 - s + s * v) = s * (a + 1 - v) := by
    rw [hr_eq]; simp only [a, s]; field_simp; ring
  have hf2 : (3 + r) * (1 - r) / (2 * r) + 1 + (1 - s + s * v) = s * (1 + v) := by
    rw [hr_eq]; simp only [s]; field_simp; ring
  rw [rhoIntegrand, hu_sq, hf1, hf2]
  have hsqrt_u : Real.sqrt (s ^ 2 * (1 - v) * (b + 1 + v)) =
      s * Real.sqrt (1 - v) * Real.sqrt (b + 1 + v) := by
    rw [mul_assoc, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs_pos.le,
      Real.sqrt_mul hv1.le, mul_assoc]
  have hsqrt_v : Real.sqrt (1 - v ^ 2) = Real.sqrt (1 - v) * Real.sqrt (1 + v) := by
    rw [show 1 - v ^ 2 = (1 - v) * (1 + v) by ring, Real.sqrt_mul hv1.le]
  rw [hsqrt_u, Real.sqrt_mul hs_pos.le, Real.sqrt_mul hs_pos.le, hsqrt_v,
    show s * Real.sqrt (1 - v) * Real.sqrt (b + 1 + v) *
        (Real.sqrt s * Real.sqrt (a + 1 - v)) * (Real.sqrt s * Real.sqrt (1 + v)) =
        s ^ 2 * (Real.sqrt (1 - v) * Real.sqrt (1 + v) * Real.sqrt (a + 1 - v) *
          Real.sqrt (b + 1 + v)) by
      calc _ = (s * (Real.sqrt s * Real.sqrt s)) * (Real.sqrt (1 - v) * Real.sqrt (1 + v) *
              Real.sqrt (a + 1 - v) * Real.sqrt (b + 1 + v)) := by ring
        _ = s ^ 2 * _ := by rw [Real.mul_self_sqrt hs_pos.le, sq],
    mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hs_pos.ne'), one_mul]

/-- Sharp asymptotic estimate for `rhoFormula r` on `(1, 11 / 10]`. -/
theorem asymptotics_rhoFormula_gt_one {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 11 / 10) :
    |rhoFormula r + 6 * Real.log (r - 1) - 12 * Real.log 2| ≤
      -14 * (r - 1) * Real.log (r - 1) + 9 * (r - 1) := by
  set ε := r - 1
  have hε0 : 0 < ε := sub_pos.mpr hr1
  have hε1 : ε ≤ 1 / 10 := by linarith
  have h4ε2_pos : 0 < 4 - ε ^ 2 := by nlinarith
  have h4ε2_ge : 399 / 100 ≤ 4 - ε ^ 2 := by nlinarith
  let a := 2 * ε ^ 2 / (4 - ε ^ 2)
  let b := 2 * (4 + ε) * ε / (4 - ε ^ 2)
  have ha0 : 0 < a := div_pos (by positivity) h4ε2_pos
  have hb0 : 0 < b := div_pos (by positivity) h4ε2_pos
  have ha_le : a ≤ (20 / 399) * ε := by rw [div_le_iff₀ h4ε2_pos]; nlinarith
  have hb_le : b ≤ (820 / 399) * ε := by rw [div_le_iff₀ h4ε2_pos]; nlinarith
  have ha1 : a < 1 := by nlinarith
  have hb1 : b < 1 := by nlinarith
  have hrho_eq := rhoFormula_gt_one_eq_symmetric hr1 hr
  set I := ∫ v in (-1 : ℝ)..1,
    (Real.sqrt (1 - v ^ 2) * Real.sqrt (a + 1 - v) * Real.sqrt (b + 1 + v))⁻¹
  have hlog4a := log_four_div_sq_le ha0 hε0 (by
    rw [show 4 / a = 2 * (4 - ε ^ 2) / ε ^ 2 by simp only [a]; field_simp; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  have hlog4b := log_four_div_le hb0 hε0 (by
    rw [show 4 / b = 2 * (4 - ε ^ 2) / ((4 + ε) * ε) by simp only [b]; field_simp; ring,
      div_le_div_iff₀ (by positivity) hε0]; nlinarith)
  have hlog1a : Real.log (1 + 1 / a) ≤ Real.log 2 + 1 / 400 - 2 * Real.log ε := by
    have hle : 1 + 1 / a ≤ (401 / 200) / ε ^ 2 := by
      rw [show 1 + 1 / a = (4 + ε ^ 2) / (2 * ε ^ 2) by simp only [a]; field_simp; ring,
        div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    calc
      Real.log (1 + 1 / a) ≤ Real.log ((401 / 200) / ε ^ 2) := Real.log_le_log (by positivity) hle
      _ = Real.log 2 + Real.log (401 / 400) - 2 * Real.log ε := by
        rw [Real.log_div (by norm_num) (by positivity),
          show (401 / 200 : ℝ) = 2 * (401 / 400) by norm_num,
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
      _ ≤ Real.log 2 + 1 / 400 - 2 * Real.log ε := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 401 / 400)]
  have hlog1b := log_one_add_inv_le_neg_half hb0 hε0 (by
    rw [show 1 + 1 / b = (4 + 8 * ε + ε ^ 2) / (2 * (4 + ε) * ε) by
      simp only [b]; field_simp; ring, div_le_div_iff₀ (by positivity) hε0]; nlinarith)
  have hmain_err : |(1 / 2) * (Real.log (8 / a) + Real.log (8 / b)) -
      (3 * Real.log 2 - (3 / 2) * Real.log ε)| ≤ (10 / 399 + 1 / 8) * ε := by
    have hl1 : Real.log (4 - ε ^ 2) = Real.log 4 + Real.log (1 - ε ^ 2 / 4) := by
      rw [← Real.log_mul (by norm_num) (by linarith)]; congr 1; ring
    have hl2 : Real.log (4 + ε) = Real.log 4 + Real.log (1 + ε / 4) := by
      rw [← Real.log_mul (by norm_num) (by linarith)]; congr 1; ring
    have hlog_main : (1 / 2) * (Real.log (8 / a) + Real.log (8 / b)) -
        (3 * Real.log 2 - (3 / 2) * Real.log ε) =
        Real.log (1 - ε ^ 2 / 4) - (1 / 2) * Real.log (1 + ε / 4) := by
      have hl8a : Real.log (8 / a) = Real.log 4 + Real.log (4 - ε ^ 2) - 2 * Real.log ε := by
        rw [show 8 / a = 4 * (4 - ε ^ 2) / ε ^ 2 by simp only [a]; field_simp; ring,
          Real.log_div (by positivity) (by positivity),
          Real.log_mul (by norm_num) h4ε2_pos.ne', Real.log_pow]; norm_num
      have hl8b : Real.log (8 / b) =
          Real.log 4 + Real.log (4 - ε ^ 2) - Real.log (4 + ε) - Real.log ε := by
        rw [show 8 / b = 4 * (4 - ε ^ 2) / ((4 + ε) * ε) by simp only [b]; field_simp; ring,
          Real.log_div (by positivity) (by positivity),
          Real.log_mul (by norm_num) h4ε2_pos.ne', Real.log_mul (by linarith) hε0.ne']; ring
      rw [hl8a, hl8b, hl1, hl2, Real.log_four_eq]; ring
    rw [hlog_main, abs_of_nonpos (by
      linarith [Real.log_nonpos (by linarith) (by nlinarith : 1 - ε ^ 2 / 4 ≤ 1),
        Real.log_nonneg (by linarith : 1 ≤ 1 + ε / 4)]), neg_sub]
    have h1_bound : -Real.log (1 - ε ^ 2 / 4) ≤ (10 / 399) * ε := by
      rw [← Real.log_inv]
      have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr (by nlinarith : 0 < 1 - ε ^ 2 / 4))
      rw [show (1 - ε ^ 2 / 4)⁻¹ - 1 = ε ^ 2 / (4 - ε ^ 2) by field_simp; ring] at hle
      exact hle.trans ((div_le_iff₀ h4ε2_pos).mpr (by nlinarith only [hε0, hε1, h4ε2_ge]))
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + ε / 4)]
  have hker_lin := symmetric_rho_error_linear ha0 ha1 hb0 hb1 hε0 hε1 (by norm_num) (by norm_num)
    ha_le hb_le hlog4a hlog4b hlog1a hlog1b
    (by linarith [Real.log_two_lt_d9] : Real.log 2 + 1 / 400 ≤ 0.6931471808 + 1 / 400)
  have hI_err : |I - (3 * Real.log 2 - (3 / 2) * Real.log ε)| ≤
      ((3 / 2) * (20 / 399 + 820 / 399)) * (-ε * Real.log ε) +
        ((1 / 2) * ((820 / 399) * (3 * 0.6931471808 - 1 / 2) +
          (20 / 399) * (0.6931471808 + (0.6931471808 + 1 / 400) + (820 / 399) * (1 / 10))) +
          (10 / 399 + 1 / 8)) * ε := by
    have htri := abs_sub_le I ((1 / 2) * (Real.log (8 / a) + Real.log (8 / b)))
      (3 * Real.log 2 - (3 / 2) * Real.log ε)
    have hker := symmetric_rho_kernel_approx ha0 ha1 hb0 hb1
    change |I - (1 / 2) * (Real.log (8 / a) + Real.log (8 / b))| ≤ _ at hker
    linarith [add_le_add (hker.trans hker_lin) hmain_err]
  obtain ⟨hC0, hC_le, hCD⟩ := sixteen_div_four_sub_sq_bounds hε0 hε1
  change rhoFormula r = (16 / (4 - ε ^ 2)) * I at hrho_eq
  rw [hrho_eq]
  exact rho_scale_combine hC0 hC_le hCD hI_err hε0 hε1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Sharp asymptotic estimate for `rhoFormula r` on `[9 / 10, 1)`. -/
theorem asymptotics_rhoFormula_lt_one {r : ℝ} (hr0 : 9 / 10 ≤ r) (hr1 : r < 1) :
    |rhoFormula r + 6 * Real.log (1 - r) - 12 * Real.log 2| ≤
      -22 * (1 - r) * Real.log (1 - r) + 23 * (1 - r) := by
  set ε := 1 - r
  have hε0 : 0 < ε := sub_pos.mpr hr1
  have hε1 : ε ≤ 1 / 10 := by linarith
  have hr_eq : r = 1 - ε := by ring
  have hr_pos : 0 < r := by linarith
  have h2ε_pos : 0 < 2 - 2 * ε := by linarith
  have h4ε_pos : 0 < 4 - ε := by linarith
  let a := ε ^ 2 / (2 - 2 * ε)
  let b := (4 - ε) * ε / (2 - 2 * ε)
  have ha0 : 0 < a := div_pos (by positivity) h2ε_pos
  have hb0 : 0 < b := div_pos (mul_pos h4ε_pos hε0) h2ε_pos
  have ha_le : a ≤ (1 / 18) * ε := by rw [div_le_iff₀ h2ε_pos]; nlinarith
  have hb_le : b ≤ (13 / 6) * ε := by rw [div_le_iff₀ h2ε_pos]; nlinarith
  have ha1 : a < 1 := by nlinarith
  have hb1 : b < 1 := by nlinarith
  have hrho_eq : rhoFormula r = (4 / (1 - ε)) * ∫ u in (-1 : ℝ)..1,
      (Real.sqrt (1 - u ^ 2) * Real.sqrt (a + 1 - u) * Real.sqrt (b + 1 + u))⁻¹ := by
    rw [rhoFormula_of_mem hr_pos (by linarith) hr1.ne, rhoLower_of_lt_one hr_pos hr1]
    congr 1
    · rw [hr_eq]
    · refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [rhoIntegrand, hr_eq,
        show (1 - (1 - ε)) ^ 2 / (2 * (1 - ε)) = a by simp only [a]; ring_nf,
        show (3 + (1 - ε)) * (1 - (1 - ε)) / (2 * (1 - ε)) = b by simp only [b]; ring_nf]
  set I := ∫ u in (-1 : ℝ)..1,
    (Real.sqrt (1 - u ^ 2) * Real.sqrt (a + 1 - u) * Real.sqrt (b + 1 + u))⁻¹
  have hlog4a := log_four_div_sq_le ha0 hε0 (by
    rw [show 4 / a = 4 * (2 - 2 * ε) / ε ^ 2 by simp only [a]; field_simp,
      div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  have hlog4b := log_four_div_le hb0 hε0 (by
    have h4e : 4 - ε ≠ 0 := h4ε_pos.ne'
    rw [show 4 / b = 4 * (2 - 2 * ε) / ((4 - ε) * ε) by simp only [b]; field_simp,
      div_le_div_iff₀ (mul_pos h4ε_pos hε0) hε0]; nlinarith)
  have hlog1a : Real.log (1 + 1 / a) ≤ Real.log 2 - 2 * Real.log ε := by
    have hpoly : 2 - 2 * ε + ε ^ 2 ≤ 2 := by nlinarith only [hε0, hε1]
    have hle : 1 + 1 / a ≤ 2 / ε ^ 2 := by
      rw [show 1 + 1 / a = (2 - 2 * ε + ε ^ 2) / ε ^ 2 by simp only [a]; field_simp; ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_right hpoly (sq_nonneg ε)
    calc
      Real.log (1 + 1 / a) ≤ Real.log (2 / ε ^ 2) := Real.log_le_log (by positivity) hle
      _ = Real.log 2 - 2 * Real.log ε := by
        rw [Real.log_div (by norm_num) (by positivity), Real.log_pow]; norm_num
  have hlog1b := log_one_add_inv_le_neg_half hb0 hε0 (by
    have h4e : 4 - ε ≠ 0 := h4ε_pos.ne'; have h2e : 2 - 2 * ε ≠ 0 := h2ε_pos.ne'
    rw [show 1 + 1 / b = (2 + 2 * ε - ε ^ 2) / ((4 - ε) * ε) by simp only [b]; field_simp; ring,
      div_le_div_iff₀ (mul_pos h4ε_pos hε0) hε0]; nlinarith)
  have hmain_err : |(1 / 2) * (Real.log (8 / a) + Real.log (8 / b)) -
      (3 * Real.log 2 - (3 / 2) * Real.log ε)| ≤ ε := by
    have hlog8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hl1 : Real.log (2 - 2 * ε) = Real.log 2 + Real.log (1 - ε) := by
      rw [← Real.log_mul (by norm_num) (by linarith)]; congr 1; ring
    have hl2 : Real.log (4 - ε) = Real.log 4 + Real.log (1 - ε / 4) := by
      rw [← Real.log_mul (by norm_num) (by linarith)]; congr 1; ring
    have hlog_main : (1 / 2) * (Real.log (8 / a) + Real.log (8 / b)) -
        (3 * Real.log 2 - (3 / 2) * Real.log ε) =
        Real.log (1 - ε) - (1 / 2) * Real.log (1 - ε / 4) := by
      have hl8a : Real.log (8 / a) = Real.log 8 + Real.log (2 - 2 * ε) - 2 * Real.log ε := by
        rw [show 8 / a = 8 * (2 - 2 * ε) / ε ^ 2 by simp only [a]; field_simp,
          Real.log_div (by positivity) (by positivity),
          Real.log_mul (by norm_num) h2ε_pos.ne', Real.log_pow]; norm_num
      have hl8b : Real.log (8 / b) =
          Real.log 8 + Real.log (2 - 2 * ε) - Real.log (4 - ε) - Real.log ε := by
        have h4e : 4 - ε ≠ 0 := h4ε_pos.ne'
        rw [show 8 / b = 8 * (2 - 2 * ε) / ((4 - ε) * ε) by simp only [b]; field_simp,
          Real.log_div (by positivity) (mul_pos h4ε_pos hε0).ne',
          Real.log_mul (by norm_num) h2ε_pos.ne', Real.log_mul h4ε_pos.ne' hε0.ne']; ring
      rw [hl8a, hl8b, hlog8, hl1, hl2, Real.log_four_eq]; ring
    rw [hlog_main, abs_of_nonpos (by
      have hle1 := Real.log_le_log (by linarith) (by linarith : 1 - ε ≤ 1 - ε / 4)
      linarith [Real.log_nonpos (by linarith) (by linarith : 1 - ε / 4 ≤ 1)]), neg_sub]
    have hlog_upper : -Real.log (1 - ε) ≤ (10 / 9) * ε := by
      rw [← Real.log_inv]
      have h1ε : 0 < 1 - ε := by linarith
      have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr h1ε)
      rw [show (1 - ε)⁻¹ - 1 = ε / (1 - ε) by have hne := h1ε.ne'; field_simp; ring] at hle
      exact hle.trans ((div_le_iff₀ h1ε).mpr (by nlinarith only [hε0, hε1]))
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - ε / 4)]
  have hker_lin := symmetric_rho_error_linear ha0 ha1 hb0 hb1 hε0 hε1 (by norm_num) (by norm_num)
    ha_le hb_le hlog4a hlog4b hlog1a hlog1b Real.log_two_lt_d9.le
  have hI_err : |I - (3 * Real.log 2 - (3 / 2) * Real.log ε)| ≤
      ((3 / 2) * (1 / 18 + 13 / 6)) * (-ε * Real.log ε) +
        ((1 / 2) * ((13 / 6) * (3 * 0.6931471808 - 1 / 2) +
          (1 / 18) * (0.6931471808 + 0.6931471808 + (13 / 6) * (1 / 10))) + 1) * ε := by
    have htri := abs_sub_le I ((1 / 2) * (Real.log (8 / a) + Real.log (8 / b)))
      (3 * Real.log 2 - (3 / 2) * Real.log ε)
    have hker := symmetric_rho_kernel_approx ha0 ha1 hb0 hb1
    change |I - (1 / 2) * (Real.log (8 / a) + Real.log (8 / b))| ≤ _ at hker
    linarith [add_le_add (hker.trans hker_lin) hmain_err]
  obtain ⟨hC0, hC_le, hCD⟩ := four_div_one_sub_bounds hε0 hε1
  rw [hrho_eq]
  exact rho_scale_combine hC0 hC_le hCD hI_err hε0 hε1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Combined asymptotic formula for `rhoFormula r` on `|r - 1| ≤ 1 / 10`, `r ≠ 1`. -/
theorem asymptotics_rhoFormula {r : ℝ} (hr : |r - 1| ≤ 1 / 10) (hr1 : r ≠ 1) :
    |rhoFormula r + 6 * Real.log |1 - r| - 12 * Real.log 2| ≤
      -22 * |r - 1| * Real.log |r - 1| + 23 * |r - 1| := by
  rcases lt_or_gt_of_ne hr1 with hlt | hgt
  · have h1 : |1 - r| = 1 - r := abs_of_pos (by linarith)
    have h2 : |r - 1| = 1 - r := by rw [abs_sub_comm]; exact h1
    rw [h1, h2]
    exact asymptotics_rhoFormula_lt_one (by linarith [(abs_le.mp hr).1]) hlt
  · have h1 : |r - 1| = r - 1 := abs_of_pos (by linarith)
    have h2 : |1 - r| = r - 1 := by rw [abs_sub_comm]; exact h1
    rw [h1, h2]
    have hgt_bound := asymptotics_rhoFormula_gt_one hgt (by linarith [(abs_le.mp hr).2])
    have hprod_nonpos : (r - 1) * Real.log (r - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos (by linarith) (by linarith))
    linarith

private lemma intervalIntegrable_inv_sqrt_one_sub_sq :
    IntervalIntegrable (fun x : ℝ ↦ (Real.sqrt (1 - x ^ 2))⁻¹) volume (-1) 1 := by
  have h01 : IntervalIntegrable (fun x : ℝ ↦ (Real.sqrt (1 - x ^ 2))⁻¹) volume 0 1 := by
    have hbase : IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
      simpa using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_sub_left 1).symm
    refine hbase.mono_fun' ?_ ?_
    · exact (by fun_prop : Measurable fun x : ℝ ↦ (Real.sqrt (1 - x ^ 2))⁻¹).aestronglyMeasurable
    · refine (ae_restrict_mem measurableSet_uIoc).mono fun x hx ↦ ?_
      dsimp only; rw [uIoc_of_le zero_le_one] at hx
      rcases eq_or_lt_of_le hx.2 with rfl | hx1
      · simp
      · have h1x : 0 < 1 - x := by linarith
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
          Real.rpow_neg h1x.le, ← Real.sqrt_eq_rpow]
        exact inv_anti₀ (Real.sqrt_pos.mpr h1x) (Real.sqrt_le_sqrt (by nlinarith [hx.1]))
  have hm10 : IntervalIntegrable (fun x : ℝ ↦ (Real.sqrt (1 - x ^ 2))⁻¹) volume (-1) 0 := by
    have h := (IntervalIntegrable.iff_comp_neg (a := 0) (b := 1)).mp h01
    rw [neg_zero] at h
    simpa only [neg_sq] using h.symm
  exact hm10.trans h01

private lemma integral_inv_sqrt_one_sub_sq :
    ∫ x in (-1 : ℝ)..1, (Real.sqrt (1 - x ^ 2))⁻¹ = Real.pi := by
  have hderiv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt Real.arcsin (Real.sqrt (1 - x ^ 2))⁻¹ x :=
    fun x hx ↦ by simpa only [one_div] using Real.hasDerivAt_arcsin hx.1.ne' hx.2.ne
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
    Real.continuous_arcsin.continuousOn hderiv intervalIntegrable_inv_sqrt_one_sub_sq,
    Real.arcsin_one, Real.arcsin_neg_one]
  ring

private lemma integral_inv_sqrt_one_sub_mul_sub {L : ℝ} (hL : L < 1) :
    IntervalIntegrable (fun u ↦ (Real.sqrt (1 - u) * Real.sqrt (u - L))⁻¹) volume L 1 ∧
      ∫ u in L..1, (Real.sqrt (1 - u) * Real.sqrt (u - L))⁻¹ = Real.pi := by
  let c := (1 - L) / 2; let d := (1 + L) / 2
  have hc0 : 0 < c := by dsimp only [c]; linarith
  have hcomp_int : IntervalIntegrable
      (fun u ↦ c⁻¹ * (Real.sqrt (1 - (c⁻¹ * (u - d)) ^ 2))⁻¹) volume L 1 := by
    have h2 := (intervalIntegrable_inv_sqrt_one_sub_sq.comp_mul_left (c := c⁻¹)).comp_sub_right d
    rw [show -1 / c⁻¹ + d = L by simp only [c, d]; field_simp; ring,
      show 1 / c⁻¹ + d = 1 by simp only [c, d]; field_simp; ring] at h2
    exact h2.const_mul c⁻¹
  have heq_Ioo : ∀ u ∈ Ioo L 1,
      c⁻¹ * (Real.sqrt (1 - (c⁻¹ * (u - d)) ^ 2))⁻¹ =
        (Real.sqrt (1 - u) * Real.sqrt (u - L))⁻¹ := by
    intro u hu
    have hsq : 1 - (c⁻¹ * (u - d)) ^ 2 = c⁻¹ ^ 2 * ((1 - u) * (u - L)) := by
      rw [show 1 - (c⁻¹ * (u - d)) ^ 2 = (1 - c⁻¹ * (u - d)) * (1 + c⁻¹ * (u - d)) by ring,
        show 1 - c⁻¹ * (u - d) = c⁻¹ * (1 - u) by simp only [c, d]; field_simp; ring,
        show 1 + c⁻¹ * (u - d) = c⁻¹ * (u - L) by simp only [c, d]; field_simp; ring]
      ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hc0.le),
      Real.sqrt_mul (by linarith [hu.2]), mul_inv, mul_inv, ← mul_assoc,
      inv_inv, inv_mul_cancel₀ hc0.ne', one_mul]
  have hint : IntervalIntegrable
      (fun u ↦ (Real.sqrt (1 - u) * Real.sqrt (u - L))⁻¹) volume L 1 := by
    refine hcomp_int.mono_fun' ?_ ?_
    · exact (by fun_prop : Measurable fun u : ℝ ↦
        (Real.sqrt (1 - u) * Real.sqrt (u - L))⁻¹).aestronglyMeasurable
    · refine (ae_restrict_mem measurableSet_uIoc).mono fun u hu ↦ ?_
      dsimp only; rw [uIoc_of_le hL.le] at hu
      rcases eq_or_lt_of_le hu.2 with rfl | hu1
      · simp only [sub_self, Real.sqrt_zero, zero_mul, inv_zero, norm_zero]; positivity
      · rw [← heq_Ioo u ⟨hu.1, hu1⟩, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_congr_Ioo_of_le hL.le fun u hu ↦ (heq_Ioo u hu).symm,
    intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.smul_integral_comp_mul_sub
    (fun v ↦ (Real.sqrt (1 - v ^ 2))⁻¹) c⁻¹ (c⁻¹ * d) (a := L) (b := 1)
  simp only [smul_eq_mul] at hcomp
  rw [show c⁻¹ * L - c⁻¹ * d = -1 by simp only [c, d]; field_simp; ring,
    show c⁻¹ * 1 - c⁻¹ * d = 1 by simp only [c, d]; field_simp; ring,
    integral_inv_sqrt_one_sub_sq] at hcomp
  rw [← hcomp]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  ring_nf

private lemma sqrt_kernel_const_eq {d r : ℝ} (hd : 0 ≤ d) (hr : 0 < r) :
    Real.sqrt (d ^ 2 / (2 * r)) * Real.sqrt ((3 + r) * d / (2 * r)) =
      ((2 * r) / (d * Real.sqrt (d * (3 + r))))⁻¹ := by
  rw [← Real.sqrt_mul (by positivity),
    show d ^ 2 / (2 * r) * ((3 + r) * d / (2 * r)) =
      (d ^ 2 * (d * (3 + r))) / (2 * r) ^ 2 by ring,
    Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd,
    Real.sqrt_sq (by linarith : 0 ≤ 2 * r), inv_div]

/-- Global upper bound for `rhoFormula r` on `(0, 1)`. -/
theorem rhoFormula_le_of_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    rhoFormula r ≤ 8 * Real.pi / ((1 - r) * Real.sqrt ((1 - r) * (3 + r))) := by
  rw [rhoFormula_of_mem hr0 (by linarith) hr1.ne, rhoLower_of_lt_one hr0 hr1]
  let a := (1 - r) ^ 2 / (2 * r); let b := (3 + r) * (1 - r) / (2 * r)
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hint_rho : IntervalIntegrable (rhoIntegrand r) volume (-1) 1 := by
    have hfun : rhoIntegrand r = fun u ↦
        (Real.sqrt (1 - u ^ 2) * Real.sqrt (a + 1 - u) * Real.sqrt (b + 1 + u))⁻¹ :=
      funext fun _ ↦ rfl
    rw [hfun]; exact intervalIntegrable_rhoKernel ha0 hb0
  let C := (2 * r) / ((1 - r) * Real.sqrt ((1 - r) * (3 + r)))
  have hbound : ∀ u ∈ Ioo (-1 : ℝ) 1, rhoIntegrand r u ≤ C * (Real.sqrt (1 - u ^ 2))⁻¹ := by
    intro u hu
    have hs1 : Real.sqrt a ≤ Real.sqrt (a + 1 - u) := Real.sqrt_le_sqrt (by linarith [hu.2])
    have hs2 : Real.sqrt b ≤ Real.sqrt (b + 1 + u) := Real.sqrt_le_sqrt (by linarith [hu.1])
    have hab_eq : Real.sqrt a * Real.sqrt b = C⁻¹ := sqrt_kernel_const_eq (by linarith) hr0
    have h1u2_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hu.1, hu.2])
    have hab_pos : 0 < Real.sqrt a * Real.sqrt b :=
      mul_pos (Real.sqrt_pos.mpr ha0) (Real.sqrt_pos.mpr hb0)
    rw [rhoIntegrand, show (1 - r) ^ 2 / (2 * r) = a by rfl,
      show (3 + r) * (1 - r) / (2 * r) = b by rfl]
    refine (inv_anti₀ (mul_pos h1u2_pos hab_pos) (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hs1 hs2 (Real.sqrt_nonneg b) (Real.sqrt_nonneg _)) h1u2_pos.le)).trans_eq ?_
    rw [hab_eq, mul_inv, inv_inv, mul_comm]
  calc
    (4 / r) * ∫ u in (-1 : ℝ)..1, rhoIntegrand r u
        ≤ (4 / r) * ∫ u in (-1 : ℝ)..1, C * (Real.sqrt (1 - u ^ 2))⁻¹ :=
      mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hint_rho
          (intervalIntegrable_inv_sqrt_one_sub_sq.const_mul C) hbound)
        (div_nonneg (by norm_num) hr0.le)
    _ = 8 * Real.pi / ((1 - r) * Real.sqrt ((1 - r) * (3 + r))) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_sqrt_one_sub_sq]
      simp only [C]; field_simp; ring

/-- Global upper bound for `rhoFormula r` on `(1, 3)`. -/
theorem rhoFormula_le_of_gt_one {r : ℝ} (hr1 : 1 < r) (hr3 : r < 3) :
    rhoFormula r ≤ 8 * Real.pi / ((r - 1) * Real.sqrt ((r - 1) * (3 + r))) := by
  have hr0 : 0 < r := by linarith
  rw [rhoFormula_of_mem hr0 hr3 hr1.ne']
  have hL_lt : rhoLower r < 1 := rhoLower_lt_one hr0 hr3
  have hL_eq : rhoLower r = -1 + (3 + r) * (r - 1) / (2 * r) := rhoLower_of_gt_one hr1
  obtain ⟨hint_base, heval_base⟩ := integral_inv_sqrt_one_sub_mul_sub hL_lt
  let a := (r - 1) ^ 2 / (2 * r); let b := (3 + r) * (r - 1) / (2 * r)
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  let C := (2 * r) / ((r - 1) * Real.sqrt ((r - 1) * (3 + r)))
  have hC_pos : 0 < C := div_pos (by linarith)
    (mul_pos (by linarith) (Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))))
  have hbound : ∀ u ∈ Ioo (rhoLower r) 1,
      rhoIntegrand r u ≤ C * (Real.sqrt (1 - u) * Real.sqrt (u - rhoLower r))⁻¹ := by
    intro u hu
    have h1mu : 0 < 1 - u := by linarith [hu.2]
    have hs1 : Real.sqrt a ≤ Real.sqrt ((1 - r) ^ 2 / (2 * r) + 1 - u) :=
      Real.sqrt_le_sqrt (by
        rw [show (1 - r) ^ 2 = (r - 1) ^ 2 by ring]; simp only [a]; linarith [hu.2])
    have hs2 : Real.sqrt b ≤ Real.sqrt (1 + u) :=
      Real.sqrt_le_sqrt (by rw [hL_eq] at hu; simp only [b]; linarith [hu.1])
    have hab_eq : Real.sqrt a * Real.sqrt b = C⁻¹ := sqrt_kernel_const_eq (by linarith) hr0
    have hcore_pos : 0 < Real.sqrt (1 - u) * Real.sqrt (u - rhoLower r) :=
      mul_pos (Real.sqrt_pos.mpr h1mu) (Real.sqrt_pos.mpr (by linarith [hu.1]))
    have hab_pos : 0 < Real.sqrt a * Real.sqrt b :=
      mul_pos (Real.sqrt_pos.mpr ha0) (Real.sqrt_pos.mpr hb0)
    rw [rhoIntegrand, show Real.sqrt (1 - u ^ 2) = Real.sqrt (1 - u) * Real.sqrt (1 + u) by
      rw [show 1 - u ^ 2 = (1 - u) * (1 + u) by ring, Real.sqrt_mul h1mu.le],
      show (3 + r) * (1 - r) / (2 * r) + 1 + u = u - rhoLower r by rw [hL_eq]; ring]
    refine (inv_anti₀ (mul_pos hcore_pos hab_pos) (by
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul hs1 hs2 (Real.sqrt_nonneg b) (Real.sqrt_nonneg _)) hcore_pos.le
      linarith)).trans_eq ?_
    rw [hab_eq, mul_inv, inv_inv, mul_comm]
  have hint_rhs := hint_base.const_mul C
  have hint_rho : IntervalIntegrable (rhoIntegrand r) volume (rhoLower r) 1 := by
    refine hint_rhs.mono_fun'
      (by unfold rhoIntegrand; fun_prop : Measurable (rhoIntegrand r)).aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_uIoc).mono fun u hu ↦ ?_
    dsimp only; rw [uIoc_of_le hL_lt.le] at hu
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · simp only [rhoIntegrand, one_pow, sub_self, Real.sqrt_zero, zero_mul, inv_zero,
        norm_zero]; positivity
    · rw [Real.norm_of_nonneg (by rw [rhoIntegrand]; positivity)]; exact hbound u ⟨hu.1, hu1⟩
  calc
    (4 / r) * ∫ u in rhoLower r..1, rhoIntegrand r u
        ≤ (4 / r) * ∫ u in rhoLower r..1, C * (Real.sqrt (1 - u) * Real.sqrt (u - rhoLower r))⁻¹ :=
      mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on_of_le_Ioo hL_lt.le
        hint_rho hint_rhs hbound) (div_nonneg (by norm_num) hr0.le)
    _ = 8 * Real.pi / ((r - 1) * Real.sqrt ((r - 1) * (3 + r))) := by
      rw [intervalIntegral.integral_const_mul, heval_base]; simp only [C]; field_simp; ring

private lemma mul_rho_off_center_le {d r : ℝ} (hd : 0 < d) (hr0 : 0 ≤ 1 + r) (hr4 : 1 + r ≤ 4)
    (hs : 1 / 4 ≤ d * (3 + r))
    (hbound : rhoFormula r ≤ 8 * Real.pi / (d * Real.sqrt (d * (3 + r)))) :
    d * (1 + r) * rhoFormula r ≤ 500 := by
  have hsqrt_quarter : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hden_ge : 1 / 2 ≤ Real.sqrt (d * (3 + r)) := hsqrt_quarter ▸ Real.sqrt_le_sqrt hs
  calc
    d * (1 + r) * rhoFormula r
        ≤ d * (1 + r) * (8 * Real.pi / (d * Real.sqrt (d * (3 + r)))) :=
      mul_le_mul_of_nonneg_left hbound (mul_nonneg hd.le hr0)
    _ = (1 + r) * 8 * Real.pi / Real.sqrt (d * (3 + r)) := by field_simp
    _ ≤ 4 * 8 * 4 / (1 / 2) := by
      refine div_le_div₀ (by positivity) ?_ (by norm_num) hden_ge
      nlinarith [Real.pi_lt_four, Real.pi_pos]
    _ ≤ 500 := by norm_num

/-- Uniform bound `|(r ^ 2 - 1) * rhoFormula r| ≤ 500` on `(0, 3) \ {1}`. -/
theorem abs_sq_sub_one_mul_rhoFormula_le {r : ℝ} (hr0 : 0 < r) (hr3 : r < 3) (hr1 : r ≠ 1) :
    |(r ^ 2 - 1) * rhoFormula r| ≤ 500 := by
  have hrho_nn : 0 ≤ rhoFormula r := rhoFormula_nonneg r
  rw [abs_mul, abs_of_nonneg hrho_nn]
  by_cases hnear : |r - 1| ≤ 1 / 10
  · set t := |r - 1|
    have ht0 : 0 < t := abs_pos.mpr (sub_ne_zero.mpr hr1)
    have hasy := asymptotics_rhoFormula hnear hr1
    rw [abs_sub_comm 1 r] at hasy
    have hrho_le : rhoFormula r ≤
        -6 * Real.log t + 12 * Real.log 2 - 22 * t * Real.log t + 23 * t := by
      linarith [(abs_le.mp hasy).2]
    have ht_log_le : t * (-Real.log t) ≤ 1 := by
      rw [← Real.log_inv]
      have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr ht0)
      have : t * (t⁻¹ - 1) ≤ 1 := by rw [mul_sub, mul_inv_cancel₀ ht0.ne', mul_one]; linarith
      exact (mul_le_mul_of_nonneg_left hle ht0.le).trans this
    have hr_sq : |r ^ 2 - 1| ≤ (21 / 10) * t := by
      rw [show r ^ 2 - 1 = (r - 1) * (r + 1) by ring, abs_mul]
      have h1 : |r + 1| ≤ 21 / 10 := by
        rw [abs_of_pos (by linarith [(abs_le.mp hnear).1])]; linarith [(abs_le.mp hnear).2]
      exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (mul_comm _ _)
    have hlog2_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    have ht_log_nn : 0 ≤ t * (-Real.log t) := by
      have := Real.log_nonpos ht0.le (by linarith); nlinarith
    have hbound_rho : t * rhoFormula r ≤
        6 * 1 + 12 * 1 * (1 / 10) + 22 * (1 / 10) * 1 + 23 * (1 / 10) ^ 2 := by
      have h1 : t * rhoFormula r ≤ 6 * (t * (-Real.log t)) + 12 * Real.log 2 * t +
          22 * t * (t * (-Real.log t)) + 23 * t ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hrho_le ht0.le]
      nlinarith [sq_nonneg t]
    have h1 : |r ^ 2 - 1| * rhoFormula r ≤ ((21 / 10) * t) * rhoFormula r :=
      mul_le_mul_of_nonneg_right hr_sq hrho_nn
    linarith [h1, show ((21 / 10) * t) * rhoFormula r = (21 / 10) * (t * rhoFormula r) by ring]
  · push Not at hnear
    rcases lt_or_gt_of_ne hr1 with hlt | hgt
    · have hr_lt : r < 9 / 10 := by rw [abs_of_neg (by linarith)] at hnear; linarith
      have h1r : 0 < 1 - r := by linarith
      have hsq : |r ^ 2 - 1| = (1 - r) * (1 + r) := by
        rw [show r ^ 2 - 1 = -(1 - r) * (1 + r) by ring, abs_mul, abs_neg,
          abs_of_pos h1r, abs_of_pos (by linarith)]
      rw [hsq]
      exact mul_rho_off_center_le h1r (by linarith) (by linarith) (by nlinarith)
        (rhoFormula_le_of_lt_one hr0 hlt)
    · have hr_gt : 11 / 10 < r := by rw [abs_of_pos (by linarith)] at hnear; linarith
      have hr1_pos : 0 < r - 1 := by linarith
      have hsq : |r ^ 2 - 1| = (r - 1) * (1 + r) := by
        rw [show r ^ 2 - 1 = (r - 1) * (1 + r) by ring, abs_mul,
          abs_of_pos hr1_pos, abs_of_pos (by linarith)]
      rw [hsq]
      exact mul_rho_off_center_le hr1_pos (by linarith) (by linarith) (by nlinarith)
        (rhoFormula_le_of_gt_one hgt hr3)

end Papers.arxiv_2304_02345
