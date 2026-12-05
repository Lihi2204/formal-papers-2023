module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
R. M. Khakimov, M. T. Makhammadaliev, and F. H. Haydarov, "New class of Gibbs measures for two
state Hard-Core model on a Cayley tree", arXiv:2306.03429 (v1), https://arxiv.org/abs/2306.03429.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2306_03429.BoundaryClassification
public import Papers.arxiv_2306_03429.PeriodicClassification

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Low-Order Alternating Gibbs Measures for `k = 4`: Quadratic and Ferrari Cases

This module formalizes the `k = 4`, `(m, r) = (1, 1)` and `(m, r) ∈ {(2, 0), (0, 2)}` cases of
Section 2.1 of `arXiv:2306.03429v1` (`HC-2-AGM.tex`, lines 520–639), including Statements 4–5,
Remarks 3 and 6, Theorem 4(2)–(3), Ferrari's depressed quartic factorization, and the `λ = 16`
erratum in Statement 5 and Theorem 4(3).

## Main declarations

* `Papers.arxiv_2306_03429.altCritLambda_four_one`, `Papers.arxiv_2306_03429.quartic411`,
  `Papers.arxiv_2306_03429.xQuad411`, `Papers.arxiv_2306_03429.yQuad411`,
  `Papers.arxiv_2306_03429.altSol_four_one_one_quad`,
  `Papers.arxiv_2306_03429.statement4_le`, `Papers.arxiv_2306_03429.statement4_gt`,
  `Papers.arxiv_2306_03429.altMeasure_swap_mem_and_ne`,
  `Papers.arxiv_2306_03429.remark6_non_periodic_and_distinct`,
  `Papers.arxiv_2306_03429.theorem4_2_le`, `Papers.arxiv_2306_03429.theorem4_2_gt`:
  complete quadratic classification, non-periodicity, and distinctness for `k = 4, m = 1, r = 1`
  (`λ_{cr} = 16`).
* `Papers.arxiv_2306_03429.altCritLambda_four_two`,
  `Papers.arxiv_2306_03429.altCritLambda_four_two_approx`,
  `Papers.arxiv_2306_03429.quartic420`, `Papers.arxiv_2306_03429.ferrari_quartic_identity`,
  `Papers.arxiv_2306_03429.ferrari_quartic_factor`,
  `Papers.arxiv_2306_03429.ferrari_discriminant_nonneg_iff`,
  `Papers.arxiv_2306_03429.ferrariP`, `Papers.arxiv_2306_03429.ferrariP_resolvent`,
  `Papers.arxiv_2306_03429.altSol_four_two_zero_crit`,
  `Papers.arxiv_2306_03429.altSol_four_zero_two_crit`: Ferrari depressed quartic factorization,
  cubic resolvent, exact critical activity `256 / 27 ≈ 9.4815`, and critical solutions for
  `k = 4`, `(m, r) ∈ {(2, 0), (0, 2)}`.
* `Papers.arxiv_2306_03429.statement5_lt`, `Papers.arxiv_2306_03429.statement5_eq`,
  `Papers.arxiv_2306_03429.statement5_gt_ne`,
  `Papers.arxiv_2306_03429.statement5_sixteen_erratum`,
  `Papers.arxiv_2306_03429.theorem4_3_lt`, `Papers.arxiv_2306_03429.theorem4_3_eq`,
  `Papers.arxiv_2306_03429.theorem4_3_gt_ne`,
  `Papers.arxiv_2306_03429.theorem4_3_sixteen_erratum`: Statement 5, Theorem 4(3), and exact
  resolution of the `λ = 16` erratum.

## Source correspondence

Formalizes `HC-2-AGM.tex` lines 355 and 520–639 (equations `\label{e14}`–`\label{e17}`,
Statements 4–5, Remarks 3 and 6, and Theorem 4(2)–(3)).

## Formalization Notes

1. For `k = 4` and `(m, r) ∈ {(2, 0), (0, 2)}`, we have `λ_{cr} = 256 / 27 < 16 = 2^4`. At the
   isolated parameter `λ = 16 > λ_{cr}`, the `u = 1` branch of `altParamFn 4 2 u = 16` produces the
   diagonal TI pair `(1 / 16, 1 / 16) = (tiSol 4 16, tiSol 4 16)` (`altParamSol_one_eq_tiSol`), so
   Statement 5(3) and Theorem 4(3) have `2` rather than `3` distinct solutions/AGMs at `λ = 16`
   (`statement5_sixteen_erratum`, `theorem4_3_sixteen_erratum`), while `3` distinct solutions/AGMs
   exist for all `λ > 256 / 27` with `λ ≠ 16` (`statement5_gt_ne`, `theorem4_3_gt_ne`).
2. In `HC-2-AGM.tex` line 604, the radical inside `x_{1,2}` is printed as `\sqrt{\sqrt{2p^4}\lambda
   - 2p^3}` instead of `\sqrt{\sqrt{2p^3}\lambda - 2p^3}` (which appears in `t_{1,2}` at line 602
   and `y_{1,2}` at line 615).
-/

public section

open MeasureTheory

namespace Papers.arxiv_2306_03429

/-! ### Section 1: `k = 4, m = 1, r = 1` — Statement 4 and Theorem 4(2) -/

/-- Exact critical activity parameter for `k = 4, m = 1, r = 1`: `altCritLambda 4 1 = 16`. -/
theorem altCritLambda_four_one : altCritLambda 4 1 = 16 := by
  rw [altCritLambda_def]
  norm_num

/-- The quartic polynomial `(1 + lam * x)^4 - lam^3 * x^2` governing non-diagonal solutions of
`AltSol 4 1 1 lam`. -/
def quartic411 (lam x : ℝ) : ℝ :=
  (1 + lam * x) ^ 4 - lam ^ 3 * x ^ 2

/-- Definitional expansion of `quartic411`. -/
theorem quartic411_def :
    quartic411 = fun lam x ↦ (1 + lam * x) ^ 4 - lam ^ 3 * x ^ 2 := by
  rfl

/-- Application identity for `quartic411`. -/
@[simp, grind =]
theorem quartic411_apply (lam x : ℝ) :
    quartic411 lam x = (1 + lam * x) ^ 4 - lam ^ 3 * x ^ 2 := by
  rfl

/-- Difference-of-squares factorization of `quartic411 lam x` into two quadratics for `0 ≤ lam`. -/
theorem quartic411_factor {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    quartic411 lam x =
      ((1 + lam * x) ^ 2 - lam * Real.sqrt lam * x) *
        ((1 + lam * x) ^ 2 + lam * Real.sqrt lam * x) := by
  rw [quartic411_apply]
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam
  linear_combination (lam ^ 2 * x ^ 2) * hsq

/-- Polynomial equivalence for non-diagonal solutions of `AltSol 4 1 1 lam`. -/
theorem altSol_four_one_one_ne_iff_quartic {lam x y : ℝ} (hlam : 0 < lam) :
    AltSol 4 1 1 lam x y ∧ x ≠ y ↔
      0 < x ∧ 0 < y ∧ lam * x ≠ 1 ∧ lam ^ 2 * x * y = 1 ∧ quartic411 lam x = 0 := by
  constructor
  · rintro ⟨hsol, hne⟩
    have hrat := altSol_ratio_le (by omega : 1 ≤ 4) (by omega : 1 ≤ 4) (by omega : 1 + 1 ≤ 4)
      hlam hsol
    rw [show 4 - 1 - 1 = 2 by rfl] at hrat
    have hsub := sub_mul_altRatioPoly 2 lam x y
    rw [altRatioPoly_two, sub_eq_zero.mpr hrat] at hsub
    have hxy : lam ^ 2 * x * y = 1 := by
      have h0 := (mul_eq_zero.mp hsub.symm).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
      linarith
    have hlx_ne : lam * x ≠ 1 := by
      intro hlx1
      have hly1 : lam * y = 1 := by nlinarith
      exact hne (mul_left_cancel₀ hlam.ne' (hlx1.trans hly1.symm))
    have hax : 0 < 1 + lam * x := by nlinarith [hsol.1]
    have hay : 0 < 1 + lam * y := by nlinarith [hsol.2.1]
    have h1y : 1 + lam * y = (1 + lam * x) / (lam * x) := by
      have hly : lam * y = (lam * x)⁻¹ := eq_inv_of_mul_eq_one_right (by linarith)
      rw [hly]
      field_simp [hlam.ne', hsol.1.ne']
      ring
    have hq : quartic411 lam x = 0 := by
      have hx_eq := hsol.2.2.1
      rw [pow_one, show 4 - 1 = 3 by rfl] at hx_eq
      have hmul : x * (1 + lam * x) * (1 + lam * y) ^ 3 = 1 := by
        calc
          x * (1 + lam * x) * (1 + lam * y) ^ 3
              = ((1 + lam * x)⁻¹ * (1 + lam * y)⁻¹ ^ 3) * (1 + lam * x) * (1 + lam * y) ^ 3 := by
                nth_rw 1 [hx_eq]
          _ = ((1 + lam * x)⁻¹ * (1 + lam * x)) * ((1 + lam * y)⁻¹ ^ 3 * (1 + lam * y) ^ 3) := by
                ring
          _ = 1 := by
                rw [inv_mul_cancel₀ hax.ne', inv_pow, inv_mul_cancel₀ (pow_ne_zero 3 hay.ne'),
                  mul_one]
      rw [h1y] at hmul
      rw [quartic411_apply]
      field_simp [hlam.ne', hsol.1.ne'] at hmul
      linarith
    exact ⟨hsol.1, hsol.2.1, hlx_ne, hxy, hq⟩
  · rintro ⟨hx, hy, hlx_ne, hxy, hq⟩
    have hax : 0 < 1 + lam * x := by nlinarith
    have hay : 0 < 1 + lam * y := by nlinarith
    have hq' : (1 + lam * x) ^ 4 = lam ^ 3 * x ^ 2 := sub_eq_zero.mp (quartic411_apply lam x ▸ hq)
    have h1y : 1 + lam * y = (1 + lam * x) / (lam * x) := by
      have hly : lam * y = (lam * x)⁻¹ := eq_inv_of_mul_eq_one_right (by linarith)
      rw [hly]
      field_simp [hlam.ne', hx.ne']
      ring
    have hne : x ≠ y := by
      intro heq
      subst heq
      have hlx_pos : 0 < lam * x := mul_pos hlam hx
      have hsq : (lam * x) ^ 2 = 1 := by linarith
      have hlx1 : lam * x = 1 := by nlinarith
      exact hlx_ne hlx1
    refine ⟨(altSol_iff 4 1 1 lam x y).mpr ⟨hx, hy, ?_, ?_⟩, hne⟩
    · rw [pow_one, show 4 - 1 = 3 by rfl, h1y, inv_div, div_pow]
      calc
        x = x * ((1 + lam * x) ^ 4 / (lam ^ 3 * x ^ 2)) := by
            rw [hq', div_self (by positivity), mul_one]
        _ = (1 + lam * x)⁻¹ * ((lam * x) ^ 3 / (1 + lam * x) ^ 3) := by
            field_simp [hlam.ne', hx.ne', hax.ne']
            linear_combination ((1 + lam * x) ^ 4 + lam ^ 3 * x ^ 2) * hq'
    · rw [pow_one, show 4 - 1 = 3 by rfl, h1y, inv_div]
      calc
        y = (1 / (lam ^ 2 * x)) * ((1 + lam * x) ^ 4 / (lam ^ 3 * x ^ 2)) := by
            have hy_eq : y = 1 / (lam ^ 2 * x) :=
              eq_div_of_mul_eq (by positivity) (by linarith)
            rw [hy_eq, hq', div_self (by positivity), mul_one]
        _ = (lam * x / (1 + lam * x)) * (1 + lam * x)⁻¹ ^ 3 := by
            field_simp [hlam.ne', hx.ne', hax.ne']
            linear_combination ((1 + lam * x) ^ 4 + lam ^ 3 * x ^ 2) * hq'

/-- Explicit larger non-diagonal coordinate `x₁ = (√lam - 2 + √(lam - 4√lam)) / (2 * lam)` for
`k = 4, m = 1, r = 1`. -/
noncomputable def xQuad411 (lam : ℝ) : ℝ :=
  (Real.sqrt lam - 2 + Real.sqrt (lam - 4 * Real.sqrt lam)) / (2 * lam)

/-- Definitional expansion of `xQuad411`. -/
theorem xQuad411_def :
    xQuad411 = fun lam ↦
      (Real.sqrt lam - 2 + Real.sqrt (lam - 4 * Real.sqrt lam)) / (2 * lam) := by
  rfl

/-- Application identity for `xQuad411`. -/
@[simp, grind =]
theorem xQuad411_apply (lam : ℝ) :
    xQuad411 lam = (Real.sqrt lam - 2 + Real.sqrt (lam - 4 * Real.sqrt lam)) / (2 * lam) := by
  rfl

/-- Explicit smaller non-diagonal coordinate `y₂ = (√lam - 2 - √(lam - 4√lam)) / (2 * lam)` for
`k = 4, m = 1, r = 1`. -/
noncomputable def yQuad411 (lam : ℝ) : ℝ :=
  (Real.sqrt lam - 2 - Real.sqrt (lam - 4 * Real.sqrt lam)) / (2 * lam)

/-- Definitional expansion of `yQuad411`. -/
theorem yQuad411_def :
    yQuad411 = fun lam ↦
      (Real.sqrt lam - 2 - Real.sqrt (lam - 4 * Real.sqrt lam)) / (2 * lam) := by
  rfl

/-- Application identity for `yQuad411`. -/
@[simp, grind =]
theorem yQuad411_apply (lam : ℝ) :
    yQuad411 lam = (Real.sqrt lam - 2 - Real.sqrt (lam - 4 * Real.sqrt lam)) / (2 * lam) := by
  rfl

private lemma disc411_pos_of_gt {lam : ℝ} (hlam : 16 < lam) :
    0 < lam - 4 * Real.sqrt lam := by
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt (by linarith)
  have hrt : 4 < Real.sqrt lam := Real.lt_sqrt_of_sq_lt (by linarith)
  nlinarith

/-- For `16 ≤ lam`, `xQuad411 lam` and `yQuad411 lam` are strictly positive. -/
theorem xQuad411_pos_and_yQuad411_pos {lam : ℝ} (hlam : 16 ≤ lam) :
    0 < xQuad411 lam ∧ 0 < yQuad411 lam := by
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt (by linarith)
  have hrt : 4 ≤ Real.sqrt lam := Real.le_sqrt_of_sq_le (by linarith)
  have hdisc : 0 ≤ lam - 4 * Real.sqrt lam := by nlinarith
  have hd_sq : Real.sqrt (lam - 4 * Real.sqrt lam) ^ 2 = lam - 4 * Real.sqrt lam :=
    Real.sq_sqrt hdisc
  have hd_nonneg : 0 ≤ Real.sqrt (lam - 4 * Real.sqrt lam) := Real.sqrt_nonneg _
  have hd_lt : Real.sqrt (lam - 4 * Real.sqrt lam) < Real.sqrt lam - 2 := by
    have hlt_sq : Real.sqrt (lam - 4 * Real.sqrt lam) ^ 2 < (Real.sqrt lam - 2) ^ 2 := by
      linarith [show (Real.sqrt lam - 2) ^ 2 = lam - 4 * Real.sqrt lam + 4 by
        linear_combination hsq]
    nlinarith
  rw [xQuad411_apply, yQuad411_apply]
  exact ⟨div_pos (by linarith) (by linarith), div_pos (by linarith) (by linarith)⟩

/-- For `16 < lam`, `yQuad411 lam < xQuad411 lam`. -/
theorem yQuad411_lt_xQuad411 {lam : ℝ} (hlam : 16 < lam) :
    yQuad411 lam < xQuad411 lam := by
  have hd_pos : 0 < Real.sqrt (lam - 4 * Real.sqrt lam) :=
    Real.sqrt_pos.mpr (disc411_pos_of_gt hlam)
  rw [yQuad411_apply, xQuad411_apply]
  exact div_lt_div_of_pos_right (by linarith) (by linarith)

/-- Vieta product `lam ^ 2 * xQuad411 lam * yQuad411 lam = 1` for `16 ≤ lam`. -/
theorem xQuad411_mul_yQuad411 {lam : ℝ} (hlam : 16 ≤ lam) :
    lam ^ 2 * xQuad411 lam * yQuad411 lam = 1 := by
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt (by linarith)
  have hrt : 4 ≤ Real.sqrt lam := Real.le_sqrt_of_sq_le (by linarith)
  have hd_sq : Real.sqrt (lam - 4 * Real.sqrt lam) ^ 2 = lam - 4 * Real.sqrt lam :=
    Real.sq_sqrt (by nlinarith)
  rw [xQuad411_apply, yQuad411_apply]
  have hnum : (Real.sqrt lam - 2 + Real.sqrt (lam - 4 * Real.sqrt lam)) *
      (Real.sqrt lam - 2 - Real.sqrt (lam - 4 * Real.sqrt lam)) = 4 := by
    linear_combination hsq - hd_sq
  calc
    lam ^ 2 * ((Real.sqrt lam - 2 + Real.sqrt (lam - 4 * Real.sqrt lam)) / (2 * lam)) *
        ((Real.sqrt lam - 2 - Real.sqrt (lam - 4 * Real.sqrt lam)) / (2 * lam))
        = ((Real.sqrt lam - 2 + Real.sqrt (lam - 4 * Real.sqrt lam)) *
            (Real.sqrt lam - 2 - Real.sqrt (lam - 4 * Real.sqrt lam))) / 4 := by
          field_simp [show lam ≠ 0 by linarith]
          ring
    _ = 4 / 4 := by rw [hnum]
    _ = 1 := by norm_num

/-- Both `xQuad411 lam` and `yQuad411 lam` are roots of `quartic411 lam` for `16 ≤ lam`. -/
theorem quartic411_xQuad411_and_yQuad411 {lam : ℝ} (hlam : 16 ≤ lam) :
    quartic411 lam (xQuad411 lam) = 0 ∧ quartic411 lam (yQuad411 lam) = 0 := by
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt (by linarith)
  have hrt : 4 ≤ Real.sqrt lam := Real.le_sqrt_of_sq_le (by linarith)
  have hd_sq : Real.sqrt (lam - 4 * Real.sqrt lam) ^ 2 = lam - 4 * Real.sqrt lam :=
    Real.sq_sqrt (by nlinarith)
  have hq_plus : (1 + lam * xQuad411 lam) ^ 2 - lam * Real.sqrt lam * xQuad411 lam = 0 := by
    rw [xQuad411_apply]
    set s := Real.sqrt lam
    set d := Real.sqrt (lam - 4 * Real.sqrt lam)
    have h1 : 1 + lam * ((s - 2 + d) / (2 * lam)) = (s + d) / 2 := by
      field_simp [show lam ≠ 0 by linarith]; ring
    rw [h1]
    have hsimp : lam * s * ((s - 2 + d) / (2 * lam)) = s * (s - 2 + d) / 2 := by
      field_simp [show lam ≠ 0 by linarith]
    rw [hsimp]
    linear_combination (1 / 4 : ℝ) * hd_sq - (1 / 4 : ℝ) * hsq
  have hq_minus : (1 + lam * yQuad411 lam) ^ 2 - lam * Real.sqrt lam * yQuad411 lam = 0 := by
    rw [yQuad411_apply]
    set s := Real.sqrt lam
    set d := Real.sqrt (lam - 4 * Real.sqrt lam)
    have h1 : 1 + lam * ((s - 2 - d) / (2 * lam)) = (s - d) / 2 := by
      field_simp [show lam ≠ 0 by linarith]; ring
    rw [h1]
    have hsimp : lam * s * ((s - 2 - d) / (2 * lam)) = s * (s - 2 - d) / 2 := by
      field_simp [show lam ≠ 0 by linarith]
    rw [hsimp]
    linear_combination (1 / 4 : ℝ) * hd_sq - (1 / 4 : ℝ) * hsq
  rw [quartic411_factor (by linarith), quartic411_factor (by linarith)]
  exact ⟨by rw [hq_plus, zero_mul], by rw [hq_minus, zero_mul]⟩

/-- At `lam = 16`, both quadratic branches collapse onto `tiSol 4 16 = 1 / 16`. -/
theorem xQuad411_sixteen_eq_tiSol :
    xQuad411 16 = tiSol 4 16 ∧ yQuad411 16 = tiSol 4 16 := by
  have hsqrt16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hti : tiSol 4 16 = 1 / 16 := by
    have h := tiSol_two_pow 4
    norm_num at h
    exact h
  rw [xQuad411_apply, yQuad411_apply, hsqrt16, hti]
  norm_num

/-- For `16 < lam`, `(xQuad411 lam, yQuad411 lam)` and `(yQuad411 lam, xQuad411 lam)` solve
`AltSol 4 1 1 lam` and strictly straddle `tiSol 4 lam`. -/
theorem altSol_four_one_one_quad {lam : ℝ} (hlam : 16 < lam) :
    AltSol 4 1 1 lam (xQuad411 lam) (yQuad411 lam) ∧
      AltSol 4 1 1 lam (yQuad411 lam) (xQuad411 lam) ∧
      yQuad411 lam < tiSol 4 lam ∧ tiSol 4 lam < xQuad411 lam := by
  have hlam_pos : 0 < lam := by linarith
  obtain ⟨hx_pos, hy_pos⟩ := xQuad411_pos_and_yQuad411_pos hlam.le
  have hxy := xQuad411_mul_yQuad411 hlam.le
  obtain ⟨hqx, _⟩ := quartic411_xQuad411_and_yQuad411 hlam.le
  have hlx_ne : lam * xQuad411 lam ≠ 1 := by
    intro hlx1
    have hly1 : lam * yQuad411 lam = 1 := by nlinarith [hxy]
    have heq : xQuad411 lam = yQuad411 lam :=
      mul_left_cancel₀ hlam_pos.ne' (hlx1.trans hly1.symm)
    exact (yQuad411_lt_xQuad411 hlam).ne' heq
  have hsol_xy : AltSol 4 1 1 lam (xQuad411 lam) (yQuad411 lam) :=
    ((altSol_four_one_one_ne_iff_quartic hlam_pos).mpr ⟨hx_pos, hy_pos, hlx_ne, hxy, hqx⟩).1
  have hsol_yx : AltSol 4 1 1 lam (yQuad411 lam) (xQuad411 lam) :=
    altSol_symm_of_eq hsol_xy
  obtain ⟨hy_lt, hlt_x⟩ :=
    altSol_lt_tiSol_lt (by omega : 1 < 4) (by omega : 1 < 4) hlam_pos hsol_yx
      (yQuad411_lt_xQuad411 hlam)
  exact ⟨hsol_xy, hsol_yx, hy_lt, hlt_x⟩

/-- When `0 < lam ≤ 16`, `AltSolSet 4 1 1 lam` consists solely of the unique diagonal
TI solution `(tiSol 4 lam, tiSol 4 lam)`. -/
theorem statement4_le {lam : ℝ} (hlam_pos : 0 < lam) (hlam : lam ≤ 16) :
    AltSolSet 4 1 1 lam = {(tiSol 4 lam, tiSol 4 lam)} ∧
      (AltSolSet 4 1 1 lam).ncard = 1 := by
  have hset : AltSolSet 4 1 1 lam = {(tiSol 4 lam, tiSol 4 lam)} := by
    rcases lt_or_eq_of_le hlam with hlt | rfl
    · exact altSolSet_eq_singleton_of_lt_crit (by omega : 2 ≤ 4) (by omega) hlam_pos
        (by rwa [altCritLambda_four_one])
    · exact altSolSet_eq_singleton_of_eq_of_eq_crit (by omega : 2 ≤ 4) (by omega) rfl
        altCritLambda_four_one.symm
  exact ⟨hset, by rw [hset, Set.ncard_singleton]⟩

/-- When `16 < lam`, `AltSolSet 4 1 1 lam` has cardinality `3` and equals
`{(tiSol 4 lam, tiSol 4 lam), (xQuad411 lam, yQuad411 lam), (yQuad411 lam, xQuad411 lam)}`. -/
theorem statement4_gt {lam : ℝ} (hlam : 16 < lam) :
    AltSolSet 4 1 1 lam =
        {(tiSol 4 lam, tiSol 4 lam),
          (xQuad411 lam, yQuad411 lam),
          (yQuad411 lam, xQuad411 lam)} ∧
      (AltSolSet 4 1 1 lam).ncard = 3 := by
  have hlam_pos : 0 < lam := by linarith
  have hcrit : altCritLambda 4 1 < lam := by rwa [altCritLambda_four_one]
  have hne16 : lam ≠ (2 : ℝ) ^ 4 := by
    have : (2 : ℝ) ^ 4 = 16 := by norm_num
    linarith
  have hncard : (AltSolSet 4 1 1 lam).ncard = 3 :=
    altSolSet_ncard_eq_three_of_gt_crit_ne_two_pow (by omega : 2 ≤ 4) (by omega) hcrit hne16
  obtain ⟨hsol_xy, hsol_yx, hy_lt, hlt_x⟩ := altSol_four_one_one_quad hlam
  have hsub : {(tiSol 4 lam, tiSol 4 lam), (xQuad411 lam, yQuad411 lam),
      (yQuad411 lam, xQuad411 lam)} ⊆ AltSolSet 4 1 1 lam := by
    rintro p (rfl | rfl | rfl)
    · exact (altSol_diag_iff_eq_tiSol (by omega) (by omega) hlam_pos).mpr rfl
    · exact hsol_xy
    · exact hsol_yx
  have hne12 : (xQuad411 lam, yQuad411 lam) ≠ (yQuad411 lam, xQuad411 lam) := by
    intro h; simp only [Prod.mk.injEq] at h; linarith
  have hfin : (AltSolSet 4 1 1 lam).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [hncard]; decide)
  have hnot_mem : (tiSol 4 lam, tiSol 4 lam) ∉
      ({(xQuad411 lam, yQuad411 lam), (yQuad411 lam, xQuad411 lam)} : Set (ℝ × ℝ)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_or]
    exact ⟨fun h ↦ hlt_x.ne h.1, fun h ↦ hy_lt.ne' h.1⟩
  have htriple_card : ({(tiSol 4 lam, tiSol 4 lam), (xQuad411 lam, yQuad411 lam),
      (yQuad411 lam, xQuad411 lam)} : Set (ℝ × ℝ)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem hnot_mem, Set.ncard_pair hne12]
  have heq : AltSolSet 4 1 1 lam = {(tiSol 4 lam, tiSol 4 lam),
      (xQuad411 lam, yQuad411 lam), (yQuad411 lam, xQuad411 lam)} :=
    (Set.eq_of_subset_of_ncard_le hsub (by rw [hncard, htriple_card]) hfin).symm
  exact ⟨heq, hncard⟩

/-- Swap distinctness in the symmetric case `m = r`: if `(x, y)` with `x ≠ y` solves
`AltSol k m m lam`, then the swapped solution `(y, x)` induces a distinct non-translation-
invariant alternating Gibbs measure `μ' ≠ μ` in `AltMeasureSet k m m`. -/
theorem altMeasure_swap_mem_and_ne {k m : ℕ} (hm : m < k) {lam x y : ℝ}
    (hlam : 0 < lam) (hne : x ≠ y) (hsol : AltSol k m m lam x y) :
    let μ := altMeasure k m m hlam hm.le hm.le x y hsol
    let μ' := altMeasure k m m hlam hm.le hm.le y x (altSol_symm_of_eq hsol)
    μ ∈ AltMeasureSet k m m hm.le hm.le hlam ∧
      μ' ∈ AltMeasureSet k m m hm.le hm.le hlam ∧
      μ ≠ μ' ∧
      ¬ IsTranslationInvariantMeasure hlam μ ∧
      ¬ IsTranslationInvariantMeasure hlam μ' := by
  intro μ μ'
  refine ⟨⟨x, y, hsol, rfl⟩, ⟨y, x, altSol_symm_of_eq hsol, rfl⟩, ?_, ?_, ?_⟩
  · exact (altMeasure_eq_iff hm hlam hsol (altSol_symm_of_eq hsol)).not.mpr fun h ↦ hne h.1
  · exact (isTranslationInvariantMeasure_altMeasure_iff hm hlam x y hsol).not.mpr hne
  · exact (isTranslationInvariantMeasure_altMeasure_iff hm hlam y x
      (altSol_symm_of_eq hsol)).not.mpr hne.symm

private lemma altSolSet_pair_of_mem4 {m r : ℕ} (hm : m ≤ 4) (hr : r ≤ 4) {lam x' y' : ℝ}
    (hlam_pos : 0 < lam) (hsol' : AltSol 4 m r lam x' y') (hne : x' ≠ y')
    (hncard : (AltSolSet 4 m r lam).ncard = 2) :
    AltSolSet 4 m r lam = {(tiSol 4 lam, tiSol 4 lam), (x', y')} ∧
      (AltSolSet 4 m r lam).ncard = 2 := by
  have hsub : {(tiSol 4 lam, tiSol 4 lam), (x', y')} ⊆ AltSolSet 4 m r lam := by
    rintro p (rfl | rfl)
    · exact (altSol_diag_iff_eq_tiSol hm hr hlam_pos).mpr rfl
    · exact hsol'
  have hpair_ne : (tiSol 4 lam, tiSol 4 lam) ≠ (x', y') := by
    intro h; simp only [Prod.mk.injEq] at h; exact hne (h.1.symm.trans h.2)
  have hfin : (AltSolSet 4 m r lam).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [hncard]; decide)
  exact ⟨(Set.eq_of_subset_of_ncard_le hsub (by rw [hncard, Set.ncard_pair hpair_ne]) hfin).symm,
    hncard⟩

private lemma altMeasureSet_pair_of_solSet4 {m r : ℕ} (hm : m < 4) (hr : r ≤ 4)
    {lam h₁ l₁ : ℝ} (hlam : 0 < lam) (hne₁ : h₁ ≠ l₁)
    (hset : AltSolSet 4 m r lam = {(tiSol 4 lam, tiSol 4 lam), (h₁, l₁)}) :
    ∃ μ' : Measure (HalfTree 4 → Bool),
      tiGibbsMeasure 4 hlam ≠ μ' ∧
      IsHCGibbsMeasure 4 lam μ' ∧
      ¬ IsTranslationInvariantMeasure hlam μ' ∧
      AltMeasureSet 4 m r hm.le hr hlam = {tiGibbsMeasure 4 hlam, μ'} ∧
      (AltMeasureSet 4 m r hm.le hr hlam).ncard = 2 := by
  have hsol1 : AltSol 4 m r lam h₁ l₁ := by
    have : (h₁, l₁) ∈ AltSolSet 4 m r lam := hset ▸ Or.inr rfl
    exact this
  set μ' := altMeasure 4 m r hlam hm.le hr h₁ l₁ hsol1
  have hti0 := isTranslationInvariantMeasure_tiGibbsMeasure (k := 4) hlam
  have hti1 : ¬ IsTranslationInvariantMeasure hlam μ' :=
    (isTranslationInvariantMeasure_altMeasure_iff hm hlam h₁ l₁ hsol1).not.mpr hne₁
  have hne01 : tiGibbsMeasure 4 hlam ≠ μ' := fun heq ↦ hti1 (heq ▸ hti0)
  have hpair_ne : (tiSol 4 lam, tiSol 4 lam) ≠ (h₁, l₁) := by
    intro heq; simp only [Prod.mk.injEq] at heq; exact hne₁ (heq.1.symm.trans heq.2)
  refine ⟨μ', hne01, altMeasure_isHCGibbsMeasure hlam hm.le hr h₁ l₁ hsol1, hti1, ?_, ?_⟩
  · ext μ
    rw [mem_altMeasureSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, l, hsol, rfl⟩
      have hmem : (h, l) ∈ ({(tiSol 4 lam, tiSol 4 lam), (h₁, l₁)} : Set (ℝ × ℝ)) := hset ▸ hsol
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (altMeasure_tiSol_eq_tiGibbsMeasure hlam hm.le hr hsol)
      · exact Or.inr ((altMeasure_eq_iff hm hlam hsol hsol1).mpr ⟨rfl, rfl⟩)
    · rintro (rfl | rfl)
      · exact ⟨tiSol 4 lam, tiSol 4 lam, (altSol_diag_iff_eq_tiSol hm.le hr hlam).mpr rfl,
          (altMeasure_tiSol_eq_tiGibbsMeasure hlam hm.le hr _).symm⟩
      · exact ⟨h₁, l₁, hsol1, rfl⟩
  · rw [altMeasure_ncard_eq hm hr hlam, hset, Set.ncard_pair hpair_ne]

private lemma altMeasureSet_triple_of_solSet4 {m r : ℕ} (hm : m < 4) (hr : r ≤ 4)
    {lam h₁ l₁ h₂ l₂ : ℝ} (hlam : 0 < lam) (hne₁ : h₁ ≠ l₁) (hne₂ : h₂ ≠ l₂)
    (hne₁₂ : (h₁, l₁) ≠ (h₂, l₂))
    (hset : AltSolSet 4 m r lam = {(tiSol 4 lam, tiSol 4 lam), (h₁, l₁), (h₂, l₂)}) :
    ∃ μ₁ μ₂ : Measure (HalfTree 4 → Bool),
      tiGibbsMeasure 4 hlam ≠ μ₁ ∧
      tiGibbsMeasure 4 hlam ≠ μ₂ ∧
      μ₁ ≠ μ₂ ∧
      IsHCGibbsMeasure 4 lam μ₁ ∧
      IsHCGibbsMeasure 4 lam μ₂ ∧
      ¬ IsTranslationInvariantMeasure hlam μ₁ ∧
      ¬ IsTranslationInvariantMeasure hlam μ₂ ∧
      AltMeasureSet 4 m r hm.le hr hlam = {tiGibbsMeasure 4 hlam, μ₁, μ₂} ∧
      (AltMeasureSet 4 m r hm.le hr hlam).ncard = 3 := by
  have hsol1 : AltSol 4 m r lam h₁ l₁ := by
    have : (h₁, l₁) ∈ AltSolSet 4 m r lam := hset ▸ Or.inr (Or.inl rfl)
    exact this
  have hsol2 : AltSol 4 m r lam h₂ l₂ := by
    have : (h₂, l₂) ∈ AltSolSet 4 m r lam := hset ▸ Or.inr (Or.inr rfl)
    exact this
  set μ₁ := altMeasure 4 m r hlam hm.le hr h₁ l₁ hsol1
  set μ₂ := altMeasure 4 m r hlam hm.le hr h₂ l₂ hsol2
  have hti0 := isTranslationInvariantMeasure_tiGibbsMeasure (k := 4) hlam
  have hti1 : ¬ IsTranslationInvariantMeasure hlam μ₁ :=
    (isTranslationInvariantMeasure_altMeasure_iff hm hlam h₁ l₁ hsol1).not.mpr hne₁
  have hti2 : ¬ IsTranslationInvariantMeasure hlam μ₂ :=
    (isTranslationInvariantMeasure_altMeasure_iff hm hlam h₂ l₂ hsol2).not.mpr hne₂
  have hne01 : tiGibbsMeasure 4 hlam ≠ μ₁ := fun heq ↦ hti1 (heq ▸ hti0)
  have hne02 : tiGibbsMeasure 4 hlam ≠ μ₂ := fun heq ↦ hti2 (heq ▸ hti0)
  have hne_m12 : μ₁ ≠ μ₂ :=
    (altMeasure_eq_iff hm hlam hsol1 hsol2).not.mpr fun h ↦ hne₁₂ (Prod.ext h.1 h.2)
  have hpair01 : (tiSol 4 lam, tiSol 4 lam) ≠ (h₁, l₁) := by
    intro heq; simp only [Prod.mk.injEq] at heq; exact hne₁ (heq.1.symm.trans heq.2)
  have hpair02 : (tiSol 4 lam, tiSol 4 lam) ≠ (h₂, l₂) := by
    intro heq; simp only [Prod.mk.injEq] at heq; exact hne₂ (heq.1.symm.trans heq.2)
  refine ⟨μ₁, μ₂, hne01, hne02, hne_m12,
    altMeasure_isHCGibbsMeasure hlam hm.le hr h₁ l₁ hsol1,
    altMeasure_isHCGibbsMeasure hlam hm.le hr h₂ l₂ hsol2, hti1, hti2, ?_, ?_⟩
  · ext μ
    rw [mem_altMeasureSet, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, l, hsol, rfl⟩
      have hmem : (h, l) ∈ ({(tiSol 4 lam, tiSol 4 lam), (h₁, l₁), (h₂, l₂)} : Set (ℝ × ℝ)) :=
        hset ▸ hsol
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (altMeasure_tiSol_eq_tiGibbsMeasure hlam hm.le hr hsol)
      · exact Or.inr (Or.inl ((altMeasure_eq_iff hm hlam hsol hsol1).mpr ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr ((altMeasure_eq_iff hm hlam hsol hsol2).mpr ⟨rfl, rfl⟩))
    · rintro (rfl | rfl | rfl)
      · exact ⟨tiSol 4 lam, tiSol 4 lam, (altSol_diag_iff_eq_tiSol hm.le hr hlam).mpr rfl,
          (altMeasure_tiSol_eq_tiGibbsMeasure hlam hm.le hr _).symm⟩
      · exact ⟨h₁, l₁, hsol1, rfl⟩
      · exact ⟨h₂, l₂, hsol2, rfl⟩
  · rw [altMeasure_ncard_eq hm hr hlam, hset,
      Set.ncard_insert_of_notMem (by simp [hpair01, hpair02]), Set.ncard_pair hne₁₂]

/-- When `0 < lam ≤ 16`, for `k = 4, m = 1, r = 1`, there is a unique alternating
Hard-Core Gibbs measure, coinciding with `tiGibbsMeasure 4 hlam_pos`. -/
theorem theorem4_2_le {lam : ℝ} (hlam_pos : 0 < lam) (hlam : lam ≤ 16) :
    IsHCGibbsMeasure 4 lam (tiGibbsMeasure 4 hlam_pos) ∧
      IsTranslationInvariantMeasure hlam_pos (tiGibbsMeasure 4 hlam_pos) ∧
      AltMeasureSet 4 1 1 (by omega) (by omega) hlam_pos = {tiGibbsMeasure 4 hlam_pos} ∧
      (AltMeasureSet 4 1 1 (by omega) (by omega) hlam_pos).ncard = 1 := by
  have hset : AltMeasureSet 4 1 1 (by omega) (by omega) hlam_pos = {tiGibbsMeasure 4 hlam_pos} := by
    rcases lt_or_eq_of_le hlam with hlt | rfl
    · exact altMeasureSet_eq_singleton_of_lt_crit (by omega : 2 ≤ 4) (by omega) (by omega)
        (by omega) hlam_pos (by rwa [altCritLambda_four_one])
    · exact altMeasureSet_eq_singleton_of_eq_of_eq_crit (by omega : 2 ≤ 4) (by omega) (by omega)
        (by omega) rfl hlam_pos altCritLambda_four_one.symm
  refine ⟨tiGibbsMeasure_isHCGibbsMeasure hlam_pos,
    isTranslationInvariantMeasure_tiGibbsMeasure hlam_pos, hset, by rw [hset, Set.ncard_singleton]⟩

/-- When `16 < lam`, for `k = 4, m = 1, r = 1`, there are exactly three alternating
Hard-Core Gibbs measures: `tiGibbsMeasure 4 hlam_pos` and two distinct non-TI AGMs `μ₁, μ₂`. -/
theorem theorem4_2_gt {lam : ℝ} (hlam : 16 < lam) :
    let hlam_pos : 0 < lam := by linarith
    ∃ μ₁ μ₂ : Measure (HalfTree 4 → Bool),
      tiGibbsMeasure 4 hlam_pos ≠ μ₁ ∧
      tiGibbsMeasure 4 hlam_pos ≠ μ₂ ∧
      μ₁ ≠ μ₂ ∧
      IsHCGibbsMeasure 4 lam μ₁ ∧
      IsHCGibbsMeasure 4 lam μ₂ ∧
      ¬ IsTranslationInvariantMeasure hlam_pos μ₁ ∧
      ¬ IsTranslationInvariantMeasure hlam_pos μ₂ ∧
      AltMeasureSet 4 1 1 (by omega) (by omega) hlam_pos =
        {tiGibbsMeasure 4 hlam_pos, μ₁, μ₂} ∧
      (AltMeasureSet 4 1 1 (by omega) (by omega) hlam_pos).ncard = 3 := by
  intro hlam_pos
  obtain ⟨_, _, hy_lt, hlt_x⟩ := altSol_four_one_one_quad hlam
  have hne : xQuad411 lam ≠ yQuad411 lam := (lt_trans hy_lt hlt_x).ne'
  have hne12 : (xQuad411 lam, yQuad411 lam) ≠ (yQuad411 lam, xQuad411 lam) := fun h ↦
    hne (congrArg Prod.fst h)
  exact altMeasureSet_triple_of_solSet4 (by omega : 1 < 4) (by omega) hlam_pos hne hne.symm hne12
    (statement4_gt hlam).1

/-- For `k = 4`, `(m, r) = (1, 1)`, `lam > 16`, and any non-diagonal solution `x ≠ y` of
`AltSol 4 1 1 lam x y` (such as `(xQuad411 lam, yQuad411 lam)` and its swap), the induced
alternating Splitting Gibbs Measure is a non-translation-invariant Hard-Core Gibbs measure that is
not `N`-periodic for any finite-index subgroup `N ≤ CayleyGroup 4` (in particular not
`evenSubgroup 4`-periodic) and does not belong to `AltMeasureSet 4 0 0`, `AltMeasureSet 4 1 0`, or
`AltMeasureSet 4 0 1`. -/
theorem remark6_non_periodic_and_distinct {lam x y : ℝ} (hlam_gt : 16 < lam)
    (hsol : AltSol 4 1 1 lam x y) (hne : x ≠ y) :
    let hlam : 0 < lam := by linarith
    let μ := altMeasure 4 1 1 hlam (by omega) (by omega) x y hsol
    IsHCGibbsMeasure 4 lam μ ∧
      ¬ IsTranslationInvariantMeasure hlam μ ∧
      (∀ (N : Subgroup (CayleyGroup 4)) [N.FiniteIndex], ¬ IsNormalPeriodicMeasure N hlam μ) ∧
      ¬ IsNormalPeriodicMeasure (evenSubgroup 4) hlam μ ∧
      μ ∉ AltMeasureSet 4 0 0 (by omega) (by omega) hlam ∧
      μ ∉ AltMeasureSet 4 1 0 (by omega) (by omega) hlam ∧
      μ ∉ AltMeasureSet 4 0 1 (by omega) (by omega) hlam := by
  intro hlam μ
  have hnot_per : ∀ (N : Subgroup (CayleyGroup 4)) [N.FiniteIndex],
      ¬ IsNormalPeriodicMeasure N hlam μ :=
    fun N _ ↦ not_isNormalPeriodicMeasure_altMeasure_of_ne_zero_zero (by omega : 2 ≤ 4)
      (by omega : 1 < 4) (by omega) (by decide) hlam hne hsol N
  refine ⟨altMeasure_isHCGibbsMeasure hlam (by omega) (by omega) x y hsol,
    mt (isTranslationInvariantMeasure_altMeasure_iff (by omega : 1 < 4) hlam x y hsol).mp hne,
    hnot_per, hnot_per (evenSubgroup 4),
    altMeasure_notMem_altMeasureSet_of_ne (by omega : 1 < 4) (by omega) (by omega) (by omega)
      hlam hne hsol (by decide),
    altMeasure_notMem_altMeasureSet_of_ne (by omega : 1 < 4) (by omega) (by omega) (by omega)
      hlam hne hsol (by decide),
    altMeasure_notMem_altMeasureSet_of_ne (by omega : 1 < 4) (by omega) (by omega) (by omega)
      hlam hne hsol (by decide)⟩

/-! ### Section 2: `k = 4, m = 2, r = 0` and `(0, 2)` — Ferrari Method, Statement 5, Theorem 4(3) -/

/-- Exact critical activity parameter for `k = 4, m = 2, r = 0`: `altCritLambda 4 2 = 256 / 27`. -/
theorem altCritLambda_four_two : altCritLambda 4 2 = 256 / 27 := by
  rw [altCritLambda_def]
  norm_num

/-- Exact critical activity parameter for `k = 4, m = 0, r = 2`: `altCritLambda 4 0 = 256 / 27`. -/
theorem altCritLambda_four_zero : altCritLambda 4 0 = 256 / 27 := by
  rw [altCritLambda_def]
  norm_num

/-- Numerical enclosure `(9.48 : ℝ) < altCritLambda 4 2 ∧ altCritLambda 4 2 < 9.49`. -/
theorem altCritLambda_four_two_approx :
    (9.48 : ℝ) < altCritLambda 4 2 ∧ altCritLambda 4 2 < 9.49 := by
  rw [altCritLambda_four_two]
  norm_num

/-- The quartic polynomial `(1 + lam * x)^4 - lam^2 * x` governing non-diagonal solutions of
`AltSol 4 2 0 lam`. -/
def quartic420 (lam x : ℝ) : ℝ :=
  (1 + lam * x) ^ 4 - lam ^ 2 * x

/-- Definitional expansion of `quartic420`. -/
theorem quartic420_def :
    quartic420 = fun lam x ↦ (1 + lam * x) ^ 4 - lam ^ 2 * x := by
  rfl

/-- Application identity for `quartic420`. -/
@[simp, grind =]
theorem quartic420_apply (lam x : ℝ) :
    quartic420 lam x = (1 + lam * x) ^ 4 - lam ^ 2 * x := by
  rfl

/-- Expanded quartic form
`lam^4 * x^4 + 4 * lam^3 * x^3 + 6 * lam^2 * x^2 + lam * (4 - lam) * x + 1`. -/
theorem quartic420_expand (lam x : ℝ) :
    quartic420 lam x =
      lam ^ 4 * x ^ 4 + 4 * lam ^ 3 * x ^ 3 + 6 * lam ^ 2 * x ^ 2 + lam * (4 - lam) * x + 1 := by
  rw [quartic420_apply]
  ring

/-- Depressed quartic identity under `x = t - lam⁻¹`. -/
theorem quartic420_depressed {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    quartic420 lam (t - lam⁻¹) = lam ^ 4 * t ^ 4 - lam ^ 2 * t + lam := by
  rw [quartic420_apply]
  field_simp [hlam]
  ring

/-- Under `lam^2 * x * y = 1`, `(1 + lam * y)^4 - lam^4 * y^3` equals
`quartic420 lam x / (lam^4 * x^4)`. -/
theorem quartic420_swap_eq {lam x y : ℝ} (hlam : lam ≠ 0) (hx : x ≠ 0)
    (hxy : lam ^ 2 * x * y = 1) :
    (1 + lam * y) ^ 4 - lam ^ 4 * y ^ 3 = quartic420 lam x / (lam ^ 4 * x ^ 4) := by
  have hy : y = 1 / (lam ^ 2 * x) := eq_div_of_mul_eq (mul_ne_zero (pow_ne_zero 2 hlam) hx)
    (by linarith)
  rw [hy, quartic420_apply]
  field_simp [hlam, hx]
  ring

/-- Ferrari depressed quartic identity: whenever `lam ≠ 0`, `p ≠ 0`,
and `8 * p ^ 3 - 8 * lam * p - lam ^ 2 = 0`, we have
`quartic420 lam (t - lam⁻¹) = (lam ^ 2 * t ^ 2 + p) ^ 2 - 2 * lam ^ 2 * p * (t + 1 / (4 * p)) ^ 2`.
-/
theorem ferrari_quartic_identity {lam p : ℝ} (hlam : lam ≠ 0) (hp : p ≠ 0)
    (hres : 8 * p ^ 3 - 8 * lam * p - lam ^ 2 = 0) (t : ℝ) :
    quartic420 lam (t - lam⁻¹) =
      (lam ^ 2 * t ^ 2 + p) ^ 2 - 2 * lam ^ 2 * p * (t + 1 / (4 * p)) ^ 2 := by
  rw [quartic420_depressed hlam]
  have hdiff :
      (lam ^ 2 * t ^ 2 + p) ^ 2 - 2 * lam ^ 2 * p * (t + 1 / (4 * p)) ^ 2 -
        (lam ^ 4 * t ^ 4 - lam ^ 2 * t + lam) =
      (8 * p ^ 3 - 8 * lam * p - lam ^ 2) / (8 * p) := by
    field_simp [hp]
    ring
  rw [hres, zero_div] at hdiff
  linarith

/-- Ferrari quadratic factorization when `0 < p`. -/
theorem ferrari_quartic_factor {lam p : ℝ} (hlam : lam ≠ 0) (hp : 0 < p)
    (hres : 8 * p ^ 3 - 8 * lam * p - lam ^ 2 = 0) (t : ℝ) :
    quartic420 lam (t - lam⁻¹) =
      (lam ^ 2 * t ^ 2 + p - lam * Real.sqrt (2 * p) * (t + 1 / (4 * p))) *
        (lam ^ 2 * t ^ 2 + p + lam * Real.sqrt (2 * p) * (t + 1 / (4 * p))) := by
  rw [ferrari_quartic_identity hlam hp.ne' hres]
  have hsq : Real.sqrt (2 * p) ^ 2 = 2 * p := Real.sq_sqrt (by linarith)
  linear_combination (lam ^ 2 * (t + 1 / (4 * p)) ^ 2) * hsq

/-- Discriminant nonnegativity criterion for Ferrari's cubic resolvent:
for `0 < lam`, `0 ≤ 81 * lam ^ 4 - 768 * lam ^ 3 ↔ 256 / 27 ≤ lam`. -/
theorem ferrari_discriminant_nonneg_iff {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ 81 * lam ^ 4 - 768 * lam ^ 3 ↔ 256 / 27 ≤ lam := by
  have hfac : 81 * lam ^ 4 - 768 * lam ^ 3 = lam ^ 3 * (81 * lam - 768) := by ring
  rw [hfac, mul_nonneg_iff_of_pos_left (pow_pos hlam 3)]
  constructor <;> intro h <;> linarith

/-- Explicit Ferrari resolvent parameter `p(λ)`. -/
noncomputable def ferrariP (lam : ℝ) : ℝ :=
  (108 * lam ^ 2 + 12 * Real.sqrt (81 * lam ^ 4 - 768 * lam ^ 3)) ^ ((1 : ℝ) / 3) / 12 +
    4 * lam / (108 * lam ^ 2 + 12 * Real.sqrt (81 * lam ^ 4 - 768 * lam ^ 3)) ^ ((1 : ℝ) / 3)

/-- Definitional expansion of `ferrariP`. -/
theorem ferrariP_def :
    ferrariP = fun lam ↦
      (108 * lam ^ 2 + 12 * Real.sqrt (81 * lam ^ 4 - 768 * lam ^ 3)) ^ ((1 : ℝ) / 3) / 12 +
        4 * lam /
          (108 * lam ^ 2 + 12 * Real.sqrt (81 * lam ^ 4 - 768 * lam ^ 3)) ^ ((1 : ℝ) / 3) := by
  rfl

/-- Application identity for `ferrariP`. -/
@[simp, grind =]
theorem ferrariP_apply (lam : ℝ) :
    ferrariP lam =
      (108 * lam ^ 2 + 12 * Real.sqrt (81 * lam ^ 4 - 768 * lam ^ 3)) ^ ((1 : ℝ) / 3) / 12 +
        4 * lam /
          (108 * lam ^ 2 + 12 * Real.sqrt (81 * lam ^ 4 - 768 * lam ^ 3)) ^ ((1 : ℝ) / 3) := by
  rfl

/-- For `256 / 27 ≤ lam`, `ferrariP lam` is strictly positive and solves Ferrari's cubic resolvent
`8 * p ^ 3 - 8 * lam * p - lam ^ 2 = 0`. -/
theorem ferrariP_pos_and_resolvent {lam : ℝ} (hlam : 256 / 27 ≤ lam) :
    0 < ferrariP lam ∧ 8 * ferrariP lam ^ 3 - 8 * lam * ferrariP lam - lam ^ 2 = 0 := by
  have hlam_pos : 0 < lam := by linarith
  have hdisc : 0 ≤ 81 * lam ^ 4 - 768 * lam ^ 3 :=
    (ferrari_discriminant_nonneg_iff hlam_pos).mpr hlam
  set s := Real.sqrt (81 * lam ^ 4 - 768 * lam ^ 3)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 81 * lam ^ 4 - 768 * lam ^ 3 := Real.sq_sqrt hdisc
  set R := 108 * lam ^ 2 + 12 * s
  have hR_pos : 0 < R := by positivity
  set c := R ^ ((1 : ℝ) / 3)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hR_pos _
  have hc_cube : c ^ 3 = R := by
    dsimp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
    norm_num
  have hR_conj : R * (108 * lam ^ 2 - 12 * s) = 110592 * lam ^ 3 := by
    dsimp only [R]
    linear_combination -144 * hs_sq
  have hp_pos : 0 < ferrariP lam := by
    rw [ferrariP_apply]
    change 0 < c / 12 + 4 * lam / c
    positivity
  refine ⟨hp_pos, ?_⟩
  rw [ferrariP_apply]
  change 8 * (c / 12 + 4 * lam / c) ^ 3 - 8 * lam * (c / 12 + 4 * lam / c) - lam ^ 2 = 0
  have hident :
      8 * (c / 12 + 4 * lam / c) ^ 3 - 8 * lam * (c / 12 + 4 * lam / c) - lam ^ 2 =
        (c ^ 3 - 216 * lam ^ 2) / 216 + 512 * lam ^ 3 / c ^ 3 := by
    field_simp [hc_pos.ne']
    ring
  rw [hident, hc_cube]
  have hR_sub : R - 216 * lam ^ 2 = -(108 * lam ^ 2 - 12 * s) := by dsimp [R]; ring
  have hR_ne : R ≠ 0 := hR_pos.ne'
  rw [hR_sub]
  have hfinal : (-(108 * lam ^ 2 - 12 * s) / 216 + 512 * lam ^ 3 / R) * (216 * R) = 0 := by
    have hcalc : (-(108 * lam ^ 2 - 12 * s) / 216 + 512 * lam ^ 3 / R) * (216 * R) =
        -(R * (108 * lam ^ 2 - 12 * s) - 110592 * lam ^ 3) := by
      field_simp [hR_ne]
      ring
    rw [hcalc, hR_conj, sub_self, neg_zero]
  exact (mul_eq_zero.mp hfinal).resolve_right (by positivity)

/-- Critical non-diagonal solution `(9 / 256, 81 / 256)` for `k = 4, m = 2, r = 0` at
`lam = 256 / 27`. -/
theorem altSol_four_two_zero_crit : AltSol 4 2 0 (256 / 27) (9 / 256) (81 / 256) := by
  rw [altSol_iff]
  norm_num

/-- Critical non-diagonal solution `(81 / 256, 9 / 256)` for `k = 4, m = 0, r = 2` at
`lam = 256 / 27`. -/
theorem altSol_four_zero_two_crit : AltSol 4 0 2 (256 / 27) (81 / 256) (9 / 256) :=
  altSol_swap.mp altSol_four_two_zero_crit

/-- For `k = 4` and `(m, r) ∈ {(2, 0), (0, 2)}`, if `0 < lam < 256 / 27`, then
`AltSolSet 4 m r lam` consists solely of the unique diagonal TI solution
`(tiSol 4 lam, tiSol 4 lam)`. -/
theorem statement5_lt {m r : ℕ} (hmr : (m = 2 ∧ r = 0) ∨ (m = 0 ∧ r = 2)) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam : lam < 256 / 27) :
    AltSolSet 4 m r lam = {(tiSol 4 lam, tiSol 4 lam)} ∧
      (AltSolSet 4 m r lam).ncard = 1 := by
  have hadd : m + r = 4 - 2 := by omega
  have hcrit : lam < altCritLambda 4 m := by
    rcases hmr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rwa [altCritLambda_four_two]
    · rwa [altCritLambda_four_zero]
  have hset := altSolSet_eq_singleton_of_lt_crit (by omega : 2 ≤ 4) hadd hlam_pos hcrit
  exact ⟨hset, by rw [hset, Set.ncard_singleton]⟩

/-- For `(4, 2, 0)`, at `lam = 256 / 27`, `AltSolSet 4 2 0 (256 / 27)` equals the
two-element set `{(tiSol 4 (256 / 27), tiSol 4 (256 / 27)), (9 / 256, 81 / 256)}`. -/
theorem statement5_eq_four_two_zero :
    AltSolSet 4 2 0 (256 / 27) =
        {(tiSol 4 (256 / 27), tiSol 4 (256 / 27)), (9 / 256, 81 / 256)} ∧
      (AltSolSet 4 2 0 (256 / 27)).ncard = 2 :=
  altSolSet_pair_of_mem4 (by omega) (by omega) (by positivity) altSol_four_two_zero_crit
    (by norm_num) (altSolSet_ncard_eq_two_of_ne_of_eq_crit (by omega : 2 ≤ 4) (by omega) (by omega)
      altCritLambda_four_two.symm)

/-- For `(4, 0, 2)`, at `lam = 256 / 27`, `AltSolSet 4 0 2 (256 / 27)` equals the
two-element set `{(tiSol 4 (256 / 27), tiSol 4 (256 / 27)), (81 / 256, 9 / 256)}`. -/
theorem statement5_eq_four_zero_two :
    AltSolSet 4 0 2 (256 / 27) =
        {(tiSol 4 (256 / 27), tiSol 4 (256 / 27)), (81 / 256, 9 / 256)} ∧
      (AltSolSet 4 0 2 (256 / 27)).ncard = 2 :=
  altSolSet_pair_of_mem4 (by omega) (by omega) (by positivity) altSol_four_zero_two_crit
    (by norm_num) (altSolSet_ncard_eq_two_of_ne_of_eq_crit (by omega : 2 ≤ 4) (by omega) (by omega)
      altCritLambda_four_zero.symm)

/-- For `k = 4`, `(m, r) ∈ {(2, 0), (0, 2)}`, at `lam = 256 / 27`,
`AltSolSet 4 m r (256 / 27)` consists of the TI solution and one non-diagonal solution. -/
theorem statement5_eq {m r : ℕ} (hmr : (m = 2 ∧ r = 0) ∨ (m = 0 ∧ r = 2)) :
    ∃ x' y' : ℝ, x' ≠ y' ∧
      AltSolSet 4 m r (256 / 27) = {(tiSol 4 (256 / 27), tiSol 4 (256 / 27)), (x', y')} ∧
      (AltSolSet 4 m r (256 / 27)).ncard = 2 := by
  rcases hmr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨9 / 256, 81 / 256, by norm_num, statement5_eq_four_two_zero⟩
  · exact ⟨81 / 256, 9 / 256, by norm_num, statement5_eq_four_zero_two⟩

/-- For `k = 4` and `(m, r) ∈ {(2, 0), (0, 2)}`, if `256 / 27 < lam`
and `lam ≠ 16`, then `AltSolSet 4 m r lam` has cardinality `3`, consisting of
`(tiSol 4 lam, tiSol 4 lam)` and two distinct non-diagonal solutions. -/
theorem statement5_gt_ne {m r : ℕ} (hmr : (m = 2 ∧ r = 0) ∨ (m = 0 ∧ r = 2)) {lam : ℝ}
    (hlam : 256 / 27 < lam) (hne : lam ≠ 16) :
    (AltSolSet 4 m r lam).ncard = 3 ∧
      ∃ x₁ y₁ x₂ y₂ : ℝ, x₁ ≠ y₁ ∧ x₂ ≠ y₂ ∧ (x₁, y₁) ≠ (x₂, y₂) ∧
        AltSolSet 4 m r lam = {(tiSol 4 lam, tiSol 4 lam), (x₁, y₁), (x₂, y₂)} := by
  have hadd : m + r = 4 - 2 := by omega
  have hcrit : altCritLambda 4 m < lam := by
    rcases hmr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rwa [altCritLambda_four_two]
    · rwa [altCritLambda_four_zero]
  have hlam_pos : 0 < lam := by linarith
  have hne_pow : lam ≠ (2 : ℝ) ^ 4 := by simpa [show (2 : ℝ) ^ 4 = 16 by norm_num] using hne
  have hncard : (AltSolSet 4 m r lam).ncard = 3 :=
    altSolSet_ncard_eq_three_of_gt_crit_ne_two_pow (by omega : 2 ≤ 4) hadd hcrit hne_pow
  obtain ⟨⟨u₁, ⟨hu₁_Ioo, hu₁_eq⟩, _⟩, ⟨u₂, ⟨hu₂_gt, hu₂_eq⟩, _⟩⟩ :=
    existsUnique_altParamFn_eq_of_gt_crit (by omega : m + 2 ≤ 4) hcrit
  have hu₁_pos : 0 < u₁ := hu₁_Ioo.1
  have hu₀_nonneg : (0 : ℝ) ≤ ((4 - m - 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
  have hu₂_pos : 0 < u₂ := lt_of_le_of_lt hu₀_nonneg hu₂_gt
  have hu₁_ne : u₁ ≠ 1 := by
    rintro rfl
    exact hne_pow (hu₁_eq.symm.trans (altParamFn_one 4 m))
  have hu₂_ne : u₂ ≠ 1 := by
    rintro rfl
    exact hne_pow (hu₂_eq.symm.trans (altParamFn_one 4 m))
  have hu₁₂_ne : u₁ ≠ u₂ := (lt_trans hu₁_Ioo.2 hu₂_gt).ne
  set x₁ : ℝ := u₁ ^ (r + 2) / (1 + u₁) ^ 4
  set y₁ : ℝ := u₁ ^ r / (1 + u₁) ^ 4
  set x₂ : ℝ := u₂ ^ (r + 2) / (1 + u₂) ^ 4
  set y₂ : ℝ := u₂ ^ r / (1 + u₂) ^ 4
  have hmul_x : ∀ {u : ℝ}, 0 < u → altParamFn 4 m u = lam →
      lam * (u ^ (r + 2) / (1 + u) ^ 4) = u := by
    intro u hu hfn
    rw [← hfn, altParamFn_def, show 4 - m - 1 = r + 1 by omega, pow_succ _ (r + 1)]
    have h1u : 0 < 1 + u := by linarith
    field_simp [hu.ne', h1u.ne']
  have hlx₁ : lam * x₁ = u₁ := hmul_x hu₁_pos hu₁_eq
  have hlx₂ : lam * x₂ = u₂ := hmul_x hu₂_pos hu₂_eq
  have hsol1 : AltSol 4 m r lam x₁ y₁ ∧ x₁ ≠ y₁ :=
    (altSol_iff_of_add_eq_sub_two (by omega : 2 ≤ 4) hadd hlam_pos).mpr
      (by dsimp only; rw [hlx₁]; exact ⟨hu₁_pos, hu₁_ne, hu₁_eq, rfl, rfl⟩)
  have hsol2 : AltSol 4 m r lam x₂ y₂ ∧ x₂ ≠ y₂ :=
    (altSol_iff_of_add_eq_sub_two (by omega : 2 ≤ 4) hadd hlam_pos).mpr
      (by dsimp only; rw [hlx₂]; exact ⟨hu₂_pos, hu₂_ne, hu₂_eq, rfl, rfl⟩)
  have hne12 : (x₁, y₁) ≠ (x₂, y₂) := by
    intro heq
    have hx12 : x₁ = x₂ := congrArg Prod.fst heq
    exact hu₁₂_ne (hlx₁.symm.trans (by rw [hx12, hlx₂]))
  have hne01 : (tiSol 4 lam, tiSol 4 lam) ≠ (x₁, y₁) := by
    intro heq
    simp only [Prod.mk.injEq] at heq
    exact hsol1.2 (heq.1.symm.trans heq.2)
  have hne02 : (tiSol 4 lam, tiSol 4 lam) ≠ (x₂, y₂) := by
    intro heq
    simp only [Prod.mk.injEq] at heq
    exact hsol2.2 (heq.1.symm.trans heq.2)
  have hsub : {(tiSol 4 lam, tiSol 4 lam), (x₁, y₁), (x₂, y₂)} ⊆ AltSolSet 4 m r lam := by
    rintro p (rfl | rfl | rfl)
    · exact (altSol_diag_iff_eq_tiSol (by omega) (by omega) hlam_pos).mpr rfl
    · exact hsol1.1
    · exact hsol2.1
  have hfin : (AltSolSet 4 m r lam).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [hncard]; decide)
  have htriple_card :
      ({(tiSol 4 lam, tiSol 4 lam), (x₁, y₁), (x₂, y₂)} : Set (ℝ × ℝ)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hne01, hne02]), Set.ncard_pair hne12]
  have heq : AltSolSet 4 m r lam = {(tiSol 4 lam, tiSol 4 lam), (x₁, y₁), (x₂, y₂)} :=
    (Set.eq_of_subset_of_ncard_le hsub (by rw [hncard, htriple_card]) hfin).symm
  exact ⟨hncard, x₁, y₁, x₂, y₂, hsol1.2, hsol2.2, hne12, heq⟩

/-- At `lam = 16` (`> 256 / 27`), the `u = 1` parametric branch
yields `(1 / 16, 1 / 16) = (tiSol 4 16, tiSol 4 16)`, so `AltSolSet 4 2 0 16` and
`AltSolSet 4 0 2 16` each have cardinality `2` rather than `3`. -/
theorem statement5_sixteen_erratum :
    tiSol 4 16 = 1 / 16 ∧
      ((1 : ℝ) ^ 2 / (1 + 1) ^ 4, (1 : ℝ) ^ 0 / (1 + 1) ^ 4) = (tiSol 4 16, tiSol 4 16) ∧
      (AltSolSet 4 2 0 16).ncard = 2 ∧
      (AltSolSet 4 0 2 16).ncard = 2 ∧
      ∃ x' y' : ℝ, x' ≠ y' ∧
        AltSolSet 4 2 0 16 = {(1 / 16, 1 / 16), (x', y')} ∧
        AltSolSet 4 0 2 16 = {(1 / 16, 1 / 16), (y', x')} := by
  have hti : tiSol 4 16 = 1 / 16 := by
    have h := tiSol_two_pow 4
    norm_num at h
    exact h
  have hu1_collapse :
      ((1 : ℝ) ^ 2 / (1 + 1) ^ 4, (1 : ℝ) ^ 0 / (1 + 1) ^ 4) = (tiSol 4 16, tiSol 4 16) := by
    rw [hti]
    norm_num
  have hcard20 : (AltSolSet 4 2 0 16).ncard = 2 :=
    altSolSet_ncard_eq_two_of_ne_of_eq_two_pow (by omega : 2 ≤ 4) (by omega) (by omega)
      (by norm_num)
  have hcard02 : (AltSolSet 4 0 2 16).ncard = 2 :=
    altSolSet_ncard_eq_two_of_ne_of_eq_two_pow (by omega : 2 ≤ 4) (by omega) (by omega)
      (by norm_num)
  have hcrit_lt : altCritLambda 4 2 < 16 := by
    rw [altCritLambda_four_two]
    norm_num
  obtain ⟨⟨u₁, ⟨hu₁_Ioo, hu₁_eq⟩, _⟩, ⟨u₂, ⟨hu₂_gt, hu₂_eq⟩, _⟩⟩ :=
    existsUnique_altParamFn_eq_of_gt_crit (by omega : 2 + 2 ≤ 4) hcrit_lt
  have hu₁_lt_one : u₁ < 1 := by
    have hu₀ : ((4 - 2 - 1 : ℕ) : ℝ) / ((2 + 1 : ℕ) : ℝ) = 1 / 3 := by norm_num
    linarith [hu₁_Ioo.2]
  have hu₁_pos : 0 < u₁ := hu₁_Ioo.1
  set x' : ℝ := u₁ ^ 2 / (1 + u₁) ^ 4
  set y' : ℝ := u₁ ^ 0 / (1 + u₁) ^ 4
  have hlx' : 16 * x' = u₁ := by
    have h1 := hu₁_eq
    rw [altParamFn_def, show 4 - 2 - 1 = 1 by rfl, pow_one] at h1
    dsimp only [x']
    have h1u : 0 < 1 + u₁ := by linarith
    calc
      16 * (u₁ ^ 2 / (1 + u₁) ^ 4)
          = ((1 + u₁) ^ 4 / u₁) * (u₁ ^ 2 / (1 + u₁) ^ 4) := by rw [h1]
      _ = u₁ := by field_simp [hu₁_pos.ne', h1u.ne']
  have hsol20 : AltSol 4 2 0 16 x' y' ∧ x' ≠ y' :=
    (altSol_iff_of_add_eq_sub_two (by omega : 2 ≤ 4) (by omega) (by positivity)).mpr
      (by dsimp only; rw [hlx']; exact ⟨hu₁_pos, hu₁_lt_one.ne, hu₁_eq, rfl, rfl⟩)
  have hsol02 : AltSol 4 0 2 16 y' x' := altSol_swap.mp hsol20.1
  have heq20 := (altSolSet_pair_of_mem4 (by omega) (by omega) (by positivity) hsol20.1
    hsol20.2 hcard20).1
  have heq02 := (altSolSet_pair_of_mem4 (by omega) (by omega) (by positivity) hsol02
    hsol20.2.symm hcard02).1
  rw [hti] at heq20 heq02
  exact ⟨hti, hu1_collapse, hcard20, hcard02, x', y', hsol20.2, heq20, heq02⟩

/-- When `0 < lam < 256 / 27`, for `k = 4` and `(m, r) ∈ {(2, 0), (0, 2)}`, there is
a unique alternating Hard-Core Gibbs measure, coinciding with `tiGibbsMeasure 4 hlam_pos`. -/
theorem theorem4_3_lt {m r : ℕ} (hmr : (m = 2 ∧ r = 0) ∨ (m = 0 ∧ r = 2))
    (hm : m ≤ 4) (hr : r ≤ 4) {lam : ℝ} (hlam_pos : 0 < lam) (hlam : lam < 256 / 27) :
    IsHCGibbsMeasure 4 lam (tiGibbsMeasure 4 hlam_pos) ∧
      IsTranslationInvariantMeasure hlam_pos (tiGibbsMeasure 4 hlam_pos) ∧
      AltMeasureSet 4 m r hm hr hlam_pos = {tiGibbsMeasure 4 hlam_pos} ∧
      (AltMeasureSet 4 m r hm hr hlam_pos).ncard = 1 := by
  have hadd : m + r = 4 - 2 := by omega
  have hcrit : lam < altCritLambda 4 m := by
    rcases hmr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rwa [altCritLambda_four_two]
    · rwa [altCritLambda_four_zero]
  have hset := altMeasureSet_eq_singleton_of_lt_crit (by omega : 2 ≤ 4) hm hr hadd hlam_pos hcrit
  refine ⟨tiGibbsMeasure_isHCGibbsMeasure hlam_pos,
    isTranslationInvariantMeasure_tiGibbsMeasure hlam_pos, hset, by rw [hset, Set.ncard_singleton]⟩

/-- When `lam = 256 / 27`, for `k = 4` and `(m, r) ∈ {(2, 0), (0, 2)}`, there are
exactly two alternating Hard-Core Gibbs measures: `tiGibbsMeasure 4 hlam_pos` and one non-TI
AGM `μ'`. -/
theorem theorem4_3_eq {m r : ℕ} (hmr : (m = 2 ∧ r = 0) ∨ (m = 0 ∧ r = 2))
    (hm : m ≤ 4) (hr : r ≤ 4) {lam : ℝ} (hlam_pos : 0 < lam) (hlam : lam = 256 / 27) :
    ∃ μ' : Measure (HalfTree 4 → Bool),
      tiGibbsMeasure 4 hlam_pos ≠ μ' ∧
      IsHCGibbsMeasure 4 lam μ' ∧
      ¬ IsTranslationInvariantMeasure hlam_pos μ' ∧
      AltMeasureSet 4 m r hm hr hlam_pos = {tiGibbsMeasure 4 hlam_pos, μ'} ∧
      (AltMeasureSet 4 m r hm hr hlam_pos).ncard = 2 := by
  subst hlam
  obtain ⟨x', y', hne, hset, _⟩ := statement5_eq hmr
  exact altMeasureSet_pair_of_solSet4 (by omega : m < 4) hr hlam_pos hne hset

/-- When `256 / 27 < lam` and `lam ≠ 16`, for `k = 4` and
`(m, r) ∈ {(2, 0), (0, 2)}`, there are exactly three alternating Hard-Core Gibbs measures:
`tiGibbsMeasure 4 hlam_pos` and two distinct non-TI AGMs `μ₁, μ₂`. -/
theorem theorem4_3_gt_ne {m r : ℕ} (hmr : (m = 2 ∧ r = 0) ∨ (m = 0 ∧ r = 2))
    (hm : m ≤ 4) (hr : r ≤ 4) {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam : 256 / 27 < lam) (hne : lam ≠ 16) :
    ∃ μ₁ μ₂ : Measure (HalfTree 4 → Bool),
      tiGibbsMeasure 4 hlam_pos ≠ μ₁ ∧
      tiGibbsMeasure 4 hlam_pos ≠ μ₂ ∧
      μ₁ ≠ μ₂ ∧
      IsHCGibbsMeasure 4 lam μ₁ ∧
      IsHCGibbsMeasure 4 lam μ₂ ∧
      ¬ IsTranslationInvariantMeasure hlam_pos μ₁ ∧
      ¬ IsTranslationInvariantMeasure hlam_pos μ₂ ∧
      AltMeasureSet 4 m r hm hr hlam_pos = {tiGibbsMeasure 4 hlam_pos, μ₁, μ₂} ∧
      (AltMeasureSet 4 m r hm hr hlam_pos).ncard = 3 := by
  obtain ⟨_, x₁, y₁, x₂, y₂, hne1, hne2, hne12, hset⟩ := statement5_gt_ne hmr hlam hne
  exact altMeasureSet_triple_of_solSet4 (by omega : m < 4) hr hlam_pos hne1 hne2 hne12 hset

/-- At `lam = 16`, for `k = 4` and `(m, r) ∈ {(2, 0), (0, 2)}`, there
are exactly two alternating Hard-Core Gibbs measures (`tiGibbsMeasure 4 h16` and one non-TI AGM
`μ'`), rather than three. -/
theorem theorem4_3_sixteen_erratum {m r : ℕ} (hmr : (m = 2 ∧ r = 0) ∨ (m = 0 ∧ r = 2))
    (hm : m ≤ 4) (hr : r ≤ 4) :
    let h16 : (0 : ℝ) < 16 := by positivity
    ∃ μ' : Measure (HalfTree 4 → Bool),
      tiGibbsMeasure 4 h16 ≠ μ' ∧
      IsHCGibbsMeasure 4 16 μ' ∧
      ¬ IsTranslationInvariantMeasure h16 μ' ∧
      AltMeasureSet 4 m r hm hr h16 = {tiGibbsMeasure 4 h16, μ'} ∧
      (AltMeasureSet 4 m r hm hr h16).ncard = 2 := by
  intro h16
  obtain ⟨hti, _, _, _, x', y', hne, heq20, heq02⟩ := statement5_sixteen_erratum
  rcases hmr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hset : AltSolSet 4 2 0 16 = {(tiSol 4 16, tiSol 4 16), (x', y')} := by
      rw [hti]; exact heq20
    exact altMeasureSet_pair_of_solSet4 (by omega : 2 < 4) hr h16 hne hset
  · have hset : AltSolSet 4 0 2 16 = {(tiSol 4 16, tiSol 4 16), (y', x')} := by
      rw [hti]; exact heq02
    exact altMeasureSet_pair_of_solSet4 (by omega : 0 < 4) hr h16 hne.symm hset

end Papers.arxiv_2306_03429
