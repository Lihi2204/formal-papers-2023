/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andersen Ang, Hans De Sterck, Stephen
   Vavasis, "MGProx: A Nonsmooth Multigrid Proximal Gradient Method with Adaptive Restriction
   for Strongly Convex Optimization", arXiv:2302.04077, https://arxiv.org/abs/2302.04077, DOI:
   https://doi.org/10.1137/23m1552140. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexample to Nash's MGOPT Interlacing Convergence Claim

Formalization of Remark 1.1 of `arXiv:2302.04077` under standard Lean
axioms
(*MGProx: A nonsmooth multigrid proximal gradient method with adaptive restriction for strongly
convex optimization*), analyzing the 1D test function `f(x) = x ^ 2 * exp (-x ^ 2)`, refuting the
paper's claimed Lipschitz constant `0.58` for `f'` (Erratum 1), establishing the true sharp global
Lipschitz constant `2` for `f'`, proving global monotone descent of the unit-step gradient map
`ρ(x) = x - f'(x)` on all of `ℝ`, and constructing the non-convergent 2-cycle under interlacing
with the globally convergent contraction `σ(x) = β * x`.

## Main declarations

* **Objective, derivatives, and global extrema**: `nashObj`,
  `nashDeriv`, `nashSecondDeriv`,
  `hasDerivAt_nashObj`, `deriv_nashObj`,
  `hasDerivAt_nashDeriv`, `nashObj_eq_zero_iff`,
  `isMinOn_nashObj_zero`, `nashObj_strictMin_zero`,
  `nashObj_le_exp_neg_one`, `nashObj_eq_exp_neg_one_iff`.
* **Sharp Lipschitz constant & Erratum 1 refutation**: `abs_nashSecondDeriv_le_two`,
  `lipschitzWith_two_nashDeriv`, `hasLipschitzGrad_two_nashObj`,
  `not_lipschitzWith_nashDeriv_of_lt_two`,
  `not_lipschitzWith_nashDeriv_point58`,
  `exists_nashDeriv_slope_gt_point58`,
  `nashDeriv_slope_zero_quarter_gt_point58`.
* **Global monotone descent of `ρ`**: `nashGradStep`,
  `nashObj_nashGradStep_le`, `nashObj_nashGradStep_lt`.
* **Contraction `σ`, 2-cycle, and refutation theorem**: `nashBeta`,
  `nashSmoothStep`, `nashBeta_pos`, `nashBeta_lt_one`,
  `tendsto_iterate_nashSmoothStep_zero`, `nashGradStep_two`,
  `nashSmoothStep_nashGradStep_two`, `nashInterlacedSeq`,
  `nashInterlacedSeq_def`, `not_tendsto_nashInterlacedSeq`,
  `exists_nash_mgopt_counterexample`.

## Source correspondence

* `1intro.tex`, lines 169–201:
  all declarations above correspond directly to the scalar counterexample in Remark 1.1.

## Formalization Notes

Erratum 1 (`1intro.tex:180`): the paper asserts that
`f'(x) = 2 * exp (-x ^ 2) * x * (1 - x ^ 2)` has a global Lipschitz constant about `0.58`.
In fact `f''(0) = 2`, so `f'` is NOT `K`-Lipschitz for any `K < 2`
(`not_lipschitzWith_nashDeriv_of_lt_two`,
`not_lipschitzWith_nashDeriv_point58`), and concretely at `(x, y) = (1 / 4, 0)` the
secant slope already exceeds `1.76 > 0.58`
(`nashDeriv_slope_zero_quarter_gt_point58`). The sharp global Lipschitz constant of
`f'` is `2` (`lipschitzWith_two_nashDeriv`,
`hasLipschitzGrad_two_nashObj`). Notwithstanding this numerical error (which meant
`α = 1 < 1 / 0.58` was justified on false grounds), the unit-step gradient map `ρ(x) = x - f'(x)`
still satisfies `f(ρ(x)) ≤ f(x)` globally for all `x : ℝ`
(`nashObj_nashGradStep_le`), so the counterexample genuinely refutes Nash's
interlacing convergence claim (`exists_nash_mgopt_counterexample`).
-/

@[expose] public section

open Filter Topology
open scoped NNReal

namespace Papers.arxiv_2302_04077

/-! ### Objective, derivatives, and global extrema -/

section Objective

/-- Scalar objective `f(x) = x ^ 2 * exp (-x ^ 2)` from Remark 1.1 of arXiv:2302.04077. -/
noncomputable def nashObj (x : ℝ) : ℝ :=
  x ^ 2 * Real.exp (-(x ^ 2))

/-- Definitional equation for `nashObj`. -/
theorem nashObj_def :
    nashObj = fun x : ℝ ↦ x ^ 2 * Real.exp (-(x ^ 2)) := rfl

/-- Evaluation formula for `nashObj`. -/
@[simp, grind =]
theorem nashObj_apply (x : ℝ) :
    nashObj x = x ^ 2 * Real.exp (-(x ^ 2)) := rfl

/-- `nashObj` vanishes at the origin. -/
theorem nashObj_zero : nashObj 0 = 0 := by
  simp

/-- `nashObj` is an even function on `ℝ`. -/
theorem nashObj_neg (x : ℝ) : nashObj (-x) = nashObj x := by
  simp [nashObj_apply]

/-- `nashObj` is nonnegative everywhere on `ℝ`. -/
theorem nashObj_nonneg (x : ℝ) : 0 ≤ nashObj x := by
  rw [nashObj_apply]
  positivity

/-- First derivative `f'(x) = 2 * exp (-x ^ 2) * x * (1 - x ^ 2)` of `nashObj`. -/
noncomputable def nashDeriv (x : ℝ) : ℝ :=
  2 * Real.exp (-(x ^ 2)) * x * (1 - x ^ 2)

/-- Definitional equation for `nashDeriv`. -/
theorem nashDeriv_def :
    nashDeriv = fun x : ℝ ↦ 2 * Real.exp (-(x ^ 2)) * x * (1 - x ^ 2) := rfl

/-- Evaluation formula for `nashDeriv`. -/
@[simp, grind =]
theorem nashDeriv_apply (x : ℝ) :
    nashDeriv x = 2 * Real.exp (-(x ^ 2)) * x * (1 - x ^ 2) := rfl

/-- `nashDeriv` vanishes at `0`. -/
theorem nashDeriv_zero : nashDeriv 0 = 0 := by
  simp

/-- `nashDeriv` is an odd function on `ℝ`. -/
theorem nashDeriv_neg (x : ℝ) : nashDeriv (-x) = -nashDeriv x := by
  simp only [nashDeriv_apply, even_two, Even.neg_pow]
  ring

/-- `nashDeriv x` is the derivative of `nashObj` at `x`. -/
theorem hasDerivAt_nashObj (x : ℝ) : HasDerivAt nashObj (nashDeriv x) x := by
  have hx2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    simpa [one_mul, pow_one] using hasDerivAt_pow 2 x
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2)))
      (Real.exp (-(x ^ 2)) * -(2 * x)) x :=
    hx2.neg.exp
  have hmul : HasDerivAt (fun y : ℝ ↦ y ^ 2 * Real.exp (-(y ^ 2)))
      (2 * x * Real.exp (-(x ^ 2)) + x ^ 2 * (Real.exp (-(x ^ 2)) * -(2 * x))) x :=
    hx2.mul hexp
  refine hmul.congr_deriv ?_
  rw [nashDeriv_apply]
  ring

/-- Pointwise `deriv` formula for `nashObj`. -/
@[simp]
theorem deriv_nashObj (x : ℝ) : deriv nashObj x = nashDeriv x :=
  (hasDerivAt_nashObj x).deriv

/-- `nashObj` is differentiable on all of `ℝ`. -/
theorem differentiable_nashObj : Differentiable ℝ nashObj :=
  fun x ↦ (hasDerivAt_nashObj x).differentiableAt

/-- Second derivative `f''(x) = 2 * exp (-x ^ 2) * (1 - 5 * x ^ 2 + 2 * x ^ 4)` of `nashObj`. -/
noncomputable def nashSecondDeriv (x : ℝ) : ℝ :=
  2 * Real.exp (-(x ^ 2)) * (1 - 5 * x ^ 2 + 2 * x ^ 4)

/-- Definitional equation for `nashSecondDeriv`. -/
theorem nashSecondDeriv_def :
    nashSecondDeriv = fun x : ℝ ↦ 2 * Real.exp (-(x ^ 2)) * (1 - 5 * x ^ 2 + 2 * x ^ 4) := rfl

/-- Evaluation formula for `nashSecondDeriv`. -/
@[simp, grind =]
theorem nashSecondDeriv_apply (x : ℝ) :
    nashSecondDeriv x = 2 * Real.exp (-(x ^ 2)) * (1 - 5 * x ^ 2 + 2 * x ^ 4) := rfl

/-- At `x = 0`, the second derivative of `nashObj` equals `2`. -/
theorem nashSecondDeriv_zero : nashSecondDeriv 0 = 2 := by
  simp

/-- `nashSecondDeriv x` is the derivative of `nashDeriv` at `x`. -/
theorem hasDerivAt_nashDeriv (x : ℝ) : HasDerivAt nashDeriv (nashSecondDeriv x) x := by
  have hx2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    simpa [one_mul, pow_one] using hasDerivAt_pow 2 x
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2)))
      (Real.exp (-(x ^ 2)) * -(2 * x)) x :=
    hx2.neg.exp
  have hpoly : HasDerivAt (fun y : ℝ ↦ y * (1 - y ^ 2))
      (1 * (1 - x ^ 2) + x * (0 - 2 * x)) x :=
    (hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub hx2)
  have hmul : HasDerivAt (fun y : ℝ ↦ 2 * Real.exp (-(y ^ 2)) * (y * (1 - y ^ 2)))
      (2 * (Real.exp (-(x ^ 2)) * -(2 * x)) * (x * (1 - x ^ 2)) +
        2 * Real.exp (-(x ^ 2)) * (1 * (1 - x ^ 2) + x * (0 - 2 * x))) x :=
    (hexp.const_mul 2).mul hpoly
  have hfun : (fun y : ℝ ↦ 2 * Real.exp (-(y ^ 2)) * (y * (1 - y ^ 2))) = nashDeriv := by
    ext y
    rw [nashDeriv_apply]
    ring
  rw [hfun] at hmul
  refine hmul.congr_deriv ?_
  rw [nashSecondDeriv_apply]
  ring

/-- Pointwise `deriv` formula for `nashDeriv`. -/
@[simp]
theorem deriv_nashDeriv (x : ℝ) : deriv nashDeriv x = nashSecondDeriv x :=
  (hasDerivAt_nashDeriv x).deriv

/-- `nashDeriv` is differentiable on all of `ℝ`. -/
theorem differentiable_nashDeriv : Differentiable ℝ nashDeriv :=
  fun x ↦ (hasDerivAt_nashDeriv x).differentiableAt

/-! #### Global Extrema -/

/-- `nashObj x = 0` if and only if `x = 0`. -/
theorem nashObj_eq_zero_iff {x : ℝ} : nashObj x = 0 ↔ x = 0 := by
  rw [nashObj_apply, mul_eq_zero, sq_eq_zero_iff, or_iff_left (Real.exp_ne_zero _)]

/-- Zero is a global minimizer of `nashObj` on `ℝ`. -/
theorem isMinOn_nashObj_zero : IsMinOn nashObj Set.univ 0 := by
  intro x _
  rw [nashObj_zero]
  exact nashObj_nonneg x

/-- Zero is the unique strict global minimizer of `nashObj` on `ℝ`. -/
theorem nashObj_strictMin_zero {x : ℝ} (hx : x ≠ 0) : nashObj 0 < nashObj x := by
  rw [nashObj_zero]
  exact lt_of_le_of_ne (nashObj_nonneg x) (Ne.symm (mt nashObj_eq_zero_iff.mp hx))

/-- Value of `nashObj` at `x = 1`. -/
theorem nashObj_one : nashObj 1 = Real.exp (-1) := by
  simp [nashObj_apply]

/-- Value of `nashObj` at `x = -1`. -/
theorem nashObj_neg_one : nashObj (-1) = Real.exp (-1) := by
  simp [nashObj_apply]

private lemma exp_sub_one_ge_self (t : ℝ) : t ≤ Real.exp (t - 1) := by
  have h := Real.add_one_le_exp (t - 1)
  linarith

private lemma mul_exp_neg_le_exp_neg_one (t : ℝ) : t * Real.exp (-t) ≤ Real.exp (-1) := by
  have h1 : t * Real.exp (-t) ≤ Real.exp (t - 1) * Real.exp (-t) :=
    mul_le_mul_of_nonneg_right (exp_sub_one_ge_self t) (Real.exp_nonneg _)
  have h2 : Real.exp (t - 1) * Real.exp (-t) = Real.exp (-1) := by
    rw [← Real.exp_add]
    ring_nf
  exact h1.trans_eq h2

/-- Global upper bound `nashObj x ≤ exp (-1)` for all `x : ℝ`. -/
theorem nashObj_le_exp_neg_one (x : ℝ) : nashObj x ≤ Real.exp (-1) := by
  rw [nashObj_apply]
  exact mul_exp_neg_le_exp_neg_one (x ^ 2)

/-- `nashObj x` attains its global maximum `exp (-1)` if and only if `x = 1` or `x = -1`. -/
theorem nashObj_eq_exp_neg_one_iff {x : ℝ} : nashObj x = Real.exp (-1) ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro hx
    rw [nashObj_apply] at hx
    have hexp_pos : 0 < Real.exp (-(x ^ 2)) := Real.exp_pos _
    have hmul_eq : x ^ 2 = Real.exp (x ^ 2 - 1) := by
      have hprod : x ^ 2 * Real.exp (-(x ^ 2)) = Real.exp (x ^ 2 - 1) * Real.exp (-(x ^ 2)) := by
        rw [hx, ← Real.exp_add]
        ring_nf
      exact mul_right_cancel₀ hexp_pos.ne' hprod
    have hx2_eq_one : x ^ 2 = 1 := by
      by_contra hne
      have hlt : (x ^ 2 - 1) + 1 < Real.exp (x ^ 2 - 1) :=
        Real.add_one_lt_exp (sub_ne_zero.mpr hne)
      linarith
    exact sq_eq_one_iff.mp hx2_eq_one
  · rintro (rfl | rfl)
    · exact nashObj_one
    · exact nashObj_neg_one

end Objective

/-! ### Sharp global Lipschitz constant and Erratum 1 refutation -/

section Lipschitz

private lemma abs_secondDeriv_poly_le_exp (u : ℝ) (hu : 0 ≤ u) :
    |1 - 5 * u + 2 * u ^ 2| ≤ Real.exp u := by
  have hexp_ge : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 ≤ Real.exp u := by
    have h4 := Real.sum_le_exp_of_nonneg hu 5
    simp [Finset.sum_range_succ, Nat.factorial] at h4
    linarith
  rw [abs_le]
  constructor
  · have hsum : 0 ≤ (u - 2) ^ 2 + (u ^ 2 - 2) ^ 2 / 24 := by positivity
    nlinarith [sq_nonneg u, sq_nonneg (u - 1), hsum]
  · by_cases hu52 : u ≤ 5 / 2
    · have h1 : 1 - 5 * u + 2 * u ^ 2 ≤ 1 := by nlinarith [hu, hu52]
      have h2 : 1 ≤ Real.exp u := Real.one_le_exp hu
      linarith
    · push Not at hu52
      have hpoly : 1 - 5 * u + 2 * u ^ 2 ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 := by
        have h1 : 0 ≤ u ^ 2 * (u - 5 / 2) := mul_nonneg (sq_nonneg u) (by linarith)
        nlinarith [sq_nonneg u, hu, h1]
      linarith

/-- Sharp global second-derivative bound `|nashSecondDeriv x| ≤ 2` for all `x : ℝ`. -/
theorem abs_nashSecondDeriv_le_two (x : ℝ) : |nashSecondDeriv x| ≤ 2 := by
  rw [nashSecondDeriv_apply, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (Real.exp_pos _), Real.exp_neg]
  have hpoly : |1 - 5 * x ^ 2 + 2 * x ^ 4| ≤ Real.exp (x ^ 2) := by
    simpa [show (x ^ 2) ^ 2 = x ^ 4 by ring] using
      abs_secondDeriv_poly_le_exp (x ^ 2) (sq_nonneg x)
  calc
    2 * (Real.exp (x ^ 2))⁻¹ * |1 - 5 * x ^ 2 + 2 * x ^ 4|
        ≤ 2 * (Real.exp (x ^ 2))⁻¹ * Real.exp (x ^ 2) := by
          gcongr
      _ = 2 := by
          rw [mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), mul_one]

/-- The first derivative `nashDeriv` is globally `2`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_two_nashDeriv : LipschitzWith 2 nashDeriv := by
  refine lipschitzWith_of_nnNorm_deriv_le differentiable_nashDeriv fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, deriv_nashDeriv]
  simpa using abs_nashSecondDeriv_le_two x

/-- `nashObj` has globally `2`-Lipschitz gradient `nashDeriv` in `TauCeti.HasLipschitzGrad`. -/
theorem hasLipschitzGrad_two_nashObj : TauCeti.HasLipschitzGrad 2 nashObj nashDeriv := by
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · refine (hasDerivAt_nashObj x).hasFDerivAt.congr_fderiv ?_
    ext
    simp [mul_comm]
  · simpa [Real.dist_eq, Real.norm_eq_abs] using lipschitzWith_two_nashDeriv.dist_le_mul x y

/-- **Sharpness of `L = 2` (Erratum 1)**: for every `K : ℝ≥0` with `(K : ℝ) < 2`,
`nashDeriv` is NOT `K`-Lipschitz on `ℝ` (witnessed near `x = 0` since `f''(0) = 2`). -/
theorem not_lipschitzWith_nashDeriv_of_lt_two {K : ℝ≥0} (hK : (K : ℝ) < 2) :
    ¬ LipschitzWith K nashDeriv := by
  intro hLip
  have hlim : Tendsto (fun x : ℝ ↦ (nashDeriv x - nashDeriv 0) / (x - 0)) (𝓝[≠] 0)
      (𝓝 (nashSecondDeriv 0)) :=
    (hasDerivAt_nashDeriv 0).tendsto_slope_zero.congr fun x ↦ by simp [div_eq_inv_mul]
  rw [nashSecondDeriv_zero] at hlim
  have hev : ∀ᶠ x : ℝ in 𝓝[≠] 0, (K : ℝ) < (nashDeriv x - nashDeriv 0) / (x - 0) :=
    hlim.eventually (Ioi_mem_nhds hK)
  have hne : ∀ᶠ x : ℝ in 𝓝[≠] 0, x ≠ 0 := eventually_nhdsWithin_of_forall fun _ hx ↦ hx
  obtain ⟨x, hx_gt, hx_ne⟩ := (hev.and hne).exists
  have hdist := hLip.dist_le_mul x 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at hdist
  have hslope_le : |(nashDeriv x - nashDeriv 0) / x| ≤ (K : ℝ) := by
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hx_ne)]
    exact hdist
  have hle_abs : (nashDeriv x - nashDeriv 0) / (x - 0) ≤
      |(nashDeriv x - nashDeriv 0) / x| := by
    rw [sub_zero]
    exact le_abs_self _
  linarith

/-- **Erratum 1 refutation**: `nashDeriv` is NOT `0.58`-Lipschitz, directly refuting the slope
Lipschitz claim in Remark 1.1 (`1intro.tex:180`). -/
theorem not_lipschitzWith_nashDeriv_point58 :
    ¬ LipschitzWith (58 / 100 : ℝ≥0) nashDeriv :=
  not_lipschitzWith_nashDeriv_of_lt_two (by norm_num)

/-- Explicit concrete secant witness at `(1 / 4, 0)`:
`|nashDeriv (1 / 4) - nashDeriv 0| > (58 / 100) * |1 / 4 - 0|`. -/
theorem nashDeriv_slope_zero_quarter_gt_point58 :
    (58 / 100 : ℝ) * |(1 / 4 : ℝ) - 0| < |nashDeriv (1 / 4) - nashDeriv 0| := by
  have hexp : (15 / 16 : ℝ) ≤ Real.exp (-(1 / 16 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 16 : ℝ))
    linarith
  have hval : nashDeriv (1 / 4) = (15 / 32 : ℝ) * Real.exp (-(1 / 16 : ℝ)) := by
    rw [nashDeriv_apply]
    norm_num
    ring
  have hpos : 0 < nashDeriv (1 / 4) := by
    rw [hval]
    positivity
  rw [nashDeriv_zero, sub_zero, sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
    abs_of_pos hpos, hval]
  linarith

/-- Explicit witness `(x, y)` with `|nashDeriv x - nashDeriv y| > 0.58 * |x - y|`. -/
theorem exists_nashDeriv_slope_gt_point58 :
    ∃ x y : ℝ, (58 / 100 : ℝ) * |x - y| < |nashDeriv x - nashDeriv y| :=
  ⟨1 / 4, 0, nashDeriv_slope_zero_quarter_gt_point58⟩

end Lipschitz

/-! ### Global monotone descent of unit-step gradient map `ρ(x) = x - f'(x)` -/

section GradStep

/-- Unit-stepsize gradient descent operator `ρ(x) = x - f'(x)` from Remark 1.1. -/
noncomputable def nashGradStep (x : ℝ) : ℝ :=
  x - nashDeriv x

/-- Definitional equation for `nashGradStep`. -/
theorem nashGradStep_def :
    nashGradStep = fun x : ℝ ↦ x - nashDeriv x := rfl

/-- Evaluation formula for `nashGradStep`. -/
@[simp, grind =]
theorem nashGradStep_apply (x : ℝ) :
    nashGradStep x = x - nashDeriv x := rfl

/-- `0` is a fixed point of `nashGradStep`. -/
theorem nashGradStep_zero : nashGradStep 0 = 0 := by
  simp

/-- `1` is a fixed point of `nashGradStep`. -/
theorem nashGradStep_one : nashGradStep 1 = 1 := by
  simp [nashGradStep_apply, nashDeriv_apply]

/-- `-1` is a fixed point of `nashGradStep`. -/
theorem nashGradStep_neg_one : nashGradStep (-1) = -1 := by
  simp [nashGradStep_apply, nashDeriv_apply]

private lemma nashGradStep_factor (x : ℝ) :
    nashGradStep x = x * (1 - 2 * Real.exp (-(x ^ 2)) * (1 - x ^ 2)) := by
  rw [nashGradStep_apply, nashDeriv_apply]
  ring

private lemma strictMonoOn_mul_exp_neg_Icc :
    StrictMonoOn (fun t : ℝ ↦ t * Real.exp (-t)) (Set.Icc 0 1) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s * Real.exp (-s))
      ((1 - t) * Real.exp (-t)) t := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * -1) t :=
      (hasDerivAt_id t).neg.exp
    have h := (hasDerivAt_id t).mul hexp
    refine h.congr_deriv ?_
    simp only [id_eq]
    ring
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ fun t ht ↦ ?_
  · fun_prop
  · rw [interior_Icc] at ht
    rw [(hderiv t).deriv]
    exact mul_pos (sub_pos.mpr ht.2) (Real.exp_pos _)

private lemma gradStep_factor_sq_le_one_of_sq_le_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 - 2 * Real.exp (-u) * (1 - u)) ^ 2 ≤ 1 := by
  have hlo : 0 ≤ 2 * Real.exp (-u) * (1 - u) := by
    have := Real.exp_pos (-u)
    nlinarith
  have hhi : 2 * Real.exp (-u) * (1 - u) ≤ 2 := by
    have hexp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  have habs : |1 - 2 * Real.exp (-u) * (1 - u)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq : |1 - 2 * Real.exp (-u) * (1 - u)| ^ 2 ≤ 1 ^ 2 := by gcongr
  simpa [sq_abs] using hsq

private lemma gradStep_factor_sq_lt_one_of_sq_lt_one {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (1 - 2 * Real.exp (-u) * (1 - u)) ^ 2 < 1 := by
  have hlo : 0 < 2 * Real.exp (-u) * (1 - u) := by
    have := Real.exp_pos (-u)
    nlinarith
  have hexp_lt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hhi_lt : 2 * Real.exp (-u) * (1 - u) < 2 := by nlinarith
  have habs : |1 - 2 * Real.exp (-u) * (1 - u)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hsq : |1 - 2 * Real.exp (-u) * (1 - u)| ^ 2 < 1 ^ 2 := by
    nlinarith [abs_nonneg (1 - 2 * Real.exp (-u) * (1 - u))]
  simpa [sq_abs] using hsq

private lemma gradStep_factor_sq_ge_one_of_one_le_sq {u : ℝ} (hu1 : 1 ≤ u) :
    1 ≤ (1 - 2 * Real.exp (-u) * (1 - u)) ^ 2 := by
  have hnn : 0 ≤ 2 * Real.exp (-u) * (u - 1) := by
    have := Real.exp_pos (-u)
    nlinarith
  have hge : 1 ≤ 1 + 2 * Real.exp (-u) * (u - 1) := by linarith
  have heq : 1 - 2 * Real.exp (-u) * (1 - u) = 1 + 2 * Real.exp (-u) * (u - 1) := by ring
  rw [heq]
  nlinarith

private lemma gradStep_factor_sq_gt_one_of_one_lt_sq {u : ℝ} (hu1 : 1 < u) :
    1 < (1 - 2 * Real.exp (-u) * (1 - u)) ^ 2 := by
  have hpos : 0 < 2 * Real.exp (-u) * (u - 1) := by
    have := Real.exp_pos (-u)
    nlinarith
  have heq : 1 - 2 * Real.exp (-u) * (1 - u) = 1 + 2 * Real.exp (-u) * (u - 1) := by ring
  rw [heq]
  nlinarith

private lemma exp_ge_one_add_sq_factor_of_one_le {u : ℝ} (hu1 : 1 ≤ u) :
    (1 - 2 * Real.exp (-u) * (1 - u)) ^ 2 ≤
      Real.exp (u * ((1 - 2 * Real.exp (-u) * (1 - u)) ^ 2 - 1)) := by
  set c : ℝ := 1 - 2 * Real.exp (-u) * (1 - u)
  have hc2 : 1 ≤ c ^ 2 := gradStep_factor_sq_ge_one_of_one_le_sq hu1
  have hlin : c ^ 2 ≤ Real.exp (c ^ 2 - 1) := by
    have h := Real.add_one_le_exp (c ^ 2 - 1)
    linarith
  have hexp_mono : Real.exp (c ^ 2 - 1) ≤ Real.exp (u * (c ^ 2 - 1)) := by
    apply Real.exp_le_exp.mpr
    have hc2_nn : 0 ≤ c ^ 2 - 1 := sub_nonneg.mpr hc2
    nlinarith
  exact hlin.trans hexp_mono

private lemma exp_gt_one_add_sq_factor_of_one_lt {u : ℝ} (hu1 : 1 < u) :
    (1 - 2 * Real.exp (-u) * (1 - u)) ^ 2 <
      Real.exp (u * ((1 - 2 * Real.exp (-u) * (1 - u)) ^ 2 - 1)) := by
  set c : ℝ := 1 - 2 * Real.exp (-u) * (1 - u)
  have hc2 : 1 < c ^ 2 := gradStep_factor_sq_gt_one_of_one_lt_sq hu1
  have hlin : c ^ 2 < Real.exp (c ^ 2 - 1) := by
    have h := Real.add_one_lt_exp (sub_ne_zero.mpr hc2.ne')
    linarith
  have hexp_mono : Real.exp (c ^ 2 - 1) < Real.exp (u * (c ^ 2 - 1)) := by
    apply Real.exp_lt_exp.mpr
    have hc2_pos : 0 < c ^ 2 - 1 := sub_pos.mpr hc2
    nlinarith
  exact hlin.trans hexp_mono

/-- **Global monotone descent of `ρ(x) = x - f'(x)`**: for EVERY `x : ℝ` (without any stepsize
condition `α ≤ 1 / L`), `nashObj (nashGradStep x) ≤ nashObj x`. -/
theorem nashObj_nashGradStep_le (x : ℝ) : nashObj (nashGradStep x) ≤ nashObj x := by
  set u : ℝ := x ^ 2
  set c : ℝ := 1 - 2 * Real.exp (-u) * (1 - u)
  have hy : nashGradStep x = x * c := nashGradStep_factor x
  rw [nashObj_apply, nashObj_apply, hy]
  have hy2 : (x * c) ^ 2 = u * c ^ 2 := by simp only [u]; ring
  rw [hy2]
  by_cases hu1 : u ≤ 1
  · have hu0 : 0 ≤ u := sq_nonneg x
    have hc2 : c ^ 2 ≤ 1 := gradStep_factor_sq_le_one_of_sq_le_one hu0 hu1
    have hmem1 : u * c ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg hu0 (sq_nonneg c), ?_⟩
      nlinarith [sq_nonneg c]
    have hmem2 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu0, hu1⟩
    have hle : u * c ^ 2 ≤ u := by nlinarith [sq_nonneg c]
    exact strictMonoOn_mul_exp_neg_Icc.monotoneOn hmem1 hmem2 hle
  · push Not at hu1
    have hcmp : c ^ 2 ≤ Real.exp (u * (c ^ 2 - 1)) := exp_ge_one_add_sq_factor_of_one_le hu1.le
    have hexp_pos : 0 < Real.exp (-(u * c ^ 2)) := Real.exp_pos _
    have hmul : u * c ^ 2 * Real.exp (-(u * c ^ 2)) ≤
        u * Real.exp (u * (c ^ 2 - 1)) * Real.exp (-(u * c ^ 2)) := by
      have hu0 : 0 ≤ u := sq_nonneg x
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcmp hu0) hexp_pos.le
    have heq : u * Real.exp (u * (c ^ 2 - 1)) * Real.exp (-(u * c ^ 2)) = u * Real.exp (-u) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 1
      ring_nf
    exact hmul.trans_eq heq

/-- **Strict global descent away from critical points `{0, 1, -1}`**: for every `x : ℝ` with
`x ≠ 0`, `x ≠ 1`, and `x ≠ -1`, `nashObj (nashGradStep x) < nashObj x`. -/
theorem nashObj_nashGradStep_lt {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hx_neg1 : x ≠ -1) :
    nashObj (nashGradStep x) < nashObj x := by
  set u : ℝ := x ^ 2
  set c : ℝ := 1 - 2 * Real.exp (-u) * (1 - u)
  have hy : nashGradStep x = x * c := nashGradStep_factor x
  rw [nashObj_apply, nashObj_apply, hy]
  have hy2 : (x * c) ^ 2 = u * c ^ 2 := by simp only [u]; ring
  rw [hy2]
  have hu_pos : 0 < u := sq_pos_iff.mpr hx0
  have hu_ne1 : u ≠ 1 := by
    intro h
    rcases sq_eq_one_iff.mp h with rfl | rfl <;> contradiction
  rcases hu_ne1.lt_or_gt with hu1 | hu1
  · have hc2 : c ^ 2 < 1 := gradStep_factor_sq_lt_one_of_sq_lt_one hu_pos hu1
    have hmem1 : u * c ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg hu_pos.le (sq_nonneg c), ?_⟩
      nlinarith [sq_nonneg c]
    have hmem2 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu_pos.le, hu1.le⟩
    have hlt : u * c ^ 2 < u := by nlinarith [sq_nonneg c]
    exact strictMonoOn_mul_exp_neg_Icc hmem1 hmem2 hlt
  · have hcmp : c ^ 2 < Real.exp (u * (c ^ 2 - 1)) := exp_gt_one_add_sq_factor_of_one_lt hu1
    have hexp_pos : 0 < Real.exp (-(u * c ^ 2)) := Real.exp_pos _
    have hmul : u * c ^ 2 * Real.exp (-(u * c ^ 2)) <
        u * Real.exp (u * (c ^ 2 - 1)) * Real.exp (-(u * c ^ 2)) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hcmp hu_pos) hexp_pos
    have heq : u * Real.exp (u * (c ^ 2 - 1)) * Real.exp (-(u * c ^ 2)) = u * Real.exp (-u) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 1
      ring_nf
    exact hmul.trans_eq heq

end GradStep

/-! ### Contraction `σ`, 2-cycle oscillation, and refutation of Nash's claim -/

section Counterexample

/-- Contraction factor `β = 1 / (1 + 6 * exp (-4))` from Remark 1.1. -/
noncomputable def nashBeta : ℝ :=
  1 / (1 + 6 * Real.exp (-4))

/-- Definitional equation for `nashBeta`. -/
theorem nashBeta_def :
    nashBeta = 1 / (1 + 6 * Real.exp (-4)) := rfl

/-- The contraction factor `nashBeta` is strictly positive. -/
theorem nashBeta_pos : 0 < nashBeta := by
  rw [nashBeta_def]
  positivity

/-- The contraction factor `nashBeta` is strictly less than `1`. -/
theorem nashBeta_lt_one : nashBeta < 1 := by
  rw [nashBeta_def, div_lt_one (by positivity)]
  have hexp : 0 < Real.exp (-4) := Real.exp_pos _
  linarith

/-- Globally convergent smoothing operator `σ(x) = β * x` from Remark 1.1. -/
noncomputable def nashSmoothStep (x : ℝ) : ℝ :=
  nashBeta * x

/-- Definitional equation for `nashSmoothStep`. -/
theorem nashSmoothStep_def :
    nashSmoothStep = fun x : ℝ ↦ nashBeta * x := rfl

/-- Evaluation formula for `nashSmoothStep`. -/
@[simp, grind =]
theorem nashSmoothStep_apply (x : ℝ) :
    nashSmoothStep x = nashBeta * x := rfl

/-- Closed-form `k`-fold iterate of `nashSmoothStep`. -/
@[simp]
theorem iterate_nashSmoothStep (k : ℕ) (x : ℝ) :
    nashSmoothStep^[k] x = nashBeta ^ k * x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, nashSmoothStep_apply, pow_succ]
    ring

/-- For every starting point `x : ℝ`, iterating `nashSmoothStep` converges to `0`. -/
theorem tendsto_iterate_nashSmoothStep_zero (x : ℝ) :
    Tendsto (fun k : ℕ ↦ nashSmoothStep^[k] x) atTop (𝓝 0) := by
  simp_rw [iterate_nashSmoothStep]
  have hpow : Tendsto (fun k : ℕ ↦ nashBeta ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one nashBeta_pos.le nashBeta_lt_one
  simpa using hpow.mul_const x

/-- Exact gradient step value `ρ(2) = 2 + 12 * exp (-4)`. -/
theorem nashGradStep_two : nashGradStep 2 = 2 + 12 * Real.exp (-4) := by
  rw [nashGradStep_apply, nashDeriv_apply]
  norm_num
  ring

/-- Exact return `σ(ρ(2)) = 2`. -/
theorem nashSmoothStep_nashGradStep_two : nashSmoothStep (nashGradStep 2) = 2 := by
  rw [nashSmoothStep_apply, nashBeta_def, nashGradStep_two]
  have hden : 1 + 6 * Real.exp (-4) ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Every iterate of the composite map `σ ∘ ρ` fixes `2`. -/
theorem iterate_nashSmoothStep_comp_nashGradStep_two (k : ℕ) :
    (nashSmoothStep ∘ nashGradStep)^[k] 2 = 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.comp_apply, ih, nashSmoothStep_nashGradStep_two]

/-- Interlaced sequence `x⁰ = 2`, `x^{2k+1} = ρ(x^{2k})`, `x^{2k+2} = σ(x^{2k+1})`. -/
noncomputable def nashInterlacedSeq : ℕ → ℝ
  | 0 => 2
  | k + 1 => if k % 2 = 0 then nashGradStep (nashInterlacedSeq k)
    else nashSmoothStep (nashInterlacedSeq k)

/-- Definitional recursion for `nashInterlacedSeq`. -/
theorem nashInterlacedSeq_def :
    nashInterlacedSeq = Nat.rec 2 (fun k prev ↦
      if k % 2 = 0 then nashGradStep prev else nashSmoothStep prev) := by
  ext k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [] at ih ⊢
    rw [nashInterlacedSeq, ih]

/-- Initial value `x⁰ = 2` of `nashInterlacedSeq`. -/
@[simp, grind =]
theorem nashInterlacedSeq_zero : nashInterlacedSeq 0 = 2 := rfl

/-- Step rule at odd indices: `x^{2k+1} = ρ(x^{2k})`. -/
@[simp]
theorem nashInterlacedSeq_succ_even (k : ℕ) :
    nashInterlacedSeq (2 * k + 1) = nashGradStep (nashInterlacedSeq (2 * k)) := by
  rw [nashInterlacedSeq, ite_eq_left_iff]
  intro h
  omega

/-- Step rule at positive even indices: `x^{2k+2} = σ(x^{2k+1})`. -/
@[simp]
theorem nashInterlacedSeq_succ_odd (k : ℕ) :
    nashInterlacedSeq (2 * k + 2) = nashSmoothStep (nashInterlacedSeq (2 * k + 1)) := by
  rw [nashInterlacedSeq, ite_eq_right_iff]
  intro h
  omega

/-- Even-indexed terms of `nashInterlacedSeq` equal `2`. -/
theorem nashInterlacedSeq_two_mul (k : ℕ) :
    nashInterlacedSeq (2 * k) = 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, nashInterlacedSeq_succ_odd,
      nashInterlacedSeq_succ_even, ih, nashSmoothStep_nashGradStep_two]

/-- Odd-indexed terms of `nashInterlacedSeq` equal `2 + 12 * exp (-4)`. -/
theorem nashInterlacedSeq_two_mul_add_one (k : ℕ) :
    nashInterlacedSeq (2 * k + 1) = 2 + 12 * Real.exp (-4) := by
  rw [nashInterlacedSeq_succ_even, nashInterlacedSeq_two_mul, nashGradStep_two]

/-- Distinctness of the two 2-cycle states `x¹ ≠ x⁰`. -/
theorem nashInterlacedSeq_one_ne_zero :
    nashInterlacedSeq 1 ≠ nashInterlacedSeq 0 := by
  rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, nashInterlacedSeq_two_mul_add_one,
    nashInterlacedSeq_zero]
  have hexp : 0 < Real.exp (-4) := Real.exp_pos _
  linarith

/-- The interlaced sequence `(2, 2 + 12e^{-4}, 2, 2 + 12e^{-4}, ...)` does not converge. -/
theorem not_tendsto_nashInterlacedSeq :
    ¬ ∃ L : ℝ, Tendsto nashInterlacedSeq atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hEven : Tendsto (fun k : ℕ ↦ nashInterlacedSeq (2 * k)) atTop (𝓝 L) :=
    hL.comp (tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun k hk ↦ by omega⟩)
  have hOdd : Tendsto (fun k : ℕ ↦ nashInterlacedSeq (2 * k + 1)) atTop (𝓝 L) :=
    hL.comp (tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun k hk ↦ by omega⟩)
  have hEven' : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 L) :=
    hEven.congr fun k ↦ nashInterlacedSeq_two_mul k
  have hOdd' : Tendsto (fun _ : ℕ ↦ 2 + 12 * Real.exp (-4)) atTop (𝓝 L) :=
    hOdd.congr fun k ↦ nashInterlacedSeq_two_mul_add_one k
  have hL2 : L = 2 := tendsto_nhds_unique hEven' tendsto_const_nhds
  have hL2' : L = 2 + 12 * Real.exp (-4) := tendsto_nhds_unique hOdd' tendsto_const_nhds
  have hexp : 0 < Real.exp (-4) := Real.exp_pos _
  linarith

/-- **Refutation of Nash's MGOPT interlacing convergence claim**:
there exists a `C^1` function `f : ℝ → ℝ` with globally `2`-Lipschitz derivative and unique global
minimum at `0`, a globally convergent contraction `σ : ℝ → ℝ` (`σ^[k](x) → 0` for all `x`), a
globally descending map `ρ : ℝ → ℝ` (`f (ρ x) ≤ f x` for all `x`), and an initial point `x₀ : ℝ`
such that the interlaced sequence `x₀, ρ(x₀), σ(ρ(x₀)), ρ(σ(ρ(x₀))), ...` does not converge. -/
theorem exists_nash_mgopt_counterexample :
    ∃ (f : ℝ → ℝ) (f' : ℝ → ℝ) (σ ρ : ℝ → ℝ) (x₀ : ℝ),
      TauCeti.HasLipschitzGrad 2 f f' ∧
      IsMinOn f Set.univ 0 ∧
      (∀ x ≠ 0, f 0 < f x) ∧
      (∀ x : ℝ, Tendsto (fun k : ℕ ↦ σ^[k] x) atTop (𝓝 0)) ∧
      (∀ x : ℝ, f (ρ x) ≤ f x) ∧
      let seq : ℕ → ℝ := Nat.rec x₀ (fun k prev ↦ if k % 2 = 0 then ρ prev else σ prev)
      ¬ ∃ L : ℝ, Tendsto seq atTop (𝓝 L) := by
  refine ⟨nashObj, nashDeriv, nashSmoothStep, nashGradStep, 2,
    hasLipschitzGrad_two_nashObj, isMinOn_nashObj_zero,
    fun _ hx ↦ nashObj_strictMin_zero hx,
    tendsto_iterate_nashSmoothStep_zero, nashObj_nashGradStep_le, ?_⟩
  rw [← nashInterlacedSeq_def]
  exact not_tendsto_nashInterlacedSeq

end Counterexample

end Papers.arxiv_2302_04077
