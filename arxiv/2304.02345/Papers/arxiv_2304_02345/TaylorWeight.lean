module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lars Becker, "Sharp Fourier extension for functions with localized support on the circle",
arXiv:2304.02345, https://arxiv.org/abs/2304.02345 (DOI: https://doi.org/10.4171/rmi/1532).
Original paper copyright (c) 2023-2024 Lars Becker, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Taylor Expansion of the Fourier Extension Weight Near `c₄`

This module formalizes the Taylor expansion and derivative bounds for the trigonometric weight
`a(c₄ + θ) - 1` in polar coordinates `(s, α)` around the vertex `c₄ = (-π/3, -π/3, 2π/3)`
(equivalently `(0, 0, π)` modulo `ℝ (1, 1, 1)`).

## Main declarations

* `Papers.arxiv_2304_02345.weightC4SubOne`: the trigonometric weight `a(c₄ + θ(s, α)) - 1`, with
  `weightC4SubOne_def`, `weightC4SubOne_zero`, `weightC4SubOne_neg`.
* `Papers.arxiv_2304_02345.trigP`, `Papers.arxiv_2304_02345.trigQ`: the homogeneous
trigonometric
  coefficients `P_{2k}` and smooth quotients `Q_{2k}`, with `trigP_eq_mul_trigQ`, `trigQ_one`,
  `trigQ_two`, `abs_trigQ_two_le`, `trigQ_three`, `abs_trigQ_three_le`, `abs_trigQ_le`,
  `contDiff_trigQ`, `continuous_trigQ`.
* `Papers.arxiv_2304_02345.psiTaylor`: the smooth remainder series `ψ(s, α)`, with
  `hasSum_psiTaylor`, `hasDerivAt_psiTaylor`, `contDiff_psiTaylor`, `contDiff_psiTaylor_s`,
  `continuous_psiTaylor`, `continuous_deriv_psiTaylor`, `weightC4SubOne_eq`, `abs_psiTaylor_le`,
  `abs_deriv_psiTaylor_le`, and the small-`s` estimates `abs_psiTaylor_lt_of_le`,
  `abs_deriv_psiTaylor_le_of_le`, `abs_mul_deriv_div_le`, `two_add_pos`, `inv_two_add_le`.

## Source correspondence

In `main.tex`:
* Lemma `\label{Auxilliary2}` (lines 655–765): `weightC4SubOne`, `trigP`, `trigQ`, `psiTaylor`,
  `trigP_eq_mul_trigQ`, `trigQ_one`, `trigQ_two`, `abs_trigQ_two_le`, `trigQ_three`,
  `abs_trigQ_three_le`, `abs_trigQ_le`, `hasSum_psiTaylor`, `hasDerivAt_psiTaylor`,
  `contDiff_psiTaylor`, `contDiff_psiTaylor_s`, `continuous_psiTaylor`,
  `continuous_deriv_psiTaylor`, `weightC4SubOne_eq`, `abs_psiTaylor_le`, `abs_deriv_psiTaylor_le`.
* Small-`s` estimates for `s ≤ 1/20` (lines 452–460): `abs_psiTaylor_lt_of_le`,
  `abs_deriv_psiTaylor_le_of_le`, `abs_mul_deriv_div_le`, `two_add_pos`, `inv_two_add_le`.

## Formalization Notes

* In `main.tex` (lines 675–676, 681–683, 704, and Table 1), the prefactor `2` and sign `(-1)^k`
  are split inconsistently across `P_{2k}` and `Q_{2k}` (`Q_2 = 1` in line 683 and Table 1, while
  line 704 includes `2^{k+1}(-1)^k` in `p(α)`, yielding `trigQ 1 α = 2` so that
  `trigP 1 α / 2! = 3 sin^2 α - cos^2 α`); line 689 swaps `(sin α, cos α)` to `(cos α, sin α)`.
* Line 718 omits the absolute value in `q(α) ≤ 24 · 2^k`.
* Lines 716–720 deduce `|α ± π/6| < 1/5` from `|√3 sin α ± cos α| < 1/2`, i.e.
  `|sin(α ± π/6)| < 1/4`, although `arcsin(1/4) ≈ 0.2527 > 1/5`; the resulting bound
  `|trigQ k α| ≤ 30 k^2 2^k` remains valid (and holds uniformly via Jordan's inequality and the
  mean value theorem with `3π k 2^k ≤ 30 k^2 2^k`).
* Line 754 writes `31 cos^2(α)` in `Q_6` instead of `31 cos^4(α)` (as in Table 1), which produced
  the intermediate upper bound `5125/312 < 17`; with the true `31 cos^4(α)` term,
  `|trigQ 3 α| ≤ 31/2 < 17`.
-/

@[expose] public section

open Filter Finset Function Metric Set
open scoped ContDiff Topology

namespace Papers.arxiv_2304_02345

/-! ### 1. The Trigonometric Weight Near `c₄` -/

/-- The trigonometric weight `a(c₄ + θ(s, α)) - 1` in polar coordinates `(s, α)`. -/
noncomputable def weightC4SubOne (s α : ℝ) : ℝ :=
  2 + 2 * Real.cos (Real.sqrt 2 * s * Real.cos α) -
    2 * Real.cos (Real.sqrt 2 * s * Real.cos (α + 2 * Real.pi / 3)) -
    2 * Real.cos (Real.sqrt 2 * s * Real.cos (α - 2 * Real.pi / 3))

/-- Unfolding lemma for `weightC4SubOne`. -/
theorem weightC4SubOne_def (s α : ℝ) : weightC4SubOne s α = 2 + 2 * Real.cos (Real.sqrt 2 * s *
    Real.cos α) - 2 * Real.cos (Real.sqrt 2 * s * Real.cos (α + 2 * Real.pi / 3)) -
    2 * Real.cos (Real.sqrt 2 * s * Real.cos (α - 2 * Real.pi / 3)) := rfl

/-- At `s = 0`, the weight `weightC4SubOne 0 α` vanishes identically. -/
@[simp, grind =] theorem weightC4SubOne_zero (α : ℝ) : weightC4SubOne 0 α = 0 := by
  simp [weightC4SubOne]

/-- The weight `weightC4SubOne` is even in the radial parameter `s`. -/
@[simp] theorem weightC4SubOne_neg (s α : ℝ) : weightC4SubOne (-s) α = weightC4SubOne s α := by
  simp only [weightC4SubOne, mul_neg, neg_mul, Real.cos_neg]

/-! ### 2. Polynomial Coefficients `trigP` and `trigQ` -/

/-- The `2k`-th Taylor coefficient polynomial `P_{2k}(sin α, cos α)`. -/
noncomputable def trigP (k : ℕ) (α : ℝ) : ℝ :=
  2 ^ (k + 1) * (-1 : ℝ) ^ k * (Real.cos α ^ (2 * k) - Real.cos (α + 2 * Real.pi / 3) ^ (2 * k) -
    Real.cos (α - 2 * Real.pi / 3) ^ (2 * k))

/-- Unfolding lemma for `trigP`. -/
theorem trigP_def (k : ℕ) (α : ℝ) : trigP k α = 2 ^ (k + 1) * (-1 : ℝ) ^ k * (Real.cos α ^
    (2 * k) - Real.cos (α + 2 * Real.pi / 3) ^ (2 * k) -
    Real.cos (α - 2 * Real.pi / 3) ^ (2 * k)) := rfl

/-- Evaluation of `trigP` at `k = 0`. -/
@[simp, grind =] theorem trigP_zero (α : ℝ) : trigP 0 α = -2 := by simp [trigP]

/-- The function `trigP k` is even. -/
theorem trigP_neg (k : ℕ) (α : ℝ) : trigP k (-α) = trigP k α := by
  simp only [trigP, Real.cos_neg]
  rw [show Real.cos (-α + 2 * Real.pi / 3) = Real.cos (α - 2 * Real.pi / 3) by
      rw [← Real.cos_neg (-α + 2 * Real.pi / 3)]; ring_nf,
    show Real.cos (-α - 2 * Real.pi / 3) = Real.cos (α + 2 * Real.pi / 3) by
      rw [← Real.cos_neg (-α - 2 * Real.pi / 3)]; ring_nf]; ring

/-- The function `trigP k` is `π`-periodic. -/
theorem trigP_add_pi (k : ℕ) (α : ℝ) : trigP k (α + Real.pi) = trigP k α := by
  have hpow (x : ℝ) : (-x) ^ (2 * k) = x ^ (2 * k) := (even_two_mul k).neg_pow x
  simp only [trigP, Real.cos_add_pi]
  rw [show Real.cos (α + Real.pi + 2 * Real.pi / 3) = -Real.cos (α + 2 * Real.pi / 3) by
      rw [show α + Real.pi + 2 * Real.pi / 3 = (α + 2 * Real.pi / 3) + Real.pi by ring,
        Real.cos_add_pi],
    show Real.cos (α + Real.pi - 2 * Real.pi / 3) = -Real.cos (α - 2 * Real.pi / 3) by
      rw [show α + Real.pi - 2 * Real.pi / 3 = (α - 2 * Real.pi / 3) + Real.pi by ring,
        Real.cos_add_pi], hpow, hpow, hpow]

/-- The smooth quotient `Q_{2k}(sin α, cos α)` satisfying
`trigP k α = (3 sin^2 α - cos^2 α) * trigQ k α` for `1 ≤ k`. -/
noncomputable def trigQ (k : ℕ) (α : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * (2 : ℝ) ^ (1 - (k : ℤ)) * ∑ j ∈ Finset.Icc 1 (2 * k - 1),
    (Nat.choose (2 * k) j : ℝ) * (-1 : ℝ) ^ j * (Real.sqrt 3 * Real.sin α - Real.cos α) ^
      (j - 1) * (Real.sqrt 3 * Real.sin α + Real.cos α) ^ (2 * k - 1 - j)

/-- Unfolding lemma for `trigQ`. -/
theorem trigQ_def (k : ℕ) (α : ℝ) :
    trigQ k α = (-1 : ℝ) ^ k * (2 : ℝ) ^ (1 - (k : ℤ)) * ∑ j ∈ Finset.Icc 1 (2 * k - 1),
      (Nat.choose (2 * k) j : ℝ) * (-1 : ℝ) ^ j * (Real.sqrt 3 * Real.sin α - Real.cos α) ^
        (j - 1) * (Real.sqrt 3 * Real.sin α + Real.cos α) ^ (2 * k - 1 - j) := rfl

/-- Evaluation of `trigQ` at `k = 0`. -/
@[simp, grind =] theorem trigQ_zero (α : ℝ) : trigQ 0 α = 0 := by simp [trigQ]

private lemma cos_two_pi_div_three_val : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

private lemma sin_two_pi_div_three_val : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma mul_uv_eq (α : ℝ) : (Real.sqrt 3 * Real.sin α - Real.cos α) *
    (Real.sqrt 3 * Real.sin α + Real.cos α) = 3 * Real.sin α ^ 2 - Real.cos α ^ 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Exact factorization of `trigP k α` by `3 * sin α ^ 2 - cos α ^ 2` for `1 ≤ k`. -/
theorem trigP_eq_mul_trigQ {k : ℕ} (hk : 1 ≤ k) (α : ℝ) :
    trigP k α = (3 * Real.sin α ^ 2 - Real.cos α ^ 2) * trigQ k α := by
  set u := Real.sqrt 3 * Real.sin α - Real.cos α; set v := Real.sqrt 3 * Real.sin α + Real.cos α
  have hcos : Real.cos α = (v - u) / 2 := by dsimp [u, v]; ring
  have hcos1 : Real.cos (α + 2 * Real.pi / 3) = -v / 2 := by
    rw [Real.cos_add, cos_two_pi_div_three_val, sin_two_pi_div_three_val]; dsimp [v]; ring
  have hcos2 : Real.cos (α - 2 * Real.pi / 3) = u / 2 := by
    rw [Real.cos_sub, cos_two_pi_div_three_val, sin_two_pi_div_three_val]; dsimp [u]; ring
  have hev : Even (2 * k) := even_two_mul k
  have hsub : (v - u) ^ (2 * k) - v ^ (2 * k) - u ^ (2 * k) =
      (u * v) * ∑ j ∈ Finset.Icc 1 (2 * k - 1),
        (Nat.choose (2 * k) j : ℝ) * (-1 : ℝ) ^ j * u ^ (j - 1) * v ^ (2 * k - 1 - j) := by
    have hsplit : (v - u) ^ (2 * k) = v ^ (2 * k) + (∑ j ∈ Finset.Icc 1 (2 * k - 1),
        (-u) ^ j * v ^ (2 * k - j) * (Nat.choose (2 * k) j : ℝ)) + u ^ (2 * k) := by
      rw [show v - u = -u + v by ring, add_pow, Finset.range_eq_Ico,
        Finset.sum_Ico_succ_top (Nat.zero_le (2 * k)), Finset.sum_eq_sum_Ico_succ_bot
          (by omega : 1 ≤ 2 * k), show Finset.Ico 1 (2 * k) = Finset.Icc 1 (2 * k - 1) by
          ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        Nat.sub_self, Nat.choose_self, hev.neg_pow]
    rw [hsplit, show v ^ (2 * k) + (∑ j ∈ Finset.Icc 1 (2 * k - 1),
          (-u) ^ j * v ^ (2 * k - j) * (Nat.choose (2 * k) j : ℝ)) + u ^ (2 * k) -
          v ^ (2 * k) - u ^ (2 * k) = ∑ j ∈ Finset.Icc 1 (2 * k - 1),
          (-u) ^ j * v ^ (2 * k - j) * (Nat.choose (2 * k) j : ℝ) by ring, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    rw [neg_pow u j, show u ^ j = u ^ (j - 1) * u by rw [← pow_succ, show j - 1 + 1 = j by omega],
      show v ^ (2 * k - j) = v ^ (2 * k - 1 - j) * v by
        rw [← pow_succ, show 2 * k - 1 - j + 1 = 2 * k - j by omega]]; ring
  rw [trigP_def, hcos, hcos1, hcos2, show ((v - u) / 2) ^ (2 * k) - (-v / 2) ^ (2 * k) -
      (u / 2) ^ (2 * k) = (2 : ℝ)⁻¹ ^ (2 * k) * ((v - u) ^ (2 * k) - v ^ (2 * k) - u ^ (2 * k))
      by simp only [div_eq_mul_inv, mul_pow, hev.neg_pow]; ring, hsub, mul_uv_eq α, trigQ_def,
    ← show (2 : ℝ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ (2 * k) = (2 : ℝ) ^ (1 - (k : ℤ)) by
      rw [inv_pow, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast,
        pow_add, pow_one, two_mul, pow_add]; field_simp,
    show 3 * Real.sin α ^ 2 - ((v - u) / 2) ^ 2 = 3 * Real.sin α ^ 2 - Real.cos α ^ 2 by
      rw [← hcos]]; ring

/-- Closed-form value of `trigQ 1 α`. -/
@[simp, grind =] theorem trigQ_one (α : ℝ) : trigQ 1 α = 2 := by simp [trigQ]

/-- Closed-form polynomial formula for `trigQ 2 α`. -/
theorem trigQ_two (α : ℝ) : trigQ 2 α = -3 * Real.sin α ^ 2 - 7 * Real.cos α ^ 2 := by
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hch : Nat.choose 4 2 = 6 := by decide
  rw [trigQ_def]; norm_num [hIcc, hch]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

/-- Uniform bound `|trigQ 2 α| ≤ 7`. -/
theorem abs_trigQ_two_le (α : ℝ) : |trigQ 2 α| ≤ 7 := by
  rw [trigQ_two, abs_le]; have hsc := Real.sin_sq_add_cos_sq α
  constructor <;> nlinarith [sq_nonneg (Real.sin α), sq_nonneg (Real.cos α)]

/-- Closed-form polynomial formula for `trigQ 3 α`. -/
theorem trigQ_three (α : ℝ) :
    trigQ 3 α = (9 * Real.sin α ^ 4 + 48 * Real.sin α ^ 2 * Real.cos α ^ 2 +
      31 * Real.cos α ^ 4) / 2 := by
  have hIcc : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
  have hc2 : Nat.choose 6 2 = 15 := by decide
  have hc3 : Nat.choose 6 3 = 20 := by decide
  have hc4 : Nat.choose 6 4 = 15 := by decide
  rw [trigQ_def]; norm_num [hIcc, hc2, hc3, hc4]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpow4 : Real.sqrt 3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]; norm_num
  ring_nf; rw [hsq, hpow4]; ring

/-- Uniform bound `|trigQ 3 α| ≤ 17` (in fact `≤ 31 / 2`). -/
theorem abs_trigQ_three_le (α : ℝ) : |trigQ 3 α| ≤ 17 := by
  rw [trigQ_three, abs_of_nonneg (by positivity)]
  have hsc := Real.sin_sq_add_cos_sq α
  have hdiff : 31 * (Real.sin α ^ 2 + Real.cos α ^ 2) ^ 2 -
      (9 * Real.sin α ^ 4 + 48 * Real.sin α ^ 2 * Real.cos α ^ 2 + 31 * Real.cos α ^ 4) =
      22 * Real.sin α ^ 4 + 14 * Real.sin α ^ 2 * Real.cos α ^ 2 := by ring
  rw [hsc, one_pow, mul_one] at hdiff; nlinarith [sq_nonneg (Real.sin α), sq_nonneg (Real.cos α)]

/-- Continuity of `trigQ k`. -/
theorem continuous_trigQ (k : ℕ) : Continuous (trigQ k) := by unfold trigQ; fun_prop

/-- Smoothness (`C^∞`) of `trigQ k`. -/
theorem contDiff_trigQ (k : ℕ) : ContDiff ℝ ∞ (trigQ k) := by unfold trigQ; fun_prop

/-- The quotient `trigQ k` is even. -/
theorem trigQ_neg (k : ℕ) (α : ℝ) : trigQ k (-α) = trigQ k α := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [trigQ_def, trigQ_def]; congr 1
  refine Finset.sum_bij (fun j _ ↦ 2 * k - j)
    (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
    (fun a ha b hb _ ↦ by simp only [Finset.mem_Icc] at ha hb; omega)
    (fun b hb ↦ by simp only [Finset.mem_Icc] at hb; exact ⟨2 * k - b, Finset.mem_Icc.mpr
      ⟨by omega, by omega⟩, by omega⟩) fun j hj ↦ ?_
  simp only [Finset.mem_Icc] at hj
  have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (j - 1) * (-1 : ℝ) ^ (2 * k - 1 - j) =
      (-1 : ℝ) ^ (2 * k - j) := by
    rw [← pow_add, ← pow_add, show j + (j - 1) + (2 * k - 1 - j) =
        (2 * k - j) + 2 * (j - 1) by omega, pow_add, (even_two_mul _).neg_one_pow, mul_one]
  rw [show Real.sqrt 3 * Real.sin (-α) - Real.cos (-α) = -(Real.sqrt 3 * Real.sin α + Real.cos α)
      by simp [Real.sin_neg, Real.cos_neg]; ring,
    show Real.sqrt 3 * Real.sin (-α) + Real.cos (-α) = -(Real.sqrt 3 * Real.sin α - Real.cos α)
      by simp [Real.sin_neg, Real.cos_neg]; ring,
    Nat.choose_symm (by omega), neg_pow (Real.sqrt 3 * Real.sin α + Real.cos α),
    neg_pow (Real.sqrt 3 * Real.sin α - Real.cos α),
    show 2 * k - 1 - (2 * k - j) = j - 1 by omega, show 2 * k - j - 1 = 2 * k - 1 - j by omega]
  calc _ = (Nat.choose (2 * k) j : ℝ) * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (j - 1) *
          (-1 : ℝ) ^ (2 * k - 1 - j)) * (Real.sqrt 3 * Real.sin α - Real.cos α) ^
          (2 * k - 1 - j) * (Real.sqrt 3 * Real.sin α + Real.cos α) ^ (j - 1) := by ring
    _ = _ := by rw [hsign]

/-- The quotient `trigQ k` is `π`-periodic. -/
theorem trigQ_add_pi (k : ℕ) (α : ℝ) : trigQ k (α + Real.pi) = trigQ k α := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [trigQ_def, trigQ_def]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_Icc] at hj
  have hsign : (-1 : ℝ) ^ (j - 1) * (-1 : ℝ) ^ (2 * k - 1 - j) = 1 := by
    rw [← pow_add, show (j - 1) + (2 * k - 1 - j) = 2 * (k - 1) by omega]
    exact (even_two_mul _).neg_one_pow
  rw [show Real.sqrt 3 * Real.sin (α + Real.pi) - Real.cos (α + Real.pi) =
        -(Real.sqrt 3 * Real.sin α - Real.cos α) by simp [Real.sin_add_pi, Real.cos_add_pi]; ring,
    show Real.sqrt 3 * Real.sin (α + Real.pi) + Real.cos (α + Real.pi) =
        -(Real.sqrt 3 * Real.sin α + Real.cos α) by simp [Real.sin_add_pi, Real.cos_add_pi]; ring,
    neg_pow (Real.sqrt 3 * Real.sin α - Real.cos α),
    neg_pow (Real.sqrt 3 * Real.sin α + Real.cos α)]
  calc _ = (Nat.choose (2 * k) j : ℝ) * (-1 : ℝ) ^ j * ((-1 : ℝ) ^ (j - 1) *
          (-1 : ℝ) ^ (2 * k - 1 - j)) * (Real.sqrt 3 * Real.sin α - Real.cos α) ^ (j - 1) *
          (Real.sqrt 3 * Real.sin α + Real.cos α) ^ (2 * k - 1 - j) := by ring
    _ = _ := by rw [hsign, mul_one]

private lemma trigQ_add_int_mul_pi (k : ℕ) (m : ℤ) (α : ℝ) :
    trigQ k (α + (m : ℝ) * Real.pi) = trigQ k α := by
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih => rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, trigQ_add_pi, ih]
  | pred i ih =>
    have h := trigQ_add_pi k (α + (-(i : ℤ) - 1 : ℤ) * Real.pi)
    rw [show α + ((-(i : ℤ) - 1 : ℤ) : ℝ) * Real.pi + Real.pi =
      α + ((-(i : ℤ) : ℤ) : ℝ) * Real.pi by push_cast; ring] at h
    exact h.symm.trans ih

private lemma abs_deriv_trigP_le {k : ℕ} (x : ℝ) : |deriv (trigP k) x| ≤ 12 * (k : ℝ) * 2 ^ k := by
  have hd_cos (c : ℝ) : HasDerivAt (fun t ↦ Real.cos (t + c) ^ (2 * k))
      (-2 * (k : ℝ) * Real.cos (x + c) ^ (2 * k - 1) * Real.sin (x + c)) x :=
    (((hasDerivAt_id x).add_const c).cos.pow (2 * k)).congr_deriv (by
      simp only [id_eq]; push_cast; ring)
  have hd1 := hd_cos 0; have hd2 := hd_cos (2 * Real.pi / 3)
  have hd3 := hd_cos (-(2 * Real.pi / 3))
  simp only [add_zero, ← sub_eq_add_neg] at hd1 hd2 hd3
  have hd : HasDerivAt (trigP k) (2 ^ (k + 1) * (-1 : ℝ) ^ k * ((-2 * (k : ℝ) * Real.cos x ^
      (2 * k - 1) * Real.sin x) - (-2 * (k : ℝ) * Real.cos (x + 2 * Real.pi / 3) ^ (2 * k - 1) *
      Real.sin (x + 2 * Real.pi / 3)) - (-2 * (k : ℝ) * Real.cos (x - 2 * Real.pi / 3) ^
      (2 * k - 1) * Real.sin (x - 2 * Real.pi / 3)))) x := by
    unfold trigP; exact ((hd1.sub hd2).sub hd3).const_mul _
  rw [hd.deriv, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (k + 1)),
    abs_pow, abs_neg, abs_one, one_pow, mul_one]
  have hterm (u : ℝ) : |-2 * (k : ℝ) * Real.cos u ^ (2 * k - 1) * Real.sin u| ≤ 2 * (k : ℝ) := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg (Nat.cast_nonneg k), abs_pow]
    calc 2 * (k : ℝ) * |Real.cos u| ^ (2 * k - 1) * |Real.sin u| ≤ 2 * (k : ℝ) * 1 * 1 := by
          gcongr; exacts [pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one u), Real.abs_sin_le_one u]
      _ = 2 * (k : ℝ) := by ring
  have h1 := abs_sub (-2 * (k : ℝ) * Real.cos x ^ (2 * k - 1) * Real.sin x - -2 * (k : ℝ) *
    Real.cos (x + 2 * Real.pi / 3) ^ (2 * k - 1) * Real.sin (x + 2 * Real.pi / 3)) (-2 * (k : ℝ) *
    Real.cos (x - 2 * Real.pi / 3) ^ (2 * k - 1) * Real.sin (x - 2 * Real.pi / 3))
  have h2 := abs_sub (-2 * (k : ℝ) * Real.cos x ^ (2 * k - 1) * Real.sin x) (-2 * (k : ℝ) *
    Real.cos (x + 2 * Real.pi / 3) ^ (2 * k - 1) * Real.sin (x + 2 * Real.pi / 3))
  have hsum : |-2 * (k : ℝ) * Real.cos x ^ (2 * k - 1) * Real.sin x - -2 * (k : ℝ) *
      Real.cos (x + 2 * Real.pi / 3) ^ (2 * k - 1) * Real.sin (x + 2 * Real.pi / 3) -
      -2 * (k : ℝ) * Real.cos (x - 2 * Real.pi / 3) ^ (2 * k - 1) *
      Real.sin (x - 2 * Real.pi / 3)| ≤ 6 * (k : ℝ) := by
    linarith [hterm x, hterm (x + 2 * Real.pi / 3), hterm (x - 2 * Real.pi / 3)]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by rw [pow_succ]; ring)

private lemma abs_trigQ_le_on_Icc_ne {k : ℕ} (hk : 1 ≤ k) {γ : ℝ} (h0 : 0 ≤ γ)
    (hpi : γ ≤ Real.pi / 2) (hne : γ ≠ Real.pi / 6) : |trigQ k γ| ≤ 30 * (k : ℝ) ^ 2 * 2 ^ k := by
  have hu : 4 / Real.pi * |γ - Real.pi / 6| ≤ |Real.sqrt 3 * Real.sin γ - Real.cos γ| := by
    rw [show Real.sqrt 3 * Real.sin γ - Real.cos γ = 2 * Real.sin (γ - Real.pi / 6) by
      rw [Real.sin_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring, abs_mul, abs_two]
    have habs : |γ - Real.pi / 6| ≤ Real.pi / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hj := mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin habs) (by norm_num : (0 : ℝ) ≤ 2)
    linarith [show 2 * (2 / Real.pi * |γ - Real.pi / 6|) = 4 / Real.pi * |γ - Real.pi / 6| by ring]
  have hv : 1 ≤ |Real.sqrt 3 * Real.sin γ + Real.cos γ| := by
    rw [show Real.sqrt 3 * Real.sin γ + Real.cos γ = 2 * Real.sin (γ + Real.pi / 6) by
      rw [Real.sin_add, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring]
    have hsin : 1 / 2 ≤ Real.sin (γ + Real.pi / 6) := by
      rcases le_or_gt (γ + Real.pi / 6) (Real.pi / 2) with h | h
      · rw [← Real.sin_pi_div_six]
        exact Real.monotoneOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], h⟩ (by linarith)
      · rw [← Real.sin_pi_sub]
        have hle : Real.pi / 3 ≤ Real.pi - (γ + Real.pi / 6) := by linarith
        have h3 := Real.monotoneOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith⟩ hle
        rw [Real.sin_pi_div_three] at h3
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    rw [abs_of_nonneg (by linarith)]; linarith
  have hmvt : |trigP k γ| ≤ 12 * (k : ℝ) * 2 ^ k * |γ - Real.pi / 6| := by
    have hp_pi : trigP k (Real.pi / 6) = 0 := by
      rw [trigP_def, show Real.cos (Real.pi / 6 + 2 * Real.pi / 3) = -Real.cos (Real.pi / 6) by
          rw [show Real.pi / 6 + 2 * Real.pi / 3 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub],
        show Real.cos (Real.pi / 6 - 2 * Real.pi / 3) = 0 by
          rw [show Real.pi / 6 - 2 * Real.pi / 3 = -(Real.pi / 2) by ring, Real.cos_neg,
            Real.cos_pi_div_two], (even_two_mul k).neg_pow, zero_pow (by omega)]; ring
    have hp_diff : Differentiable ℝ (trigP k) := by unfold trigP; fun_prop
    simpa [hp_pi, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ hp_diff x) (fun x _ ↦ by simpa [Real.norm_eq_abs] using abs_deriv_trigP_le x)
      convex_univ (mem_univ (Real.pi / 6)) (mem_univ γ)
  have hfac : |trigP k γ| = |Real.sqrt 3 * Real.sin γ - Real.cos γ| *
      |Real.sqrt 3 * Real.sin γ + Real.cos γ| * |trigQ k γ| := by
    rw [trigP_eq_mul_trigQ hk, ← mul_uv_eq γ, abs_mul, abs_mul]
  have h4pi : 4 / Real.pi * |trigQ k γ| ≤ 12 * (k : ℝ) * 2 ^ k := by
    have hmul : |γ - Real.pi / 6| * (4 / Real.pi * |trigQ k γ|) ≤
        |γ - Real.pi / 6| * (12 * (k : ℝ) * 2 ^ k) := by
      have h1 : 4 / Real.pi * |γ - Real.pi / 6| ≤
          |Real.sqrt 3 * Real.sin γ - Real.cos γ| * |Real.sqrt 3 * Real.sin γ + Real.cos γ| := by
        nlinarith [abs_nonneg (Real.sqrt 3 * Real.sin γ - Real.cos γ)]
      nlinarith [hfac, hmvt, abs_nonneg (trigQ k γ)]
    exact le_of_mul_le_mul_left hmul (abs_pos.mpr (sub_ne_zero.mpr hne))
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have h3pi : |trigQ k γ| ≤ 3 * Real.pi * (k : ℝ) * 2 ^ k := by
    have h := mul_le_mul_of_nonneg_left h4pi (show 0 ≤ Real.pi / 4 by positivity)
    rw [show Real.pi / 4 * (4 / Real.pi * |trigQ k γ|) = |trigQ k γ| by field_simp,
      show Real.pi / 4 * (12 * (k : ℝ) * 2 ^ k) = 3 * Real.pi * (k : ℝ) * 2 ^ k by ring] at h
    exact h
  have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by have : (1 : ℝ) ≤ k := mod_cast hk; nlinarith
  calc |trigQ k γ| ≤ 3 * Real.pi * (k : ℝ) * 2 ^ k := h3pi
    _ ≤ 3 * 4 * (k : ℝ) ^ 2 * 2 ^ k := by gcongr; exact Real.pi_lt_four.le
    _ ≤ 30 * (k : ℝ) ^ 2 * 2 ^ k := by
        nlinarith [mul_nonneg (sq_nonneg (k : ℝ)) (by positivity : 0 ≤ (2 : ℝ) ^ k)]

/-- Uniform growth bound `|trigQ k α| ≤ 30 k^2 2^k` for all `1 ≤ k` and `α : ℝ`. -/
theorem abs_trigQ_le {k : ℕ} (hk : 1 ≤ k) (α : ℝ) : |trigQ k α| ≤ 30 * (k : ℝ) ^ 2 * 2 ^ k := by
  let m : ℤ := round (α / Real.pi); let β : ℝ := α + (-m : ℤ) * Real.pi; let γ : ℝ := |β|
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hβ_bound : γ ≤ Real.pi / 2 := by
    have hr : |α / Real.pi - (m : ℝ)| ≤ 1 / 2 := abs_sub_round (α / Real.pi)
    rw [show γ = |(α / Real.pi - (m : ℝ)) * Real.pi| by
        dsimp [β, γ]; congr 1; push_cast; field_simp; ring, abs_mul, abs_of_pos hpi0]; nlinarith
  have hqγ : trigQ k γ = trigQ k α := by
    have h1 : trigQ k β = trigQ k α := trigQ_add_int_mul_pi k (-m) α
    rcases le_total 0 β with hβ | hβ
    · simpa [γ, abs_of_nonneg hβ] using h1
    · simpa [γ, abs_of_nonpos hβ, trigQ_neg] using h1
  rw [← hqγ]
  rcases eq_or_ne γ (Real.pi / 6) with hγ | hne
  · rw [hγ]
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 10)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine le_of_tendsto ((continuous_trigQ k).abs.continuousAt.tendsto.comp
        (by simpa using tendsto_const_nhds.add h0 :
          Tendsto (fun n : ℕ ↦ Real.pi / 6 + 1 / ((n : ℝ) + 10)) atTop (nhds (Real.pi / 6))))
      (Eventually.of_forall fun n ↦ ?_)
    have h10 : 1 / ((n : ℝ) + 10) ≤ 1 / 10 := by gcongr; linarith
    have hpos : 0 < 1 / ((n : ℝ) + 10) := by positivity
    exact abs_trigQ_le_on_Icc_ne hk (by positivity) (by linarith [Real.pi_gt_three]) (by linarith)
  · exact abs_trigQ_le_on_Icc_ne hk (abs_nonneg β) hβ_bound hne

/-! ### 3. The Smooth Function `psiTaylor` and Its Estimates -/

/-- The smooth remainder series `ψ(s, α)` in the Taylor expansion of `weightC4SubOne`. -/
noncomputable def psiTaylor (s α : ℝ) : ℝ :=
  ∑' k : ℕ, s ^ (2 * k + 2) / ((2 * k + 4).factorial : ℝ) * trigQ (k + 2) α

/-- Unfolding lemma for `psiTaylor`. -/
theorem psiTaylor_def (s α : ℝ) : psiTaylor s α =
    ∑' k : ℕ, s ^ (2 * k + 2) / ((2 * k + 4).factorial : ℝ) * trigQ (k + 2) α := rfl

/-- At `s = 0`, `psiTaylor 0 α = 0`. -/
@[simp, grind =] theorem psiTaylor_zero (α : ℝ) : psiTaylor 0 α = 0 := by simp [psiTaylor]

/-- The series defining `psiTaylor` is even in `s`. -/
@[simp] theorem psiTaylor_neg (s α : ℝ) : psiTaylor (-s) α = psiTaylor s α := by
  refine tsum_congr fun k ↦ ?_
  have hev : Even (2 * k + 2) := ⟨k + 1, by ring⟩
  rw [hev.neg_pow]

private lemma summable_exp_bound (R : ℝ) (hR : 0 ≤ R) (d : ℕ) :
    Summable fun k : ℕ ↦ (R ^ k * ((2 * k + 4 : ℕ) : ℝ) ^ d) / ((2 * k + 4).factorial : ℝ) := by
  have hle (k : ℕ) : (R ^ k * ((2 * k + 4 : ℕ) : ℝ) ^ d) / ((2 * k + 4).factorial : ℝ) ≤
      ((R + 1) * (2 : ℝ) ^ (2 * d)) ^ (k + 2) / ((k + 2).factorial : ℝ) := by
    have hpow_real : ((2 * k + 4 : ℕ) : ℝ) ^ d ≤ ((2 : ℝ) ^ (2 * d)) ^ (k + 2) := by
      have h1 : ((2 * k + 4 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * k + 4) := mod_cast Nat.lt_two_pow_self.le
      calc ((2 * k + 4 : ℕ) : ℝ) ^ d ≤ ((2 : ℝ) ^ (2 * k + 4)) ^ d := by gcongr
        _ = ((2 : ℝ) ^ (2 * d)) ^ (k + 2) := by
          rw [← pow_mul, ← pow_mul, show (2 * k + 4) * d = 2 * d * (k + 2) by ring]
    have hfac : ((k + 2).factorial : ℝ) ≤ ((2 * k + 4).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hRpow : R ^ k ≤ (R + 1) ^ (k + 2) :=
      (pow_le_pow_left₀ hR (by linarith) k).trans (pow_le_pow_right₀ (by linarith) (by omega))
    rw [mul_pow]; gcongr
  exact .of_nonneg_of_le (fun k ↦ by positivity) hle ((Real.summable_pow_div_factorial
    ((R + 1) * (2 : ℝ) ^ (2 * d))).comp_injective (add_left_injective 2))

private lemma summable_trigQ_bound_aux (R : ℝ) (hR : 0 ≤ R) (d : ℕ) :
    Summable fun k : ℕ ↦ (R ^ k * ((2 * k + 4 : ℕ) : ℝ) ^ d) / ((2 * k + 4).factorial : ℝ) *
      (30 * ((k + 2 : ℕ) : ℝ) ^ 2 * 2 ^ (k + 2)) := by
  have hle (k : ℕ) : (R ^ k * ((2 * k + 4 : ℕ) : ℝ) ^ d) / ((2 * k + 4).factorial : ℝ) *
      (30 * ((k + 2 : ℕ) : ℝ) ^ 2 * 2 ^ (k + 2)) ≤ 120 *
      (((2 * R) ^ k * ((2 * k + 4 : ℕ) : ℝ) ^ (d + 2)) / ((2 * k + 4).factorial : ℝ)) := by
    have hk2 : ((k + 2 : ℕ) : ℝ) ≤ ((2 * k + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ _)
    rw [show (2 : ℝ) ^ (k + 2) = 4 * 2 ^ k by rw [pow_add]; ring, pow_add, mul_pow]
    calc (R ^ k * ((2 * k + 4 : ℕ) : ℝ) ^ d) / ((2 * k + 4).factorial : ℝ) *
          (30 * ((k + 2 : ℕ) : ℝ) ^ 2 * (4 * 2 ^ k))
        ≤ (R ^ k * ((2 * k + 4 : ℕ) : ℝ) ^ d) / ((2 * k + 4).factorial : ℝ) *
            (30 * ((2 * k + 4 : ℕ) : ℝ) ^ 2 * (4 * 2 ^ k)) := by gcongr
      _ = 120 * ((2 ^ k * R ^ k * (((2 * k + 4 : ℕ) : ℝ) ^ d * ((2 * k + 4 : ℕ) : ℝ) ^ 2)) /
            ((2 * k + 4).factorial : ℝ)) := by ring
  exact .of_nonneg_of_le (fun k ↦ by positivity) hle
    ((summable_exp_bound (2 * R) (by positivity) (d + 2)).mul_left 120)

private lemma summable_psiTaylor_terms (s α : ℝ) :
    Summable fun k : ℕ ↦ s ^ (2 * k + 2) / ((2 * k + 4).factorial : ℝ) * trigQ (k + 2) α := by
  have hbd : Summable fun k : ℕ ↦ |s| ^ (2 * k + 2) / ((2 * k + 4).factorial : ℝ) *
      (30 * ((k + 2 : ℕ) : ℝ) ^ 2 * 2 ^ (k + 2)) := by
    refine ((summable_trigQ_bound_aux (|s| ^ 2) (sq_nonneg _) 0).mul_left (|s| ^ 2)).congr
      fun k ↦ ?_
    rw [pow_zero, mul_one, ← pow_mul, show 2 * k + 2 = 2 + 2 * k by omega, pow_add]; ring
  refine .of_norm_bounded hbd fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < ((2 * k + 4).factorial : ℝ))]
  exact mul_le_mul_of_nonneg_left (abs_trigQ_le (by omega) α) (by positivity)

/-- The series defining `psiTaylor s α` converges unconditionally to `psiTaylor s α`. -/
theorem hasSum_psiTaylor (s α : ℝ) : HasSum (fun k ↦ s ^ (2 * k + 2) /
    ((2 * k + 4).factorial : ℝ) * trigQ (k + 2) α) (psiTaylor s α) :=
  (summable_psiTaylor_terms s α).hasSum

private lemma summable_deriv_psiTaylor_bound (R : ℝ) (hR : 0 ≤ R) :
    Summable fun k : ℕ ↦ (2 * k + 2 : ℝ) * R ^ (2 * k + 1) / ((2 * k + 4).factorial : ℝ) *
      (30 * ((k + 2 : ℕ) : ℝ) ^ 2 * 2 ^ (k + 2)) := by
  have hle (k : ℕ) : (2 * k + 2 : ℝ) * R ^ (2 * k + 1) / ((2 * k + 4).factorial : ℝ) *
      (30 * ((k + 2 : ℕ) : ℝ) ^ 2 * 2 ^ (k + 2)) ≤ R * (((R ^ 2) ^ k *
      ((2 * k + 4 : ℕ) : ℝ) ^ 1) / ((2 * k + 4).factorial : ℝ) *
      (30 * ((k + 2 : ℕ) : ℝ) ^ 2 * 2 ^ (k + 2))) := by
    have hk1 : (2 * k + 2 : ℝ) ≤ ((2 * k + 4 : ℕ) : ℝ) :=
      by exact_mod_cast (by omega : 2 * k + 2 ≤ 2 * k + 4)
    rw [pow_one, ← pow_mul, show R * ((R ^ (2 * k) * ((2 * k + 4 : ℕ) : ℝ)) /
        ((2 * k + 4).factorial : ℝ) * (30 * ((k + 2 : ℕ) : ℝ) ^ 2 * 2 ^ (k + 2))) =
      ((2 * k + 4 : ℕ) : ℝ) * R ^ (2 * k + 1) / ((2 * k + 4).factorial : ℝ) *
      (30 * ((k + 2 : ℕ) : ℝ) ^ 2 * 2 ^ (k + 2)) by rw [pow_add R (2 * k) 1, pow_one]; ring]
    gcongr
  exact .of_nonneg_of_le (fun k ↦ by positivity) hle
    ((summable_trigQ_bound_aux (R ^ 2) (sq_nonneg R) 1).mul_left R)

/-- Termwise radial differentiation of `psiTaylor s α`. -/
theorem hasDerivAt_psiTaylor (s α : ℝ) :
    HasDerivAt (fun t ↦ psiTaylor t α) (∑' k : ℕ, (2 * k + 2 : ℝ) * s ^ (2 * k + 1) /
      ((2 * k + 4).factorial : ℝ) * trigQ (k + 2) α) s := by
  let R : ℝ := |s| + 1
  let g : ℕ → ℝ → ℝ := fun k t ↦ t ^ (2 * k + 2) / ((2 * k + 4).factorial : ℝ) * trigQ (k + 2) α
  let g' : ℕ → ℝ → ℝ := fun k t ↦
    (2 * k + 2 : ℝ) * t ^ (2 * k + 1) / ((2 * k + 4).factorial : ℝ) * trigQ (k + 2) α
  have hg (k : ℕ) (y : ℝ) (_ : y ∈ ball (0 : ℝ) R) : HasDerivAt (g k) (g' k y) y := by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (2 * k + 2)) ((2 * k + 2 : ℝ) * y ^ (2 * k + 1)) y := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using (hasDerivAt_pow (2 * k + 2) y)
    simpa [g, g', div_mul_eq_mul_div, mul_assoc] using
      (hpow.div_const ((2 * k + 4).factorial : ℝ)).mul_const (trigQ (k + 2) α)
  have hg' (k : ℕ) (y : ℝ) (hy : y ∈ ball (0 : ℝ) R) :
      ‖g' k y‖ ≤ (2 * k + 2 : ℝ) * R ^ (2 * k + 1) / ((2 * k + 4).factorial : ℝ) *
        (30 * ((k + 2 : ℕ) : ℝ) ^ 2 * 2 ^ (k + 2)) := by
    have hyR : |y| ≤ R := by simpa [Real.dist_eq] using (mem_ball.mp hy).le
    rw [Real.norm_eq_abs]; simp only [g']
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (2 * k + 2 : ℝ)),
      abs_of_pos (by positivity : (0 : ℝ) < ((2 * k + 4).factorial : ℝ))]
    gcongr; exact abs_trigQ_le (by omega) α
  exact hasDerivAt_tsum_of_isPreconnected (summable_deriv_psiTaylor_bound R (by positivity))
    isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected hg hg' (mem_ball_self (by positivity))
    (by simp [g]) (by simp [R])

private lemma norm_iteratedDeriv_pow_le {f : ℝ → ℝ} {C : ℝ} {m : ℕ}
    (hf : ContDiff ℝ ∞ f) (hC : 0 ≤ C) (hb : ∀ d ≤ m, ∀ x, ‖iteratedDeriv d f x‖ ≤ C) :
    ∀ (r d : ℕ), d ≤ m → ∀ x, ‖iteratedDeriv d (fun y ↦ f y ^ r) x‖ ≤ C ^ r * (r : ℝ) ^ d := by
  intro r; induction r with
  | zero => intro d _ x; rcases d with _ | d <;> simp [iteratedDeriv_const]
  | succ r ih =>
    intro d hd x
    rw [show (fun y ↦ f y ^ (r + 1)) = f * (fun y ↦ f y ^ r) by ext y; simp [pow_succ'],
      iteratedDeriv_mul (hf.contDiffAt.of_le (mod_cast le_top))
        ((hf.pow r).contDiffAt.of_le (mod_cast le_top))]
    calc ‖∑ i ∈ Finset.range (d + 1), _‖
        ≤ ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * ‖iteratedDeriv i f x‖ *
            ‖iteratedDeriv (d - i) (fun y ↦ f y ^ r) x‖ := (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun i _ ↦ by
            rw [norm_mul, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)])
      _ ≤ ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * C * (C ^ r * (r : ℝ) ^ (d - i)) :=
          Finset.sum_le_sum fun i hi ↦ by
            have hid := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have := hb i (hid.trans hd) x; have := ih (d - i) ((Nat.sub_le d i).trans hd) x; gcongr
      _ = C ^ (r + 1) * ∑ i ∈ Finset.range (d + 1), 1 ^ i * (r : ℝ) ^ (d - i) *
            (d.choose i : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [pow_succ']; ring
      _ = C ^ (r + 1) * ((r + 1 : ℕ) : ℝ) ^ d := by
          rw [← add_pow (1 : ℝ) (r : ℝ) d, Nat.cast_add, Nat.cast_one, add_comm 1 (r : ℝ)]

private lemma norm_iteratedDeriv_linear_trig_le (a b : ℝ) (ha : |a| + |b| ≤ 3) :
    ∀ d α, ‖iteratedDeriv d (fun t ↦ a * Real.sin t + b * Real.cos t) α‖ ≤ 3 := by
  intro d α
  rw [show (fun t ↦ a * Real.sin t + b * Real.cos t) = (fun t ↦ a * Real.sin t) +
      (fun t ↦ b * Real.cos t) by rfl, iteratedDeriv_add ((contDiff_const.mul
      Real.contDiff_sin).contDiffAt.of_le (mod_cast le_top)) ((contDiff_const.mul
      Real.contDiff_cos).contDiffAt.of_le (mod_cast le_top)), iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field]
  calc ‖a * iteratedDeriv d Real.sin α + b * iteratedDeriv d Real.cos α‖
      ≤ |a| * |iteratedDeriv d Real.sin α| + |b| * |iteratedDeriv d Real.cos α| := by
        simpa [Real.norm_eq_abs, abs_mul] using
          norm_add_le (a * iteratedDeriv d Real.sin α) (b * iteratedDeriv d Real.cos α)
    _ ≤ |a| * 1 + |b| * 1 := by
        gcongr
        · exact Real.abs_iteratedDeriv_sin_le_one d α
        · exact Real.abs_iteratedDeriv_cos_le_one d α
    _ ≤ 3 := by linarith

private lemma norm_iteratedDeriv_trigQ_le (n d : ℕ) (hn : 1 ≤ n) (α : ℝ) :
    ‖iteratedDeriv d (trigQ n) α‖ ≤ 2 ^ (n + 1) * (3 : ℝ) ^ (2 * n - 2) *
      ((2 * n - 2 : ℕ) : ℝ) ^ d := by
  let u : ℝ → ℝ := fun t ↦ Real.sqrt 3 * Real.sin t + (-1) * Real.cos t
  let v : ℝ → ℝ := fun t ↦ Real.sqrt 3 * Real.sin t + 1 * Real.cos t
  have h3_le : |Real.sqrt 3| + 1 ≤ 3 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg 3)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hu_cd : ContDiff ℝ ∞ u := by unfold u; fun_prop
  have hv_cd : ContDiff ℝ ∞ v := by unfold v; fun_prop
  have hu_bd : ∀ j ≤ d, ∀ t, ‖iteratedDeriv j u t‖ ≤ 3 := fun j _ t ↦
    norm_iteratedDeriv_linear_trig_le (Real.sqrt 3) (-1) (by simpa using h3_le) j t
  have hv_bd : ∀ j ≤ d, ∀ t, ‖iteratedDeriv j v t‖ ≤ 3 := fun j _ t ↦
    norm_iteratedDeriv_linear_trig_le (Real.sqrt 3) 1 (by simpa using h3_le) j t
  have hterm (j : ℕ) (hj : j ∈ Finset.Icc 1 (2 * n - 1)) :
      ‖iteratedDeriv d (fun t ↦ u t ^ (j - 1) * v t ^ (2 * n - 1 - j)) α‖ ≤
        (3 : ℝ) ^ (2 * n - 2) * ((2 * n - 2 : ℕ) : ℝ) ^ d := by
    simp only [Finset.mem_Icc] at hj
    rw [show (fun t ↦ u t ^ (j - 1) * v t ^ (2 * n - 1 - j)) = (fun t ↦ u t ^ (j - 1)) *
        (fun t ↦ v t ^ (2 * n - 1 - j)) by rfl,
      iteratedDeriv_mul ((hu_cd.pow _).contDiffAt.of_le (mod_cast le_top))
        ((hv_cd.pow _).contDiffAt.of_le (mod_cast le_top))]
    calc ‖∑ i ∈ Finset.range (d + 1), _‖
        ≤ ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * ‖iteratedDeriv i (fun t ↦ u t ^ (j - 1))
            α‖ * ‖iteratedDeriv (d - i) (fun t ↦ v t ^ (2 * n - 1 - j)) α‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
            rw [norm_mul, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)])
      _ ≤ ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * ((3 : ℝ) ^ (j - 1) *
            ((j - 1 : ℕ) : ℝ) ^ i) * ((3 : ℝ) ^ (2 * n - 1 - j) *
              ((2 * n - 1 - j : ℕ) : ℝ) ^ (d - i)) := Finset.sum_le_sum fun i hi ↦ by
          have hid := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have := norm_iteratedDeriv_pow_le hu_cd (by norm_num) hu_bd (j - 1) i hid α
          have := norm_iteratedDeriv_pow_le hv_cd (by norm_num) hv_bd (2 * n - 1 - j) (d - i)
            (Nat.sub_le d i) α; gcongr
      _ = (3 : ℝ) ^ (2 * n - 2) * ∑ i ∈ Finset.range (d + 1), ((j - 1 : ℕ) : ℝ) ^ i *
            ((2 * n - 1 - j : ℕ) : ℝ) ^ (d - i) * (d.choose i : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← show (3 : ℝ) ^ (j - 1) * (3 : ℝ) ^ (2 * n - 1 - j) = (3 : ℝ) ^ (2 * n - 2) by
            rw [← pow_add, show (j - 1) + (2 * n - 1 - j) = 2 * n - 2 by omega]]; ring
      _ = (3 : ℝ) ^ (2 * n - 2) * ((2 * n - 2 : ℕ) : ℝ) ^ d := by
          rw [← add_pow (((j - 1 : ℕ) : ℝ)) (((2 * n - 1 - j : ℕ) : ℝ)) d,
            show ((j - 1 : ℕ) : ℝ) + ((2 * n - 1 - j : ℕ) : ℝ) = ((2 * n - 2 : ℕ) : ℝ) by
              exact_mod_cast (by omega : (j - 1) + (2 * n - 1 - j) = 2 * n - 2)]
  have hterm_cd (j : ℕ) : ContDiff ℝ ∞ (fun t ↦ ((Nat.choose (2 * n) j : ℝ) * (-1 : ℝ) ^ j) *
      (u t ^ (j - 1) * v t ^ (2 * n - 1 - j))) :=
    contDiff_const.mul ((hu_cd.pow _).mul (hv_cd.pow _))
  rw [show trigQ n = fun t ↦ ((-1 : ℝ) ^ n * (2 : ℝ) ^ (1 - (n : ℤ))) *
      ∑ j ∈ Finset.Icc 1 (2 * n - 1), ((Nat.choose (2 * n) j : ℝ) * (-1 : ℝ) ^ j) *
        (u t ^ (j - 1) * v t ^ (2 * n - 1 - j)) by
      ext t; rw [trigQ_def]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [u, v]; ring,
    iteratedDeriv_const_mul_field, iteratedDeriv_fun_sum (fun j _ ↦ (hterm_cd j).contDiffAt.of_le
      (mod_cast le_top)), norm_mul, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (1 - (n : ℤ)))]
  have hsum_le : ‖∑ j ∈ Finset.Icc 1 (2 * n - 1), iteratedDeriv d (fun t ↦ ((Nat.choose (2 * n) j :
        ℝ) * (-1 : ℝ) ^ j) * (u t ^ (j - 1) * v t ^ (2 * n - 1 - j))) α‖ ≤
      (2 : ℝ) ^ (2 * n) * ((3 : ℝ) ^ (2 * n - 2) * ((2 * n - 2 : ℕ) : ℝ) ^ d) := by
    calc ‖∑ j ∈ Finset.Icc 1 (2 * n - 1), _‖
        ≤ ∑ j ∈ Finset.Icc 1 (2 * n - 1), (Nat.choose (2 * n) j : ℝ) *
            ‖iteratedDeriv d (fun t ↦ u t ^ (j - 1) * v t ^ (2 * n - 1 - j)) α‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            rw [iteratedDeriv_const_mul_field, norm_mul, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_neg, abs_one, one_pow, mul_one])
      _ ≤ (∑ j ∈ Finset.Icc 1 (2 * n - 1), (Nat.choose (2 * n) j : ℝ)) *
            ((3 : ℝ) ^ (2 * n - 2) * ((2 * n - 2 : ℕ) : ℝ) ^ d) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j hj ↦ by gcongr; exact hterm j hj
      _ ≤ (2 : ℝ) ^ (2 * n) * ((3 : ℝ) ^ (2 * n - 2) * ((2 * n - 2 : ℕ) : ℝ) ^ d) := by
          have hsub : ∑ j ∈ Finset.Icc 1 (2 * n - 1), (Nat.choose (2 * n) j : ℝ) ≤
              ∑ j ∈ Finset.range (2 * n + 1), (Nat.choose (2 * n) j : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_range.mpr
              (by simp only [Finset.mem_Icc] at hj; omega)) fun _ _ _ ↦ Nat.cast_nonneg _
          gcongr; exact hsub.trans (by exact_mod_cast (Nat.sum_range_choose (2 * n)).le)
  have htwo_eq : (2 : ℝ) ^ (1 - (n : ℤ)) * (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ (n + 1) := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast,
      div_mul_eq_mul_div, ← pow_succ', show 2 * n + 1 = n + (n + 1) by omega, pow_add]; field_simp
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
    (by rw [← mul_assoc, htwo_eq]; ring)

private lemma norm_iteratedFDeriv_comp_clm_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (L : ℝ × ℝ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (i : ℕ) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ i (f ∘ L) p‖ ≤ ‖iteratedDeriv i f (L p)‖ := by
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right L hf p (mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
    mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg L) hL) (abs_nonneg _)

private lemma contDiff_psiTaylor_cut (χ : ℝ → ℝ) (hχ_cd : ContDiff ℝ ∞ χ) (m : ℕ) (C : ℝ)
    (hC1 : 1 ≤ C) (hC_bd : ∀ d ≤ m, ∀ s, ‖iteratedDeriv d χ s‖ ≤ C) : ContDiff ℝ m (fun p :
      ℝ × ℝ ↦ ∑' k : ℕ, ((2 * k + 4).factorial : ℝ)⁻¹ * (χ p.1) ^ (2 * k + 2) *
      trigQ (k + 2) p.2) := by
  let L₁ := ContinuousLinearMap.fst ℝ ℝ ℝ; let L₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let f₁ : ℕ → ℝ → ℝ := fun k s ↦ ((2 * k + 4).factorial : ℝ)⁻¹ * χ s ^ (2 * k + 2)
  have hf₁_cd (k : ℕ) : ContDiff ℝ ∞ (f₁ k) := contDiff_const.mul (hχ_cd.pow (2 * k + 2))
  let R : ℝ := 2 * 3 ^ 2 * C ^ 2 + 1
  let v : ℕ → ℕ → ℝ := fun d k ↦ (2 ^ 3 * 3 ^ 2 * C ^ 2 * 2 ^ d) *
    (R ^ k * ((2 * k + 4 : ℕ) : ℝ) ^ d) / ((2 * k + 4).factorial : ℝ)
  have hv_sum (d : ℕ) (_ : (d : ℕ∞) ≤ m) : Summable (v d) := by
    simpa [v, mul_div_assoc] using
      (summable_exp_bound R (by positivity) d).mul_left (2 ^ 3 * 3 ^ 2 * C ^ 2 * 2 ^ d)
  refine contDiff_tsum (fun k ↦ (((hf₁_cd k).comp L₁.contDiff).mul
      ((contDiff_trigQ (k + 2)).comp L₂.contDiff)).of_le (mod_cast le_top)) hv_sum fun d k p hd ↦ ?_
  have hdm : d ≤ m := Nat.cast_le.mp hd
  refine (norm_iteratedFDeriv_mul_le ((hf₁_cd k).comp L₁.contDiff)
    ((contDiff_trigQ (k + 2)).comp L₂.contDiff) p (mod_cast le_top)).trans ?_
  have hpow_bd (i : ℕ) (hi : i ≤ d) : ‖iteratedFDeriv ℝ i (f₁ k ∘ L₁) p‖ ≤
      ((2 * k + 4).factorial : ℝ)⁻¹ * (C ^ (2 * k + 2) * ((2 * k + 2 : ℕ) : ℝ) ^ i) := by
    refine (norm_iteratedFDeriv_comp_clm_le (hf₁_cd k) L₁
      (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) i p).trans ?_
    dsimp [f₁]; rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg (by positivity)]
    gcongr; exact norm_iteratedDeriv_pow_le hχ_cd (by positivity) hC_bd (2 * k + 2) i
      (hi.trans hdm) p.1
  have hq_bd (j : ℕ) : ‖iteratedFDeriv ℝ j (trigQ (k + 2) ∘ L₂) p‖ ≤
      2 ^ (k + 3) * (3 : ℝ) ^ (2 * k + 2) * ((2 * k + 2 : ℕ) : ℝ) ^ j := by
    refine (norm_iteratedFDeriv_comp_clm_le (contDiff_trigQ (k + 2)) L₂
      (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) j p).trans ?_
    simpa [L₂, show k + 2 + 1 = k + 3 by omega, show 2 * (k + 2) - 2 = 2 * k + 2 by omega] using
      norm_iteratedDeriv_trigQ_le (k + 2) j (by omega) p.2
  calc ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (f₁ k ∘ L₁) p‖ * ‖iteratedFDeriv ℝ (d - i) (trigQ (k + 2) ∘ L₂) p‖
      ≤ ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * (((2 * k + 4).factorial : ℝ)⁻¹ *
          (C ^ (2 * k + 2) * ((2 * k + 2 : ℕ) : ℝ) ^ i)) * (2 ^ (k + 3) * (3 : ℝ) ^ (2 * k + 2) *
          ((2 * k + 2 : ℕ) : ℝ) ^ (d - i)) := Finset.sum_le_sum fun i hi ↦ by
          have hid := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          gcongr; exacts [hpow_bd i hid, hq_bd (d - i)]
    _ = ((2 * k + 4).factorial : ℝ)⁻¹ * (C ^ (2 * k + 2) * 2 ^ (k + 3) * (3 : ℝ) ^ (2 * k + 2)) *
          ((4 * k + 4 : ℕ) : ℝ) ^ d := by
        rw [← show ∑ i ∈ Finset.range (d + 1), ((2 * k + 2 : ℕ) : ℝ) ^ i *
            ((2 * k + 2 : ℕ) : ℝ) ^ (d - i) * (d.choose i : ℝ) = ((4 * k + 4 : ℕ) : ℝ) ^ d by
          rw [← add_pow (((2 * k + 2 : ℕ) : ℝ)) (((2 * k + 2 : ℕ) : ℝ)) d,
            show ((2 * k + 2 : ℕ) : ℝ) + ((2 * k + 2 : ℕ) : ℝ) = ((4 * k + 4 : ℕ) : ℝ) by
              exact_mod_cast (by omega : (2 * k + 2) + (2 * k + 2) = 4 * k + 4)],
          Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    _ ≤ v d k := by
        have h4k : ((4 * k + 4 : ℕ) : ℝ) ^ d ≤ 2 ^ d * ((2 * k + 4 : ℕ) : ℝ) ^ d := by
          rw [← mul_pow]; gcongr; exact_mod_cast (by omega : 4 * k + 4 ≤ 2 * (2 * k + 4))
        have h2pow : C ^ (2 * k + 2) * 2 ^ (k + 3) * (3 : ℝ) ^ (2 * k + 2) =
            (2 ^ 3 * 3 ^ 2 * C ^ 2) * (2 * 3 ^ 2 * C ^ 2) ^ k := by
          rw [pow_add, pow_add, pow_add, pow_mul, pow_mul, mul_pow, mul_pow]; ring
        have hRpow : (2 * 3 ^ 2 * C ^ 2 : ℝ) ^ k ≤ R ^ k := by gcongr; simp [R]
        calc ((2 * k + 4).factorial : ℝ)⁻¹ * _ * ((4 * k + 4 : ℕ) : ℝ) ^ d
            ≤ ((2 * k + 4).factorial : ℝ)⁻¹ * ((2 ^ 3 * 3 ^ 2 * C ^ 2) * R ^ k) *
                (2 ^ d * ((2 * k + 4 : ℕ) : ℝ) ^ d) := by rw [h2pow]; gcongr
          _ = v d k := by dsimp [v]; ring

/-- Smoothness (`C^∞`) of `Function.uncurry psiTaylor` in both variables `(s, α)`. -/
theorem contDiff_psiTaylor : ContDiff ℝ ∞ (Function.uncurry psiTaylor) := by
  rw [contDiff_iff_contDiffAt]; intro ⟨s₀, α₀⟩; rw [contDiffAt_infty]; intro m
  let b : ContDiffBump s₀ := ⟨1, 2, zero_lt_one, one_lt_two⟩; let χ : ℝ → ℝ := fun s ↦ s * b s
  have hχ_cd : ContDiff ℝ ∞ χ := contDiff_id.mul b.contDiff
  obtain ⟨C₀, _, hC₀⟩ := b.hasCompactSupport.mul_left.exists_bound_iteratedFDeriv (𝕜 := ℝ) hχ_cd m
  have hsum_cd := contDiff_psiTaylor_cut χ hχ_cd m (max C₀ 1) (le_max_right _ _) fun d hd s ↦ by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact (hC₀ d hd s).trans (le_max_left _ _)
  have heq : (fun p : ℝ × ℝ ↦ ∑' k : ℕ, ((2 * k + 4).factorial : ℝ)⁻¹ * (χ p.1) ^ (2 * k + 2) *
      trigQ (k + 2) p.2) =ᶠ[𝓝 (s₀, α₀)] Function.uncurry psiTaylor := by
    filter_upwards [(isOpen_ball.prod isOpen_univ).mem_nhds
      (⟨mem_ball_self zero_lt_one, trivial⟩ : (s₀, α₀) ∈ ball s₀ 1 ×ˢ univ)] with p hp
    simp only [χ, b.one_of_mem_closedBall (mem_closedBall.mpr (mem_ball.mp hp.1).le), mul_one]
    rw [uncurry_apply_pair, psiTaylor_def]; exact tsum_congr fun k ↦ by ring
  exact hsum_cd.contDiffAt.congr_of_eventuallyEq heq.symm

/-- Smoothness (`C^∞`) of `s ↦ psiTaylor s α` for fixed `α`. -/
theorem contDiff_psiTaylor_s (α : ℝ) : ContDiff ℝ ∞ (fun s ↦ psiTaylor s α) :=
  contDiff_psiTaylor.comp (contDiff_id.prodMk contDiff_const)

/-- Continuity of `psiTaylor` in both arguments `(s, α)`. -/
theorem continuous_psiTaylor : Continuous (Function.uncurry psiTaylor) :=
  contDiff_psiTaylor.continuous

/-- Continuity of the radial derivative `(s, α) ↦ ∂_s psiTaylor s α` in both variables. -/
theorem continuous_deriv_psiTaylor :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun t ↦ psiTaylor t p.2) p.1) := by
  have hderiv_eq : (fun p : ℝ × ℝ ↦ deriv (fun t ↦ psiTaylor t p.2) p.1) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry psiTaylor) p (1, 0) := by
    ext ⟨s, α⟩
    have hf : HasFDerivAt (Function.uncurry psiTaylor) (fderiv ℝ (Function.uncurry psiTaylor)
        (s, α)) (s, α) := (contDiff_psiTaylor.differentiable (by simp) (s, α)).hasFDerivAt
    exact (hf.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s α))).deriv
  rw [hderiv_eq]; exact (contDiff_psiTaylor.continuous_fderiv (by simp)).clm_apply continuous_const

/-- Exact Taylor factorization of `weightC4SubOne s α`. -/
theorem weightC4SubOne_eq (s α : ℝ) :
    weightC4SubOne s α = s ^ 2 * (3 * Real.sin α ^ 2 - Real.cos α ^ 2) * (1 + psiTaylor s α) := by
  let x₀ := Real.sqrt 2 * s * Real.cos α
  let x₁ := Real.sqrt 2 * s * Real.cos (α + 2 * Real.pi / 3)
  let x₂ := Real.sqrt 2 * s * Real.cos (α - 2 * Real.pi / 3)
  have hcos_sub (x : ℝ) : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1)) /
      ((2 * (n + 1)).factorial : ℝ)) (Real.cos x - 1) := by
    have h0 := Real.hasSum_cos x; rw [← hasSum_nat_add_iff' 1] at h0; convert h0 using 1; simp
  have hcomb := (((hcos_sub x₀).mul_left 2).sub ((hcos_sub x₁).mul_left 2)).sub
    ((hcos_sub x₂).mul_left 2)
  rw [show 2 * (Real.cos x₀ - 1) - 2 * (Real.cos x₁ - 1) - 2 * (Real.cos x₂ - 1) =
      weightC4SubOne s α by rw [weightC4SubOne_def]; ring] at hcomb
  have hterm_eq (n : ℕ) : 2 * ((-1 : ℝ) ^ (n + 1) * x₀ ^ (2 * (n + 1)) /
        ((2 * (n + 1)).factorial : ℝ)) - 2 * ((-1 : ℝ) ^ (n + 1) * x₁ ^ (2 * (n + 1)) /
        ((2 * (n + 1)).factorial : ℝ)) - 2 * ((-1 : ℝ) ^ (n + 1) * x₂ ^ (2 * (n + 1)) /
        ((2 * (n + 1)).factorial : ℝ)) = s ^ 2 * (3 * Real.sin α ^ 2 - Real.cos α ^ 2) *
        (s ^ (2 * n) / ((2 * (n + 1)).factorial : ℝ) * trigQ (n + 1) α) := by
    have hx_pow (c : ℝ) : (Real.sqrt 2 * s * c) ^ (2 * (n + 1)) = 2 ^ (n + 1) *
        s ^ (2 * (n + 1)) * c ^ (2 * (n + 1)) := by
      rw [mul_pow, mul_pow, pow_mul, Real.sq_sqrt (by norm_num)]
    dsimp [x₀, x₁, x₂]; rw [hx_pow, hx_pow, hx_pow]
    calc 2 * _ - 2 * _ - 2 * _
        = s ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) * trigP (n + 1) α := by
          rw [trigP_def, pow_succ (2 : ℝ) (n + 1)]; ring
      _ = s ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) *
            ((3 * Real.sin α ^ 2 - Real.cos α ^ 2) * trigQ (n + 1) α) := by
          rw [trigP_eq_mul_trigQ (by omega : 1 ≤ n + 1) α]
      _ = _ := by rw [show s ^ (2 * (n + 1)) = s ^ 2 * s ^ (2 * n) by
          rw [mul_add, mul_one, pow_add]; ring]; ring
  have hrhs1 : HasSum (fun n : ℕ ↦ s ^ 2 * (3 * Real.sin α ^ 2 - Real.cos α ^ 2) *
        (s ^ (2 * n) / ((2 * (n + 1)).factorial : ℝ) * trigQ (n + 1) α))
      (s ^ 2 * (3 * Real.sin α ^ 2 - Real.cos α ^ 2) * (1 + psiTaylor s α)) := by
    rw [← hasSum_nat_add_iff' 1]
    have h0 : s ^ 2 * (3 * Real.sin α ^ 2 - Real.cos α ^ 2) * (s ^ (2 * 0) /
        ((2 * (0 + 1)).factorial : ℝ) * trigQ (0 + 1) α) = s ^ 2 * (3 * Real.sin α ^ 2 -
        Real.cos α ^ 2) := by simp [Nat.factorial]
    rw [Finset.sum_range_one, h0, show s ^ 2 * (3 * Real.sin α ^ 2 - Real.cos α ^ 2) *
        (1 + psiTaylor s α) - s ^ 2 * (3 * Real.sin α ^ 2 - Real.cos α ^ 2) = s ^ 2 *
        (3 * Real.sin α ^ 2 - Real.cos α ^ 2) * psiTaylor s α by ring]
    refine ((hasSum_psiTaylor s α).mul_left
      (s ^ 2 * (3 * Real.sin α ^ 2 - Real.cos α ^ 2))).congr_fun fun k ↦ ?_
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, show 2 * (k + 1 + 1) = 2 * k + 4 by omega,
      show k + 1 + 1 = k + 2 by omega]
  exact (hcomb.congr_fun fun n ↦ (hterm_eq n).symm).unique hrhs1

private lemma abs_tsum_tail_le_exp {s C : ℝ} (hs : 0 ≤ s) {g : ℕ → ℝ} (hg : Summable g)
    (hbd : ∀ r : ℕ, |g r| ≤ C * ((Real.sqrt 2 * s) ^ (2 * r) / ((2 * r).factorial : ℝ))) :
    |∑' r : ℕ, g r| ≤ C * Real.exp (Real.sqrt 2 * s) := by
  have hnonneg : 0 ≤ Real.sqrt 2 * s := mul_nonneg (Real.sqrt_nonneg 2) hs
  have hexp : ∑' r : ℕ, (Real.sqrt 2 * s) ^ (2 * r) / ((2 * r).factorial : ℝ) ≤
      Real.exp (Real.sqrt 2 * s) := by
    rw [← Real.cosh_eq_tsum, Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (by linarith : -(Real.sqrt 2 * s) ≤ Real.sqrt 2 * s)]
  have hC0 : 0 ≤ C := by
    have h0 := hbd 0; simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      mul_one] at h0; exact (abs_nonneg (g 0)).trans h0
  calc |∑' r : ℕ, g r| ≤ ∑' r : ℕ, |g r| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hg.norm
    _ ≤ ∑' r : ℕ, C * ((Real.sqrt 2 * s) ^ (2 * r) / ((2 * r).factorial : ℝ)) :=
        hg.abs.tsum_le_tsum hbd ((Real.hasSum_cosh (Real.sqrt 2 * s)).summable.mul_left C)
    _ = C * ∑' r : ℕ, (Real.sqrt 2 * s) ^ (2 * r) / ((2 * r).factorial : ℝ) := tsum_mul_left
    _ ≤ C * Real.exp (Real.sqrt 2 * s) := by gcongr

private lemma tail_coeff_deriv_le (r : ℕ) :
    (2 * ((r + 2 : ℕ) : ℝ) + 2) * (30 * ((r + 4 : ℕ) : ℝ) ^ 2 * 2 ^ (r + 4)) /
      ((2 * (r + 2) + 4).factorial : ℝ) ≤ 2 * 2 ^ r / ((2 * r).factorial : ℝ) := by
  have hnat : 240 * (r + 4) ^ 2 * (2 * r + 6) * (2 * r).factorial ≤ (2 * r + 8).factorial := by
    have hstep : (2 * r + 8).factorial = ((2 * r + 8) * (2 * r + 7) * (2 * r + 5) * (2 * r + 4) *
        (2 * r + 3) * (2 * r + 2) * (2 * r + 1)) * (2 * r + 6) * (2 * r).factorial := by
      simp only [show 2 * r + 8 = (2 * r + 7) + 1 by omega, Nat.factorial_succ,
        show 2 * r + 7 = (2 * r + 6) + 1 by omega, show 2 * r + 6 = (2 * r + 5) + 1 by omega,
        show 2 * r + 5 = (2 * r + 4) + 1 by omega, show 2 * r + 4 = (2 * r + 3) + 1 by omega,
        show 2 * r + 3 = (2 * r + 2) + 1 by omega, show 2 * r + 2 = (2 * r + 1) + 1 by omega]; ring
    have h12 : 2 * (r + 4) * (r + 4) ≤ (2 * r + 8) * (2 * r + 7) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h35 : 5 * 4 * 3 * 2 * 1 ≤ (2 * r + 5) * (2 * r + 4) * (2 * r + 3) * (2 * r + 2) *
        (2 * r + 1) := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (by omega) (by omega)) (by omega)) (by omega)) (by omega)
    rw [hstep]; refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
    calc 240 * (r + 4) ^ 2 = 2 * (r + 4) * (r + 4) * (5 * 4 * 3 * 2 * 1) := by ring
      _ ≤ _ := Nat.mul_le_mul h12 h35
      _ = _ := by ring
  have hineq : (240 * ((r + 4 : ℕ) : ℝ) ^ 2 * (2 * r + 6 : ℝ) * ((2 * r).factorial : ℝ)) ≤
      ((2 * (r + 2) + 4).factorial : ℝ) := by
    exact_mod_cast (by simpa [show 2 * (r + 2) + 4 = 2 * r + 8 by omega] using hnat)
  rw [div_le_div_iff₀ (by positivity) (by positivity),
    show (2 * ((r + 2 : ℕ) : ℝ) + 2) * (30 * ((r + 4 : ℕ) : ℝ) ^ 2 * 2 ^ (r + 4)) *
      ((2 * r).factorial : ℝ) = (240 * ((r + 4 : ℕ) : ℝ) ^ 2 * (2 * r + 6 : ℝ) *
      ((2 * r).factorial : ℝ)) * (2 * 2 ^ r) by
        rw [show 2 * ((r + 2 : ℕ) : ℝ) + 2 = 2 * r + 6 by push_cast; ring,
          show (2 : ℝ) ^ (r + 4) = 16 * (2 : ℝ) ^ r by rw [pow_add]; ring]; ring,
    mul_comm (2 * 2 ^ r)]; gcongr

private lemma tail_coeff_psi_le (r : ℕ) :
    30 * ((r + 4 : ℕ) : ℝ) ^ 2 * 2 ^ (r + 4) / ((2 * (r + 2) + 4).factorial : ℝ) ≤
      2 ^ r / ((2 * r).factorial : ℝ) := by
  have h2le : (2 : ℝ) ≤ 2 * ((r + 2 : ℕ) : ℝ) + 2 := by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; push_cast; linarith
  have hmul := mul_le_mul_of_nonneg_right h2le (by positivity : 0 ≤ 30 *
    ((r + 4 : ℕ) : ℝ) ^ 2 * 2 ^ (r + 4) / ((2 * (r + 2) + 4).factorial : ℝ))
  have htd := tail_coeff_deriv_le r
  rw [mul_div_assoc (2 * ((r + 2 : ℕ) : ℝ) + 2), mul_div_assoc 2] at htd
  linarith [hmul.trans htd]

/-- Uniform remainder bound on `|psiTaylor s α|` for `0 ≤ s`. -/
theorem abs_psiTaylor_le {s : ℝ} (hs : 0 ≤ s) (α : ℝ) :
    |psiTaylor s α| ≤ 7 / 24 * s ^ 2 + 17 / 720 * s ^ 4 + s ^ 6 * Real.exp (Real.sqrt 2 * s) := by
  let f : ℕ → ℝ := fun k ↦ s ^ (2 * k + 2) / ((2 * k + 4).factorial : ℝ) * trigQ (k + 2) α
  have hsum_f := summable_psiTaylor_terms s α
  have h0 : |f 0| ≤ 7 / 24 * s ^ 2 := by
    rw [show f 0 = s ^ 2 / 24 * trigQ 2 α by norm_num [f, Nat.factorial], abs_mul, abs_div,
      abs_of_nonneg (sq_nonneg s), abs_of_pos (by norm_num : (0 : ℝ) < 24)]
    linarith [mul_le_mul_of_nonneg_left (abs_trigQ_two_le α) (show 0 ≤ s ^ 2 / 24 by positivity)]
  have h1 : |f 1| ≤ 17 / 720 * s ^ 4 := by
    rw [show f 1 = s ^ 4 / 720 * trigQ 3 α by norm_num [f, Nat.factorial], abs_mul, abs_div,
      abs_of_nonneg (pow_nonneg hs 4), abs_of_pos (by norm_num : (0 : ℝ) < 720)]
    linarith [mul_le_mul_of_nonneg_left (abs_trigQ_three_le α) (show 0 ≤ s ^ 4 / 720 by positivity)]
  have htail : |∑' r : ℕ, f (r + 2)| ≤ s ^ 6 * Real.exp (Real.sqrt 2 * s) := by
    refine abs_tsum_tail_le_exp hs (hsum_f.comp_injective (add_left_injective 2)) fun r ↦ ?_
    simp only [f]; rw [abs_mul, abs_div, abs_of_nonneg (pow_nonneg hs _),
      abs_of_pos (by positivity : (0 : ℝ) < ((2 * (r + 2) + 4).factorial : ℝ))]
    calc s ^ (2 * (r + 2) + 2) / ((2 * (r + 2) + 4).factorial : ℝ) * |trigQ (r + 2 + 2) α|
        ≤ s ^ (2 * (r + 2) + 2) / ((2 * (r + 2) + 4).factorial : ℝ) *
            (30 * ((r + 4 : ℕ) : ℝ) ^ 2 * 2 ^ (r + 4)) :=
          mul_le_mul_of_nonneg_left (abs_trigQ_le (by omega) α) (by positivity)
      _ = s ^ 6 * s ^ (2 * r) * (30 * ((r + 4 : ℕ) : ℝ) ^ 2 * 2 ^ (r + 4) /
            ((2 * (r + 2) + 4).factorial : ℝ)) := by
          rw [show s ^ (2 * (r + 2) + 2) = s ^ 6 * s ^ (2 * r) by rw [← pow_add]; congr 1; omega]
          ring
      _ ≤ s ^ 6 * s ^ (2 * r) * (2 ^ r / ((2 * r).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (tail_coeff_psi_le r) (by positivity)
      _ = s ^ 6 * ((Real.sqrt 2 * s) ^ (2 * r) / ((2 * r).factorial : ℝ)) := by
          rw [mul_pow, pow_mul (Real.sqrt 2) 2 r, Real.sq_sqrt (by norm_num)]; ring
  calc |psiTaylor s α| = |f 0 + f 1 + ∑' r : ℕ, f (r + 2)| := by
        rw [psiTaylor_def, ← hsum_f.sum_add_tsum_nat_add 2]
        dsimp [f]; rw [Finset.sum_range_succ, Finset.sum_range_one]
    _ ≤ |f 0| + |f 1| + |∑' r : ℕ, f (r + 2)| :=
        le_trans (abs_add_le _ _) (by linarith [abs_add_le (f 0) (f 1)])
    _ ≤ _ := by linarith

/-- Uniform bound on the radial derivative `|∂_s psiTaylor s α|` for `0 ≤ s`. -/
theorem abs_deriv_psiTaylor_le {s : ℝ} (hs : 0 ≤ s) (α : ℝ) :
    |deriv (fun t ↦ psiTaylor t α) s| ≤
      14 / 24 * s + 17 / 180 * s ^ 3 + 2 * s ^ 5 * Real.exp (Real.sqrt 2 * s) := by
  let g : ℕ → ℝ := fun k ↦
    (2 * k + 2 : ℝ) * s ^ (2 * k + 1) / ((2 * k + 4).factorial : ℝ) * trigQ (k + 2) α
  have hsum_g : Summable g := by
    refine .of_norm_bounded (summable_deriv_psiTaylor_bound |s| (abs_nonneg s)) fun k ↦ ?_
    rw [Real.norm_eq_abs]; simp only [g]
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (2 * k + 2 : ℝ)),
      abs_of_pos (by positivity : (0 : ℝ) < ((2 * k + 4).factorial : ℝ))]
    gcongr; exact abs_trigQ_le (by omega) α
  have h0 : |g 0| ≤ 14 / 24 * s := by
    rw [show g 0 = 2 * s / 24 * trigQ 2 α by norm_num [g, Nat.factorial], abs_mul, abs_div,
      abs_mul, abs_two, abs_of_nonneg hs, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
    linarith [mul_le_mul_of_nonneg_left (abs_trigQ_two_le α) (show 0 ≤ 2 * s / 24 by positivity)]
  have h1 : |g 1| ≤ 17 / 180 * s ^ 3 := by
    rw [show g 1 = 4 * s ^ 3 / 720 * trigQ 3 α by norm_num [g, Nat.factorial], abs_mul, abs_div,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (pow_nonneg hs 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 720)]
    linarith [mul_le_mul_of_nonneg_left (abs_trigQ_three_le α) (show 0 ≤ 4 * s ^ 3 / 720 by
      positivity)]
  have htail : |∑' r : ℕ, g (r + 2)| ≤ 2 * s ^ 5 * Real.exp (Real.sqrt 2 * s) := by
    refine abs_tsum_tail_le_exp hs (hsum_g.comp_injective (add_left_injective 2)) fun r ↦ ?_
    simp only [g]; rw [abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) <
        (2 * (r + 2 : ℕ) + 2 : ℝ)), abs_of_nonneg (pow_nonneg hs _), abs_of_pos (by positivity :
        (0 : ℝ) < ((2 * (r + 2) + 4).factorial : ℝ))]
    calc (2 * ((r + 2 : ℕ) : ℝ) + 2) * s ^ (2 * (r + 2) + 1) / ((2 * (r + 2) + 4).factorial :
          ℝ) * |trigQ (r + 2 + 2) α|
        ≤ (2 * ((r + 2 : ℕ) : ℝ) + 2) * s ^ (2 * (r + 2) + 1) / ((2 * (r + 2) + 4).factorial :
            ℝ) * (30 * ((r + 4 : ℕ) : ℝ) ^ 2 * 2 ^ (r + 4)) :=
          mul_le_mul_of_nonneg_left (abs_trigQ_le (by omega) α) (by positivity)
      _ = s ^ 5 * s ^ (2 * r) * ((2 * ((r + 2 : ℕ) : ℝ) + 2) * (30 * ((r + 4 : ℕ) : ℝ) ^ 2 *
            2 ^ (r + 4)) / ((2 * (r + 2) + 4).factorial : ℝ)) := by
          rw [show s ^ (2 * (r + 2) + 1) = s ^ 5 * s ^ (2 * r) by rw [← pow_add]; congr 1; omega]
          ring
      _ ≤ s ^ 5 * s ^ (2 * r) * (2 * 2 ^ r / ((2 * r).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (tail_coeff_deriv_le r) (by positivity)
      _ = (2 * s ^ 5) * ((Real.sqrt 2 * s) ^ (2 * r) / ((2 * r).factorial : ℝ)) := by
          rw [mul_pow, pow_mul (Real.sqrt 2) 2 r, Real.sq_sqrt (by norm_num)]; ring
  calc |deriv (fun t ↦ psiTaylor t α) s| = |g 0 + g 1 + ∑' r : ℕ, g (r + 2)| := by
        rw [(hasDerivAt_psiTaylor s α).deriv, ← hsum_g.sum_add_tsum_nat_add 2]
        dsimp [g]; rw [Finset.sum_range_succ, Finset.sum_range_one]
    _ ≤ |g 0| + |g 1| + |∑' r : ℕ, g (r + 2)| :=
        le_trans (abs_add_le _ _) (by linarith [abs_add_le (g 0) (g 1)])
    _ ≤ _ := by linarith

private lemma exp_sqrt_two_mul_lt_three {s : ℝ} (hs : s ≤ 1 / 20) :
    Real.exp (Real.sqrt 2 * s) < 3 := by
  have : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  exact (Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg 2] :
    Real.sqrt 2 * s ≤ 1)).trans_lt (Real.exp_one_lt_d9.trans (by norm_num))

/-- For `0 ≤ s ≤ 1 / 20`, `|psiTaylor s α| < 1 / 100`. -/
theorem abs_psiTaylor_lt_of_le {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 20) (α : ℝ) :
    |psiTaylor s α| < 1 / 100 := by
  have h1 := abs_psiTaylor_le hs0 α
  have hs2 := pow_le_pow_left₀ hs0 hs 2; have hs4 := pow_le_pow_left₀ hs0 hs 4
  have h6 : s ^ 6 * Real.exp (Real.sqrt 2 * s) ≤ (1 / 20 : ℝ) ^ 6 * 3 := by
    have := exp_sqrt_two_mul_lt_three hs; have := pow_le_pow_left₀ hs0 hs 6; gcongr
  linarith

/-- For `0 ≤ s ≤ 1 / 20`, `|deriv (fun t ↦ psiTaylor t α) s| ≤ 1 / 10`. -/
theorem abs_deriv_psiTaylor_le_of_le {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 20) (α : ℝ) :
    |deriv (fun t ↦ psiTaylor t α) s| ≤ 1 / 10 := by
  have h1 := abs_deriv_psiTaylor_le hs0 α; have hs3 := pow_le_pow_left₀ hs0 hs 3
  have h5 : 2 * s ^ 5 * Real.exp (Real.sqrt 2 * s) ≤ 2 * (1 / 20 : ℝ) ^ 5 * 3 := by
    have := exp_sqrt_two_mul_lt_three hs; have := pow_le_pow_left₀ hs0 hs 5; gcongr
  linarith

/-- For `0 ≤ s ≤ 1 / 20`, `|s * ψ'(s, α) / (1 + ψ(s, α))| ≤ 1 / 198`. -/
theorem abs_mul_deriv_div_le {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 20) (α : ℝ) :
    |s * deriv (fun t ↦ psiTaylor t α) s / (1 + psiTaylor s α)| ≤ 1 / 198 := by
  have hden : 99 / 100 < 1 + psiTaylor s α := by
    linarith [(abs_lt.mp (abs_psiTaylor_lt_of_le hs0 hs α)).1]
  have hden_pos : 0 < 1 + psiTaylor s α := by linarith
  have hd := abs_deriv_psiTaylor_le_of_le hs0 hs α
  rw [abs_div, abs_mul, abs_of_nonneg hs0, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  have hnum : s * |deriv (fun t ↦ psiTaylor t α) s| ≤ (1 / 20) * (1 / 10) := by gcongr
  linarith

/-- Positivity of `2 + s * ψ'(s, α) / (1 + ψ(s, α))` for `0 ≤ s ≤ 1 / 20`. -/
theorem two_add_pos {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 20) (α : ℝ) :
    0 < 2 + s * deriv (fun t ↦ psiTaylor t α) s / (1 + psiTaylor s α) := by
  linarith [(abs_le.mp (abs_mul_deriv_div_le hs0 hs α)).1]

/-- For `0 ≤ s ≤ 1 / 20`, `(2 + s * ψ'(s, α) / (1 + ψ(s, α)))⁻¹ ≤ 101 / 200`. -/
theorem inv_two_add_le {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 20) (α : ℝ) :
    (2 + s * deriv (fun t ↦ psiTaylor t α) s / (1 + psiTaylor s α))⁻¹ ≤ 101 / 200 := by
  have hlow : 395 / 198 ≤ 2 + s * deriv (fun t ↦ psiTaylor t α) s / (1 + psiTaylor s α) := by
    linarith [(abs_le.mp (abs_mul_deriv_div_le hs0 hs α)).1]
  linarith [(inv_le_inv₀ (two_add_pos hs0 hs α) (by norm_num)).mpr hlow]

end Papers.arxiv_2304_02345
