

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ross J. Kang, Matthieu Rosenfeld, "On
   Vizing's problem for triangle-free graphs", arXiv:2309.10876,
   https://arxiv.org/abs/2309.10876. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Positivity

/-!
# Convexity and Monotonicity of the Repaired Hurley--Pirot Function

Standard Lean axioms, Mathlib-only formalization of the convexity and monotonicity lemma (following
Hurley and
Pirot's method) from Ross J. Kang and Matthieu Rosenfeld, *On Vizing's problem for triangle-free
graphs* (`arXiv:2309.10876`, `vizingq.tex`), together with the
compiling disproof of the literal `\min` typographical error and the finite uniform-average Jensen
inequality for the repaired `\max` function.

Rather than differentiating twice on `(0, +∞)` and checking smoothness across `0`, we express the
repaired function for `0 ≤ c`, `0 ≤ a`, and `1 < b` as `c` times the truncated perspective
`z ↦ if 0 < z then z * Real.exp (-K / z) else 0` of `Real.exp` with nonnegative parameter
`K = -a * b * Real.log (1 - 1 / b) ≥ 0`, deriving both monotonicity and global convexity on `ℝ`
directly from `convexOn_exp` and elementary order algebra.

## Main declarations

- **Literal `\min` expression and compiling errata counterexamples**:
  - `Real.hurleyPirotLiteralMinFn`: the literal expression
    `z ↦ min 0 (c * z * (1 - 1 / b) ^ (a * b / z))`, with `Real.hurleyPirotLiteralMinFn_def`,
    `Real.hurleyPirotLiteralMinFn_zero`, and `Real.hurleyPirotLiteralMinFn_nonpos`.
  - `Real.hurleyPirotLiteralMinFn_eq_zero_of_nonneg`: for `0 ≤ c`, `1 < b`, and `0 ≤ z`,
    `Real.hurleyPirotLiteralMinFn c a b z = 0`, showing that restricting the literal `\min`
    formula to `(0, +∞)` collapses identically to `0`.
  - `Real.not_convexOn_univ_hurleyPirotLiteralMinFn`: universal disproof showing that for all
    `0 < c`, `0 < a`, and `1 < b`, `Real.hurleyPirotLiteralMinFn c a b` is not convex on `ℝ`.
  - `Real.exists_pos_not_convexOn_univ_hurleyPirotLiteralMinFn`: concrete counterexample witness
    (`c = 1`, `a = 1`, `b = 2`).
- **Repaired `\max` function, sign API, monotonicity, convexity, and Jensen helper**:
  - `Real.hurleyPirotConvexFn`: the repaired function
    `z ↦ max 0 (c * z * (1 - 1 / b) ^ (a * b / z))`, with `Real.hurleyPirotConvexFn_def`,
    `Real.hurleyPirotConvexFn_nonneg`, `Real.hurleyPirotConvexFn_zero`,
    `Real.hurleyPirotConvexFn_of_nonpos`, `Real.hurleyPirotConvexFn_of_pos`,
    `Real.hurleyPirotConvexFn_pos`, and `Real.hurleyPirotConvexFn_eq_ite`.
  - `Real.monotone_hurleyPirotConvexFn`: monotonicity of `Real.hurleyPirotConvexFn c a b` on `ℝ`
    for `0 ≤ c`, `0 ≤ a`, and `1 < b`.
  - `Real.convexOn_univ_hurleyPirotConvexFn`, `Real.convexOn_Ioi_hurleyPirotConvexFn`, and
    `Real.convexOn_univ_max_zero_mul_rpow_div`: convexity on `Set.univ` and `Set.Ioi 0`.
  - `Real.hurleyPirotConvexFn_sum_div_card_le`: finite uniform-average Jensen inequality over any
    nonempty `S : Finset ι`.

## Source correspondence

Corresponds to `vizingq.tex`:
- `\label{convexity}` (Lemma 5, lines 124–131): `Real.convexOn_univ_max_zero_mul_rpow_div`,
  `Real.convexOn_univ_hurleyPirotConvexFn`, `Real.convexOn_Ioi_hurleyPirotConvexFn`, together with
  disproofs `Real.not_convexOn_univ_hurleyPirotLiteralMinFn` and
  `Real.exists_pos_not_convexOn_univ_hurleyPirotLiteralMinFn`.
- Uniform-average Jensen and monotonicity chain (lines 207–218):
  `Real.hurleyPirotConvexFn_sum_div_card_le`, `Real.monotone_hurleyPirotConvexFn`, and
  `Real.hurleyPirotConvexFn_of_pos`.

-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2309_10876

/-! ### Private algebraic and perspective helpers -/

private lemma one_sub_one_div_pos {b : ℝ} (hb : 1 < b) : 0 < 1 - 1 / b := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  exact sub_pos.mpr ((div_lt_one hb0).mpr hb)

private lemma one_sub_one_div_lt_one {b : ℝ} (hb : 1 < b) : 1 - 1 / b < 1 := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  linarith [one_div_pos.mpr hb0]

private noncomputable def expPerspective (K z : ℝ) : ℝ :=
  if 0 < z then z * Real.exp (-K / z) else 0

private lemma expPerspective_of_nonpos {K z : ℝ} (hz : z ≤ 0) : expPerspective K z = 0 := by
  simp [expPerspective, not_lt.mpr hz]

private lemma expPerspective_of_pos {K z : ℝ} (hz : 0 < z) :
    expPerspective K z = z * Real.exp (-K / z) := by
  simp [expPerspective, hz]

private lemma expPerspective_nonneg (K z : ℝ) : 0 ≤ expPerspective K z := by
  unfold expPerspective
  split_ifs with hz
  · exact mul_nonneg hz.le (Real.exp_pos _).le
  · exact le_rfl

private lemma exp_neg_div_mono {K x y : ℝ} (hK : 0 ≤ K) (hx : 0 < x) (hxy : x ≤ y) :
    Real.exp (-K / x) ≤ Real.exp (-K / y) := by
  have hdiv : K / y ≤ K / x := div_le_div_of_nonneg_left hK hx hxy
  rw [neg_div, neg_div, Real.exp_le_exp]
  exact neg_le_neg hdiv

private lemma monotone_expPerspective {K : ℝ} (hK : 0 ≤ K) : Monotone (expPerspective K) := by
  intro x y hxy
  by_cases hx : 0 < x
  · have hy : 0 < y := hx.trans_le hxy
    rw [expPerspective_of_pos hx, expPerspective_of_pos hy]
    exact mul_le_mul hxy (exp_neg_div_mono hK hx hxy) (Real.exp_pos _).le hy.le
  · rw [expPerspective_of_nonpos (not_lt.mp hx)]
    exact expPerspective_nonneg K y

private lemma convexOn_univ_expPerspective {K : ℝ} (hK : 0 ≤ K) :
    ConvexOn ℝ Set.univ (expPerspective K) := by
  refine LinearOrder.convexOn_of_lt convex_univ fun x _ y _ hxy u v hu hv huv ↦ ?_
  simp only [smul_eq_mul]
  set z := u * x + v * y
  by_cases hz : 0 < z
  · rw [expPerspective_of_pos hz]
    by_cases hx : 0 < x
    · have hy : 0 < y := hx.trans hxy
      rw [expPerspective_of_pos hx, expPerspective_of_pos hy]
      set p := u * x / z
      set q := v * y / z
      have hp : 0 ≤ p := by positivity
      have hq : 0 ≤ q := by positivity
      have hpq : p + q = 1 := by
        dsimp only [p, q]
        rw [← add_div]
        exact div_self hz.ne'
      have hcomb : p • (-K / x) + q • (-K / y) = -K / z := by
        simp only [smul_eq_mul, p, q]
        have hx0 : x ≠ 0 := hx.ne'
        have hy0 : y ≠ 0 := hy.ne'
        have hz0 : z ≠ 0 := hz.ne'
        field_simp
        nlinarith [huv]
      have hexp := convexOn_exp.2 (Set.mem_univ (-K / x)) (Set.mem_univ (-K / y)) hp hq hpq
      rw [hcomb] at hexp
      simp only [smul_eq_mul] at hexp
      calc
        z * Real.exp (-K / z)
          ≤ z * (p * Real.exp (-K / x) + q * Real.exp (-K / y)) :=
            mul_le_mul_of_nonneg_left hexp hz.le
        _ = (z * p) * Real.exp (-K / x) + (z * q) * Real.exp (-K / y) := by ring
        _ = u * (x * Real.exp (-K / x)) + v * (y * Real.exp (-K / y)) := by
            have hzp : z * p = u * x := mul_div_cancel₀ (u * x) hz.ne'
            have hzq : z * q = v * y := mul_div_cancel₀ (v * y) hz.ne'
            rw [hzp, hzq]
            ring
    · have hx_le : x ≤ 0 := not_lt.mp hx
      have hux : u * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu.le hx_le
      have hzy_mul : z ≤ v * y := by linarith
      have hvy_pos : 0 < v * y := hz.trans_le hzy_mul
      have hy : 0 < y := (mul_pos_iff_of_pos_left hv).mp hvy_pos
      have hv_le_one : v ≤ 1 := by linarith
      have hzy : z ≤ y := hzy_mul.trans (by nlinarith)
      rw [expPerspective_of_nonpos hx_le, expPerspective_of_pos hy, mul_zero, zero_add]
      calc
        z * Real.exp (-K / z)
          ≤ (v * y) * Real.exp (-K / y) :=
            mul_le_mul hzy_mul (exp_neg_div_mono hK hz hzy) (Real.exp_pos _).le hvy_pos.le
        _ = v * (y * Real.exp (-K / y)) := by ring
  · rw [expPerspective_of_nonpos (not_lt.mp hz)]
    exact add_nonneg (mul_nonneg hu.le (expPerspective_nonneg K x))
      (mul_nonneg hv.le (expPerspective_nonneg K y))

/-! ### Literal `\min` expression and compiling disproofs -/

/-- The literal minimum expression `z ↦ min 0 (c * z * (1 - 1 / b) ^ (a * b / z))` on `ℝ`. -/
noncomputable def hurleyPirotLiteralMinFn (c a b z : ℝ) : ℝ :=
  min 0 (c * z * (1 - 1 / b) ^ (a * b / z))

/-- Definitional unfolding of `Real.hurleyPirotLiteralMinFn`. -/
theorem hurleyPirotLiteralMinFn_def (c a b z : ℝ) :
    hurleyPirotLiteralMinFn c a b z = min 0 (c * z * (1 - 1 / b) ^ (a * b / z)) :=
  rfl

/-- `Real.hurleyPirotLiteralMinFn` vanishes at `0`. -/
@[simp, grind =]
theorem hurleyPirotLiteralMinFn_zero (c a b : ℝ) :
    hurleyPirotLiteralMinFn c a b 0 = 0 := by
  simp [hurleyPirotLiteralMinFn]

/-- `Real.hurleyPirotLiteralMinFn` is nonpositive everywhere on `ℝ`. -/
theorem hurleyPirotLiteralMinFn_nonpos (c a b z : ℝ) :
    hurleyPirotLiteralMinFn c a b z ≤ 0 :=
  min_le_left 0 _

/-- For `0 ≤ c`, `1 < b`, and `0 ≤ z`, `Real.hurleyPirotLiteralMinFn c a b z` collapses
identically to `0`. -/
theorem hurleyPirotLiteralMinFn_eq_zero_of_nonneg {c a b z : ℝ}
    (hc : 0 ≤ c) (hb : 1 < b) (hz : 0 ≤ z) :
    hurleyPirotLiteralMinFn c a b z = 0 := by
  rw [hurleyPirotLiteralMinFn_def, min_eq_left_iff]
  have hpow : 0 ≤ (1 - 1 / b) ^ (a * b / z) :=
    Real.rpow_nonneg (one_sub_one_div_pos hb).le (a * b / z)
  exact mul_nonneg (mul_nonneg hc hz) hpow

/-- For all `0 < c`, `0 < a`, and `1 < b`, the literal minimum expression
`Papers.arxiv_2309_10876.hurleyPirotLiteralMinFn c a b` fails to be convex on `ℝ`. -/
theorem not_convexOn_univ_hurleyPirotLiteralMinFn {c a b : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hb : 1 < b) :
    ¬ ConvexOn ℝ Set.univ (hurleyPirotLiteralMinFn c a b) := by
  intro hconv
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hab : 0 < a * b := mul_pos ha hb0
  have hpow_neg : 0 < (1 - 1 / b) ^ (a * b / -(a * b)) :=
    Real.rpow_pos_of_pos (one_sub_one_div_pos hb) (a * b / -(a * b))
  have hval_neg : hurleyPirotLiteralMinFn c a b (-(a * b)) < 0 := by
    rw [hurleyPirotLiteralMinFn_def]
    refine min_lt_of_right_lt ?_
    have hcz : c * -(a * b) < 0 := by
      linarith [mul_pos hc hab]
    exact mul_neg_of_neg_of_pos hcz hpow_neg
  have hval_pos : hurleyPirotLiteralMinFn c a b (a * b) = 0 :=
    hurleyPirotLiteralMinFn_eq_zero_of_nonneg hc.le hb hab.le
  have hmid := hconv.2 (Set.mem_univ (-(a * b))) (Set.mem_univ (a * b))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hzero : (1 / 2 : ℝ) • -(a * b) + (1 / 2 : ℝ) • (a * b) = 0 := by
    simp only [smul_eq_mul]
    ring
  rw [hzero, hurleyPirotLiteralMinFn_zero, hval_pos] at hmid
  simp only [smul_eq_mul, mul_zero, add_zero] at hmid
  linarith

/-- Concrete counterexample (`c = 1`, `a = 1`, `b = 2`) showing that there exist parameters
`0 < c`, `0 < a`, and `1 < b` for which `Real.hurleyPirotLiteralMinFn c a b` is not convex on
`ℝ`. -/
theorem exists_pos_not_convexOn_univ_hurleyPirotLiteralMinFn :
    ∃ c a b : ℝ, 0 < c ∧ 0 < a ∧ 1 < b ∧
      ¬ ConvexOn ℝ Set.univ (hurleyPirotLiteralMinFn c a b) :=
  ⟨1, 1, 2, zero_lt_one, zero_lt_one, one_lt_two,
    not_convexOn_univ_hurleyPirotLiteralMinFn zero_lt_one zero_lt_one one_lt_two⟩

/-! ### Repaired `\max` function and evaluation API -/

/-- The repaired convex function `z ↦ max 0 (c * z * (1 - 1 / b) ^ (a * b / z))` on `ℝ`. -/
noncomputable def hurleyPirotConvexFn (c a b z : ℝ) : ℝ :=
  max 0 (c * z * (1 - 1 / b) ^ (a * b / z))

/-- Definitional unfolding of `Real.hurleyPirotConvexFn`. -/
theorem hurleyPirotConvexFn_def (c a b z : ℝ) :
    hurleyPirotConvexFn c a b z = max 0 (c * z * (1 - 1 / b) ^ (a * b / z)) :=
  rfl

/-- `Real.hurleyPirotConvexFn` is nonnegative everywhere on `ℝ`. -/
theorem hurleyPirotConvexFn_nonneg (c a b z : ℝ) :
    0 ≤ hurleyPirotConvexFn c a b z :=
  le_max_left 0 _

/-- `Real.hurleyPirotConvexFn` vanishes at `0`. -/
@[simp, grind =]
theorem hurleyPirotConvexFn_zero (c a b : ℝ) :
    hurleyPirotConvexFn c a b 0 = 0 := by
  simp [hurleyPirotConvexFn]

/-- For `0 ≤ c`, `1 < b`, and `z ≤ 0`, `Real.hurleyPirotConvexFn c a b z` vanishes. -/
theorem hurleyPirotConvexFn_of_nonpos {c a b z : ℝ}
    (hc : 0 ≤ c) (hb : 1 < b) (hz : z ≤ 0) :
    hurleyPirotConvexFn c a b z = 0 := by
  rw [hurleyPirotConvexFn_def, max_eq_left_iff]
  have hpow : 0 ≤ (1 - 1 / b) ^ (a * b / z) :=
    Real.rpow_nonneg (one_sub_one_div_pos hb).le (a * b / z)
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc hz) hpow

/-- For `0 ≤ c`, `1 < b`, and `0 < z`, `hurleyPirotConvexFn c a b z` equals
`c * z * (1 - 1 / b) ^ (a * b / z)`. -/
theorem hurleyPirotConvexFn_of_pos {c a b z : ℝ}
    (hc : 0 ≤ c) (hb : 1 < b) (hz : 0 < z) :
    hurleyPirotConvexFn c a b z = c * z * (1 - 1 / b) ^ (a * b / z) := by
  rw [hurleyPirotConvexFn_def, max_eq_right_iff]
  have hpow : 0 ≤ (1 - 1 / b) ^ (a * b / z) :=
    Real.rpow_nonneg (one_sub_one_div_pos hb).le (a * b / z)
  exact mul_nonneg (mul_nonneg hc hz.le) hpow

/-- For `0 < c`, `1 < b`, and `0 < z`, `hurleyPirotConvexFn c a b z` is strictly positive. -/
theorem hurleyPirotConvexFn_pos {c a b z : ℝ}
    (hc : 0 < c) (hb : 1 < b) (hz : 0 < z) :
    0 < hurleyPirotConvexFn c a b z := by
  rw [hurleyPirotConvexFn_of_pos hc.le hb hz]
  exact mul_pos (mul_pos hc hz) (Real.rpow_pos_of_pos (one_sub_one_div_pos hb) (a * b / z))

/-- Piecewise characterization of `Real.hurleyPirotConvexFn c a b z` for `0 ≤ c` and `1 < b`. -/
theorem hurleyPirotConvexFn_eq_ite {c a b z : ℝ} (hc : 0 ≤ c) (hb : 1 < b) :
    hurleyPirotConvexFn c a b z =
      if 0 < z then c * z * (1 - 1 / b) ^ (a * b / z) else 0 := by
  split_ifs with hz
  · exact hurleyPirotConvexFn_of_pos hc hb hz
  · exact hurleyPirotConvexFn_of_nonpos hc hb (not_lt.mp hz)

private lemma hurleyPirotConvexFn_eq_mul_expPerspective {c a b : ℝ} (hc : 0 ≤ c) (hb : 1 < b) :
    hurleyPirotConvexFn c a b =
      fun z ↦ c * expPerspective (-a * b * Real.log (1 - 1 / b)) z := by
  funext z
  rw [hurleyPirotConvexFn_eq_ite hc hb]
  unfold expPerspective
  split_ifs with hz
  · rw [Real.rpow_def_of_pos (one_sub_one_div_pos hb) (a * b / z)]
    have hexp_arg :
        Real.log (1 - 1 / b) * (a * b / z) = -(-a * b * Real.log (1 - 1 / b)) / z := by ring
    rw [hexp_arg]
    ring
  · rw [mul_zero]

private lemma neg_mul_mul_log_one_sub_one_div_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 1 < b) :
    0 ≤ -a * b * Real.log (1 - 1 / b) := by
  have hb0 : 0 ≤ b := (zero_lt_one.trans hb).le
  have hlog : Real.log (1 - 1 / b) < 0 :=
    Real.log_neg (one_sub_one_div_pos hb) (one_sub_one_div_lt_one hb)
  have hneg_log : 0 ≤ -Real.log (1 - 1 / b) := by linarith
  calc
    0 ≤ a * b * (-Real.log (1 - 1 / b)) := mul_nonneg (mul_nonneg ha hb0) hneg_log
    _ = -a * b * Real.log (1 - 1 / b) := by ring

/-! ### Monotonicity, convexity, and finite uniform-average Jensen inequality -/

/-- For `0 ≤ c`, `0 ≤ a`, and `1 < b`, `Real.hurleyPirotConvexFn c a b` is monotone non-decreasing
on `ℝ`. -/
theorem monotone_hurleyPirotConvexFn {c a b : ℝ}
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 1 < b) :
    Monotone (hurleyPirotConvexFn c a b) := by
  rw [hurleyPirotConvexFn_eq_mul_expPerspective hc hb]
  exact (monotone_expPerspective (neg_mul_mul_log_one_sub_one_div_nonneg ha hb)).const_mul hc

/-- For `0 ≤ c`, `0 ≤ a`, and `1 < b`, `Real.hurleyPirotConvexFn c a b` is convex on `ℝ`. -/
theorem convexOn_univ_hurleyPirotConvexFn {c a b : ℝ}
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 1 < b) :
    ConvexOn ℝ Set.univ (hurleyPirotConvexFn c a b) := by
  rw [hurleyPirotConvexFn_eq_mul_expPerspective hc hb]
  exact (convexOn_univ_expPerspective (neg_mul_mul_log_one_sub_one_div_nonneg ha hb)).smul hc

/-- For `0 ≤ c`, `0 ≤ a`, and `1 < b`, `Real.hurleyPirotConvexFn c a b` is convex on `(0, +∞)`. -/
theorem convexOn_Ioi_hurleyPirotConvexFn {c a b : ℝ}
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 1 < b) :
    ConvexOn ℝ (Set.Ioi 0) (hurleyPirotConvexFn c a b) :=
  (convexOn_univ_hurleyPirotConvexFn hc ha hb).subset (Set.subset_univ _) (convex_Ioi 0)

/-- For all `0 < c`, `0 < a`, and `1 < b`, the function
`z ↦ max 0 (c * z * (1 - 1 / b) ^ (a * b / z))` is convex on `ℝ`. -/
theorem convexOn_univ_max_zero_mul_rpow_div {c a b : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hb : 1 < b) :
    ConvexOn ℝ Set.univ (fun z : ℝ ↦ max 0 (c * z * (1 - 1 / b) ^ (a * b / z))) :=
  convexOn_univ_hurleyPirotConvexFn hc.le ha.le hb

/-- Finite uniform-average Jensen inequality for `Real.hurleyPirotConvexFn`: for any nonempty
finite set `S`, function `g : ι → ℝ`, and parameters `0 ≤ c`, `0 ≤ a`, and `1 < b`, the value at
the empirical average `(∑ i ∈ S, g i) / #S` is at most the empirical average of the values. -/
theorem hurleyPirotConvexFn_sum_div_card_le {ι : Type*} {S : Finset ι}
    (hS : S.Nonempty) (g : ι → ℝ) {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 1 < b) :
    hurleyPirotConvexFn c a b ((∑ i ∈ S, g i) / #S) ≤
      (∑ i ∈ S, hurleyPirotConvexFn c a b (g i)) / #S := by
  have hcard_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS.card_pos
  have hcard_ne : (#S : ℝ) ≠ 0 := hcard_pos.ne'
  have hw_nonneg : ∀ i ∈ S, (0 : ℝ) ≤ (1 : ℝ) / #S := fun _ _ ↦ by positivity
  have hw_sum : ∑ _ ∈ S, (1 : ℝ) / #S = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcard_ne]
  have hjensen := (convexOn_univ_hurleyPirotConvexFn hc ha hb).map_sum_le
    hw_nonneg hw_sum (fun i _ ↦ Set.mem_univ (g i))
  have hlhs : (∑ i ∈ S, ((1 : ℝ) / #S) • g i) = (∑ i ∈ S, g i) / #S := by
    simp_rw [smul_eq_mul]
    rw [← Finset.mul_sum, one_div_mul_eq_div]
  have hrhs :
      (∑ i ∈ S, ((1 : ℝ) / #S) • hurleyPirotConvexFn c a b (g i)) =
        (∑ i ∈ S, hurleyPirotConvexFn c a b (g i)) / #S := by
    simp_rw [smul_eq_mul]
    rw [← Finset.mul_sum, one_div_mul_eq_div]
  rwa [hlhs, hrhs] at hjensen

end Papers.arxiv_2309_10876
