module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiehong Zhao, Miaokun Wang, "A lower bound
   for the beta function", arXiv:2305.02754, https://arxiv.org/abs/2305.02754. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02754.DiagonalAndCaseOne

/-!
# Section 3, Case 2: Directional Derivative Difference and Interior Positivity

Formalizes Section 3, Case 2 (`0 < x < 1 / 5`, `x ≤ y ≤ 1 - x`) of Tiehong Zhao and Miaokun
Wang, *A lower bound for the beta function* (`arXiv:2305.02754v1`), lines 348–433, strictly
inside `namespace Papers.arxiv_2305_02754`.

## Main declarations

- `betaLowerGradDiff`, `betaLowerGradDiff_def`, `betaLowerGradDiff_diag`,
  `betaLowerGradDiff_skew`, `betaLowerGradDiff_zero_zero`, `betaLowerGradDiff_zero_one`:
  directional derivative difference `G(x, y) = \partial_x F(x, y) - \partial_y F(x, y)` from
  `\eqref{pr-4}`.
- `hasDerivAt_betaLowerGradDiff_left`, `hasDerivAt_betaLowerGradDiff_right`,
  `strictMonoOn_partial_left_betaLowerGradDiff`,
  `strictMonoOn_partial_right_betaLowerGradDiff`: partial derivatives (`\eqref{pr-5}`) and
  mixed-partial monotonicity of `\partial_x G` and `\partial_y G`.
- `subcaseAGradLower`, `subcaseAGradLower_pos`, `betaLowerGradDiff_pos_subcaseA`,
  `betaLowerGradDiff_pos_subcaseB`, `betaLowerGradDiff_pos_subcaseC`, `betaLowerGradDiff_pos`:
  strict positivity `G(x, y) > 0` across Subcases A, B, and C.
- `betaLowerDiff_zero_left`, `betaLowerDiff_zero_right`, `betaLowerDiff_boundary_one_fifth`,
  `betaLowerDiff_pos_case_two`: boundary behavior on `\partial D` and strict positivity
  `F(x, y) > 0` for `0 < x < 1 / 5` and `x ≤ y ≤ 1 - x`.

## Source correspondence

- `main.tex`:
  - Section 3, Case 2 (`\label{pr-4}`–`\label{pr-6}`, lines 348–433): `betaLowerGradDiff`,
    Subcases A–C, boundary properties `(i)–(iv)`, and `betaLowerDiff_pos_case_two`.

## Formalization notes

- Section 3, Case 2 property `(iv)` (`main.tex:426`) prints `1/5 ≤ x ≤ 4/5` for the range of
  `y` in `F(1/5, y) > 0`; formalized with the intended `y` variable in
  `betaLowerDiff_boundary_one_fifth`.
-/

@[expose] public section

namespace Papers.arxiv_2305_02754

open Filter Set
open scoped Topology

/-- Directional derivative difference
`G(x, y) = \partial_x F(x, y) - \partial_y F(x, y)` from Section 3, Case 2 (`\eqref{pr-4}`). -/
noncomputable def betaLowerGradDiff (x y : ℝ) : ℝ :=
  Real.digamma (x + 1) - Real.digamma (y + 1) - 2 * (x - y) / (1 + x + y - 2 * x * y)

/-- Definitional unfolding of `betaLowerGradDiff`. -/
lemma betaLowerGradDiff_def (x y : ℝ) :
    betaLowerGradDiff x y =
      Real.digamma (x + 1) - Real.digamma (y + 1) - 2 * (x - y) / (1 + x + y - 2 * x * y) :=
  rfl

/-- Diagonal vanishing `G(x, x) = 0`. -/
lemma betaLowerGradDiff_diag (x : ℝ) : betaLowerGradDiff x x = 0 := by
  dsimp only [betaLowerGradDiff]
  simp

/-- Skew-symmetry `G(x, y) = -G(y, x)`. -/
lemma betaLowerGradDiff_skew (x y : ℝ) : betaLowerGradDiff x y = -betaLowerGradDiff y x := by
  dsimp only [betaLowerGradDiff]
  have h1 : 1 + x + y - 2 * x * y = 1 + y + x - 2 * y * x := by ring
  have h2 : 2 * (x - y) = -(2 * (y - x)) := by ring
  rw [h1, h2]
  ring

/-- Boundary value `G(0, 0) = 0`. -/
lemma betaLowerGradDiff_zero_zero : betaLowerGradDiff 0 0 = 0 :=
  betaLowerGradDiff_diag 0

/-- Boundary value `G(0, 1) = 0`. -/
lemma betaLowerGradDiff_zero_one : betaLowerGradDiff 0 1 = 0 := by
  dsimp only [betaLowerGradDiff]
  have h2 : Real.digamma 2 = Real.digamma 1 + 1 := by
    have h := Real.digamma_apply_add_one (x := (1 : ℝ))
      (fun m : ℕ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
    norm_num at h
    linarith
  norm_num [h2]

private lemma one_add_sub_two_mul_pos' {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 < 1 + x + y - 2 * x * y := by
  have hxy : x * y ≤ 1 := by nlinarith
  have h1 : 0 ≤ 1 - x * y := sub_nonneg.mpr hxy
  have h2 : 0 ≤ x * (1 - y) := mul_nonneg hx0 (sub_nonneg.mpr hy1)
  have hid : 1 + x + y - 2 * x * y = (1 - x * y) + x * (1 - y) + y := by ring
  rw [hid]
  rcases hy0.eq_or_lt with rfl | hy_pos
  · simp; linarith
  · linarith

/-- Algebraic identity expressing `G(x, y)` as `\partial_x F(x, y) - \partial_y F(x, y)`. -/
lemma betaLowerGradDiff_eq_partial_sub {x y : ℝ} (hsum : 1 + x + y ≠ 0) :
    betaLowerGradDiff x y =
      (Real.digamma (x + 1) - Real.digamma (x + y + 1) +
        2 * y * (1 + y) / ((1 + x + y) * (1 + x + y - 2 * x * y))) -
      (Real.digamma (y + 1) - Real.digamma (x + y + 1) +
        2 * x * (1 + x) / ((1 + x + y) * (1 + x + y - 2 * x * y))) := by
  dsimp only [betaLowerGradDiff]
  have hdig : Real.digamma (x + 1) - Real.digamma (y + 1) =
      (Real.digamma (x + 1) - Real.digamma (x + y + 1)) -
        (Real.digamma (y + 1) - Real.digamma (x + y + 1)) := by ring
  rw [hdig]
  by_cases h2 : 1 + x + y - 2 * x * y = 0
  · simp [h2]
  · field_simp [hsum, h2]
    ring

/-- Partial derivative `\partial_x G(x, y)` (`\eqref{pr-5}`). -/
theorem hasDerivAt_betaLowerGradDiff_left {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    HasDerivAt (fun t : ℝ ↦ betaLowerGradDiff t y)
      (Real.polygamma 1 (x + 1) -
        2 * (1 + 2 * y - 2 * y ^ 2) / (1 + x + y - 2 * x * y) ^ 2) x := by
  have hden : 0 < 1 + x + y - 2 * x * y := one_add_sub_two_mul_pos' hx0 hx1 hy0 hy1
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.digamma (t + 1)) (Real.polygamma 1 (x + 1)) x := by
    have hd := (Real.differentiableAt_polygamma 0
      (fun k : ℕ ↦ (by linarith [Nat.cast_nonneg (α := ℝ) k] : (x + 1) + (k : ℝ) ≠ 0))).hasDerivAt
    have hpg0 : Real.polygamma 0 = Real.digamma := funext Real.polygamma_zero
    rw [← Real.polygamma_succ, hpg0] at hd
    have hcomp : HasDerivAt (fun t : ℝ ↦ Real.digamma (t + 1)) (Real.polygamma 1 (x + 1) * 1) x :=
      hd.comp x ((hasDerivAt_id x).add_const (1 : ℝ))
    rwa [mul_one] at hcomp
  have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * (t - y) / (1 + t + y - 2 * t * y))
      (2 * (1 + 2 * y - 2 * y ^ 2) / (1 + x + y - 2 * x * y) ^ 2) x := by
    have hnum : HasDerivAt (fun t : ℝ ↦ 2 * (t - y)) 2 x := by
      simpa using ((hasDerivAt_id x).sub_const y).const_mul (2 : ℝ)
    have hden' : HasDerivAt (fun t : ℝ ↦ 1 + t + y - 2 * t * y) (1 - 2 * y) x := by
      have ha : HasDerivAt (fun t : ℝ ↦ 1 + t + y) 1 x := by
        simpa using ((hasDerivAt_id x).const_add (1 : ℝ)).add_const y
      have hb : HasDerivAt (fun t : ℝ ↦ 2 * t * y) (2 * y) x := by
        simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).mul_const y
      exact (ha.sub hb).congr_deriv (by ring)
    refine (hnum.div hden' hden.ne').congr_deriv ?_
    field_simp [hden.ne']
    ring
  exact ((hd1.sub (hasDerivAt_const x (Real.digamma (y + 1)))).sub hd2).congr_deriv (by ring)

/-- Partial derivative `\partial_y G(x, y)`. -/
theorem hasDerivAt_betaLowerGradDiff_right {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    HasDerivAt (fun t : ℝ ↦ betaLowerGradDiff x t)
      (-Real.polygamma 1 (y + 1) +
        2 * (1 + 2 * x - 2 * x ^ 2) / (1 + x + y - 2 * x * y) ^ 2) y := by
  have h := hasDerivAt_betaLowerGradDiff_left hy0 hy1 hx0 hx1
  have hcongr : (fun t : ℝ ↦ betaLowerGradDiff x t) = (fun t : ℝ ↦ -betaLowerGradDiff t x) := by
    ext t; exact betaLowerGradDiff_skew x t
  rw [hcongr]
  refine h.neg.congr_deriv ?_
  have h1 : 1 + y + x - 2 * y * x = 1 + x + y - 2 * x * y := by ring
  rw [h1]
  ring

private lemma hasDerivAt_neg_two_quad_div {x y : ℝ} (hden : 1 + x + y - 2 * x * y ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ -(2 * (1 + 2 * t - 2 * t ^ 2) / (1 + x + t - 2 * x * t) ^ 2))
      (12 * (y - x) / (1 + x + y - 2 * x * y) ^ 3) y := by
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * (1 + 2 * t - 2 * t ^ 2)) (4 - 8 * y) y := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t) 2 y := by
      simpa using ((hasDerivAt_id y).const_mul (2 : ℝ)).add_const (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (4 * y) y := by
      simpa [mul_assoc] using ((hasDerivAt_pow 2 y).const_mul (2 : ℝ)).congr_deriv (by ring)
    refine ((h1.sub h2).const_mul (2 : ℝ)).congr_deriv ?_
    ring
  have hden_lin : HasDerivAt (fun t : ℝ ↦ 1 + x + t - 2 * x * t) (1 - 2 * x) y := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + x + t) 1 y :=
      (hasDerivAt_id y).const_add (1 + x)
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * x * t) (2 * x) y := by
      simpa using (hasDerivAt_id y).const_mul (2 * x)
    exact (h1.sub h2).congr_deriv (by ring)
  have hden_sq : HasDerivAt (fun t : ℝ ↦ (1 + x + t - 2 * x * t) ^ 2)
      (2 * (1 + x + y - 2 * x * y) * (1 - 2 * x)) y := by
    have hcomp : HasDerivAt ((fun u : ℝ ↦ u ^ 2) ∘ fun t : ℝ ↦ 1 + x + t - 2 * x * t)
        ((2 : ℕ) * (1 + x + y - 2 * x * y) ^ (2 - 1) * (1 - 2 * x)) y :=
      (hasDerivAt_pow 2 (1 + x + y - 2 * x * y)).comp y hden_lin
    simpa [Function.comp_def, mul_assoc] using hcomp
  refine (hnum.div hden_sq (pow_ne_zero 2 hden)).neg.congr_deriv ?_
  field_simp [hden]
  ring

/-- For fixed `x ∈ [0, 1)`, `y ↦ \partial_x G(x, y)` is strictly increasing on `[x, 1]`. -/
theorem strictMonoOn_partial_left_betaLowerGradDiff {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    StrictMonoOn (fun y : ℝ ↦ Real.polygamma 1 (x + 1) -
      2 * (1 + 2 * y - 2 * y ^ 2) / (1 + x + y - 2 * x * y) ^ 2) (Icc x 1) := by
  have hmono : StrictMonoOn
      (fun y : ℝ ↦ -(2 * (1 + 2 * y - 2 * y ^ 2) / (1 + x + y - 2 * x * y) ^ 2)) (Icc x 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc x 1)
      (fun y hy ↦ (hasDerivAt_neg_two_quad_div
        (one_add_sub_two_mul_pos' hx0 hx1.le
          (hx0.trans hy.1) hy.2).ne').continuousAt.continuousWithinAt)
      (fun y hy ↦ ?_)
    rw [interior_Icc] at hy
    have hden := one_add_sub_two_mul_pos' hx0 hx1.le (hx0.trans hy.1.le) hy.2.le
    rw [(hasDerivAt_neg_two_quad_div hden.ne').deriv]
    exact div_pos (by linarith [hy.1]) (pow_pos hden 3)
  intro a ha b hb hab
  have hlt := hmono ha hb hab
  dsimp only at hlt ⊢
  linarith

/-- For fixed `y ∈ (0, 1]`, `x ↦ \partial_y G(x, y)` is strictly increasing on `[0, y]`. -/
theorem strictMonoOn_partial_right_betaLowerGradDiff {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    StrictMonoOn (fun x : ℝ ↦ -Real.polygamma 1 (y + 1) +
      2 * (1 + 2 * x - 2 * x ^ 2) / (1 + x + y - 2 * x * y) ^ 2) (Icc 0 y) := by
  have hmono : StrictMonoOn
      (-fun x : ℝ ↦ -(2 * (1 + 2 * x - 2 * x ^ 2) / (1 + y + x - 2 * y * x) ^ 2)) (Icc 0 y) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 y)
      (fun x hx ↦ (hasDerivAt_neg_two_quad_div
        (one_add_sub_two_mul_pos' hy0.le hy1 hx.1
          (hx.2.trans hy1)).ne').neg.continuousAt.continuousWithinAt)
      (fun x hx ↦ ?_)
    rw [interior_Icc] at hx
    have hden := one_add_sub_two_mul_pos' hy0.le hy1 hx.1.le (hx.2.le.trans hy1)
    rw [(hasDerivAt_neg_two_quad_div (x := y) (y := x) hden.ne').neg.deriv, ← neg_div]
    exact div_pos (by linarith [hx.2] : 0 < -(12 * (x - y))) (pow_pos hden 3)
  intro a ha b hb hab
  have hlt := hmono ha hb hab
  dsimp only [Pi.neg_apply] at hlt ⊢
  rw [neg_neg, neg_neg] at hlt
  have h1 : 1 + y + a - 2 * y * a = 1 + a + y - 2 * a * y := by ring
  have h2 : 1 + y + b - 2 * y * b = 1 + b + y - 2 * b * y := by ring
  rw [h1, h2] at hlt
  linarith

/-- Auxiliary function `g(x) = \partial_x G(x, x + 9 / 25)` from Subcase A (`\eqref{pr-6}`). -/
noncomputable def subcaseAGradLower (x : ℝ) : ℝ :=
  Real.polygamma 1 (x + 1) -
    (913 + 350 * x - 1250 * x ^ 2) / (2 * (17 + 16 * x - 25 * x ^ 2) ^ 2)

/-- Definitional unfolding of `subcaseAGradLower`. -/
lemma subcaseAGradLower_def (x : ℝ) :
    subcaseAGradLower x =
      Real.polygamma 1 (x + 1) -
        (913 + 350 * x - 1250 * x ^ 2) / (2 * (17 + 16 * x - 25 * x ^ 2) ^ 2) :=
  rfl

private lemma quad17_pos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 5) :
    0 < 17 + 16 * x - 25 * x ^ 2 := by
  nlinarith

/-- Evaluation of `\partial_x G(x, x + 9 / 25)` equals `g(x)`. -/
lemma partial_left_betaLowerGradDiff_shift (x : ℝ) :
    Real.polygamma 1 (x + 1) -
      2 * (1 + 2 * (x + 9 / 25) - 2 * (x + 9 / 25) ^ 2) /
        (1 + x + (x + 9 / 25) - 2 * x * (x + 9 / 25)) ^ 2 =
      subcaseAGradLower x := by
  dsimp only [subcaseAGradLower]
  congr 1
  have h0 : 1 + x + (x + 9 / 25) - 2 * x * (x + 9 / 25) =
      2 * (17 + 16 * x - 25 * x ^ 2) / 25 := by ring
  rw [h0]
  by_cases h : 17 + 16 * x - 25 * x ^ 2 = 0
  · simp [h]
  · rw [div_eq_div_iff (pow_ne_zero 2 (div_ne_zero (mul_ne_zero two_ne_zero h) (by norm_num)))
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 h))]
    ring

/-- Derivative of `g(x)` on `[0, 1 / 5]`. -/
theorem hasDerivAt_subcaseAGradLower {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 5) :
    HasDerivAt subcaseAGradLower
      (Real.polygamma 2 (x + 1) +
        (11633 - 21600 * x - 13125 * x ^ 2 + 31250 * x ^ 3) /
          (17 + 16 * x - 25 * x ^ 2) ^ 3) x := by
  have hq : 0 < 17 + 16 * x - 25 * x ^ 2 := quad17_pos hx0 hx1
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.polygamma 1 (t + 1)) (Real.polygamma 2 (x + 1)) x := by
    have hd := (Real.differentiableAt_polygamma 1
      (fun k : ℕ ↦ (by linarith [Nat.cast_nonneg (α := ℝ) k] : (x + 1) + (k : ℝ) ≠ 0))).hasDerivAt
    rw [← Real.polygamma_succ] at hd
    have hcomp : HasDerivAt (fun t : ℝ ↦ Real.polygamma 1 (t + 1))
        (Real.polygamma 2 (x + 1) * 1) x :=
      hd.comp x ((hasDerivAt_id x).add_const (1 : ℝ))
    rwa [mul_one] at hcomp
  have hd2 : HasDerivAt
      (fun t : ℝ ↦ (913 + 350 * t - 1250 * t ^ 2) / (2 * (17 + 16 * t - 25 * t ^ 2) ^ 2))
      (-((11633 - 21600 * x - 13125 * x ^ 2 + 31250 * x ^ 3) /
        (17 + 16 * x - 25 * x ^ 2) ^ 3)) x := by
    have hnum : HasDerivAt (fun t : ℝ ↦ 913 + 350 * t - 1250 * t ^ 2) (350 - 2500 * x) x := by
      have ha : HasDerivAt (fun t : ℝ ↦ 913 + 350 * t) 350 x := by
        simpa using ((hasDerivAt_id x).const_mul (350 : ℝ)).const_add (913 : ℝ)
      have hb : HasDerivAt (fun t : ℝ ↦ 1250 * t ^ 2) (2500 * x) x := by
        simpa [mul_assoc] using ((hasDerivAt_pow 2 x).const_mul (1250 : ℝ)).congr_deriv (by ring)
      exact ha.sub hb
    have hbase : HasDerivAt (fun t : ℝ ↦ 17 + 16 * t - 25 * t ^ 2) (16 - 50 * x) x := by
      have ha : HasDerivAt (fun t : ℝ ↦ 17 + 16 * t) 16 x := by
        simpa using ((hasDerivAt_id x).const_mul (16 : ℝ)).const_add (17 : ℝ)
      have hb : HasDerivAt (fun t : ℝ ↦ 25 * t ^ 2) (50 * x) x := by
        simpa [mul_assoc] using ((hasDerivAt_pow 2 x).const_mul (25 : ℝ)).congr_deriv (by ring)
      exact ha.sub hb
    have hden : HasDerivAt (fun t : ℝ ↦ 2 * (17 + 16 * t - 25 * t ^ 2) ^ 2)
        (4 * (17 + 16 * x - 25 * x ^ 2) * (16 - 50 * x)) x := by
      have hsq := (hasDerivAt_pow 2 (17 + 16 * x - 25 * x ^ 2)).comp x hbase
      refine (hsq.const_mul (2 : ℝ)).congr_deriv ?_
      ring
    refine (hnum.div hden (mul_ne_zero two_ne_zero (pow_ne_zero 2 hq.ne'))).congr_deriv ?_
    field_simp [hq.ne']
    ring
  exact (hd1.sub hd2).congr_deriv (by ring)

private lemma polygamma_one_six_fifths_gt : (7775 : ℝ) / 6144 < Real.polygamma 1 (6 / 5) := by
  have hsum := Real.hasSum_polygamma_of_pos (by omega : 1 ≤ 1) (by norm_num : (0 : ℝ) < 6 / 5)
  have hsum_simp : HasSum (fun k : ℕ ↦ 1 / ((6 : ℝ) / 5 + (k : ℝ)) ^ 2)
      (Real.polygamma 1 (6 / 5)) := by
    refine hsum.congr_fun fun k ↦ ?_
    norm_num [Nat.factorial]
  have htel : HasSum (fun k : ℕ ↦ 1 / ((6 : ℝ) / 5 + (k : ℝ)) - 1 / ((6 : ℝ) / 5 + (k : ℝ) + 1))
      (1 / ((6 : ℝ) / 5 + 0)) := by
    have hlim : Tendsto (fun n : ℕ ↦ 1 / ((6 : ℝ) / 5 + (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left atTop ((6 : ℝ) / 5) tendsto_natCast_atTop_atTop)
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hpos1 : 0 < (6 : ℝ) / 5 + k := by linarith
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le hpos1 (le_add_of_nonneg_right zero_le_one)) _).mpr ?_
    have hpart : ∀ n : ℕ,
        ∑ k ∈ Finset.range n, (1 / ((6 : ℝ) / 5 + (k : ℝ)) - 1 / ((6 : ℝ) / 5 + (k : ℝ) + 1)) =
          1 / ((6 : ℝ) / 5 + 0) - 1 / ((6 : ℝ) / 5 + (n : ℝ)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    simp_rw [hpart]
    simpa using tendsto_const_nhds.sub hlim
  have hshift := (hasSum_nat_add_iff' 25).mpr htel
  have htail_lt : ∑' k : ℕ, (1 / ((6 : ℝ) / 5 + (k : ℝ) + 25) -
      1 / ((6 : ℝ) / 5 + (k : ℝ) + 25 + 1)) <
      ∑' k : ℕ, 1 / ((6 : ℝ) / 5 + ((k + 25 : ℕ) : ℝ)) ^ 2 := by
    have hsumm1 : Summable (fun k : ℕ ↦ 1 / ((6 : ℝ) / 5 + (k : ℝ) + 25) -
        1 / ((6 : ℝ) / 5 + (k : ℝ) + 25 + 1)) := by
      convert hshift.summable using 1
      ext k; push_cast; ring
    have hsumm2 : Summable (fun k : ℕ ↦ 1 / ((6 : ℝ) / 5 + ((k + 25 : ℕ) : ℝ)) ^ 2) :=
      (summable_nat_add_iff 25).mpr hsum_simp.summable
    refine hsumm1.tsum_lt_tsum (fun k ↦ ?_) (i := 0) ?_ hsumm2
    · push_cast
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : 0 < (6 : ℝ) / 5 + k + 25 := by linarith
      have h2 : 0 < (6 : ℝ) / 5 + k + 25 + 1 := by linarith
      have heq : 1 / ((6 : ℝ) / 5 + k + 25) - 1 / ((6 : ℝ) / 5 + k + 25 + 1) =
          1 / (((6 : ℝ) / 5 + k + 25) * ((6 : ℝ) / 5 + k + 25 + 1)) := by
        field_simp [h1.ne', h2.ne']; ring
      rw [heq]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    · push_cast
      norm_num
  have htel_val : ∑' k : ℕ, (1 / ((6 : ℝ) / 5 + (k : ℝ) + 25) -
      1 / ((6 : ℝ) / 5 + (k : ℝ) + 25 + 1)) = 1 / ((6 : ℝ) / 5 + 25) := by
    have heq : (fun k : ℕ ↦ 1 / ((6 : ℝ) / 5 + ((k + 25 : ℕ) : ℝ)) -
        1 / ((6 : ℝ) / 5 + ((k + 25 : ℕ) : ℝ) + 1)) =
        (fun k : ℕ ↦ 1 / ((6 : ℝ) / 5 + (k : ℝ) + 25) -
          1 / ((6 : ℝ) / 5 + (k : ℝ) + 25 + 1)) := by
      ext k; push_cast; ring
    rw [← heq, hshift.tsum_eq]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hsplit := hsum_simp.summable.sum_add_tsum_nat_add 25
  rw [hsum_simp.tsum_eq] at hsplit
  have hfin : (7775 : ℝ) / 6144 <
      (∑ k ∈ Finset.range 25, 1 / ((6 : ℝ) / 5 + (k : ℝ)) ^ 2) + 1 / ((6 : ℝ) / 5 + 25) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  linarith

/-- Positivity `g(1 / 5) > 0` (`g(1 / 5) = 0.001914...`). -/
theorem subcaseAGradLower_one_fifth_pos : 0 < subcaseAGradLower (1 / 5) := by
  dsimp only [subcaseAGradLower]
  have h1 : (1 : ℝ) / 5 + 1 = 6 / 5 := by norm_num
  have h2 : (913 + 350 * ((1 : ℝ) / 5) - 1250 * ((1 : ℝ) / 5) ^ 2) /
      (2 * (17 + 16 * ((1 : ℝ) / 5) - 25 * ((1 : ℝ) / 5) ^ 2) ^ 2) = 7775 / 6144 := by norm_num
  rw [h1, h2]
  linarith [polygamma_one_six_fifths_gt]

/-- Strict positivity `g(x) > 0` for all `x ∈ (0, 1 / 5]`. -/
theorem subcaseAGradLower_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 5) :
    0 < subcaseAGradLower x := by
  by_cases hx_le : x ≤ 3 / 20
  · have hyang := Real.yangTrigammaApprox_four_fifths_lt_polygamma_one hx0
    rw [Real.yangTrigammaApprox_four_fifths] at hyang
    have hp0 := zhaoWangP0_pos ⟨hx0.le, hx_le⟩
    have hd1 : 0 < 17 + 16 * x - 25 * x ^ 2 := quad17_pos hx0.le hx1
    have hd2 : 0 < 17 + 15 * x + 15 * x ^ 2 := by positivity
    have hd3 : 0 < 11 + 36 * x + 36 * x ^ 2 := by positivity
    have hid :
        3 * (1 + 2 * x) * (199 + 180 * x + 180 * x ^ 2) /
            (2 * (17 + 15 * x + 15 * x ^ 2) * (11 + 36 * x + 36 * x ^ 2)) -
          (913 + 350 * x - 1250 * x ^ 2) / (2 * (17 + 16 * x - 25 * x ^ 2) ^ 2) =
        (zhaoWangP0 x + 307230 * x ^ 5 + 823500 * x ^ 6 + 675000 * x ^ 7) /
          (2 * (17 + 15 * x + 15 * x ^ 2) * (17 + 16 * x - 25 * x ^ 2) ^ 2 *
            (11 + 36 * x + 36 * x ^ 2)) := by
      rw [zhaoWangP0_def, div_sub_div _ _ (by positivity) (by positivity),
        div_eq_div_iff (by positivity) (by positivity)]
      ring
    have hrat_pos :
        0 < 3 * (1 + 2 * x) * (199 + 180 * x + 180 * x ^ 2) /
            (2 * (17 + 15 * x + 15 * x ^ 2) * (11 + 36 * x + 36 * x ^ 2)) -
          (913 + 350 * x - 1250 * x ^ 2) / (2 * (17 + 16 * x - 25 * x ^ 2) ^ 2) := by
      rw [hid]
      positivity
    dsimp only [subcaseAGradLower]
    linarith
  · push Not at hx_le
    rcases hx1.eq_or_lt with rfl | hx_lt
    · exact subcaseAGradLower_one_fifth_pos
    · have hanti : StrictAntiOn subcaseAGradLower (Icc (1 / 10) (1 / 5)) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc (1 / 10) (1 / 5))
          (fun t ht ↦ (hasDerivAt_subcaseAGradLower
            (by linarith [ht.1]) ht.2).continuousAt.continuousWithinAt)
          (fun t ht ↦ ?_)
        rw [interior_Icc] at ht
        rw [(hasDerivAt_subcaseAGradLower (by linarith [ht.1]) ht.2.le).deriv]
        have hyang := Real.polygamma_two_lt_yangTetragammaApprox_four_fifths
          (by linarith [ht.1] : 0 < t)
        rw [Real.yangTetragammaApprox_four_fifths] at hyang
        have hp1 := zhaoWangP1_pos ⟨by linarith [ht.1], ht.2.le⟩
        have hd1 : 0 < 17 + 16 * t - 25 * t ^ 2 := quad17_pos (by linarith [ht.1]) ht.2.le
        have hd2 : 0 < 17 + 15 * t + 15 * t ^ 2 := by nlinarith [ht.1]
        have hd3 : 0 < 11 + 36 * t + 36 * t ^ 2 := by nlinarith [ht.1]
        have hid :
            -(3 * (46537 + 322206 * t + 784446 * t ^ 2 + 1118880 * t ^ 3 +
                1045440 * t ^ 4 + 583200 * t ^ 5 + 194400 * t ^ 6) /
              (2 * (17 + 15 * t + 15 * t ^ 2) ^ 2 * (11 + 36 * t + 36 * t ^ 2) ^ 2)) +
              (11633 - 21600 * t - 13125 * t ^ 2 + 31250 * t ^ 3) /
                (17 + 16 * t - 25 * t ^ 2) ^ 3 =
            -((127679911 * (10 * t - 1) + t * zhaoWangP1 t) /
              (2 * (17 + 15 * t + 15 * t ^ 2) ^ 2 * (17 + 16 * t - 25 * t ^ 2) ^ 3 *
                (11 + 36 * t + 36 * t ^ 2) ^ 2)) := by
          rw [zhaoWangP1_def, add_comm, ← sub_eq_add_neg,
            div_sub_div _ _ (by positivity) (by positivity), ← neg_div,
            div_eq_div_iff (by positivity) (by positivity)]
          ring
        have hrat_neg :
            -(3 * (46537 + 322206 * t + 784446 * t ^ 2 + 1118880 * t ^ 3 +
                1045440 * t ^ 4 + 583200 * t ^ 5 + 194400 * t ^ 6) /
              (2 * (17 + 15 * t + 15 * t ^ 2) ^ 2 * (11 + 36 * t + 36 * t ^ 2) ^ 2)) +
              (11633 - 21600 * t - 13125 * t ^ 2 + 31250 * t ^ 3) /
                (17 + 16 * t - 25 * t ^ 2) ^ 3 < 0 := by
          rw [hid]
          have ht0 : 0 < t := by linarith [ht.1]
          have h10t : 0 < 10 * t - 1 := by linarith [ht.1]
          exact neg_lt_zero.mpr (by positivity)
        linarith
      have hgt := hanti ⟨by linarith, hx_lt.le⟩ ⟨by norm_num, le_rfl⟩ hx_lt
      linarith [subcaseAGradLower_one_fifth_pos]

/-- Second derivative of `y ↦ G(0, y)` on `[0, 1]`. -/
theorem hasDerivAt_partial_right_betaLowerGradDiff_zero {y : ℝ} (hy0 : 0 ≤ y) :
    HasDerivAt (fun t : ℝ ↦ -Real.polygamma 1 (t + 1) + 2 / (1 + t) ^ 2)
      (-4 / (1 + y) ^ 3 - Real.polygamma 2 (y + 1)) y := by
  have hy1 : 0 < 1 + y := by linarith
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.polygamma 1 (t + 1)) (Real.polygamma 2 (y + 1)) y := by
    have hd := (Real.differentiableAt_polygamma 1
      (fun k : ℕ ↦ (by linarith [Nat.cast_nonneg (α := ℝ) k] : (y + 1) + (k : ℝ) ≠ 0))).hasDerivAt
    rw [← Real.polygamma_succ] at hd
    have hcomp : HasDerivAt (fun t : ℝ ↦ Real.polygamma 1 (t + 1))
        (Real.polygamma 2 (y + 1) * 1) y :=
      hd.comp y ((hasDerivAt_id y).add_const (1 : ℝ))
    rwa [mul_one] at hcomp
  have hd2 : HasDerivAt (fun t : ℝ ↦ 2 / (1 + t) ^ 2) (-4 / (1 + y) ^ 3) y := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 y := (hasDerivAt_id y).const_add (1 : ℝ)
    have hsq : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2) (2 * (1 + y)) y := by
      have hcomp : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2) ((2 : ℕ) * (1 + y) ^ (2 - 1) * 1) y :=
        (hasDerivAt_pow 2 (1 + y)).comp y hlin
      simpa using hcomp
    refine ((hasDerivAt_const y (2 : ℝ)).div hsq (pow_ne_zero 2 hy1.ne')).congr_deriv ?_
    field_simp [hy1.ne']
    ring
  exact (hd1.neg.add hd2).congr_deriv (by ring)

/-- Strict concavity of `y ↦ G(0, y)` on `[0, 1]`, implying `G(0, y) > 0` for all `y ∈ (0, 1)`. -/
theorem betaLowerGradDiff_zero_left_pos {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    0 < betaLowerGradDiff 0 y := by
  have hconc : StrictConcaveOn ℝ (Icc 0 1) (fun t : ℝ ↦ betaLowerGradDiff 0 t) := by
    refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 1)
      (fun t ht ↦ (hasDerivAt_betaLowerGradDiff_right
        le_rfl zero_le_one ht.1 ht.2).continuousAt.continuousWithinAt)
      (fun t ht ↦ ?_)
    rw [interior_Icc] at ht
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    have hderiv_eq : EqOn (deriv (fun s : ℝ ↦ betaLowerGradDiff 0 s))
        (fun s : ℝ ↦ -Real.polygamma 1 (s + 1) + 2 / (1 + s) ^ 2) (Ioo 0 1) := by
      intro s hs
      rw [(hasDerivAt_betaLowerGradDiff_right le_rfl zero_le_one hs.1.le hs.2.le).deriv]
      ring_nf
    rw [(hderiv_eq.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)).deriv_eq,
      (hasDerivAt_partial_right_betaLowerGradDiff_zero ht.1.le).deriv]
    have hyang := Real.yangTetragammaApprox_two_fifths_lt_polygamma_two ht.1
    rw [Real.yangTetragammaApprox_two_fifths] at hyang
    have hp2 := zhaoWangP2_pos ⟨ht.1.le, ht.2.le⟩
    have hd1 : 0 < 1 + t := by linarith [ht.1]
    have hd2 : 0 < 11 + 15 * t + 15 * t ^ 2 := by nlinarith [ht.1]
    have hd3 : 0 < 5 + 18 * t + 18 * t ^ 2 := by nlinarith [ht.1]
    have hid :
        -4 / (1 + t) ^ 3 -
          (-(3 * (4993 + 36546 * t + 110526 * t ^ 2 + 196560 * t ^ 3 + 219780 * t ^ 4 +
              145800 * t ^ 5 + 48600 * t ^ 6) /
            (2 * (11 + 15 * t + 15 * t ^ 2) ^ 2 * (5 + 18 * t + 18 * t ^ 2) ^ 2))) =
        -(zhaoWangP2 t /
          (2 * (1 + t) ^ 3 * (11 + 15 * t + 15 * t ^ 2) ^ 2 * (5 + 18 * t + 18 * t ^ 2) ^ 2)) := by
      rw [zhaoWangP2_def, sub_neg_eq_add, add_comm (-4 / (1 + t) ^ 3), neg_div,
        ← sub_eq_add_neg, div_sub_div _ _ (by positivity) (by positivity), ← neg_div,
        div_eq_div_iff (by positivity) (by positivity)]
      ring
    have hrat_neg :
        -4 / (1 + t) ^ 3 -
          (-(3 * (4993 + 36546 * t + 110526 * t ^ 2 + 196560 * t ^ 3 + 219780 * t ^ 4 +
              145800 * t ^ 5 + 48600 * t ^ 6) /
            (2 * (11 + 15 * t + 15 * t ^ 2) ^ 2 * (5 + 18 * t + 18 * t ^ 2) ^ 2))) < 0 := by
      rw [hid]
      exact neg_lt_zero.mpr (by positivity)
    linarith
  have h1 : (1 - y) * (0 : ℝ) + y * 1 = y := by ring
  have hpos := hconc.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (by norm_num)
    (sub_pos.mpr hy1) hy0 (by ring)
  simp only [smul_eq_mul] at hpos
  rw [h1, betaLowerGradDiff_zero_zero, betaLowerGradDiff_zero_one] at hpos
  linarith

/-- **Section 3, Case 2, Subcase A**: `G(x, y) > 0` for `0 < x < 1 / 5` and
`x + 9 / 25 ≤ y ≤ 1 - x`. -/
theorem betaLowerGradDiff_pos_subcaseA {x y : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1 / 5) (hy_lo : x + 9 / 25 ≤ y) (hy_hi : y ≤ 1 - x) :
    0 < betaLowerGradDiff x y := by
  have hy0 : 0 < y := by linarith
  have hy1 : y < 1 := by linarith
  have hmono : StrictMonoOn (fun t : ℝ ↦ betaLowerGradDiff t y) (Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x)
      (fun t ht ↦ (hasDerivAt_betaLowerGradDiff_left ht.1
        (by linarith [ht.2]) hy0.le hy1.le).continuousAt.continuousWithinAt)
      (fun t ht ↦ ?_)
    rw [interior_Icc] at ht
    rw [(hasDerivAt_betaLowerGradDiff_left ht.1.le (by linarith [ht.2]) hy0.le hy1.le).deriv]
    have hshift_le : t + 9 / 25 ≤ y := by linarith [ht.2]
    have hpart_ge : subcaseAGradLower t ≤
        Real.polygamma 1 (t + 1) -
          2 * (1 + 2 * y - 2 * y ^ 2) / (1 + t + y - 2 * t * y) ^ 2 := by
      rw [← partial_left_betaLowerGradDiff_shift t]
      exact (strictMonoOn_partial_left_betaLowerGradDiff ht.1.le (by linarith [ht.2])).monotoneOn
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith [ht.2], hy1.le⟩ hshift_le
    linarith [subcaseAGradLower_pos ht.1 (ht.2.le.trans hx1.le)]
  have hlt := hmono ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0
  linarith [betaLowerGradDiff_zero_left_pos hy0 hy1]

private lemma quad8_pos {y : ℝ} (hy0 : 9 / 25 ≤ y) (hy1 : y ≤ 14 / 25) :
    0 < 8 + 34 * y - 25 * y ^ 2 := by
  nlinarith

/-- Evaluation of `\partial_y G(y - 9 / 25, y)` in Subcase B. -/
lemma partial_right_betaLowerGradDiff_shift (y : ℝ) :
    -Real.polygamma 1 (y + 1) +
      2 * (1 + 2 * (y - 9 / 25) - 2 * (y - 9 / 25) ^ 2) /
        (1 + (y - 9 / 25) + y - 2 * (y - 9 / 25) * y) ^ 2 =
      (13 + 2150 * y - 1250 * y ^ 2) / (2 * (8 + 34 * y - 25 * y ^ 2) ^ 2) -
        Real.polygamma 1 (y + 1) := by
  rw [add_comm (-Real.polygamma 1 (y + 1)), sub_eq_add_neg]
  congr 1
  have h0 : 1 + (y - 9 / 25) + y - 2 * (y - 9 / 25) * y =
      2 * (8 + 34 * y - 25 * y ^ 2) / 25 := by ring
  rw [h0]
  by_cases h : 8 + 34 * y - 25 * y ^ 2 = 0
  · simp [h]
  · field_simp [h]
    ring

/-- Second derivative of `x ↦ G(x, 9 / 25)` on `[0, 1 / 5]`. -/
theorem hasDerivAt_partial_left_betaLowerGradDiff_nine_twentyFifths {x : ℝ} (hx0 : 0 ≤ x) :
    HasDerivAt
      (fun t : ℝ ↦ Real.polygamma 1 (t + 1) -
        2 * (1 + 2 * ((9 : ℝ) / 25) - 2 * ((9 : ℝ) / 25) ^ 2) /
          (1 + t + (9 : ℝ) / 25 - 2 * t * ((9 : ℝ) / 25)) ^ 2)
      (Real.polygamma 2 (x + 1) + 25564 / (34 + 7 * x) ^ 3) x := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.polygamma 1 (t + 1)) (Real.polygamma 2 (x + 1)) x := by
    have hd := (Real.differentiableAt_polygamma 1
      (fun k : ℕ ↦ (by linarith [Nat.cast_nonneg (α := ℝ) k] : (x + 1) + (k : ℝ) ≠ 0))).hasDerivAt
    rw [← Real.polygamma_succ] at hd
    have hcomp : HasDerivAt (fun t : ℝ ↦ Real.polygamma 1 (t + 1))
        (Real.polygamma 2 (x + 1) * 1) x :=
      hd.comp x ((hasDerivAt_id x).add_const (1 : ℝ))
    rwa [mul_one] at hcomp
  have hx34 : 0 < 34 + 7 * x := by linarith
  have hd2 : HasDerivAt
      (fun t : ℝ ↦ 2 * (1 + 2 * ((9 : ℝ) / 25) - 2 * ((9 : ℝ) / 25) ^ 2) /
        (1 + t + (9 : ℝ) / 25 - 2 * t * ((9 : ℝ) / 25)) ^ 2)
      (-(25564 / (34 + 7 * x) ^ 3)) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t + (9 : ℝ) / 25 - 2 * t * ((9 : ℝ) / 25))
        (7 / 25) x := by
      have ha : HasDerivAt (fun t : ℝ ↦ 1 + t + (9 : ℝ) / 25) 1 x := by
        simpa using ((hasDerivAt_id x).const_add (1 : ℝ)).add_const ((9 : ℝ) / 25)
      have hb : HasDerivAt (fun t : ℝ ↦ 2 * t * ((9 : ℝ) / 25)) (18 / 25) x :=
        (((hasDerivAt_id x).const_mul (2 : ℝ)).mul_const ((9 : ℝ) / 25)).congr_deriv (by ring)
      exact (ha.sub hb).congr_deriv (by ring)
    have hden : HasDerivAt
        (fun t : ℝ ↦ (1 + t + (9 : ℝ) / 25 - 2 * t * ((9 : ℝ) / 25)) ^ 2)
        (2 * (1 + x + (9 : ℝ) / 25 - 2 * x * ((9 : ℝ) / 25)) * (7 / 25)) x := by
      have hcomp : HasDerivAt
          ((fun u : ℝ ↦ u ^ 2) ∘ fun t : ℝ ↦ 1 + t + (9 : ℝ) / 25 - 2 * t * ((9 : ℝ) / 25))
          ((2 : ℕ) * (1 + x + (9 : ℝ) / 25 - 2 * x * ((9 : ℝ) / 25)) ^ (2 - 1) * (7 / 25)) x :=
        (hasDerivAt_pow 2 (1 + x + (9 : ℝ) / 25 - 2 * x * ((9 : ℝ) / 25))).comp x hlin
      simpa [Function.comp_def] using hcomp
    have h0 : 1 + x + (9 : ℝ) / 25 - 2 * x * ((9 : ℝ) / 25) ≠ 0 := by linarith
    refine ((hasDerivAt_const x (2 * (1 + 2 * ((9 : ℝ) / 25) - 2 * ((9 : ℝ) / 25) ^ 2))).div
      hden (pow_ne_zero 2 h0)).congr_deriv ?_
    have h0eq : 1 + x + (9 : ℝ) / 25 - 2 * x * ((9 : ℝ) / 25) = (34 + 7 * x) / 25 := by ring
    rw [h0eq]
    field_simp [hx34.ne']
    ring
  exact (hd1.sub hd2).congr_deriv (by ring)

private lemma digamma_thirtyFour_twentyFifths_sub_one_lt :
    Real.digamma (34 / 25) - Real.digamma 1 < 9 / 17 := by
  have hsum := Real.hasSum_sub_div_mul_digamma_sub_digamma zero_lt_one
    (by norm_num : (0 : ℝ) < 34 / 25)
  have hsum_simp : HasSum (fun k : ℕ ↦ (9 / 25) / (((k : ℝ) + 1) * ((k : ℝ) + 34 / 25)))
      (Real.digamma (34 / 25) - Real.digamma 1) := by
    refine hsum.congr_fun fun k ↦ by ring
  have htel : HasSum (fun k : ℕ ↦ (9 / 25) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)))
      ((9 / 25) * (1 / ((0 : ℝ) + 1))) := by
    have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have h1 : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) (1 / ((0 : ℝ) + 1)) := by
      refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by
        have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le (by linarith) (by linarith)) _).mpr ?_
      have hpart : ∀ n : ℕ,
          ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
            1 / ((0 : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast; ring
      simp_rw [hpart]
      simpa using tendsto_const_nhds.sub hlim
    exact h1.mul_left (9 / 25)
  have htail_lt :
      ∑' k : ℕ, (9 / 25) / ((((k + 5 : ℕ) : ℝ) + 1) * (((k + 5 : ℕ) : ℝ) + 34 / 25)) <
      ∑' k : ℕ, (9 / 25) * (1 / (((k + 4 : ℕ) : ℝ) + 1) - 1 / (((k + 4 : ℕ) : ℝ) + 2)) := by
    have hsumm1 : Summable (fun k : ℕ ↦
        (9 / 25) / ((((k + 5 : ℕ) : ℝ) + 1) * (((k + 5 : ℕ) : ℝ) + 34 / 25))) :=
      (summable_nat_add_iff 5).mpr hsum_simp.summable
    have hsumm2 : Summable (fun k : ℕ ↦
        (9 / 25) * (1 / (((k + 4 : ℕ) : ℝ) + 1) - 1 / (((k + 4 : ℕ) : ℝ) + 2))) :=
      (summable_nat_add_iff 4).mpr htel.summable
    refine hsumm1.tsum_lt_tsum (fun k ↦ ?_) (i := 0) ?_ hsumm2
    · push_cast
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : 0 < (k : ℝ) + 4 + 1 := by linarith
      have h2 : 0 < (k : ℝ) + 4 + 2 := by linarith
      have heq2 : (9 / 25) * (1 / ((k : ℝ) + 4 + 1) - 1 / ((k : ℝ) + 4 + 2)) =
          (9 / 25) / (((k : ℝ) + 4 + 1) * ((k : ℝ) + 4 + 2)) := by
        field_simp [h1.ne', h2.ne']; ring
      rw [heq2]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    · push_cast; norm_num
  have hsplit := hsum_simp.summable.sum_add_tsum_nat_add 5
  rw [hsum_simp.tsum_eq] at hsplit
  have htel_split := htel.summable.sum_add_tsum_nat_add 4
  rw [htel.tsum_eq] at htel_split
  have hfin : (∑ k ∈ Finset.range 5, (9 / 25) / (((k : ℝ) + 1) * ((k : ℝ) + 34 / 25))) +
      ((9 / 25) * (1 / ((0 : ℝ) + 1)) -
        ∑ k ∈ Finset.range 4, (9 / 25) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))) < 9 / 17 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  linarith

private lemma digamma_thirtyFour_twentyFifths_sub_six_fifths_lt :
    Real.digamma (34 / 25) - Real.digamma (6 / 5) < 40 / 177 := by
  have hsum := Real.hasSum_sub_div_mul_digamma_sub_digamma
    (by norm_num : (0 : ℝ) < 6 / 5) (by norm_num : (0 : ℝ) < 34 / 25)
  have hsum_simp : HasSum (fun k : ℕ ↦ (4 / 25) / (((k : ℝ) + 6 / 5) * ((k : ℝ) + 34 / 25)))
      (Real.digamma (34 / 25) - Real.digamma (6 / 5)) := by
    refine hsum.congr_fun fun k ↦ by ring
  have htel : HasSum (fun k : ℕ ↦ (4 / 25) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)))
      ((4 / 25) * (1 / ((0 : ℝ) + 1))) := by
    have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have h1 : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) (1 / ((0 : ℝ) + 1)) := by
      refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by
        have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le (by linarith) (by linarith)) _).mpr ?_
      have hpart : ∀ n : ℕ,
          ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
            1 / ((0 : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast; ring
      simp_rw [hpart]
      simpa using tendsto_const_nhds.sub hlim
    exact h1.mul_left (4 / 25)
  have htail_lt :
      ∑' k : ℕ, (4 / 25) / ((((k + 5 : ℕ) : ℝ) + 6 / 5) * (((k + 5 : ℕ) : ℝ) + 34 / 25)) <
      ∑' k : ℕ, (4 / 25) * (1 / (((k + 4 : ℕ) : ℝ) + 1) - 1 / (((k + 4 : ℕ) : ℝ) + 2)) := by
    have hsumm1 : Summable (fun k : ℕ ↦
        (4 / 25) / ((((k + 5 : ℕ) : ℝ) + 6 / 5) * (((k + 5 : ℕ) : ℝ) + 34 / 25))) :=
      (summable_nat_add_iff 5).mpr hsum_simp.summable
    have hsumm2 : Summable (fun k : ℕ ↦
        (4 / 25) * (1 / (((k + 4 : ℕ) : ℝ) + 1) - 1 / (((k + 4 : ℕ) : ℝ) + 2))) :=
      (summable_nat_add_iff 4).mpr htel.summable
    refine hsumm1.tsum_lt_tsum (fun k ↦ ?_) (i := 0) ?_ hsumm2
    · push_cast
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : 0 < (k : ℝ) + 4 + 1 := by linarith
      have h2 : 0 < (k : ℝ) + 4 + 2 := by linarith
      have heq2 : (4 / 25) * (1 / ((k : ℝ) + 4 + 1) - 1 / ((k : ℝ) + 4 + 2)) =
          (4 / 25) / (((k : ℝ) + 4 + 1) * ((k : ℝ) + 4 + 2)) := by
        field_simp [h1.ne', h2.ne']; ring
      rw [heq2]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    · push_cast; norm_num
  have hsplit := hsum_simp.summable.sum_add_tsum_nat_add 5
  rw [hsum_simp.tsum_eq] at hsplit
  have htel_split := htel.summable.sum_add_tsum_nat_add 4
  rw [htel.tsum_eq] at htel_split
  have hfin : (∑ k ∈ Finset.range 5, (4 / 25) / (((k : ℝ) + 6 / 5) * ((k : ℝ) + 34 / 25))) +
      ((4 / 25) * (1 / ((0 : ℝ) + 1)) -
        ∑ k ∈ Finset.range 4, (4 / 25) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))) < 40 / 177 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  linarith

/-- Positivity `G(0, 9 / 25) > 0` (`0.0554... > 0`). -/
theorem betaLowerGradDiff_zero_nine_twentyFifths_pos :
    0 < betaLowerGradDiff 0 (9 / 25) := by
  dsimp only [betaLowerGradDiff]
  have h1 : (0 : ℝ) + 1 = 1 := by norm_num
  have h2 : (9 : ℝ) / 25 + 1 = 34 / 25 := by norm_num
  have h3 : -(2 * ((0 : ℝ) - 9 / 25) / (1 + 0 + 9 / 25 - 2 * 0 * (9 / 25))) = 9 / 17 := by norm_num
  rw [h1, h2]
  linarith [digamma_thirtyFour_twentyFifths_sub_one_lt]

/-- Positivity `G(1 / 5, 9 / 25) > 0` (`0.04015... > 0`). -/
theorem betaLowerGradDiff_one_fifth_nine_twentyFifths_pos :
    0 < betaLowerGradDiff (1 / 5) (9 / 25) := by
  dsimp only [betaLowerGradDiff]
  have h1 : (1 / 5 : ℝ) + 1 = 6 / 5 := by norm_num
  have h2 : (9 / 25 : ℝ) + 1 = 34 / 25 := by norm_num
  have h3 : 2 * ((1 / 5 : ℝ) - 9 / 25) /
      (1 + 1 / 5 + 9 / 25 - 2 * (1 / 5) * (9 / 25)) = -40 / 177 := by norm_num
  rw [h1, h2, h3]
  linarith [digamma_thirtyFour_twentyFifths_sub_six_fifths_lt]

/-- Strict concavity of `x ↦ G(x, 9 / 25)` on `[0, 1 / 5]`, implying `G(x, 9 / 25) > 0`
on `[0, 1 / 5]`. -/
theorem betaLowerGradDiff_nine_twentyFifths_pos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 5) :
    0 < betaLowerGradDiff x (9 / 25) := by
  rcases hx0.eq_or_lt with rfl | hx0_lt
  · exact betaLowerGradDiff_zero_nine_twentyFifths_pos
  rcases hx1.eq_or_lt with rfl | hx1_lt
  · exact betaLowerGradDiff_one_fifth_nine_twentyFifths_pos
  have hconc : StrictConcaveOn ℝ (Icc 0 (1 / 5)) (fun t : ℝ ↦ betaLowerGradDiff t (9 / 25)) := by
    refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 (1 / 5))
      (fun t ht ↦ (hasDerivAt_betaLowerGradDiff_left ht.1 (ht.2.trans (by norm_num))
        (by norm_num) (by norm_num)).continuousAt.continuousWithinAt)
      (fun t ht ↦ ?_)
    rw [interior_Icc] at ht
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    have hderiv_eq : EqOn (deriv (fun s : ℝ ↦ betaLowerGradDiff s (9 / 25)))
        (fun s : ℝ ↦ Real.polygamma 1 (s + 1) -
          2 * (1 + 2 * ((9 : ℝ) / 25) - 2 * ((9 : ℝ) / 25) ^ 2) /
            (1 + s + (9 : ℝ) / 25 - 2 * s * ((9 : ℝ) / 25)) ^ 2) (Ioo 0 (1 / 5)) := by
      intro s hs
      exact (hasDerivAt_betaLowerGradDiff_left hs.1.le (hs.2.le.trans (by norm_num))
        (by norm_num) (by norm_num)).deriv
    rw [(hderiv_eq.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)).deriv_eq,
      (hasDerivAt_partial_left_betaLowerGradDiff_nine_twentyFifths ht.1.le).deriv]
    have hyang := Real.polygamma_two_lt_yangTetragammaApprox_four_fifths ht.1
    rw [Real.yangTetragammaApprox_four_fifths] at hyang
    have hp3 := zhaoWangP3_pos ⟨ht.1.le, by linarith [ht.2]⟩
    have hd1 : 0 < 34 + 7 * t := by linarith [ht.1]
    have hd2 : 0 < 17 + 15 * t + 15 * t ^ 2 := by nlinarith [ht.1]
    have hd3 : 0 < 11 + 36 * t + 36 * t ^ 2 := by nlinarith [ht.1]
    have hid :
        -(3 * (46537 + 322206 * t + 784446 * t ^ 2 + 1118880 * t ^ 3 +
            1045440 * t ^ 4 + 583200 * t ^ 5 + 194400 * t ^ 6) /
          (2 * (17 + 15 * t + 15 * t ^ 2) ^ 2 * (11 + 36 * t + 36 * t ^ 2) ^ 2)) +
          25564 / (34 + 7 * t) ^ 3 =
        -((zhaoWangP3 t + 200037600 * t ^ 9) /
          (2 * (34 + 7 * t) ^ 3 * (17 + 15 * t + 15 * t ^ 2) ^ 2 *
            (11 + 36 * t + 36 * t ^ 2) ^ 2)) := by
      rw [zhaoWangP3_def, add_comm, ← sub_eq_add_neg,
        div_sub_div _ _ (by positivity) (by positivity), ← neg_div,
        div_eq_div_iff (by positivity) (by positivity)]
      ring
    have hrat_neg :
        -(3 * (46537 + 322206 * t + 784446 * t ^ 2 + 1118880 * t ^ 3 +
            1045440 * t ^ 4 + 583200 * t ^ 5 + 194400 * t ^ 6) /
          (2 * (17 + 15 * t + 15 * t ^ 2) ^ 2 * (11 + 36 * t + 36 * t ^ 2) ^ 2)) +
          25564 / (34 + 7 * t) ^ 3 < 0 := by
      rw [hid]
      have ht0 : 0 < t := ht.1
      exact neg_lt_zero.mpr (by positivity)
    linarith
  have ha : 0 < 1 - 5 * x := by linarith
  have hb : 0 < 5 * x := by linarith
  have hcomb : (1 - 5 * x) * (0 : ℝ) + (5 * x) * (1 / 5) = x := by ring
  have hpos := hconc.2 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num) ha hb (by ring)
  simp only [smul_eq_mul] at hpos
  rw [hcomb] at hpos
  have hmin : 0 < (1 - 5 * x) * betaLowerGradDiff 0 (9 / 25) +
      (5 * x) * betaLowerGradDiff (1 / 5) (9 / 25) := by
    have h0 := betaLowerGradDiff_zero_nine_twentyFifths_pos
    have h1 := betaLowerGradDiff_one_fifth_nine_twentyFifths_pos
    positivity
  linarith

/-- **Section 3, Case 2, Subcase B**: `G(x, y) > 0` for `0 < x < 1 / 5` and
`9 / 25 < y < x + 9 / 25`. -/
theorem betaLowerGradDiff_pos_subcaseB {x y : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1 / 5) (hy_lo : 9 / 25 < y) (hy_hi : y < x + 9 / 25) :
    0 < betaLowerGradDiff x y := by
  have hy_ub : y < 14 / 25 := by linarith
  have hmono : StrictMonoOn (fun t : ℝ ↦ betaLowerGradDiff x t) (Icc (9 / 25) y) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (9 / 25) y)
      (fun t ht ↦ (hasDerivAt_betaLowerGradDiff_right hx0.le (by linarith) (by linarith [ht.1])
        (by linarith [ht.2])).continuousAt.continuousWithinAt)
      (fun t ht ↦ ?_)
    rw [interior_Icc] at ht
    rw [(hasDerivAt_betaLowerGradDiff_right hx0.le (by linarith) (by linarith [ht.1])
      (by linarith [ht.2])).deriv]
    have ht_shift_lt : t - 9 / 25 < x := by linarith [ht.2]
    have hpart_gt :
        (13 + 2150 * t - 1250 * t ^ 2) / (2 * (8 + 34 * t - 25 * t ^ 2) ^ 2) -
          Real.polygamma 1 (t + 1) <
        -Real.polygamma 1 (t + 1) +
          2 * (1 + 2 * x - 2 * x ^ 2) / (1 + x + t - 2 * x * t) ^ 2 := by
      rw [← partial_right_betaLowerGradDiff_shift t]
      exact strictMonoOn_partial_right_betaLowerGradDiff (by linarith [ht.1]) (by linarith [ht.2])
        ⟨by linarith [ht.1], by linarith [ht.1]⟩ ⟨hx0.le, by linarith [ht.1, ht.2]⟩ ht_shift_lt
    have hyang := Real.polygamma_one_lt_yangTrigammaApprox_two_fifths (by linarith [ht.1] : 0 < t)
    rw [Real.yangTrigammaApprox_two_fifths] at hyang
    have hd1 : 0 < 8 + 34 * t - 25 * t ^ 2 := quad8_pos ht.1.le (ht.2.le.trans hy_ub.le)
    have hd2 : 0 < 11 + 15 * t + 15 * t ^ 2 := by nlinarith [ht.1]
    have hd3 : 0 < 5 + 18 * t + 18 * t ^ 2 := by nlinarith [ht.1]
    have hid :
        (13 + 2150 * t - 1250 * t ^ 2) / (2 * (8 + 34 * t - 25 * t ^ 2) ^ 2) -
          3 * (1 + 2 * t) * (61 + 90 * t + 90 * t ^ 2) /
            (2 * (11 + 15 * t + 15 * t ^ 2) * (5 + 18 * t + 18 * t ^ 2)) =
        (5275352 + (25 * t - 9) *
          (4404553 + 18643550 * t + 55576875 * t ^ 2 + 88996875 * t ^ 3 +
            9375000 * t ^ 4 + 843750 * t ^ 4 * (1 - t) * (57 + 50 * t))) /
          (6250 * (11 + 15 * t + 15 * t ^ 2) * (5 + 18 * t + 18 * t ^ 2) *
            (8 + 34 * t - 25 * t ^ 2) ^ 2) := by
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_eq_div_iff (by positivity) (by positivity)]
      ring
    have hrat_pos :
        0 < (13 + 2150 * t - 1250 * t ^ 2) / (2 * (8 + 34 * t - 25 * t ^ 2) ^ 2) -
          3 * (1 + 2 * t) * (61 + 90 * t + 90 * t ^ 2) /
            (2 * (11 + 15 * t + 15 * t ^ 2) * (5 + 18 * t + 18 * t ^ 2)) := by
      rw [hid]
      have ht0 : 0 < t := by linarith [ht.1]
      have h25t : 0 < 25 * t - 9 := by linarith [ht.1]
      have h1t : 0 < 1 - t := by linarith [ht.2]
      positivity
    linarith
  have hlt := hmono ⟨le_rfl, hy_lo.le⟩ ⟨hy_lo.le, le_rfl⟩ hy_lo
  linarith [betaLowerGradDiff_nine_twentyFifths_pos hx0.le hx1.le]

/-- **Section 3, Case 2, Subcase C**: `G(x, y) > 0` for `0 < x < y ≤ 9 / 25`. -/
theorem betaLowerGradDiff_pos_subcaseC {x y : ℝ}
    (hx0 : 0 < x) (hxy : x < y) (hy_hi : y ≤ 9 / 25) :
    0 < betaLowerGradDiff x y := by
  have hy1 : y ≤ 1 := by linarith
  have hmono : StrictMonoOn (fun t : ℝ ↦ betaLowerGradDiff x t) (Icc x y) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc x y)
      (fun t ht ↦ (hasDerivAt_betaLowerGradDiff_right hx0.le (by linarith) (by linarith [ht.1])
        (by linarith [ht.2])).continuousAt.continuousWithinAt)
      (fun t ht ↦ ?_)
    rw [interior_Icc] at ht
    rw [(hasDerivAt_betaLowerGradDiff_right hx0.le (by linarith) (by linarith [ht.1])
      (by linarith [ht.2])).deriv]
    have ht0 : 0 < t := by linarith [ht.1]
    have hpart_gt :
        -Real.polygamma 1 (t + 1) + 2 / (1 + t) ^ 2 <
        -Real.polygamma 1 (t + 1) +
          2 * (1 + 2 * x - 2 * x ^ 2) / (1 + x + t - 2 * x * t) ^ 2 := by
      have h0 := strictMonoOn_partial_right_betaLowerGradDiff ht0 (by linarith [ht.2])
        ⟨le_rfl, ht0.le⟩ ⟨hx0.le, ht.1.le⟩ hx0
      dsimp only at h0
      have h1 : 1 + 0 + t - 2 * 0 * t = 1 + t := by ring
      rw [h1] at h0
      simpa using h0
    have hyang := Real.polygamma_one_lt_yangTrigammaApprox_two_fifths ht0
    rw [Real.yangTrigammaApprox_two_fifths] at hyang
    have hp4 := zhaoWangP4_pos ⟨ht0.le, ht.2.le.trans hy_hi⟩
    have hd1 : 0 < 1 + t := by linarith
    have hd2 : 0 < 11 + 15 * t + 15 * t ^ 2 := by positivity
    have hd3 : 0 < 5 + 18 * t + 18 * t ^ 2 := by positivity
    have hid :
        2 / (1 + t) ^ 2 -
          3 * (1 + 2 * t) * (61 + 90 * t + 90 * t ^ 2) /
            (2 * (11 + 15 * t + 15 * t ^ 2) * (5 + 18 * t + 18 * t ^ 2)) =
        zhaoWangP4 t /
          (2 * (1 + t) ^ 2 * (11 + 15 * t + 15 * t ^ 2) * (5 + 18 * t + 18 * t ^ 2)) := by
      rw [zhaoWangP4_def]
      field_simp [hd1.ne', hd2.ne', hd3.ne']
      ring
    have hrat_pos :
        0 < 2 / (1 + t) ^ 2 -
          3 * (1 + 2 * t) * (61 + 90 * t + 90 * t ^ 2) /
            (2 * (11 + 15 * t + 15 * t ^ 2) * (5 + 18 * t + 18 * t ^ 2)) := by
      rw [hid]
      positivity
    linarith
  have hlt := hmono ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy
  dsimp only at hlt
  rw [betaLowerGradDiff_diag] at hlt
  exact hlt

/-- **Section 3, Case 2**: combined strict positivity `G(x, y) > 0` for all `0 < x < 1 / 5` and
`x < y ≤ 1 - x`. -/
theorem betaLowerGradDiff_pos {x y : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1 / 5) (hxy : x < y) (hy_hi : y ≤ 1 - x) :
    0 < betaLowerGradDiff x y := by
  by_cases hy_ge : x + 9 / 25 ≤ y
  · exact betaLowerGradDiff_pos_subcaseA hx0 hx1 hy_ge hy_hi
  · push Not at hy_ge
    by_cases hy_gt : 9 / 25 < y
    · exact betaLowerGradDiff_pos_subcaseB hx0 hx1 hy_gt hy_ge
    · push Not at hy_gt
      exact betaLowerGradDiff_pos_subcaseC hx0 hxy hy_gt

/-- Boundary property `(ii)` on `\partial D`: `F(0, y) = 0` for `y > -1`. -/
theorem betaLowerDiff_zero_left {y : ℝ} (hy : -1 < y) : betaLowerDiff 0 y = 0 := by
  rw [betaLowerDiff_def]
  have hGy : Real.Gamma (y + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  simp [div_self hGy]

/-- Symmetric boundary property on `\partial D`: `F(x, 0) = 0` for `x > -1`. -/
theorem betaLowerDiff_zero_right {x : ℝ} (hx : -1 < x) : betaLowerDiff x 0 = 0 := by
  rw [betaLowerDiff_comm]
  exact betaLowerDiff_zero_left hx

/-- Boundary property `(iv)` on `\partial D`: `F(1 / 5, y) > 0` for `1 / 5 ≤ y ≤ 4 / 5`. -/
theorem betaLowerDiff_boundary_one_fifth {y : ℝ} (hy_lo : 1 / 5 ≤ y) (hy_hi : y ≤ 4 / 5) :
    0 < betaLowerDiff (1 / 5) y :=
  betaLowerDiff_pos_case_one le_rfl (by norm_num) hy_lo (by linarith)

private lemma hasDerivAt_betaLowerDiff_anti_diag {x y t : ℝ}
    (hxt0 : 0 ≤ x - t) (hxt1 : x - t ≤ 1) (hyt0 : 0 ≤ y + t) (hyt1 : y + t ≤ 1) :
    HasDerivAt (fun s : ℝ ↦ betaLowerDiff (x - s) (y + s))
      (-betaLowerGradDiff (x - t) (y + t)) t := by
  have hden1 : 0 < 1 + (x - t) + (y + t) := by linarith
  have hden2 : 0 < 1 + (x - t) + (y + t) - 2 * (x - t) * (y + t) :=
    one_add_sub_two_mul_pos' hxt0 hxt1 hyt0 hyt1
  have hlog_eq : ∀ᶠ s in 𝓝 t,
      betaLowerDiff (x - s) (y + s) =
        Real.log (Real.Gamma ((-1 : ℝ) * s + (x + 1))) +
          Real.log (Real.Gamma ((1 : ℝ) * s + (y + 1))) -
          Real.log (Real.Gamma (x + y + 1)) -
          Real.log (1 - 2 * (x - s) * (y + s) / (x + y + 1)) := by
    filter_upwards [Ioo_mem_nhds
      (by linarith : t - 1 / 2 < t) (by linarith : t < t + 1 / 2)] with s hs
    have hs1 : -1 / 2 < x - s := by linarith [hs.2]
    have hs2 : -1 / 2 < y + s := by linarith [hs.1]
    have hGx : 0 < Real.Gamma (x - s + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hGy : 0 < Real.Gamma (y + s + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hGxy : 0 < Real.Gamma (x + y + 1) := Real.Gamma_pos_of_pos (by linarith)
    rw [betaLowerDiff_def]
    have h1 : (-1 : ℝ) * s + (x + 1) = x - s + 1 := by ring
    have h2 : (1 : ℝ) * s + (y + 1) = y + s + 1 := by ring
    have h3 : x - s + (y + s) + 1 = x + y + 1 := by ring
    rw [h1, h2, h3, Real.log_div (mul_ne_zero hGx.ne' hGy.ne') hGxy.ne',
      Real.log_mul hGx.ne' hGy.ne']
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (Real.Gamma ((-1 : ℝ) * s + (x + 1))))
      ((-1 : ℝ) * Real.digamma ((-1 : ℝ) * t + (x + 1))) t := by
    have hpole : ∀ m : ℕ, (-1 : ℝ) * t + (x + 1) ≠ -(m : ℝ) := by
      intro m; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hlin : HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) * s + (x + 1)) (-1) t := by
      simpa using ((hasDerivAt_id t).const_mul (-1 : ℝ)).add_const (x + 1)
    have hcomp : HasDerivAt
        ((fun u : ℝ ↦ Real.log (Real.Gamma u)) ∘ fun s : ℝ ↦ (-1 : ℝ) * s + (x + 1))
        (Real.digamma ((-1 : ℝ) * t + (x + 1)) * (-1)) t :=
      (Real.hasDerivAt_log_Gamma hpole).comp t hlin
    dsimp only [Function.comp_def] at hcomp
    rwa [mul_comm] at hcomp
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (Real.Gamma ((1 : ℝ) * s + (y + 1))))
      ((1 : ℝ) * Real.digamma ((1 : ℝ) * t + (y + 1))) t := by
    have hpole : ∀ m : ℕ, (1 : ℝ) * t + (y + 1) ≠ -(m : ℝ) := by
      intro m; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) * s + (y + 1)) 1 t := by
      simpa using ((hasDerivAt_id t).const_mul (1 : ℝ)).add_const (y + 1)
    have hcomp : HasDerivAt
        ((fun u : ℝ ↦ Real.log (Real.Gamma u)) ∘ fun s : ℝ ↦ (1 : ℝ) * s + (y + 1))
        (Real.digamma ((1 : ℝ) * t + (y + 1)) * 1) t :=
      (Real.hasDerivAt_log_Gamma hpole).comp t hlin
    dsimp only [Function.comp_def] at hcomp
    rwa [mul_comm] at hcomp
  have hd_rat : HasDerivAt (fun s : ℝ ↦ 1 - 2 * (x - s) * (y + s) / (x + y + 1))
      (-(2 * (x - y - 2 * t) / (x + y + 1))) t := by
    have hprod : HasDerivAt (fun s : ℝ ↦ 2 * (x - s) * (y + s)) (2 * (x - y - 2 * t)) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ 2 * (x - s)) (-2) t := by
        simpa using ((hasDerivAt_id t).const_sub x).const_mul (2 : ℝ)
      have hb : HasDerivAt (fun s : ℝ ↦ y + s) 1 t := (hasDerivAt_id t).const_add y
      refine (ha.mul hb).congr_deriv ?_
      ring
    exact ((hasDerivAt_const t (1 : ℝ)).sub (hprod.div_const (x + y + 1))).congr_deriv (by ring)
  have harg : 0 < 1 - 2 * (x - t) * (y + t) / (x + y + 1) := by
    have heq : 1 - 2 * (x - t) * (y + t) / (x + y + 1) =
        (1 + (x - t) + (y + t) - 2 * (x - t) * (y + t)) / (x + y + 1) := by
      field_simp [(by linarith : x + y + 1 ≠ 0)]; ring
    rw [heq]
    exact div_pos hden2 (by linarith)
  have hd3 := hd_rat.log harg.ne'
  refine (((hd1.add hd2).sub_const
    (Real.log (Real.Gamma (x + y + 1)))).sub hd3).congr_of_eventuallyEq
    hlog_eq |>.congr_deriv ?_
  dsimp only [betaLowerGradDiff]
  have h1 : (-1 : ℝ) * t + (x + 1) = x - t + 1 := by ring
  have h2 : (1 : ℝ) * t + (y + 1) = y + t + 1 := by ring
  rw [h1, h2]
  have heq : 1 - 2 * (x - t) * (y + t) / (x + y + 1) =
      (1 + (x - t) + (y + t) - 2 * (x - t) * (y + t)) / (x + y + 1) := by
    field_simp [(by linarith : x + y + 1 ≠ 0)]; ring
  rw [heq]
  field_simp [(by linarith : x + y + 1 ≠ 0), hden2.ne']
  ring

/-- Critical-point equivalence in the interior domain `D`:
`\partial_x F(x, y) = \partial_y F(x, y) ↔ G(x, y) = 0`, so `F` has no interior critical point
on `D` (`0 < x < 1 / 5`, `x < y < 1 - x`). -/
theorem no_interior_critical_point_case_two {x y : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1 / 5) (hxy : x < y) (hy_hi : y < 1 - x) :
    deriv (fun t : ℝ ↦ betaLowerDiff t y) x ≠ deriv (fun t : ℝ ↦ betaLowerDiff x t) y := by
  have hd1 := hasDerivAt_betaLowerDiff_left hx0.le (by linarith) (by linarith) (by linarith)
    (fun h ↦ by linarith [h.1])
  have hd2 := hasDerivAt_betaLowerDiff_right hx0.le (by linarith) (by linarith) (by linarith)
    (fun h ↦ by linarith [h.1])
  rw [hd1.deriv, hd2.deriv, ← sub_ne_zero, ← betaLowerGradDiff_eq_partial_sub (by linarith)]
  exact (betaLowerGradDiff_pos hx0 hx1 hxy hy_hi.le).ne'

/-- **Section 3, Case 2**: for `0 < x < 1 / 5` and `x ≤ y ≤ 1 - x`, `betaLowerDiff x y > 0`. -/
theorem betaLowerDiff_pos_case_two {x y : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1 / 5) (hy_lo : x ≤ y) (hy_hi : y ≤ 1 - x) :
    0 < betaLowerDiff x y := by
  have hsqrt : (1 : ℝ) / 5 < (Real.sqrt 3 + 1) / 2 := by
    have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  rcases hy_lo.eq_or_lt with rfl | hxy
  · rw [betaLowerDiff_diag]
    exact diagLogBetaDiff_pos hx0 (hx1.trans hsqrt)
  · have hanti : StrictAntiOn (fun t : ℝ ↦ betaLowerDiff (x - t) (y + t)) (Icc 0 x) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 x)
        (fun t ht ↦ (hasDerivAt_betaLowerDiff_anti_diag (by linarith [ht.2]) (by linarith [ht.1])
          (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt)
        (fun t ht ↦ ?_)
      rw [interior_Icc] at ht
      rw [(hasDerivAt_betaLowerDiff_anti_diag (by linarith [ht.2]) (by linarith [ht.1])
        (by linarith [ht.1]) (by linarith [ht.2])).deriv]
      have hG := betaLowerGradDiff_pos (by linarith [ht.2]) (by linarith [ht.1])
        (by linarith [ht.1]) (by linarith : y + t ≤ 1 - (x - t))
      linarith
    have hgt := hanti ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0
    dsimp only at hgt
    rw [sub_zero, add_zero, sub_self, betaLowerDiff_zero_left (by linarith : -1 < y + x)] at hgt
    exact hgt

end Papers.arxiv_2305_02754
