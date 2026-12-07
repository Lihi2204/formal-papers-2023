module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Sun, Jin Xu, Junjie Zhou, "Effort
   Discrimination and Curvature of Contest Technology in Conflict Networks", arXiv:2302.09861
   (v2), https://arxiv.org/abs/2302.09861. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2302_09861.Equilibrium

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Conflict Networks and Contest Production Functions

This module formalizes the motivating triangle conflict network, the simplicial conflict network,
explicit contest production functions (rational, Tullock power, piecewise-concave, CARA,
Hirshleifer exponential, and square-root-linear), quadratic effort cost, closed-form
discriminatory-effort equilibrium total efforts, and intended-domain non-vacuity witnesses in Lean
with standard axioms.

## Main declarations

- **Quadratic effort cost**: `quadCost`, `deriv_quadCost`, `isCostFn_quadCost`.
- **Contest production functions and inverse semi-elasticities**:
  - `prodFn1`, `isContestProdFn_prodFn1`, `invSemiElast_prodFn1`,
    `convexOn_invSemiElast_prodFn1`, `strictConvexOn_invSemiElast_prodFn1`.
  - `tullockProdFn`, `isContestProdFn_tullockProdFn`, `invSemiElast_tullockProdFn`.
  - `prodFn2`, `isContestProdFn_prodFn2`, `invSemiElast_prodFn2`.
  - `prodFn3`, `isWeakContestProdFn_prodFn3`, `invSemiElast_prodFn3_of_le`,
    `invSemiElast_prodFn3_of_gt`, `concaveOn_invSemiElast_prodFn3`.
  - `caraProdFn`, `isContestProdFn_caraProdFn`, `invSemiElast_caraProdFn`,
    `convexOn_invSemiElast_caraProdFn`, `invSemiElast_exp_mul`.
  - `sqrtLinearProdFn`, `isContestProdFn_sqrtLinearProdFn`, `invSemiElast_sqrtLinearProdFn`,
    `strictConcaveOn_invSemiElast_sqrtLinearProdFn`.
- **Triangle conflict network**: `triangleConflict`, `isSemiRegular_triangleConflict`,
  `battleSizes_triangleConflict`, `deg_triangleConflict_two`, `deg_triangleConflict_three`,
  `trianglePrizes`, `triangleNetwork`, `isSemiSymmetricNetwork_triangleNetwork`,
  `isWeakSemiSymmetricNetwork_triangleNetwork`, `triangleNetwork_deEqmTotalEffort_eq`,
  `triangleNetwork_deEqm_foc_two`, `triangleNetwork_deEqm_foc_three`,
  `deEqmTotalEffort_triangleNetwork_prodFn2`, `deEqmTotalEffort_triangleNetwork_prodFn3`.
- **Simplicial conflict network**: `simplicialConflict`, `isSemiRegular_simplicialConflict`,
  `battleSizes_simplicialConflict`, `deg_simplicialConflict_two`, `deg_simplicialConflict_three`,
  `deg_simplicialConflict_four`, `simplicialPrizes`, `simplicialNetwork`,
  `isSemiSymmetricNetwork_simplicialNetwork`, `simplicialTullockProdFn`,
  `simplicialTullockNetwork`, `isSemiSymmetricNetwork_simplicialTullockNetwork`,
  `deEqmTotalEffort_simplicialTullockNetwork`.
- **Non-vacuity witnesses**: `exists_nontrivial_semiSymmetricNetwork`,
  `exists_simplicial_semiSymmetricNetwork`.

## Source correspondence

Anchored to `2023_0219_DeUe.tex` (`arXiv:2302.09861v2`):

- `\label{sec:example}`, `\label{fig-triangle}`: `quadCost`, `prodFn1`, `prodFn2`, `prodFn3`,
  `strictConvexOn_invSemiElast_prodFn1`, `triangleConflict`, `isSemiRegular_triangleConflict`,
  `battleSizes_triangleConflict`, `deg_triangleConflict_two`, `deg_triangleConflict_three`,
  `triangleNetwork`, `deEqmTotalEffort_triangleNetwork_prodFn2`,
  `deEqmTotalEffort_triangleNetwork_prodFn3`.
- `\label{exam-simplex}`, `\label{fig-simplex}`: `simplicialConflict`,
  `isSemiRegular_simplicialConflict`, `battleSizes_simplicialConflict`,
  `deg_simplicialConflict_two`, `deg_simplicialConflict_three`, `deg_simplicialConflict_four`,
  `simplicialNetwork`.
- `\label{eq:DE1}`, `\label{eq:DE2}`: `triangleNetwork_deEqm_foc_two`,
  `triangleNetwork_deEqm_foc_three`.
- `\label{thm:comparison-h}` (footnote): `tullockProdFn`, `caraProdFn`,
  `invSemiElast_tullockProdFn`, `invSemiElast_caraProdFn`, `convexOn_invSemiElast_caraProdFn`,
  `invSemiElast_exp_mul`, `sqrtLinearProdFn`, `strictConcaveOn_invSemiElast_sqrtLinearProdFn`.
- `\label{eq:sim-de}`: `simplicialTullockNetwork`, `deEqmTotalEffort_simplicialTullockNetwork`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_09861

section QuadraticCost

/-- Quadratic total effort cost function $C(x) = \frac{1}{2} x^2$. -/
noncomputable def quadCost (x : ℝ) : ℝ :=
  x ^ 2 / 2

/-- Definitional equality for `quadCost`. -/
theorem quadCost_def (x : ℝ) : quadCost x = x ^ 2 / 2 :=
  rfl

/-- Evaluation lemma for `quadCost`. -/
@[simp, grind =]
theorem quadCost_apply {x : ℝ} : quadCost x = x ^ 2 / 2 :=
  rfl

private lemma hasDerivAt_quadCost (x : ℝ) : HasDerivAt quadCost x x :=
  ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by norm_num)

/-- Marginal quadratic cost $C'(x) = x$. -/
@[simp]
theorem deriv_quadCost (x : ℝ) : deriv quadCost x = x :=
  (hasDerivAt_quadCost x).deriv

/-- The quadratic cost function $C(x) = \frac{1}{2} x^2$ satisfies `IsCostFn`. -/
theorem isCostFn_quadCost : IsCostFn quadCost where
  nonneg x _ := by
    simp only [quadCost_apply]
    positivity
  contDiffOn_two := ((contDiff_id.pow 2).div_const 2).contDiffOn
  strictMonoOn := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ ↦ (hasDerivAt_quadCost x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [deriv_quadCost]
    exact hx
  convexOn := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0)
      (fun x _ ↦ (hasDerivAt_quadCost x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hasDerivAt_quadCost x).hasDerivWithinAt)
      (fun x _ ↦ (hasDerivAt_id x).hasDerivWithinAt)
      fun _ _ ↦ zero_le_one

instance : IsCostFn quadCost :=
  isCostFn_quadCost

end QuadraticCost

section ContestProductionFunctions

/-- Rational contest production function $f_1(x) = \frac{x}{x + 1}$. -/
noncomputable def prodFn1 (x : ℝ) : ℝ :=
  x / (x + 1)

/-- Definitional equality for `prodFn1`. -/
theorem prodFn1_def (x : ℝ) : prodFn1 x = x / (x + 1) :=
  rfl

/-- Evaluation lemma for `prodFn1`. -/
@[simp, grind =]
theorem prodFn1_apply {x : ℝ} : prodFn1 x = x / (x + 1) :=
  rfl

private lemma hasDerivAt_prodFn1 {x : ℝ} (hx : x + 1 ≠ 0) :
    HasDerivAt prodFn1 (1 / (x + 1) ^ 2) x :=
  ((hasDerivAt_id x).div ((hasDerivAt_id x).add_const 1) hx).congr_deriv
    (by simp only [id_eq]; ring)

private lemma deriv_prodFn1 {x : ℝ} (hx : x + 1 ≠ 0) :
    deriv prodFn1 x = 1 / (x + 1) ^ 2 :=
  (hasDerivAt_prodFn1 hx).deriv

/-- The rational production function $f_1(x) = \frac{x}{x + 1}$ satisfies `IsContestProdFn`. -/
theorem isContestProdFn_prodFn1 : IsContestProdFn prodFn1 where
  map_zero := by simp [prodFn1_apply]
  continuousWithinAt_zero := (hasDerivAt_prodFn1 (by norm_num)).continuousAt.continuousWithinAt
  differentiableAt_pos x hx := (hasDerivAt_prodFn1 (by linarith)).differentiableAt
  deriv_pos x hx := by
    rw [deriv_prodFn1 (by linarith)]
    positivity
  differentiableAt_deriv_pos x hx := by
    have hev : deriv prodFn1 =ᶠ[nhds x] fun t ↦ 1 / (t + 1) ^ 2 := by
      filter_upwards [lt_mem_nhds hx] with t ht
      exact deriv_prodFn1 (by linarith)
    have hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ 1 / (t + 1) ^ 2) x :=
      (differentiableAt_const 1).div (((differentiableAt_id).add_const 1).pow 2) (by positivity)
    exact hdiff.congr_of_eventuallyEq hev
  deriv_deriv_nonpos x hx := by
    have hev : deriv prodFn1 =ᶠ[nhds x] fun t ↦ 1 / (t + 1) ^ 2 := by
      filter_upwards [lt_mem_nhds hx] with t ht
      exact deriv_prodFn1 (by linarith)
    have hd : HasDerivAt (fun t : ℝ ↦ 1 / (t + 1) ^ 2) (-2 / (x + 1) ^ 3) x := by
      have hden : HasDerivAt (fun t : ℝ ↦ (t + 1) ^ 2) (2 * (x + 1) ^ 1 * 1) x :=
        ((hasDerivAt_id x).add_const 1).pow 2
      refine ((hasDerivAt_const x (1 : ℝ)).div hden (by positivity)).congr_deriv ?_
      field_simp
      ring
    rw [hev.deriv_eq, hd.deriv]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)

instance : IsContestProdFn prodFn1 :=
  isContestProdFn_prodFn1

/-- Inverse semi-elasticity $h_1(x) = x(x + 1)$ of $f_1(x) = \frac{x}{x + 1}$ for $x > 0$. -/
theorem invSemiElast_prodFn1 {x : ℝ} (hx : 0 < x) :
    invSemiElast prodFn1 x = x * (x + 1) := by
  have hx1 : x + 1 ≠ 0 := by linarith
  rw [invSemiElast_apply, prodFn1_apply, deriv_prodFn1 hx1]
  field_simp

/-- Convexity of $h_1(x) = x(x + 1)$ on $(0, \infty)$. -/
theorem convexOn_invSemiElast_prodFn1 : ConvexOn ℝ (Set.Ioi 0) (invSemiElast prodFn1) := by
  refine @convexOn_of_hasDerivWithinAt2_nonneg (Set.Ioi 0) (convex_Ioi 0)
    (invSemiElast prodFn1) (fun t ↦ 2 * t + 1) (fun _ ↦ 2)
    continuousOn_invSemiElast (fun x hx ↦ ?_) (fun x _ ↦ ?_) fun _ _ ↦ by norm_num
  · rw [interior_Ioi] at hx
    have hev : invSemiElast prodFn1 =ᶠ[nhds x] fun t ↦ t * (t + 1) := by
      filter_upwards [lt_mem_nhds hx] with t ht
      exact invSemiElast_prodFn1 ht
    have hd : HasDerivAt (fun t : ℝ ↦ t * (t + 1)) (2 * x + 1) x :=
      ((hasDerivAt_id x).mul ((hasDerivAt_id x).add_const 1)).congr_deriv
        (by simp only [id_eq]; ring)
    exact (hd.congr_of_eventuallyEq hev).hasDerivWithinAt
  · have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * t + 1) 2 x :=
      (((hasDerivAt_id x).const_mul 2).add_const 1).congr_deriv (by ring)
    exact hd2.hasDerivWithinAt

/-- Strict convexity of $h_1(x) = x(x + 1)$ on $(0, \infty)$. -/
theorem strictConvexOn_invSemiElast_prodFn1 :
    StrictConvexOn ℝ (Set.Ioi 0) (invSemiElast prodFn1) := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hxy_pos : 0 < a * x + b * y := convex_Ioi 0 hx hy ha.le hb.le hab
  rw [invSemiElast_prodFn1 hx, invSemiElast_prodFn1 hy, invSemiElast_prodFn1 hxy_pos]
  have hdiff :
      a * (x * (x + 1)) + b * (y * (y + 1)) - (a * x + b * y) * (a * x + b * y + 1) =
        a * b * (x - y) ^ 2 := by
    rw [show b = 1 - a by linarith]
    ring
  have hpos : 0 < a * b * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  linarith

/-- Tullock contest production function $f(x) = A x^r$ with scale $A > 0$ and exponent
$r \in (0, 1]$. -/
noncomputable def tullockProdFn (A r x : ℝ) : ℝ :=
  A * x ^ r

/-- Definitional equality for `tullockProdFn`. -/
theorem tullockProdFn_def (A r x : ℝ) : tullockProdFn A r x = A * x ^ r :=
  rfl

/-- Evaluation lemma for `tullockProdFn`. -/
@[simp, grind =]
theorem tullockProdFn_apply {A r x : ℝ} : tullockProdFn A r x = A * x ^ r :=
  rfl

private lemma hasDerivAt_tullockProdFn (A r : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (tullockProdFn A r) (A * r * x ^ (r - 1)) x :=
  (((Real.hasStrictDerivAt_rpow_const_of_ne hx.ne' r).hasDerivAt).const_mul A).congr_deriv
    (by ring)

private lemma deriv_tullockProdFn (A r : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (tullockProdFn A r) x = A * r * x ^ (r - 1) :=
  (hasDerivAt_tullockProdFn A r hx).deriv

/-- For $A > 0$ and $0 < r \le 1$, the Tullock production function $f(x) = A x^r$ satisfies
`IsContestProdFn`. -/
theorem isContestProdFn_tullockProdFn {A r : ℝ} (hA : 0 < A) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    IsContestProdFn (tullockProdFn A r) where
  map_zero := by simp [tullockProdFn_apply, Real.zero_rpow hr0.ne']
  continuousWithinAt_zero := by
    have hp : ContinuousAt (fun x : ℝ ↦ (x, r)) 0 := continuousAt_id.prodMk continuousAt_const
    have hpow : ContinuousAt (fun x : ℝ ↦ x ^ r) 0 :=
      (Real.continuousAt_rpow_of_pos (0, r) hr0).comp
        (f := fun x : ℝ ↦ (x, r)) (g := fun p : ℝ × ℝ ↦ p.1 ^ p.2) hp
    exact (continuousAt_const.mul hpow).continuousWithinAt
  differentiableAt_pos x hx := (hasDerivAt_tullockProdFn A r hx).differentiableAt
  deriv_pos x hx := by
    rw [deriv_tullockProdFn A r hx]
    exact mul_pos (mul_pos hA hr0) (Real.rpow_pos_of_pos hx _)
  differentiableAt_deriv_pos x hx := by
    have hev : deriv (tullockProdFn A r) =ᶠ[nhds x] fun t ↦ A * r * t ^ (r - 1) := by
      filter_upwards [lt_mem_nhds hx] with t ht
      exact deriv_tullockProdFn A r ht
    have hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ A * r * t ^ (r - 1)) x :=
      ((Real.hasStrictDerivAt_rpow_const_of_ne hx.ne' (r - 1)).hasDerivAt.const_mul
        (A * r)).differentiableAt
    exact hdiff.congr_of_eventuallyEq hev
  deriv_deriv_nonpos x hx := by
    have hev : deriv (tullockProdFn A r) =ᶠ[nhds x] fun t ↦ A * r * t ^ (r - 1) := by
      filter_upwards [lt_mem_nhds hx] with t ht
      exact deriv_tullockProdFn A r ht
    have hd : HasDerivAt (fun t : ℝ ↦ A * r * t ^ (r - 1))
        (A * r * ((r - 1) * x ^ (r - 1 - 1))) x :=
      ((Real.hasStrictDerivAt_rpow_const_of_ne hx.ne' (r - 1)).hasDerivAt).const_mul (A * r)
    rw [hev.deriv_eq, hd.deriv]
    have h1 : 0 < A * r := mul_pos hA hr0
    have h2 : r - 1 ≤ 0 := by linarith
    have h3 : 0 < x ^ (r - 1 - 1) := Real.rpow_pos_of_pos hx _
    exact mul_nonpos_of_nonneg_of_nonpos h1.le (mul_nonpos_of_nonpos_of_nonneg h2 h3.le)

/-- Linear inverse semi-elasticity $h(x) = x / r$ of the Tullock production function
$f(x) = A x^r$ for $x > 0$. -/
theorem invSemiElast_tullockProdFn {A r : ℝ} (hA : 0 < A) (hr0 : 0 < r) {x : ℝ} (hx : 0 < x) :
    invSemiElast (tullockProdFn A r) x = x / r := by
  rw [invSemiElast_apply, tullockProdFn_apply, deriv_tullockProdFn A r hx,
    Real.rpow_sub_one hx.ne' r]
  have hA_ne : A ≠ 0 := hA.ne'
  have hr_ne : r ≠ 0 := hr0.ne'
  have hx_ne : x ≠ 0 := hx.ne'
  have hpow_ne : x ^ r ≠ 0 := (Real.rpow_pos_of_pos hx r).ne'
  field_simp

/-- Square-root contest production function $f_2(x) = 2 x^{1/2}$ from Section 2. -/
noncomputable def prodFn2 : ℝ → ℝ :=
  tullockProdFn 2 (1 / 2)

/-- Definitional equality for `prodFn2`. -/
theorem prodFn2_def : prodFn2 = tullockProdFn 2 (1 / 2) :=
  rfl

/-- Evaluation lemma for `prodFn2`. -/
@[simp, grind =]
theorem prodFn2_apply {x : ℝ} : prodFn2 x = 2 * x ^ ((1 : ℝ) / 2) :=
  rfl

/-- The square-root production function $f_2(x) = 2 x^{1/2}$ satisfies `IsContestProdFn`. -/
theorem isContestProdFn_prodFn2 : IsContestProdFn prodFn2 :=
  isContestProdFn_tullockProdFn (by norm_num) (by norm_num) (by norm_num)

instance : IsContestProdFn prodFn2 :=
  isContestProdFn_prodFn2

/-- Inverse semi-elasticity $h_2(x) = 2x$ of $f_2(x) = 2 x^{1/2}$ for $x > 0$. -/
theorem invSemiElast_prodFn2 {x : ℝ} (hx : 0 < x) :
    invSemiElast prodFn2 x = 2 * x := by
  rw [prodFn2_def, invSemiElast_tullockProdFn (by norm_num) (by norm_num) hx]
  ring

/-- Piecewise-concave contest production function $f_3(x) = 2 x^{1/2}$ for $x \le 1$ and
$f_3(x) = x + 1$ for $x > 1$ from Section 2. -/
noncomputable def prodFn3 (x : ℝ) : ℝ :=
  if x ≤ 1 then 2 * x ^ ((1 : ℝ) / 2) else x + 1

/-- Definitional equality for `prodFn3`. -/
theorem prodFn3_def (x : ℝ) :
    prodFn3 x = if x ≤ 1 then 2 * x ^ ((1 : ℝ) / 2) else x + 1 :=
  rfl

/-- Evaluation lemma for `prodFn3`. -/
@[simp, grind =]
theorem prodFn3_apply {x : ℝ} :
    prodFn3 x = if x ≤ 1 then 2 * x ^ ((1 : ℝ) / 2) else x + 1 :=
  rfl

private lemma hasDerivAt_prodFn3_of_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    HasDerivAt prodFn3 (x ^ (-(1 : ℝ) / 2)) x := by
  rcases lt_or_eq_of_le hx1 with hlt | rfl
  · have hev : prodFn3 =ᶠ[nhds x] prodFn2 := by
      filter_upwards [gt_mem_nhds hlt] with t ht
      simp only [prodFn3_apply, prodFn2_apply, le_of_lt ht, ↓reduceIte]
    have hd : HasDerivAt prodFn2 (x ^ (-(1 : ℝ) / 2)) x := by
      refine (hasDerivAt_tullockProdFn 2 ((1 : ℝ) / 2) hx0).congr_deriv ?_
      norm_num
    exact hd.congr_of_eventuallyEq hev
  · have hd2 : HasDerivAt prodFn2 1 1 := by
      refine (hasDerivAt_tullockProdFn 2 ((1 : ℝ) / 2) zero_lt_one).congr_deriv ?_
      norm_num
    have hleft : HasDerivWithinAt prodFn3 1 (Set.Iic 1) 1 :=
      hd2.hasDerivWithinAt.congr (fun t ht ↦ by
        simp only [prodFn3_apply, prodFn2_apply, Set.mem_Iic.mp ht, ↓reduceIte])
        (by simp [prodFn3_apply, prodFn2_apply])
    have hd_lin : HasDerivAt (fun t : ℝ ↦ t + 1) 1 1 :=
      ((hasDerivAt_id (1 : ℝ)).add_const 1).congr_deriv (by ring)
    have hright : HasDerivWithinAt prodFn3 1 (Set.Ici 1) 1 := by
      refine hd_lin.hasDerivWithinAt.congr (fun t ht ↦ ?_) (by norm_num [prodFn3_apply])
      rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hgt
      · norm_num [prodFn3_apply]
      · simp only [prodFn3_apply, not_le.mpr hgt, ↓reduceIte]
    have hunion : HasDerivWithinAt prodFn3 1 Set.univ 1 := by
      simpa only [Set.Iic_union_Ici] using hleft.union hright
    refine (hasDerivWithinAt_univ.mp hunion).congr_deriv ?_
    norm_num

private lemma hasDerivAt_prodFn3_of_gt {x : ℝ} (hx1 : 1 < x) :
    HasDerivAt prodFn3 1 x := by
  have hev : prodFn3 =ᶠ[nhds x] fun t ↦ t + 1 := by
    filter_upwards [lt_mem_nhds hx1] with t ht
    simp only [prodFn3_apply, not_le.mpr ht, ↓reduceIte]
  have hd : HasDerivAt (fun t : ℝ ↦ t + 1) 1 x :=
    ((hasDerivAt_id x).add_const 1).congr_deriv (by ring)
  exact hd.congr_of_eventuallyEq hev

private lemma deriv_prodFn3_of_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    deriv prodFn3 x = x ^ (-(1 : ℝ) / 2) :=
  (hasDerivAt_prodFn3_of_le hx0 hx1).deriv

private lemma deriv_prodFn3_of_gt {x : ℝ} (hx1 : 1 < x) :
    deriv prodFn3 x = 1 :=
  (hasDerivAt_prodFn3_of_gt hx1).deriv

private lemma one_le_rpow_neg_half {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    1 ≤ x ^ (-(1 : ℝ) / 2) := by
  have h1 : x ^ ((1 : ℝ) / 2) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hx0.le hx1 (by norm_num)
  have hpos : 0 < x ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hx0 _
  have heq : x ^ (-(1 : ℝ) / 2) = (x ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_neg hx0.le]
    congr 1
    ring
  rw [heq]
  exact one_le_inv₀ hpos |>.mpr h1

/-- The piecewise-concave production function $f_3$ satisfies `IsWeakContestProdFn`. -/
theorem isWeakContestProdFn_prodFn3 : IsWeakContestProdFn prodFn3 where
  map_zero := by norm_num [prodFn3_apply]
  continuousWithinAt_zero := by
    have hev : prodFn3 =ᶠ[nhdsWithin 0 (Set.Ici 0)] prodFn2 := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t ht
      simp only [prodFn3_apply, prodFn2_apply, le_of_lt ht, ↓reduceIte]
    exact isContestProdFn_prodFn2.continuousWithinAt_zero.congr_of_eventuallyEq hev
      (by norm_num [prodFn3_apply, prodFn2_apply])
  differentiableAt_pos x hx := by
    rcases le_or_gt x 1 with hx1 | hx1
    · exact (hasDerivAt_prodFn3_of_le hx hx1).differentiableAt
    · exact (hasDerivAt_prodFn3_of_gt hx1).differentiableAt
  continuousOn_deriv := by
    let g : ℝ → ℝ := fun x ↦ if x ≤ 1 then x ^ (-(1 : ℝ) / 2) else 1
    have heq : Set.EqOn (deriv prodFn3) g (Set.Ioi 0) := by
      intro x hx
      dsimp only [g]
      split_ifs with hx1
      · exact deriv_prodFn3_of_le hx hx1
      · exact deriv_prodFn3_of_gt (not_le.mp hx1)
    refine ContinuousOn.congr (fun x hx ↦ ?_) heq
    rcases lt_trichotomy x 1 with hlt | rfl | hgt
    · have hev : g =ᶠ[nhds x] fun t : ℝ ↦ t ^ (-(1 : ℝ) / 2) := by
        filter_upwards [gt_mem_nhds hlt] with t ht
        simp only [g, le_of_lt ht, ↓reduceIte]
      have hc : ContinuousAt (fun t : ℝ ↦ t ^ (-(1 : ℝ) / 2)) x :=
        (Real.hasStrictDerivAt_rpow_const_of_ne hx.ne' (-(1 : ℝ) / 2)).hasDerivAt.continuousAt
      exact (hc.congr_of_eventuallyEq hev).continuousWithinAt
    · have hc_left : ContinuousWithinAt g (Set.Iic 1) 1 := by
        have hc1 : ContinuousWithinAt (fun t : ℝ ↦ t ^ (-(1 : ℝ) / 2)) (Set.Iic 1) 1 :=
          (Real.hasStrictDerivAt_rpow_const_of_ne one_ne_zero
            (-(1 : ℝ) / 2)).hasDerivAt.continuousAt.continuousWithinAt
        exact hc1.congr (fun t ht ↦ by simp only [g, Set.mem_Iic.mp ht, ↓reduceIte])
          (by simp [g])
      have hc_right : ContinuousWithinAt g (Set.Ici 1) 1 := by
        refine (continuousWithinAt_const (b := (1 : ℝ))).congr (fun t ht ↦ ?_) (by simp [g])
        rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hgt
        · simp [g]
        · simp only [g, not_le.mpr hgt, ↓reduceIte]
      have hunion : ContinuousWithinAt g (Set.Iic 1 ∪ Set.Ici 1) 1 := hc_left.union hc_right
      rw [Set.Iic_union_Ici, continuousWithinAt_univ] at hunion
      exact hunion.continuousWithinAt
    · have hev : g =ᶠ[nhds x] fun _ : ℝ ↦ 1 := by
        filter_upwards [lt_mem_nhds hgt] with t ht
        simp only [g, not_le.mpr ht, ↓reduceIte]
      exact (continuousAt_const.congr_of_eventuallyEq hev).continuousWithinAt
  deriv_pos x hx := by
    rcases le_or_gt x 1 with hx1 | hx1
    · rw [deriv_prodFn3_of_le hx hx1]
      exact Real.rpow_pos_of_pos hx _
    · rw [deriv_prodFn3_of_gt hx1]
      exact zero_lt_one
  antitoneOn_deriv x hx y hy hxy := by
    rcases le_or_gt y 1 with hy1 | hy1
    · have hx1 : x ≤ 1 := hxy.trans hy1
      rw [deriv_prodFn3_of_le hx hx1, deriv_prodFn3_of_le hy hy1]
      exact Real.rpow_le_rpow_of_nonpos hx hxy (by norm_num)
    · rw [deriv_prodFn3_of_gt hy1]
      rcases le_or_gt x 1 with hx1 | hx1
      · rw [deriv_prodFn3_of_le hx hx1]
        exact one_le_rpow_neg_half hx hx1
      · rw [deriv_prodFn3_of_gt hx1]

instance : IsWeakContestProdFn prodFn3 :=
  isWeakContestProdFn_prodFn3

/-- On $(0, 1]$, the inverse semi-elasticity of $f_3$ equals $h_3(x) = 2x$. -/
theorem invSemiElast_prodFn3_of_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    invSemiElast prodFn3 x = 2 * x := by
  rw [invSemiElast_apply, prodFn3_apply]
  simp only [hx1, ↓reduceIte]
  rw [deriv_prodFn3_of_le hx0 hx1, mul_div_assoc, ← Real.rpow_sub hx0]
  norm_num

/-- On $(1, \infty)$, the inverse semi-elasticity of $f_3$ equals $h_3(x) = x + 1$. -/
theorem invSemiElast_prodFn3_of_gt {x : ℝ} (hx1 : 1 < x) :
    invSemiElast prodFn3 x = x + 1 := by
  rw [invSemiElast_apply, prodFn3_apply]
  simp only [not_le.mpr hx1, ↓reduceIte]
  rw [deriv_prodFn3_of_gt hx1, div_one]

/-- Concavity of $h_3(x) = \min(2x, x + 1)$ on $(0, \infty)$. -/
theorem concaveOn_invSemiElast_prodFn3 : ConcaveOn ℝ (Set.Ioi 0) (invSemiElast prodFn3) := by
  have heq : ∀ x ∈ Set.Ioi (0 : ℝ), invSemiElast prodFn3 x = min (2 * x) (x + 1) := by
    intro x hx
    rcases le_or_gt x 1 with hx1 | hx1
    · rw [invSemiElast_prodFn3_of_le hx hx1, min_eq_left (by linarith)]
    · rw [invSemiElast_prodFn3_of_gt hx1, min_eq_right (by linarith)]
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hxy : a * x + b * y ∈ Set.Ioi (0 : ℝ) := convex_Ioi 0 hx hy ha hb hab
  rw [heq x hx, heq y hy, heq _ hxy]
  refine le_min ?_ ?_
  · have h1 : a * min (2 * x) (x + 1) ≤ a * (2 * x) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) ha
    have h2 : b * min (2 * y) (y + 1) ≤ b * (2 * y) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hb
    linarith
  · have h1 : a * min (2 * x) (x + 1) ≤ a * (x + 1) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) ha
    have h2 : b * min (2 * y) (y + 1) ≤ b * (y + 1) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hb
    linarith

/-- CARA contest production function $f(x) = 1 - e^{-\alpha x}$ ($\alpha > 0$) from the footnote
to Theorem 1. -/
noncomputable def caraProdFn (α x : ℝ) : ℝ :=
  1 - Real.exp (-α * x)

/-- Definitional equality for `caraProdFn`. -/
theorem caraProdFn_def (α x : ℝ) : caraProdFn α x = 1 - Real.exp (-α * x) :=
  rfl

/-- Evaluation lemma for `caraProdFn`. -/
@[simp, grind =]
theorem caraProdFn_apply {α x : ℝ} : caraProdFn α x = 1 - Real.exp (-α * x) :=
  rfl

private lemma hasDerivAt_caraProdFn (α x : ℝ) :
    HasDerivAt (caraProdFn α) (α * Real.exp (-α * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -α * t) (-α) x :=
    ((hasDerivAt_id x).const_mul (-α)).congr_deriv (by ring)
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-α * t)) (Real.exp (-α * x) * (-α)) x :=
    (Real.hasDerivAt_exp (-α * x)).comp x hlin
  exact ((hasDerivAt_const x (1 : ℝ)).sub hexp).congr_deriv (by ring)

private lemma deriv_caraProdFn (α x : ℝ) :
    deriv (caraProdFn α) x = α * Real.exp (-α * x) :=
  (hasDerivAt_caraProdFn α x).deriv

private lemma hasDerivAt_deriv_caraProdFn (α x : ℝ) :
    HasDerivAt (deriv (caraProdFn α)) (-α ^ 2 * Real.exp (-α * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -α * t) (-α) x :=
    ((hasDerivAt_id x).const_mul (-α)).congr_deriv (by ring)
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-α * t)) (Real.exp (-α * x) * (-α)) x :=
    (Real.hasDerivAt_exp (-α * x)).comp x hlin
  have heq : deriv (caraProdFn α) = fun t ↦ α * Real.exp (-α * t) := funext (deriv_caraProdFn α)
  rw [heq]
  exact (hexp.const_mul α).congr_deriv (by ring)

/-- For $\alpha > 0$, the CARA production function $f(x) = 1 - e^{-\alpha x}$ satisfies
`IsContestProdFn`. -/
theorem isContestProdFn_caraProdFn {α : ℝ} (hα : 0 < α) :
    IsContestProdFn (caraProdFn α) where
  map_zero := by simp [caraProdFn_apply]
  continuousWithinAt_zero := (hasDerivAt_caraProdFn α 0).continuousAt.continuousWithinAt
  differentiableAt_pos x _ := (hasDerivAt_caraProdFn α x).differentiableAt
  deriv_pos x _ := by
    rw [deriv_caraProdFn]
    exact mul_pos hα (Real.exp_pos _)
  differentiableAt_deriv_pos x _ := (hasDerivAt_deriv_caraProdFn α x).differentiableAt
  deriv_deriv_nonpos x _ := by
    rw [(hasDerivAt_deriv_caraProdFn α x).deriv]
    have hsq : 0 ≤ α ^ 2 := sq_nonneg α
    have hexp : 0 < Real.exp (-α * x) := Real.exp_pos _
    nlinarith

/-- Inverse semi-elasticity $h(x) = \frac{1}{\alpha}(e^{\alpha x} - 1)$ of the CARA production
function $f(x) = 1 - e^{-\alpha x}$ for $x > 0$. -/
theorem invSemiElast_caraProdFn {α : ℝ} (hα : 0 < α) {x : ℝ} (hx : 0 < x) :
    invSemiElast (caraProdFn α) x = (Real.exp (α * x) - 1) / α := by
  have hx_pos : 0 < invSemiElast (caraProdFn α) x :=
    @invSemiElast_pos _ (isContestProdFn_caraProdFn hα).toIsWeakContestProdFn _ hx
  rw [invSemiElast_apply, caraProdFn_apply, deriv_caraProdFn] at hx_pos ⊢
  have hexp_ne : Real.exp (-α * x) ≠ 0 := (Real.exp_pos _).ne'
  have hα_ne : α ≠ 0 := hα.ne'
  have hmul : Real.exp (-α * x) * Real.exp (α * x) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  calc
    (1 - Real.exp (-α * x)) / (α * Real.exp (-α * x)) =
        (Real.exp (-α * x) * Real.exp (α * x) - Real.exp (-α * x)) /
          (α * Real.exp (-α * x)) := by rw [hmul]
    _ = (Real.exp (α * x) - 1) / α := by field_simp

/-- Convexity of $h(x) = \frac{1}{\alpha}(e^{\alpha x} - 1)$ on $(0, \infty)$. -/
theorem convexOn_invSemiElast_caraProdFn {α : ℝ} (hα : 0 < α) :
    ConvexOn ℝ (Set.Ioi 0) (invSemiElast (caraProdFn α)) := by
  have hcont : ContinuousOn (invSemiElast (caraProdFn α)) (Set.Ioi 0) :=
    @continuousOn_invSemiElast _ (isContestProdFn_caraProdFn hα).toIsWeakContestProdFn
  refine @convexOn_of_hasDerivWithinAt2_nonneg (Set.Ioi 0) (convex_Ioi 0)
    (invSemiElast (caraProdFn α)) (fun t ↦ Real.exp (α * t)) (fun t ↦ α * Real.exp (α * t))
    hcont (fun x hx ↦ ?_) (fun x _ ↦ ?_) fun x _ ↦ mul_nonneg hα.le (Real.exp_pos _).le
  · rw [interior_Ioi] at hx
    have hev : invSemiElast (caraProdFn α) =ᶠ[nhds x] fun t ↦ (Real.exp (α * t) - 1) / α := by
      filter_upwards [lt_mem_nhds hx] with t ht
      exact invSemiElast_caraProdFn hα ht
    have hlin : HasDerivAt (fun t : ℝ ↦ α * t) α x :=
      ((hasDerivAt_id x).const_mul α).congr_deriv (by ring)
    have hd : HasDerivAt (fun t : ℝ ↦ (Real.exp (α * t) - 1) / α) (Real.exp (α * x)) x := by
      refine ((((Real.hasDerivAt_exp (α * x)).comp x hlin).sub_const 1).div_const α).congr_deriv ?_
      have hα_ne : α ≠ 0 := hα.ne'
      field_simp
    exact (hd.congr_of_eventuallyEq hev).hasDerivWithinAt
  · have hlin : HasDerivAt (fun t : ℝ ↦ α * t) α x :=
      ((hasDerivAt_id x).const_mul α).congr_deriv (by ring)
    exact ((Real.hasDerivAt_exp (α * x)).comp x hlin).congr_deriv (by ring) |>.hasDerivWithinAt

/-- The Hirshleifer exponential contest production function $f(x) = e^{\alpha x}$ ($\alpha > 0$)
from the footnote to Theorem 1 has constant inverse semi-elasticity $h(x) = 1 / \alpha$. -/
theorem invSemiElast_exp_mul {α : ℝ} (hα : 0 < α) (x : ℝ) :
    invSemiElast (fun t ↦ Real.exp (α * t)) x = 1 / α := by
  have hlin : HasDerivAt (fun t : ℝ ↦ α * t) α x :=
    ((hasDerivAt_id x).const_mul α).congr_deriv (by ring)
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (α * t)) (Real.exp (α * x) * α) x :=
    (Real.hasDerivAt_exp (α * x)).comp x hlin
  rw [invSemiElast_apply, hd.deriv]
  have hexp_ne : Real.exp (α * x) ≠ 0 := (Real.exp_pos _).ne'
  have hα_ne : α ≠ 0 := hα.ne'
  field_simp

/-- Smooth square-root-linear contest production function $f(x) = x + \sqrt{x}$ whose inverse
semi-elasticity $h(x)$ is strictly concave on $(0, \infty)$. -/
noncomputable def sqrtLinearProdFn (x : ℝ) : ℝ :=
  x + Real.sqrt x

/-- Definitional equality for `sqrtLinearProdFn`. -/
theorem sqrtLinearProdFn_def (x : ℝ) : sqrtLinearProdFn x = x + Real.sqrt x :=
  rfl

/-- Evaluation lemma for `sqrtLinearProdFn`. -/
@[simp, grind =]
theorem sqrtLinearProdFn_apply {x : ℝ} : sqrtLinearProdFn x = x + Real.sqrt x :=
  rfl

private lemma hasDerivAt_sqrtLinearProdFn {x : ℝ} (hx : 0 < x) :
    HasDerivAt sqrtLinearProdFn (1 + 1 / (2 * Real.sqrt x)) x :=
  (hasDerivAt_id x).add (Real.hasDerivAt_sqrt hx.ne')

private lemma deriv_sqrtLinearProdFn {x : ℝ} (hx : 0 < x) :
    deriv sqrtLinearProdFn x = 1 + 1 / (2 * Real.sqrt x) :=
  (hasDerivAt_sqrtLinearProdFn hx).deriv

private lemma hasDerivAt_deriv_sqrtLinearProdFn {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv sqrtLinearProdFn) (-(1 / (4 * x * Real.sqrt x))) x := by
  have hev : deriv sqrtLinearProdFn =ᶠ[nhds x] fun t ↦ 1 + 1 / (2 * Real.sqrt t) := by
    filter_upwards [lt_mem_nhds hx] with t ht
    exact deriv_sqrtLinearProdFn ht
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hden : HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt t) (1 / Real.sqrt x) x :=
    ((Real.hasDerivAt_sqrt hx.ne').const_mul 2).congr_deriv (by field_simp)
  have hd : HasDerivAt (fun t : ℝ ↦ 1 + 1 / (2 * Real.sqrt t))
      (-(1 / (4 * x * Real.sqrt x))) x := by
    refine ((hasDerivAt_const x (1 : ℝ)).add
      ((hasDerivAt_const x (1 : ℝ)).div hden (by positivity))).congr_deriv ?_
    set u := Real.sqrt x
    have hu_sq : u ^ 2 = x := Real.sq_sqrt hx.le
    field_simp
    rw [← hu_sq]
    ring
  exact hd.congr_of_eventuallyEq hev

/-- The square-root-linear production function $f(x) = x + \sqrt{x}$ satisfies
`IsContestProdFn`. -/
theorem isContestProdFn_sqrtLinearProdFn : IsContestProdFn sqrtLinearProdFn where
  map_zero := by simp [sqrtLinearProdFn_apply]
  continuousWithinAt_zero := (continuous_id.add Real.continuous_sqrt).continuousWithinAt
  differentiableAt_pos x hx := (hasDerivAt_sqrtLinearProdFn hx).differentiableAt
  deriv_pos x hx := by
    rw [deriv_sqrtLinearProdFn hx]
    positivity
  differentiableAt_deriv_pos x hx := (hasDerivAt_deriv_sqrtLinearProdFn hx).differentiableAt
  deriv_deriv_nonpos x hx := by
    rw [(hasDerivAt_deriv_sqrtLinearProdFn hx).deriv]
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    exact neg_nonpos.mpr (by positivity)

instance : IsContestProdFn sqrtLinearProdFn :=
  isContestProdFn_sqrtLinearProdFn

/-- Inverse semi-elasticity $h(x) = \frac{2x(\sqrt{x} + 1)}{2\sqrt{x} + 1}$ of
$f(x) = x + \sqrt{x}$ for $x > 0$. -/
theorem invSemiElast_sqrtLinearProdFn {x : ℝ} (hx : 0 < x) :
    invSemiElast sqrtLinearProdFn x = 2 * x * (Real.sqrt x + 1) / (2 * Real.sqrt x + 1) := by
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  rw [invSemiElast_apply, sqrtLinearProdFn_apply, deriv_sqrtLinearProdFn hx]
  set u := Real.sqrt x
  have hu_sq : u ^ 2 = x := Real.sq_sqrt hx.le
  field_simp
  rw [← hu_sq]
  ring

private lemma deriv_invSemiElast_sqrtLinearProdFn {x : ℝ} (hx : 0 < x) :
    deriv (invSemiElast sqrtLinearProdFn) x =
      1 + (Real.sqrt x + 1) / (2 * Real.sqrt x + 1) ^ 2 := by
  have hev : invSemiElast sqrtLinearProdFn =ᶠ[nhds x]
      fun t ↦ 2 * t * (Real.sqrt t + 1) / (2 * Real.sqrt t + 1) := by
    filter_upwards [lt_mem_nhds hx] with t ht
    exact invSemiElast_sqrtLinearProdFn ht
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t * (Real.sqrt t + 1))
      (2 * (Real.sqrt x + 1) + 2 * x * (1 / (2 * Real.sqrt x))) x :=
    (((hasDerivAt_id x).const_mul 2).congr_deriv (by ring)).mul
      ((Real.hasDerivAt_sqrt hx.ne').add_const 1)
  have hden : HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt t + 1) (1 / Real.sqrt x) x :=
    (((Real.hasDerivAt_sqrt hx.ne').const_mul 2).add_const 1).congr_deriv (by field_simp)
  have hd : HasDerivAt (fun t : ℝ ↦ 2 * t * (Real.sqrt t + 1) / (2 * Real.sqrt t + 1))
      (1 + (Real.sqrt x + 1) / (2 * Real.sqrt x + 1) ^ 2) x := by
    refine (hnum.div hden (by positivity)).congr_deriv ?_
    set u := Real.sqrt x
    have hu_sq : u ^ 2 = x := Real.sq_sqrt hx.le
    field_simp
    rw [← hu_sq]
    ring
  exact (hd.congr_of_eventuallyEq hev).deriv

/-- Strict concavity of the inverse semi-elasticity of $f(x) = x + \sqrt{x}$ on
$(0, \infty)$. -/
theorem strictConcaveOn_invSemiElast_sqrtLinearProdFn :
    StrictConcaveOn ℝ (Set.Ioi 0) (invSemiElast sqrtLinearProdFn) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0) continuousOn_invSemiElast ?_
  rw [interior_Ioi]
  intro x hx y hy hxy
  rw [deriv_invSemiElast_sqrtLinearProdFn hx, deriv_invSemiElast_sqrtLinearProdFn hy]
  have hu : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hv : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have huv : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt hx.le hxy
  have hlt :
      (Real.sqrt y + 1) / (2 * Real.sqrt y + 1) ^ 2 <
        (Real.sqrt x + 1) / (2 * Real.sqrt x + 1) ^ 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hdiff :
        (Real.sqrt x + 1) * (2 * Real.sqrt y + 1) ^ 2 -
          (Real.sqrt y + 1) * (2 * Real.sqrt x + 1) ^ 2 =
          (Real.sqrt y - Real.sqrt x) *
            (4 * Real.sqrt x * Real.sqrt y + 4 * Real.sqrt x + 4 * Real.sqrt y + 3) := by
      ring
    have hpos :
        0 < (Real.sqrt y - Real.sqrt x) *
          (4 * Real.sqrt x * Real.sqrt y + 4 * Real.sqrt x + 4 * Real.sqrt y + 3) :=
      mul_pos (sub_pos.mpr huv) (by positivity)
    linarith
  linarith

end ContestProductionFunctions

section TriangleConflict

/-- The triangle conflict structure from Section 2:
three players (`Fin 3`) and four battles (`Fin 4`) where battles `0, 1, 2` are bilateral edges
`{0, 1}`, `{1, 2}`, `{2, 0}` and battle `3` is the three-player triangle `{0, 1, 2}`. -/
def triangleConflict : ConflictStructure (Fin 3) (Fin 4) where
  participates i t := match t with
    | 0 => i == 0 || i == 1
    | 1 => i == 1 || i == 2
    | 2 => i == 2 || i == 0
    | 3 => true

/-- Definitional equality for `triangleConflict`. -/
theorem triangleConflict_def :
    triangleConflict = ⟨fun i t ↦ match t with
      | 0 => i == 0 || i == 1
      | 1 => i == 1 || i == 2
      | 2 => i == 2 || i == 0
      | 3 => true⟩ :=
  rfl

/-- Evaluation lemma for `triangleConflict.participates`. -/
@[simp, grind =]
theorem triangleConflict_participates_apply {i : Fin 3} {t : Fin 4} :
    triangleConflict.participates i t = match t with
      | 0 => i == 0 || i == 1
      | 1 => i == 1 || i == 2
      | 2 => i == 2 || i == 0
      | 3 => true :=
  rfl

private lemma triangleConflict_battleSize_le (t : Fin 4) : triangleConflict.battleSize t ≤ 3 := by
  fin_cases t <;> decide

private lemma triangleConflict_playerSizeCount_eq_zero {k : ℕ} (hk : 4 ≤ k) (i : Fin 3) :
    triangleConflict.playerSizeCount i k = 0 := by
  rw [ConflictStructure.playerSizeCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t _
  have hle := triangleConflict_battleSize_le t
  omega

/-- The triangle conflict structure is semi-regular. -/
theorem isSemiRegular_triangleConflict : IsSemiRegular triangleConflict where
  two_le_card_players := by decide
  one_le_card_battles := by decide
  two_le_battleSize := by decide
  one_le_playerBattleCount := by decide
  playerSizeCount_const i j k := by
    rcases lt_or_ge k 4 with hk | hk
    · fin_cases i <;> fin_cases j <;> interval_cases k <;> decide
    · rw [triangleConflict_playerSizeCount_eq_zero hk i,
        triangleConflict_playerSizeCount_eq_zero hk j]

instance : IsSemiRegular triangleConflict :=
  isSemiRegular_triangleConflict

/-- Realized battle sizes of the triangle conflict structure: $\mathcal{K} = \{2, 3\}$. -/
theorem battleSizes_triangleConflict : triangleConflict.battleSizes = {2, 3} := by
  decide

/-- Degree of size-2 battles in the triangle conflict structure: $d_2 = 2$. -/
theorem deg_triangleConflict_two : triangleConflict.deg 2 = 2 := by
  decide

/-- Degree of size-3 battles in the triangle conflict structure: $d_3 = 1$. -/
theorem deg_triangleConflict_three : triangleConflict.deg 3 = 1 := by
  decide

/-- Size-indexed prize vector for the triangle conflict network. -/
def trianglePrizes (v₂ v₃ : ℝ) (k : ℕ) : ℝ :=
  if k = 2 then v₂ else if k = 3 then v₃ else 0

/-- Definitional equality for `trianglePrizes`. -/
theorem trianglePrizes_def (v₂ v₃ : ℝ) (k : ℕ) :
    trianglePrizes v₂ v₃ k = if k = 2 then v₂ else if k = 3 then v₃ else 0 :=
  rfl

/-- Evaluation lemma for `trianglePrizes`. -/
@[simp, grind =]
theorem trianglePrizes_apply {v₂ v₃ : ℝ} {k : ℕ} :
    trianglePrizes v₂ v₃ k = if k = 2 then v₂ else if k = 3 then v₃ else 0 :=
  rfl

/-- Semi-symmetric conflict network on the triangle conflict structure with common production
function $f$, prizes $(v_2, v_3)$, and quadratic effort cost. -/
noncomputable def triangleNetwork (f : ℝ → ℝ) (v₂ v₃ : ℝ) : SemiSymmetricNetwork (Fin 3) (Fin 4) :=
  SemiSymmetricNetwork.ofCommon triangleConflict f (trianglePrizes v₂ v₃) quadCost

/-- Definitional equality for `triangleNetwork`. -/
theorem triangleNetwork_def (f : ℝ → ℝ) (v₂ v₃ : ℝ) :
    triangleNetwork f v₂ v₃ =
      SemiSymmetricNetwork.ofCommon triangleConflict f (trianglePrizes v₂ v₃) quadCost :=
  rfl

/-- Evaluation lemma for `triangleNetwork`. -/
@[simp, grind =]
theorem triangleNetwork_apply {f : ℝ → ℝ} {v₂ v₃ : ℝ} :
    triangleNetwork f v₂ v₃ =
      SemiSymmetricNetwork.ofCommon triangleConflict f (trianglePrizes v₂ v₃) quadCost :=
  rfl

/-- When $f$ is a weak contest production function and $v_2, v_3 > 0$, `triangleNetwork f v₂ v₃`
is a valid weak semi-symmetric conflict network. -/
theorem isWeakSemiSymmetricNetwork_triangleNetwork {f : ℝ → ℝ} [hf : IsWeakContestProdFn f]
    {v₂ v₃ : ℝ} (hv₂ : 0 < v₂) (hv₃ : 0 < v₃) :
    IsWeakSemiSymmetricNetwork (triangleNetwork f v₂ v₃) where
  semiRegular := isSemiRegular_triangleConflict
  prodFn_weak _ _ := hf
  prize_pos k hk := by
    rw [triangleNetwork_apply, SemiSymmetricNetwork.ofCommon_toConflictStructure,
      battleSizes_triangleConflict, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [trianglePrizes_apply, hv₂, hv₃]
  cost_valid := isCostFn_quadCost

/-- When $f$ is a contest production function and $v_2, v_3 > 0$, `triangleNetwork f v₂ v₃` is a
valid semi-symmetric conflict network. -/
theorem isSemiSymmetricNetwork_triangleNetwork {f : ℝ → ℝ} [hf : IsContestProdFn f]
    {v₂ v₃ : ℝ} (hv₂ : 0 < v₂) (hv₃ : 0 < v₃) :
    IsSemiSymmetricNetwork (triangleNetwork f v₂ v₃) where
  semiRegular := isSemiRegular_triangleConflict
  prodFn_valid _ _ := hf
  prize_pos k hk := by
    rw [triangleNetwork_apply, SemiSymmetricNetwork.ofCommon_toConflictStructure,
      battleSizes_triangleConflict, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [trianglePrizes_apply, hv₂, hv₃]
  cost_valid := isCostFn_quadCost

/-- Decomposition of discriminatory-effort equilibrium total effort in the triangle conflict:
$X^* = 2 x_2^* + x_3^*$. -/
theorem triangleNetwork_deEqmTotalEffort_eq {f : ℝ → ℝ} [IsWeakContestProdFn f]
    {v₂ v₃ : ℝ} (hv₂ : 0 < v₂) (hv₃ : 0 < v₃) :
    deEqmTotalEffort (triangleNetwork f v₂ v₃) =
      2 * deEqmEffort (triangleNetwork f v₂ v₃) 2 +
        deEqmEffort (triangleNetwork f v₂ v₃) 3 := by
  have := isWeakSemiSymmetricNetwork_triangleNetwork (f := f) hv₂ hv₃
  rw [deEqmTotalEffort_eq, triangleNetwork_apply, SemiSymmetricNetwork.ofCommon_toConflictStructure,
    battleSizes_triangleConflict, Finset.sum_insert (by decide), Finset.sum_singleton,
    deg_triangleConflict_two, deg_triangleConflict_three]
  push_cast
  ring

/-- Discriminatory-effort first-order condition for size-2 battles in the
triangle conflict: $v_2 \cdot \frac{1}{4} \cdot \frac{1}{h(x_2^*)} = X^*$. -/
theorem triangleNetwork_deEqm_foc_two {f : ℝ → ℝ} [hf : IsWeakContestProdFn f]
    {v₂ v₃ : ℝ} (hv₂ : 0 < v₂) (hv₃ : 0 < v₃) :
    v₂ * (1 / 4) * (1 / invSemiElast f (deEqmEffort (triangleNetwork f v₂ v₃) 2)) =
      deEqmTotalEffort (triangleNetwork f v₂ v₃) := by
  have := isWeakSemiSymmetricNetwork_triangleNetwork (f := f) hv₂ hv₃
  have hk2 : (2 : ℕ) ∈ (triangleNetwork f v₂ v₃).toConflictStructure.battleSizes := by
    simp [triangleNetwork_apply, battleSizes_triangleConflict]
  have hfoc := deEqmEffort_invSemiElast_foc (triangleNetwork f v₂ v₃) hk2
  have hmc : deEqmMarginalCost (triangleNetwork f v₂ v₃) =
      deEqmTotalEffort (triangleNetwork f v₂ v₃) := by
    rw [deEqmMarginalCost_apply, triangleNetwork_apply, SemiSymmetricNetwork.ofCommon_cost,
      deriv_quadCost]
  have hx2_pos : 0 < deEqmEffort (triangleNetwork f v₂ v₃) 2 :=
    deEqmEffort_pos (triangleNetwork f v₂ v₃) hk2
  have hh_ne : invSemiElast f (deEqmEffort (triangleNetwork f v₂ v₃) 2) ≠ 0 :=
    (invSemiElast_pos hx2_pos).ne'
  have hX_ne : deEqmTotalEffort (triangleNetwork f v₂ v₃) ≠ 0 :=
    (deEqmTotalEffort_pos _).ne'
  rw [hmc] at hfoc
  have hpri : (triangleNetwork f v₂ v₃).prize 2 = v₂ := by
    simp [triangleNetwork_apply, trianglePrizes_apply]
  have hprod : (triangleNetwork f v₂ v₃).prodFn 2 = f := by
    simp [triangleNetwork_apply]
  rw [hpri, hprod] at hfoc
  push_cast at hfoc
  rw [div_eq_iff hX_ne] at hfoc
  have h1 : v₂ * ((2 - 1) / (2 : ℝ) ^ 2) = v₂ * (1 / 4) := by ring
  rw [h1] at hfoc
  calc
    v₂ * (1 / 4) * (1 / invSemiElast f (deEqmEffort (triangleNetwork f v₂ v₃) 2)) =
        (v₂ * (1 / 4)) / invSemiElast f (deEqmEffort (triangleNetwork f v₂ v₃) 2) := by ring
    _ = deEqmTotalEffort (triangleNetwork f v₂ v₃) := by
        rw [div_eq_iff hh_ne]
        linarith

/-- Discriminatory-effort first-order condition for size-3 battles in the
triangle conflict: $v_3 \cdot \frac{2}{9} \cdot \frac{1}{h(x_3^*)} = X^*$. -/
theorem triangleNetwork_deEqm_foc_three {f : ℝ → ℝ} [hf : IsWeakContestProdFn f]
    {v₂ v₃ : ℝ} (hv₂ : 0 < v₂) (hv₃ : 0 < v₃) :
    v₃ * (2 / 9) * (1 / invSemiElast f (deEqmEffort (triangleNetwork f v₂ v₃) 3)) =
      deEqmTotalEffort (triangleNetwork f v₂ v₃) := by
  have := isWeakSemiSymmetricNetwork_triangleNetwork (f := f) hv₂ hv₃
  have hk3 : (3 : ℕ) ∈ (triangleNetwork f v₂ v₃).toConflictStructure.battleSizes := by
    simp [triangleNetwork_apply, battleSizes_triangleConflict]
  have hfoc := deEqmEffort_invSemiElast_foc (triangleNetwork f v₂ v₃) hk3
  have hmc : deEqmMarginalCost (triangleNetwork f v₂ v₃) =
      deEqmTotalEffort (triangleNetwork f v₂ v₃) := by
    rw [deEqmMarginalCost_apply, triangleNetwork_apply, SemiSymmetricNetwork.ofCommon_cost,
      deriv_quadCost]
  have hx3_pos : 0 < deEqmEffort (triangleNetwork f v₂ v₃) 3 :=
    deEqmEffort_pos (triangleNetwork f v₂ v₃) hk3
  have hh_ne : invSemiElast f (deEqmEffort (triangleNetwork f v₂ v₃) 3) ≠ 0 :=
    (invSemiElast_pos hx3_pos).ne'
  have hX_ne : deEqmTotalEffort (triangleNetwork f v₂ v₃) ≠ 0 :=
    (deEqmTotalEffort_pos _).ne'
  rw [hmc] at hfoc
  have hpri : (triangleNetwork f v₂ v₃).prize 3 = v₃ := by
    simp [triangleNetwork_apply, trianglePrizes_apply]
  have hprod : (triangleNetwork f v₂ v₃).prodFn 3 = f := by
    simp [triangleNetwork_apply]
  rw [hpri, hprod] at hfoc
  push_cast at hfoc
  rw [div_eq_iff hX_ne] at hfoc
  have h1 : v₃ * ((3 - 1) / (3 : ℝ) ^ 2) = v₃ * (2 / 9) := by ring
  rw [h1] at hfoc
  calc
    v₃ * (2 / 9) * (1 / invSemiElast f (deEqmEffort (triangleNetwork f v₂ v₃) 3)) =
        (v₃ * (2 / 9)) / invSemiElast f (deEqmEffort (triangleNetwork f v₂ v₃) 3) := by ring
    _ = deEqmTotalEffort (triangleNetwork f v₂ v₃) := by
        rw [div_eq_iff hh_ne]
        linarith

/-- Closed-form discriminatory-effort equilibrium total effort in Section 2 for
$f_2(x) = 2 x^{1/2}$, $v_2 = 5$, and $v_3 = 72$: $X^* = \sqrt{37} / 2$. -/
theorem deEqmTotalEffort_triangleNetwork_prodFn2 :
    deEqmTotalEffort (triangleNetwork prodFn2 5 72) = Real.sqrt 37 / 2 := by
  have := isWeakSemiSymmetricNetwork_triangleNetwork (f := prodFn2)
    (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 72)
  set net := triangleNetwork prodFn2 5 72
  set X := deEqmTotalEffort net
  set x₂ := deEqmEffort net 2
  set x₃ := deEqmEffort net 3
  have hk2 : (2 : ℕ) ∈ net.toConflictStructure.battleSizes := by
    simp [net, triangleNetwork_apply, battleSizes_triangleConflict]
  have hk3 : (3 : ℕ) ∈ net.toConflictStructure.battleSizes := by
    simp [net, triangleNetwork_apply, battleSizes_triangleConflict]
  have hX_pos : 0 < X := deEqmTotalEffort_pos net
  have hx2_pos : 0 < x₂ := deEqmEffort_pos net hk2
  have hx3_pos : 0 < x₃ := deEqmEffort_pos net hk3
  have hfoc2 := triangleNetwork_deEqm_foc_two (f := prodFn2) (by norm_num : (0 : ℝ) < 5)
    (by norm_num : (0 : ℝ) < 72)
  have hfoc3 := triangleNetwork_deEqm_foc_three (f := prodFn2) (by norm_num : (0 : ℝ) < 5)
    (by norm_num : (0 : ℝ) < 72)
  change (5 : ℝ) * (1 / 4) * (1 / invSemiElast prodFn2 x₂) = X at hfoc2
  change (72 : ℝ) * (2 / 9) * (1 / invSemiElast prodFn2 x₃) = X at hfoc3
  rw [invSemiElast_prodFn2 hx2_pos] at hfoc2
  rw [invSemiElast_prodFn2 hx3_pos] at hfoc3
  have hx2_ne : x₂ ≠ 0 := hx2_pos.ne'
  have hx3_ne : x₃ ≠ 0 := hx3_pos.ne'
  have hX_ne : X ≠ 0 := hX_pos.ne'
  have hx2_eq : x₂ = 5 / (8 * X) := by
    field_simp at hfoc2 ⊢
    linarith
  have hx3_eq : x₃ = 8 / X := by
    field_simp at hfoc3 ⊢
    linarith
  have hsum : X = 2 * x₂ + x₃ :=
    triangleNetwork_deEqmTotalEffort_eq (f := prodFn2) (by norm_num) (by norm_num)
  have hsq : X ^ 2 = 37 / 4 := by
    rw [hx2_eq, hx3_eq] at hsum
    have hmul : X * X = 37 / 4 := by
      field_simp at hsum ⊢
      linarith
    linarith [sq X]
  calc
    X = Real.sqrt (X ^ 2) := (Real.sqrt_sq hX_pos.le).symm
    _ = Real.sqrt (37 / 4) := by rw [hsq]
    _ = Real.sqrt 37 / Real.sqrt 4 := Real.sqrt_div (by norm_num) 4
    _ = Real.sqrt 37 / 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Closed-form discriminatory-effort equilibrium total effort in Section 2 for
$f_3(x) = 2 x^{1/2}$ ($x \le 1$), $x + 1$ ($x > 1$), $v_2 = 5$, and $v_3 = 72$:
$X^* = (\sqrt{70} - 1) / 2$. -/
theorem deEqmTotalEffort_triangleNetwork_prodFn3 :
    deEqmTotalEffort (triangleNetwork prodFn3 5 72) = (Real.sqrt 70 - 1) / 2 := by
  have := isWeakSemiSymmetricNetwork_triangleNetwork (f := prodFn3)
    (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 72)
  set net := triangleNetwork prodFn3 5 72
  set X : ℝ := (Real.sqrt 70 - 1) / 2
  set x₂ : ℝ := 5 / (8 * X)
  set x₃ : ℝ := 16 / X - 1
  have hsqrt_sq : Real.sqrt 70 ^ 2 = 70 := Real.sq_sqrt (by norm_num)
  have hsqrt_gt : (8 : ℝ) < Real.sqrt 70 := by
    rw [show (8 : ℝ) = Real.sqrt 64 by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_lt : Real.sqrt 70 < 9 := by
    rw [show (9 : ℝ) = Real.sqrt 81 by
      rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hX_pos : 0 < X := by dsimp only [X]; linarith
  have hX_lt : X < 4 := by dsimp only [X]; linarith
  have hx2_pos : 0 < x₂ := by dsimp only [x₂]; positivity
  have hx2_le : x₂ ≤ 1 := by
    dsimp only [x₂]
    rw [div_le_one (by positivity)]
    dsimp only [X]
    linarith
  have hx3_gt : 1 < x₃ := by
    dsimp only [x₃]
    have h16 : (2 : ℝ) < 16 / X := by rw [lt_div_iff₀ hX_pos]; linarith
    linarith
  have hsum : 2 * x₂ + x₃ = X := by
    have hX_ne : X ≠ 0 := hX_pos.ne'
    have hquad : X * (X + 1) = 69 / 4 := by
      dsimp only [X]
      nlinarith [hsqrt_sq]
    dsimp only [x₂, x₃]
    field_simp
    linarith
  let v : ℕ → ℝ := fun k ↦ if k = 2 then x₂ else x₃
  have hv_pos : ∀ k ∈ net.toConflictStructure.battleSizes, 0 < v k := by
    intro k hk
    rw [show net.toConflictStructure.battleSizes = {2, 3} by
      simp [net, triangleNetwork_apply, battleSizes_triangleConflict]] at hk
    rw [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp only [v, ↓reduceIte, Nat.reduceEqDiff]
    · exact hx2_pos
    · linarith
  have hv_sum : ∑ l ∈ net.toConflictStructure.battleSizes,
      (net.toConflictStructure.deg l : ℝ) * v l = X := by
    have hcs : net.toConflictStructure = triangleConflict := rfl
    rw [hcs, battleSizes_triangleConflict, Finset.sum_insert (by decide), Finset.sum_singleton,
      deg_triangleConflict_two, deg_triangleConflict_three]
    simp only [v, ↓reduceIte, Nat.reduceEqDiff]
    push_cast
    linarith
  have hv_eq : ∀ k ∈ net.toConflictStructure.battleSizes, v k = deEqmEffort net k := by
    refine deEqmEffort_unique net hv_pos fun k hk ↦ ?_
    rw [hv_sum, show deriv net.cost X = X by
      simp [net, triangleNetwork_apply, deriv_quadCost]]
    rw [show net.toConflictStructure.battleSizes = {2, 3} by
      simp [net, triangleNetwork_apply, battleSizes_triangleConflict]] at hk
    rw [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · simp only [net, triangleNetwork_apply, SemiSymmetricNetwork.ofCommon_prize,
        SemiSymmetricNetwork.ofCommon_prodFn, trianglePrizes_apply, v, ↓reduceIte, Nat.cast_ofNat]
      rw [invSemiElast_prodFn3_of_le hx2_pos hx2_le]
      have hX_ne : X ≠ 0 := hX_pos.ne'
      dsimp only [x₂]
      field_simp
      norm_num
    · simp only [net, triangleNetwork_apply, SemiSymmetricNetwork.ofCommon_prize,
        SemiSymmetricNetwork.ofCommon_prodFn, trianglePrizes_apply, v, Nat.reduceEqDiff, ↓reduceIte,
        Nat.cast_ofNat]
      rw [invSemiElast_prodFn3_of_gt hx3_gt]
      have hX_ne : X ≠ 0 := hX_pos.ne'
      dsimp only [x₃]
      field_simp
      ring
  have hk2 : (2 : ℕ) ∈ net.toConflictStructure.battleSizes := by
    simp [net, triangleNetwork_apply, battleSizes_triangleConflict]
  have hk3 : (3 : ℕ) ∈ net.toConflictStructure.battleSizes := by
    simp [net, triangleNetwork_apply, battleSizes_triangleConflict]
  have heq2 : deEqmEffort net 2 = x₂ := (hv_eq 2 hk2).symm
  have heq3 : deEqmEffort net 3 = x₃ := (hv_eq 3 hk3).symm
  rw [triangleNetwork_deEqmTotalEffort_eq (f := prodFn3) (by norm_num) (by norm_num),
    heq2, heq3, hsum]

end TriangleConflict

section SimplicialConflict

/-- The simplicial conflict structure from Example 1: four players (`Fin 4`) and nine battles
(`Fin 9`) consisting of four
bilateral edges (`0..3`), four size-3 triangular faces (`4..7`), and one size-4 full simplex
battle (`8`). -/
def simplicialConflict : ConflictStructure (Fin 4) (Fin 9) where
  participates i t := match t with
    | 0 => i == 0 || i == 1
    | 1 => i == 1 || i == 2
    | 2 => i == 2 || i == 3
    | 3 => i == 3 || i == 0
    | 4 => i != 0
    | 5 => i != 1
    | 6 => i != 2
    | 7 => i != 3
    | 8 => true

/-- Definitional equality for `simplicialConflict`. -/
theorem simplicialConflict_def :
    simplicialConflict = ⟨fun i t ↦ match t with
      | 0 => i == 0 || i == 1
      | 1 => i == 1 || i == 2
      | 2 => i == 2 || i == 3
      | 3 => i == 3 || i == 0
      | 4 => i != 0
      | 5 => i != 1
      | 6 => i != 2
      | 7 => i != 3
      | 8 => true⟩ :=
  rfl

/-- Evaluation lemma for `simplicialConflict.participates`. -/
@[simp, grind =]
theorem simplicialConflict_participates_apply {i : Fin 4} {t : Fin 9} :
    simplicialConflict.participates i t = match t with
      | 0 => i == 0 || i == 1
      | 1 => i == 1 || i == 2
      | 2 => i == 2 || i == 3
      | 3 => i == 3 || i == 0
      | 4 => i != 0
      | 5 => i != 1
      | 6 => i != 2
      | 7 => i != 3
      | 8 => true :=
  rfl

private lemma simplicialConflict_battleSize_le (t : Fin 9) :
    simplicialConflict.battleSize t ≤ 4 := by
  fin_cases t <;> decide

private lemma simplicialConflict_playerSizeCount_eq_zero {k : ℕ} (hk : 5 ≤ k) (i : Fin 4) :
    simplicialConflict.playerSizeCount i k = 0 := by
  rw [ConflictStructure.playerSizeCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t _
  have hle := simplicialConflict_battleSize_le t
  omega

/-- The simplicial conflict structure is semi-regular. -/
theorem isSemiRegular_simplicialConflict : IsSemiRegular simplicialConflict where
  two_le_card_players := by decide
  one_le_card_battles := by decide
  two_le_battleSize := by decide
  one_le_playerBattleCount := by decide
  playerSizeCount_const i j k := by
    rcases lt_or_ge k 5 with hk | hk
    · fin_cases i <;> fin_cases j <;> interval_cases k <;> decide
    · rw [simplicialConflict_playerSizeCount_eq_zero hk i,
        simplicialConflict_playerSizeCount_eq_zero hk j]

instance : IsSemiRegular simplicialConflict :=
  isSemiRegular_simplicialConflict

/-- Realized battle sizes of the simplicial conflict structure: $\mathcal{K} = \{2, 3, 4\}$. -/
theorem battleSizes_simplicialConflict : simplicialConflict.battleSizes = {2, 3, 4} := by
  decide

/-- Degree of size-2 battles in the simplicial conflict structure: $d_2 = 2$. -/
theorem deg_simplicialConflict_two : simplicialConflict.deg 2 = 2 := by
  decide

/-- Degree of size-3 battles in the simplicial conflict structure: $d_3 = 3$. -/
theorem deg_simplicialConflict_three : simplicialConflict.deg 3 = 3 := by
  decide

/-- Degree of size-4 battles in the simplicial conflict structure: $d_4 = 1$. -/
theorem deg_simplicialConflict_four : simplicialConflict.deg 4 = 1 := by
  decide

/-- Size-indexed prize vector for the simplicial conflict network. -/
def simplicialPrizes (v₂ v₃ v₄ : ℝ) (k : ℕ) : ℝ :=
  if k = 2 then v₂ else if k = 3 then v₃ else if k = 4 then v₄ else 0

/-- Definitional equality for `simplicialPrizes`. -/
theorem simplicialPrizes_def (v₂ v₃ v₄ : ℝ) (k : ℕ) :
    simplicialPrizes v₂ v₃ v₄ k =
      if k = 2 then v₂ else if k = 3 then v₃ else if k = 4 then v₄ else 0 :=
  rfl

/-- Evaluation lemma for `simplicialPrizes`. -/
@[simp, grind =]
theorem simplicialPrizes_apply {v₂ v₃ v₄ : ℝ} {k : ℕ} :
    simplicialPrizes v₂ v₃ v₄ k =
      if k = 2 then v₂ else if k = 3 then v₃ else if k = 4 then v₄ else 0 :=
  rfl

/-- Semi-symmetric conflict network on the simplicial conflict structure with common production
function $f$, prizes $(v_2, v_3, v_4)$, and quadratic effort cost. -/
noncomputable def simplicialNetwork (f : ℝ → ℝ) (v₂ v₃ v₄ : ℝ) :
    SemiSymmetricNetwork (Fin 4) (Fin 9) :=
  SemiSymmetricNetwork.ofCommon simplicialConflict f (simplicialPrizes v₂ v₃ v₄) quadCost

/-- Definitional equality for `simplicialNetwork`. -/
theorem simplicialNetwork_def (f : ℝ → ℝ) (v₂ v₃ v₄ : ℝ) :
    simplicialNetwork f v₂ v₃ v₄ =
      SemiSymmetricNetwork.ofCommon simplicialConflict f (simplicialPrizes v₂ v₃ v₄) quadCost :=
  rfl

/-- Evaluation lemma for `simplicialNetwork`. -/
@[simp, grind =]
theorem simplicialNetwork_apply {f : ℝ → ℝ} {v₂ v₃ v₄ : ℝ} :
    simplicialNetwork f v₂ v₃ v₄ =
      SemiSymmetricNetwork.ofCommon simplicialConflict f (simplicialPrizes v₂ v₃ v₄) quadCost :=
  rfl

/-- When $f$ is a contest production function and $v_2, v_3, v_4 > 0$,
`simplicialNetwork f v₂ v₃ v₄` is a valid semi-symmetric conflict network. -/
theorem isSemiSymmetricNetwork_simplicialNetwork {f : ℝ → ℝ} [hf : IsContestProdFn f]
    {v₂ v₃ v₄ : ℝ} (hv₂ : 0 < v₂) (hv₃ : 0 < v₃) (hv₄ : 0 < v₄) :
    IsSemiSymmetricNetwork (simplicialNetwork f v₂ v₃ v₄) where
  semiRegular := isSemiRegular_simplicialConflict
  prodFn_valid _ _ := hf
  prize_pos k hk := by
    rw [simplicialNetwork_apply, SemiSymmetricNetwork.ofCommon_toConflictStructure,
      battleSizes_simplicialConflict, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> simp [simplicialPrizes_apply, hv₂, hv₃, hv₄]
  cost_valid := isCostFn_quadCost

/-- Size-indexed Tullock production functions $f_k(x) = A_k x^{r_k}$ ($k \in \{2, 3, 4\}$) for the
simplicial conflict network. -/
noncomputable def simplicialTullockProdFn (A₂ A₃ A₄ r₂ r₃ r₄ : ℝ) (k : ℕ) : ℝ → ℝ :=
  if k = 2 then tullockProdFn A₂ r₂
  else if k = 3 then tullockProdFn A₃ r₃
  else if k = 4 then tullockProdFn A₄ r₄
  else tullockProdFn 1 1

/-- Definitional equality for `simplicialTullockProdFn`. -/
theorem simplicialTullockProdFn_def (A₂ A₃ A₄ r₂ r₃ r₄ : ℝ) (k : ℕ) :
    simplicialTullockProdFn A₂ A₃ A₄ r₂ r₃ r₄ k =
      if k = 2 then tullockProdFn A₂ r₂
      else if k = 3 then tullockProdFn A₃ r₃
      else if k = 4 then tullockProdFn A₄ r₄
      else tullockProdFn 1 1 :=
  rfl

/-- Evaluation lemma for `simplicialTullockProdFn`. -/
@[simp, grind =]
theorem simplicialTullockProdFn_apply {A₂ A₃ A₄ r₂ r₃ r₄ : ℝ} {k : ℕ} :
    simplicialTullockProdFn A₂ A₃ A₄ r₂ r₃ r₄ k =
      if k = 2 then tullockProdFn A₂ r₂
      else if k = 3 then tullockProdFn A₃ r₃
      else if k = 4 then tullockProdFn A₄ r₄
      else tullockProdFn 1 1 :=
  rfl

/-- Simplicial conflict network with heterogeneous Tullock technologies
$f_k(x) = A_k x^{r_k}$ ($k \in \{2, 3, 4\}$) and quadratic cost. -/
noncomputable def simplicialTullockNetwork (A₂ A₃ A₄ r₂ r₃ r₄ v₂ v₃ v₄ : ℝ) :
    SemiSymmetricNetwork (Fin 4) (Fin 9) where
  toConflictStructure := simplicialConflict
  prodFn := simplicialTullockProdFn A₂ A₃ A₄ r₂ r₃ r₄
  prize := simplicialPrizes v₂ v₃ v₄
  cost := quadCost

/-- Definitional equality for `simplicialTullockNetwork`. -/
theorem simplicialTullockNetwork_def (A₂ A₃ A₄ r₂ r₃ r₄ v₂ v₃ v₄ : ℝ) :
    simplicialTullockNetwork A₂ A₃ A₄ r₂ r₃ r₄ v₂ v₃ v₄ =
      ⟨simplicialConflict, simplicialTullockProdFn A₂ A₃ A₄ r₂ r₃ r₄,
        simplicialPrizes v₂ v₃ v₄, quadCost⟩ :=
  rfl

/-- Evaluation lemma for `simplicialTullockNetwork`. -/
@[simp, grind =]
theorem simplicialTullockNetwork_apply {A₂ A₃ A₄ r₂ r₃ r₄ v₂ v₃ v₄ : ℝ} :
    simplicialTullockNetwork A₂ A₃ A₄ r₂ r₃ r₄ v₂ v₃ v₄ =
      ⟨simplicialConflict, simplicialTullockProdFn A₂ A₃ A₄ r₂ r₃ r₄,
        simplicialPrizes v₂ v₃ v₄, quadCost⟩ :=
  rfl

/-- Validity of `simplicialTullockNetwork` as a semi-symmetric conflict network when
$A_k > 0$, $r_k \in (0, 1]$, and $v_k > 0$. -/
theorem isSemiSymmetricNetwork_simplicialTullockNetwork
    {A₂ A₃ A₄ r₂ r₃ r₄ v₂ v₃ v₄ : ℝ}
    (hA₂ : 0 < A₂) (hA₃ : 0 < A₃) (hA₄ : 0 < A₄)
    (hr₂0 : 0 < r₂) (hr₂1 : r₂ ≤ 1)
    (hr₃0 : 0 < r₃) (hr₃1 : r₃ ≤ 1)
    (hr₄0 : 0 < r₄) (hr₄1 : r₄ ≤ 1)
    (hv₂ : 0 < v₂) (hv₃ : 0 < v₃) (hv₄ : 0 < v₄) :
    IsSemiSymmetricNetwork (simplicialTullockNetwork A₂ A₃ A₄ r₂ r₃ r₄ v₂ v₃ v₄) where
  semiRegular := isSemiRegular_simplicialConflict
  prodFn_valid k hk := by
    rw [simplicialTullockNetwork_apply, battleSizes_simplicialConflict, Finset.mem_insert,
      Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> simp only [simplicialTullockNetwork_apply,
      simplicialTullockProdFn_apply, Nat.reduceEqDiff, ↓reduceIte]
    · exact isContestProdFn_tullockProdFn hA₂ hr₂0 hr₂1
    · exact isContestProdFn_tullockProdFn hA₃ hr₃0 hr₃1
    · exact isContestProdFn_tullockProdFn hA₄ hr₄0 hr₄1
  prize_pos k hk := by
    rw [simplicialTullockNetwork_apply, battleSizes_simplicialConflict, Finset.mem_insert,
      Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> simp [simplicialTullockNetwork_apply,
      simplicialPrizes_apply, hv₂, hv₃, hv₄]
  cost_valid := isCostFn_quadCost

/-- Closed-form discriminatory-effort equilibrium total effort on the
simplicial conflict network with Tullock technologies $f_k(x) = A_k x^{r_k}$:
$$X^* = \sqrt{\frac{v_2 r_2}{2} + \frac{2 v_3 r_3}{3} + \frac{3 v_4 r_4}{16}}.$$ -/
theorem deEqmTotalEffort_simplicialTullockNetwork
    {A₂ A₃ A₄ r₂ r₃ r₄ v₂ v₃ v₄ : ℝ}
    (hA₂ : 0 < A₂) (hA₃ : 0 < A₃) (hA₄ : 0 < A₄)
    (hr₂0 : 0 < r₂) (hr₂1 : r₂ ≤ 1)
    (hr₃0 : 0 < r₃) (hr₃1 : r₃ ≤ 1)
    (hr₄0 : 0 < r₄) (hr₄1 : r₄ ≤ 1)
    (hv₂ : 0 < v₂) (hv₃ : 0 < v₃) (hv₄ : 0 < v₄) :
    deEqmTotalEffort (simplicialTullockNetwork A₂ A₃ A₄ r₂ r₃ r₄ v₂ v₃ v₄) =
      Real.sqrt (v₂ * r₂ / 2 + 2 * v₃ * r₃ / 3 + 3 * v₄ * r₄ / 16) := by
  have := isSemiSymmetricNetwork_simplicialTullockNetwork hA₂ hA₃ hA₄ hr₂0 hr₂1 hr₃0 hr₃1
    hr₄0 hr₄1 hv₂ hv₃ hv₄
  set net := simplicialTullockNetwork A₂ A₃ A₄ r₂ r₃ r₄ v₂ v₃ v₄
  set X := deEqmTotalEffort net
  set x₂ := deEqmEffort net 2
  set x₃ := deEqmEffort net 3
  set x₄ := deEqmEffort net 4
  have hk2 : (2 : ℕ) ∈ net.toConflictStructure.battleSizes := by
    simp [net, simplicialTullockNetwork_apply, battleSizes_simplicialConflict]
  have hk3 : (3 : ℕ) ∈ net.toConflictStructure.battleSizes := by
    simp [net, simplicialTullockNetwork_apply, battleSizes_simplicialConflict]
  have hk4 : (4 : ℕ) ∈ net.toConflictStructure.battleSizes := by
    simp [net, simplicialTullockNetwork_apply, battleSizes_simplicialConflict]
  have hX_pos : 0 < X := deEqmTotalEffort_pos net
  have hx2_pos : 0 < x₂ := deEqmEffort_pos net hk2
  have hx3_pos : 0 < x₃ := deEqmEffort_pos net hk3
  have hx4_pos : 0 < x₄ := deEqmEffort_pos net hk4
  have hmc : deEqmMarginalCost net = X := by
    rw [deEqmMarginalCost_apply]
    simp [net, simplicialTullockNetwork_apply, deriv_quadCost, X]
  have hfoc2 := deEqmEffort_invSemiElast_foc net hk2
  have hfoc3 := deEqmEffort_invSemiElast_foc net hk3
  have hfoc4 := deEqmEffort_invSemiElast_foc net hk4
  rw [hmc] at hfoc2 hfoc3 hfoc4
  simp only [net, simplicialTullockNetwork_apply, simplicialPrizes_apply,
    simplicialTullockProdFn_apply, Nat.reduceEqDiff, ↓reduceIte, Nat.cast_ofNat]
    at hfoc2 hfoc3 hfoc4
  change v₂ * ((2 - 1) / (2 : ℝ) ^ 2) / X = invSemiElast (tullockProdFn A₂ r₂) x₂ at hfoc2
  change v₃ * ((3 - 1) / (3 : ℝ) ^ 2) / X = invSemiElast (tullockProdFn A₃ r₃) x₃ at hfoc3
  change v₄ * ((4 - 1) / (4 : ℝ) ^ 2) / X = invSemiElast (tullockProdFn A₄ r₄) x₄ at hfoc4
  rw [invSemiElast_tullockProdFn hA₂ hr₂0 hx2_pos] at hfoc2
  rw [invSemiElast_tullockProdFn hA₃ hr₃0 hx3_pos] at hfoc3
  rw [invSemiElast_tullockProdFn hA₄ hr₄0 hx4_pos] at hfoc4
  have hX_ne : X ≠ 0 := hX_pos.ne'
  have hr₂_ne : r₂ ≠ 0 := hr₂0.ne'
  have hr₃_ne : r₃ ≠ 0 := hr₃0.ne'
  have hr₄_ne : r₄ ≠ 0 := hr₄0.ne'
  have hx2_eq : x₂ = v₂ * r₂ / (4 * X) := by
    field_simp at hfoc2 ⊢
    linarith
  have hx3_eq : x₃ = 2 * v₃ * r₃ / (9 * X) := by
    field_simp at hfoc3 ⊢
    linarith
  have hx4_eq : x₄ = 3 * v₄ * r₄ / (16 * X) := by
    field_simp at hfoc4 ⊢
    linarith
  have hsum : X = 2 * x₂ + 3 * x₃ + x₄ := by
    have h := deEqmTotalEffort_eq net
    have hcs : net.toConflictStructure = simplicialConflict := rfl
    change X = ∑ k ∈ net.toConflictStructure.battleSizes,
      (net.toConflictStructure.deg k : ℝ) * deEqmEffort net k at h
    rw [hcs, battleSizes_simplicialConflict, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, deg_simplicialConflict_two,
      deg_simplicialConflict_three, deg_simplicialConflict_four] at h
    push_cast at h
    change X = 2 * x₂ + (3 * x₃ + 1 * x₄) at h
    linarith
  have hsq : X ^ 2 = v₂ * r₂ / 2 + 2 * v₃ * r₃ / 3 + 3 * v₄ * r₄ / 16 := by
    rw [hx2_eq, hx3_eq, hx4_eq] at hsum
    have hmul : X * X = v₂ * r₂ / 2 + 2 * v₃ * r₃ / 3 + 3 * v₄ * r₄ / 16 := by
      field_simp at hsum ⊢
      linarith
    linarith [sq X]
  calc
    X = Real.sqrt (X ^ 2) := (Real.sqrt_sq hX_pos.le).symm
    _ = Real.sqrt (v₂ * r₂ / 2 + 2 * v₃ * r₃ / 3 + 3 * v₄ * r₄ / 16) := by rw [hsq]

end SimplicialConflict

section NonVacuityWitnesses

/-- Joint intended-domain non-vacuity witness: there exists a valid semi-symmetric conflict network
with common contest production function on a conflict structure possessing at least two distinct
battle sizes (realized by the triangle conflict network). -/
theorem exists_nontrivial_semiSymmetricNetwork :
    ∃ (cs : ConflictStructure (Fin 3) (Fin 4)) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ),
      IsSemiSymmetricNetwork (SemiSymmetricNetwork.ofCommon cs f v C) ∧
        2 ≤ cs.battleSizes.card := by
  refine ⟨triangleConflict, prodFn2, trianglePrizes 5 72, quadCost, ?_, ?_⟩
  · exact isSemiSymmetricNetwork_triangleNetwork (f := prodFn2) (by norm_num) (by norm_num)
  · decide

/-- Joint intended-domain non-vacuity witness with heterogeneous size-indexed Tullock technologies
on a semi-regular conflict structure possessing three distinct battle sizes (realized by the
simplicial conflict network). -/
theorem exists_simplicial_semiSymmetricNetwork :
    ∃ (cs : ConflictStructure (Fin 4) (Fin 9)) (f : ℕ → ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ),
      IsSemiSymmetricNetwork ⟨cs, f, v, C⟩ ∧ 3 ≤ cs.battleSizes.card := by
  refine ⟨simplicialConflict, simplicialTullockProdFn 1 1 1 (1 / 2) (1 / 3) (1 / 4),
    simplicialPrizes 2 3 16, quadCost, ?_, ?_⟩
  · exact isSemiSymmetricNetwork_simplicialTullockNetwork
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · decide

end NonVacuityWitnesses

end Papers.arxiv_2302_09861
