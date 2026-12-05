module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maojun Zhang, Yang Li, Dongzhu Liu, Richeng
   Jin, Guangxu Zhu, Caijun Zhong, Tony Q. S. Quek, "Joint Compression and Deadline Optimization
   for Wireless Federated Learning", arXiv:2305.03969 (v2), https://arxiv.org/abs/2305.03969.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strict
public import Papers.arxiv_2305_03969.CompressionOptimization

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Deadline Optimization and Bisection Convergence for Wireless Federated Learning

Formalization of the rate-latency convexity lemma, the per-round transmission deadline subproblem
$\mathscr{P}_5$, equivalence with the joint surrogate $\mathscr{P}_3$, unique optimal deadline
existence and stationary-point characterization under positive asymptotic slope, adaptive deadline
monotonicity in $B_t$ (Remark 4), unboundedness below under negative slope, and geometric
convergence plus $\lceil \log_2(\mathscr{R} / \mathrm{tol}) \rceil_+$ step complexity of
bisection (Remark 5) from Zhang, Li, Liu, Jin, Zhu, Zhong, and Quek (`arXiv:2305.03969v2`,
Section 4.2.2 and Appendix E).

## Main declarations

- `mulExpTwoPowDiv`, `hasDerivAt_mulExpTwoPowDiv`, `hasDerivAt_deriv_mulExpTwoPowDiv`,
  `deriv_deriv_mulExpTwoPowDiv`, `deriv2_mulExpTwoPowDiv_pos`, `strictConvexOn_mulExpTwoPowDiv`,
  `convexOn_mulExpTwoPowDiv`, `not_convexOn_mulExpTwoPowDiv_at_boundary`.
- `maxCompTime`, `problemP5Obj`, `problemP3Obj_eq_problemP5Obj`, `lemma4_problemP5_convex`,
  `lemma4_problemP5_strictConvex`, `problemP3_deadline_convex`, `problemP3_deadline_strictConvex`.
- `isMinOn_problemP5Obj_iff_deriv_eq_zero`, `existsUnique_optimalDeadline_P5`,
  `existsUnique_optimalDeadline_P3`, `optimalDeadline`, `maxCompTime_lt_optimalDeadline`,
  `problemP3Obj_optimalDeadline_le`, `problemP3Obj_optimalDeadline_lt`,
  `problemP5_unbounded_below_of_neg_slope`, `optimalDeadline_anti_B_t`,
  `optimalDeadline_strictAnti_B_t`.
- `bisectionStep`, `bisectionApprox`, `bisectionApprox_dist_le`,
  `bisectionApprox_dist_le_of_strictMonoOn`, `problemP5_bisection_dist_le`,
  `optimalDeadline_bisection_dist_le`, `bisectionApprox_tol_of_natCeil_logb`,
  `invMulTwoPow_bisection_dist_le`, `invMulTwoPow_bisection_tol`, `optimalDeadline_bisection_tol`.

## Source correspondence

- `JCDO_formal_paper_final.tex` (`arXiv:2305.03969v2`):
  - Section 4.2.2: Subproblem $\mathscr{P}_5$ (lines 947--952), Lemma 4 (`\label{convex lemma}`,
    lines 953--958), bisection search (line 960), Remark 4 (adaptive deadline adjustment,
    lines 961--970; Remark 3 in v1), and Remark 5 (`\label{remark: time complexity analysis}`,
    lines 1132--1141, bisection complexity for $h^{-1}$ and $\mathscr{P}_5$): `maxCompTime`,
    `problemP5Obj`, `problemP3Obj_eq_problemP5Obj`, `lemma4_problemP5_convex`,
    `lemma4_problemP5_strictConvex`, `existsUnique_optimalDeadline_P5`, `optimalDeadline`,
    `optimalDeadline_anti_B_t`, `optimalDeadline_strictAnti_B_t`, `bisectionStep`,
    `bisectionApprox`, `problemP5_bisection_dist_le`, `optimalDeadline_bisection_dist_le`,
    `bisectionApprox_tol_of_natCeil_logb`, `invMulTwoPow_bisection_dist_le`,
    `invMulTwoPow_bisection_tol`, `optimalDeadline_bisection_tol`.
  - Appendix E (`\label{subsec:proof of convex lemma}`, lines 1540--1552): `mulExpTwoPowDiv`,
    `deriv_deriv_mulExpTwoPowDiv`, `deriv2_mulExpTwoPowDiv_pos`, `strictConvexOn_mulExpTwoPowDiv`,
    `convexOn_mulExpTwoPowDiv`, `not_convexOn_mulExpTwoPowDiv_at_boundary`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2305_03969

private lemma log_two_pos_dl : 0 < Real.log 2 := Real.log_pos one_lt_two

/-! ### 1. Auxiliary Rate-Latency Function and Second-Derivative Strict Convexity -/

/-- Auxiliary rate-latency function `x ↦ x * Real.exp (((2 : ℝ) ^ (c / (x - b)) - 1) / y)`. -/
def mulExpTwoPowDiv (b c y x : ℝ) : ℝ := x * Real.exp (((2 : ℝ) ^ (c / (x - b)) - 1) / y)

/-- Definitional equality for `mulExpTwoPowDiv`. -/
theorem mulExpTwoPowDiv_def (b c y x : ℝ) :
    mulExpTwoPowDiv b c y x = x * Real.exp (((2 : ℝ) ^ (c / (x - b)) - 1) / y) := by rfl

@[simp] theorem mulExpTwoPowDiv_zero (b c y : ℝ) : mulExpTwoPowDiv b c y 0 = 0 := by
  simp [mulExpTwoPowDiv_def]

private lemma hasDerivAt_two_pow_div (b c : ℝ) {x : ℝ} (hx : b < x) :
    HasDerivAt (fun t : ℝ ↦ (2 : ℝ) ^ (c / (t - b)))
      (-(Real.log 2 * c * (2 : ℝ) ^ (c / (x - b)) / (x - b) ^ 2)) x := by
  have hxb : x - b ≠ 0 := sub_ne_zero.mpr hx.ne'
  have hdiv : HasDerivAt (fun t : ℝ ↦ c / (t - b)) (-c / (x - b) ^ 2) x := by
    convert (hasDerivAt_const x c).div ((hasDerivAt_id x).sub_const b) hxb using 1
    · ext t; simp
    · simp only [id_eq]; ring
  convert ((hdiv.const_mul (Real.log 2)).exp) using 1
  · ext t; exact Real.rpow_def_of_pos zero_lt_two (c / (t - b))
  · rw [← Real.rpow_def_of_pos zero_lt_two (c / (x - b))]; ring

private lemma hasDerivAt_exp_two_pow_div (b c : ℝ) {y x : ℝ} (hy : 0 < y) (hx : b < x) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (((2 : ℝ) ^ (c / (t - b)) - 1) / y))
      (-(Real.log 2 * c * (2 : ℝ) ^ (c / (x - b)) *
        Real.exp (((2 : ℝ) ^ (c / (x - b)) - 1) / y) / (y * (x - b) ^ 2))) x := by
  convert (((hasDerivAt_two_pow_div b c hx).sub_const 1).div_const y).exp using 1
  have hxb : x - b ≠ 0 := sub_ne_zero.mpr hx.ne'
  field_simp [hy.ne', hxb]

/-- First derivative of `mulExpTwoPowDiv b c y` at any `x > b` when `0 < y`. -/
theorem hasDerivAt_mulExpTwoPowDiv (b c : ℝ) {y x : ℝ} (hy : 0 < y) (hx : b < x) :
    HasDerivAt (mulExpTwoPowDiv b c y)
      (Real.exp (((2 : ℝ) ^ (c / (x - b)) - 1) / y) *
        (1 - Real.log 2 * c * x * (2 : ℝ) ^ (c / (x - b)) / (y * (x - b) ^ 2))) x := by
  convert (hasDerivAt_id x).mul (hasDerivAt_exp_two_pow_div b c hy hx) using 1
  · ext t; simp [mulExpTwoPowDiv_def]
  · have hxb : x - b ≠ 0 := sub_ne_zero.mpr hx.ne'
    simp only [id_eq]; field_simp [hy.ne', hxb]; ring

/-- Second derivative `HasDerivAt` of `deriv (mulExpTwoPowDiv b c y)` at `x > b` when `0 < y`. -/
theorem hasDerivAt_deriv_mulExpTwoPowDiv (b c : ℝ) {y x : ℝ} (hy : 0 < y) (hx : b < x) :
    HasDerivAt (deriv (mulExpTwoPowDiv b c y))
      (Real.log 2 * c * (2 : ℝ) ^ (c / (x - b)) * Real.exp (((2 : ℝ) ^ (c / (x - b)) - 1) / y) *
        (Real.log 2 * c * x * (2 : ℝ) ^ (c / (x - b)) + Real.log 2 * c * y * x +
          2 * b * y * (x - b)) / (y ^ 2 * (x - b) ^ 4)) x := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (((2 : ℝ) ^ (c / (t - b)) - 1) / y) *
    (1 - Real.log 2 * c * t * (2 : ℝ) ^ (c / (t - b)) / (y * (t - b) ^ 2))
  have hev : deriv (mulExpTwoPowDiv b c y) =ᶠ[𝓝 x] g := by
    filter_upwards [Ioi_mem_nhds hx] with t ht; exact (hasDerivAt_mulExpTwoPowDiv b c hy ht).deriv
  have hxb : x - b ≠ 0 := sub_ne_zero.mpr hx.ne'
  have hden_ne : y * (x - b) ^ 2 ≠ 0 := mul_ne_zero hy.ne' (pow_ne_zero 2 hxb)
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.log 2 * c * t) (Real.log 2 * c) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.log 2 * c)
  have hnum : HasDerivAt (fun t : ℝ ↦ Real.log 2 * c * t * (2 : ℝ) ^ (c / (t - b)))
      (Real.log 2 * c * (2 : ℝ) ^ (c / (x - b)) +
        Real.log 2 * c * x * (-(Real.log 2 * c * (2 : ℝ) ^ (c / (x - b)) / (x - b) ^ 2))) x :=
    hlin.mul (hasDerivAt_two_pow_div b c hx)
  have hsub_id : HasDerivAt (fun t : ℝ ↦ t - b) 1 x := (hasDerivAt_id x).sub_const b
  have hden : HasDerivAt (fun t : ℝ ↦ y * (t - b) ^ 2) (y * (1 * (x - b) + (x - b) * 1)) x := by
    convert (hsub_id.mul hsub_id).const_mul y using 1; ext t; simp only [Pi.mul_apply]; ring
  have hfac : HasDerivAt
      (fun t : ℝ ↦ 1 - Real.log 2 * c * t * (2 : ℝ) ^ (c / (t - b)) / (y * (t - b) ^ 2))
      (-(((Real.log 2 * c * (2 : ℝ) ^ (c / (x - b)) +
          Real.log 2 * c * x * (-(Real.log 2 * c * (2 : ℝ) ^ (c / (x - b)) / (x - b) ^ 2))) *
          (y * (x - b) ^ 2) - (Real.log 2 * c * x * (2 : ℝ) ^ (c / (x - b))) *
          (y * (1 * (x - b) + (x - b) * 1))) / (y * (x - b) ^ 2) ^ 2)) x := by
    convert (hasDerivAt_const x 1).sub (hnum.div hden hden_ne) using 1; ring
  have hg : HasDerivAt g
      (Real.log 2 * c * (2 : ℝ) ^ (c / (x - b)) * Real.exp (((2 : ℝ) ^ (c / (x - b)) - 1) / y) *
        (Real.log 2 * c * x * (2 : ℝ) ^ (c / (x - b)) + Real.log 2 * c * y * x +
          2 * b * y * (x - b)) / (y ^ 2 * (x - b) ^ 4)) x := by
    convert (hasDerivAt_exp_two_pow_div b c hy hx).mul hfac using 1
    field_simp [hy.ne', hxb]; ring
  exact hg.congr_of_eventuallyEq hev

/-- Explicit second-derivative formula for `mulExpTwoPowDiv b c y` at `x > b` when `0 < y`. -/
theorem deriv_deriv_mulExpTwoPowDiv (b c : ℝ) {y x : ℝ} (hy : 0 < y) (hx : b < x) :
    deriv (deriv (mulExpTwoPowDiv b c y)) x =
      Real.log 2 * c * (2 : ℝ) ^ (c / (x - b)) * Real.exp (((2 : ℝ) ^ (c / (x - b)) - 1) / y) *
        (Real.log 2 * c * x * (2 : ℝ) ^ (c / (x - b)) + Real.log 2 * c * y * x +
          2 * b * y * (x - b)) / (y ^ 2 * (x - b) ^ 4) :=
  (hasDerivAt_deriv_mulExpTwoPowDiv b c hy hx).deriv

/-- Strict positivity of `deriv (deriv (mulExpTwoPowDiv b c y))` on `(b, ∞)`. -/
theorem deriv2_mulExpTwoPowDiv_pos {b c y x : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hy : 0 < y)
    (hx : b < x) : 0 < deriv (deriv (mulExpTwoPowDiv b c y)) x := by
  rw [deriv_deriv_mulExpTwoPowDiv b c hy hx]
  have hx_pos : 0 < x := hb.trans_lt hx
  have hpow_pos : 0 < (2 : ℝ) ^ (c / (x - b)) := Real.rpow_pos_of_pos zero_lt_two _
  have hbrack_pos : 0 < Real.log 2 * c * x * (2 : ℝ) ^ (c / (x - b)) +
      Real.log 2 * c * y * x + 2 * b * y * (x - b) := by
    have h1 := mul_pos (mul_pos (mul_pos log_two_pos_dl hc) hx_pos) hpow_pos
    have h2 := mul_pos (mul_pos (mul_pos log_two_pos_dl hc) hy) hx_pos
    have h3 : 0 ≤ 2 * b * y * (x - b) := by positivity
    linarith
  exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos log_two_pos_dl hc) hpow_pos)
    (Real.exp_pos _)) hbrack_pos) (mul_pos (sq_pos_of_pos hy) (pow_pos (sub_pos.mpr hx) 4))

/-- Strict convexity of `mulExpTwoPowDiv b c y` on `(b, ∞)` for `0 ≤ b`, `0 < c`, and `0 < y`. -/
theorem strictConvexOn_mulExpTwoPowDiv {b c y : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hy : 0 < y) :
    StrictConvexOn ℝ (Set.Ioi b) (mulExpTwoPowDiv b c y) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioi b)
    (fun x hx ↦ (hasDerivAt_mulExpTwoPowDiv b c hy hx).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx; exact deriv2_mulExpTwoPowDiv_pos hb hc hy hx

/-- Convexity of `mulExpTwoPowDiv b c y` on `(b, ∞)` for `0 ≤ b`, `0 < c`, and `0 < y`. -/
theorem convexOn_mulExpTwoPowDiv {b c y : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hy : 0 < y) :
    ConvexOn ℝ (Set.Ioi b) (mulExpTwoPowDiv b c y) :=
  (strictConvexOn_mulExpTwoPowDiv hb hc hy).convexOn

private lemma mulExpTwoPowDiv_ge_self {b c y x : ℝ} (hc : 0 < c) (hy : 0 < y) (hx : b < x)
    (hx_nn : 0 ≤ x) : x ≤ mulExpTwoPowDiv b c y x := by
  rw [mulExpTwoPowDiv_def]
  have hpow_ge := Real.one_le_rpow one_le_two (div_pos hc (sub_pos.mpr hx)).le
  exact le_mul_of_one_le_right hx_nn (Real.one_le_exp (div_nonneg (sub_nonneg.mpr hpow_ge) hy.le))

private lemma mulExpTwoPowDiv_lower_near_boundary {b c y x : ℝ}
    (hb : 0 ≤ b) (hc : 0 < c) (hy : 0 < y) (hx : b < x) :
    (c * Real.log 2) ^ 2 / (2 * y * (x - b)) ≤ mulExpTwoPowDiv b c y x := by
  set δ : ℝ := x - b
  have hδ_pos : 0 < δ := sub_pos.mpr hx
  set z : ℝ := c * Real.log 2 / δ
  have hz_pos : 0 < z := div_pos (mul_pos hc log_two_pos_dl) hδ_pos
  have hsum3 : 1 + z + z ^ 2 / 2 ≤ Real.exp z := by
    have h := Real.sum_le_exp_of_nonneg hz_pos.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at h; linarith
  have hpow_sub : z ^ 2 / 2 ≤ (2 : ℝ) ^ (c / δ) - 1 := by
    rw [Real.rpow_def_of_pos zero_lt_two, show Real.log 2 * (c / δ) = z by simp only [z]; ring]
    linarith
  have hexp_ge : z ^ 2 / (2 * y) ≤ Real.exp (((2 : ℝ) ^ (c / δ) - 1) / y) := by
    have h1 : z ^ 2 / (2 * y) ≤ ((2 : ℝ) ^ (c / δ) - 1) / y := by
      rw [show z ^ 2 / (2 * y) = (z ^ 2 / 2) / y by ring]
      exact div_le_div_of_nonneg_right hpow_sub hy.le
    exact h1.trans (by linarith [Real.add_one_le_exp (((2 : ℝ) ^ (c / δ) - 1) / y)])
  rw [mulExpTwoPowDiv_def]
  calc (c * Real.log 2) ^ 2 / (2 * y * δ)
      = δ * (z ^ 2 / (2 * y)) := by simp only [z]; field_simp [hδ_pos.ne', hy.ne']
    _ ≤ x * (z ^ 2 / (2 * y)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ x * Real.exp (((2 : ℝ) ^ (c / δ) - 1) / y) :=
        mul_le_mul_of_nonneg_left hexp_ge (hb.trans hx.le)

/-- Boundary sharpness: `mulExpTwoPowDiv b c y` is not convex on the closed ray `Set.Ici b`. -/
theorem not_convexOn_mulExpTwoPowDiv_at_boundary {b c y : ℝ}
    (hb : 0 ≤ b) (hc : 0 < c) (hy : 0 < y) :
    ¬ ConvexOn ℝ (Set.Ici b) (mulExpTwoPowDiv b c y) := by
  intro hconv
  set f : ℝ → ℝ := mulExpTwoPowDiv b c y
  have hf_b : f b = b := by simp [f, mulExpTwoPowDiv_def]
  have hf_b1_nn : 0 ≤ f (b + 1) := mul_nonneg (by linarith) (Real.exp_pos _).le
  set K : ℝ := (c * Real.log 2) ^ 2 / (2 * y)
  have hK_pos := div_pos (sq_pos_of_pos (mul_pos hc log_two_pos_dl)) (mul_pos zero_lt_two hy)
  set B : ℝ := b + f (b + 1) + 1
  have hB_pos : 0 < B := by linarith
  set t : ℝ := min (1 / 2 : ℝ) (K / (2 * B))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hK_pos (mul_pos zero_lt_two hB_pos))
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hineq := hconv.2 self_mem_Ici (by simp : b + 1 ∈ Set.Ici b) (sub_pos.mpr ht_lt_one).le
    ht_pos.le (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hineq
  rw [show (1 - t) * b + t * (b + 1) = b + t by ring, hf_b] at hineq
  have hupper : (1 - t) * b + t * f (b + 1) ≤ B - 1 := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : 1 - t ≤ 1) hb,
      mul_le_mul_of_nonneg_right ht_lt_one.le hf_b1_nn]
  have hlow : K / t ≤ f (b + t) := by
    have h := mulExpTwoPowDiv_lower_near_boundary hb hc hy (by linarith : b < b + t)
    rwa [add_sub_cancel_left, ← div_div] at h
  have hK_ge : 2 * B ≤ K / t := by
    rw [le_div_iff₀ ht_pos]
    have hmul := mul_le_mul_of_nonneg_left (min_le_right (1 / 2 : ℝ) (K / (2 * B)))
      (by linarith : (0 : ℝ) ≤ 2 * B)
    rw [mul_div_cancel₀ _ (by linarith : 2 * B ≠ 0)] at hmul; linarith
  linarith

private lemma strictConvexOn_const_mul_Ioi {f : ℝ → ℝ} {b a : ℝ}
    (ha : 0 < a) (hf : StrictConvexOn ℝ (Set.Ioi b) f) :
    StrictConvexOn ℝ (Set.Ioi b) (fun x : ℝ ↦ a * f x) := by
  refine ⟨convex_Ioi b, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  have hlt := hf.2 hx hy hxy hu hv huv
  simp only [smul_eq_mul] at hlt ⊢; linarith [mul_lt_mul_of_pos_left hlt ha]

private lemma convexOn_linear_add_sum_mulExpTwoPowDiv
    {ι : Type*} (s : Finset ι) (w₀ : ℝ) (a b c y : ι → ℝ) (bMax : ℝ)
    (ha_nonneg : ∀ i ∈ s, 0 ≤ a i) (hb_nonneg : ∀ i ∈ s, 0 ≤ b i)
    (hb_le : ∀ i ∈ s, b i ≤ bMax) (hc_pos : ∀ i ∈ s, 0 < c i) (hy_pos : ∀ i ∈ s, 0 < y i) :
    ConvexOn ℝ (Set.Ioi bMax)
      (fun x : ℝ ↦ w₀ * x + ∑ i ∈ s, a i * mulExpTwoPowDiv (b i) (c i) (y i) x) := by
  classical
  have hlin : ConvexOn ℝ (Set.Ioi bMax) (fun x : ℝ ↦ w₀ * x) :=
    ⟨convex_Ioi bMax, fun _ _ _ _ _ _ _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
  refine hlin.add ?_
  induction s using Finset.induction_on with
  | empty => simpa using (convexOn_const (0 : ℝ) (convex_Ioi bMax))
  | insert i t hit ih =>
    have hi : i ∈ insert i t := Finset.mem_insert_self i t
    have ht : ∀ j ∈ t, j ∈ insert i t := fun _ hj ↦ Finset.mem_insert_of_mem hj
    have ih' := ih (fun j hj ↦ ha_nonneg j (ht j hj)) (fun j hj ↦ hb_nonneg j (ht j hj))
      (fun j hj ↦ hb_le j (ht j hj)) (fun j hj ↦ hc_pos j (ht j hj))
      (fun j hj ↦ hy_pos j (ht j hj))
    have hterm : ConvexOn ℝ (Set.Ioi bMax)
        (fun x ↦ a i * mulExpTwoPowDiv (b i) (c i) (y i) x) := by
      simpa only [smul_eq_mul] using
        ((convexOn_mulExpTwoPowDiv (hb_nonneg i hi) (hc_pos i hi) (hy_pos i hi)).subset
          (Ioi_subset_Ioi (hb_le i hi)) (convex_Ioi bMax)).smul (ha_nonneg i hi)
    convert hterm.add ih' using 1; ext x; exact Finset.sum_insert hit

/-! ### 2. Maximum Computation Time, Deadline Subproblem, and Convexity -/

/-- Maximum local computation time `max_m compTime sys m` across all edge devices. -/
def maxCompTime (sys : FeelSystem) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hM⟩⟩) (compTime sys)

/-- Definitional equality for `maxCompTime`. -/
theorem maxCompTime_def (sys : FeelSystem) :
    maxCompTime sys =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hM⟩⟩) (compTime sys) := by rfl

/-- Each device's local computation time is bounded above by `maxCompTime sys`. -/
theorem compTime_le_maxCompTime (sys : FeelSystem) (m : Fin sys.M) :
    compTime sys m ≤ maxCompTime sys :=
  Finset.le_sup' (compTime sys) (Finset.mem_univ m)

/-- Deadlines strictly above `maxCompTime sys` strictly exceed every device's computation time. -/
theorem lt_of_maxCompTime_lt {sys : FeelSystem} {T_D : ℝ} (hTD : maxCompTime sys < T_D)
    (m : Fin sys.M) : compTime sys m < T_D :=
  (compTime_le_maxCompTime sys m).trans_lt hTD

/-- Nonnegativity of `maxCompTime sys`. -/
theorem maxCompTime_nonneg (sys : FeelSystem) : 0 ≤ maxCompTime sys :=
  (compTime_nonneg sys ⟨0, sys.hM⟩).trans (compTime_le_maxCompTime sys ⟨0, sys.hM⟩)

/-- Existence of a device attaining `maxCompTime sys`. -/
theorem exists_compTime_eq_maxCompTime (sys : FeelSystem) :
    ∃ m : Fin sys.M, compTime sys m = maxCompTime sys := by
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hM⟩⟩) (compTime sys)
  exact ⟨m, hm.symm⟩

private lemma devRateConst_pos (sys : FeelSystem) {r : ℝ} (hr : 0 < r) :
    0 < sys.b * (sys.S : ℝ) * r / sys.B :=
  div_pos (mul_pos (mul_pos sys.hb (Nat.cast_pos.mpr sys.hS)) hr) sys.hB

private lemma devSnr_pos (sys : FeelSystem) (m : Fin sys.M) :
    0 < sys.P m * sys.σSq m / (sys.B * sys.N₀) :=
  div_pos (mul_pos (sys.hP m) (sys.hσSq m)) (mul_pos sys.hB sys.hN₀)

/-- Per-round deadline optimization objective combining `B_t * T_D` and device outage terms. -/
def problemP5Obj (sys : FeelSystem) (B_t : ℝ) (α r : Fin sys.M → ℝ) (T_D : ℝ) : ℝ :=
  B_t * T_D + T_D * ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m / r m) *
    Real.exp ((sys.B * sys.N₀ / (sys.P m * sys.σSq m)) *
      ((2 : ℝ) ^ ((sys.b * (sys.S : ℝ) * r m) / (sys.B * (T_D - compTime sys m))) - 1))

/-- Definitional equality for `problemP5Obj`. -/
theorem problemP5Obj_def (sys : FeelSystem) (B_t : ℝ) (α r : Fin sys.M → ℝ) (T_D : ℝ) :
    problemP5Obj sys B_t α r T_D =
      B_t * T_D + T_D * ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m / r m) *
        Real.exp ((sys.B * sys.N₀ / (sys.P m * sys.σSq m)) *
          ((2 : ℝ) ^ ((sys.b * (sys.S : ℝ) * r m) / (sys.B * (T_D - compTime sys m))) - 1)) := by
  rfl

@[simp] theorem problemP5Obj_zero (sys : FeelSystem) (B_t : ℝ) (α r : Fin sys.M → ℝ) :
    problemP5Obj sys B_t α r 0 = 0 := by simp [problemP5Obj_def]

/-- Decomposition of `problemP5Obj` into `B_t * T_D` plus a weighted sum of `mulExpTwoPowDiv`. -/
theorem problemP5Obj_eq_sum_mulExpTwoPowDiv (sys : FeelSystem) (B_t : ℝ)
    (α r : Fin sys.M → ℝ) (T_D : ℝ) :
    problemP5Obj sys B_t α r T_D =
      B_t * T_D + ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m / r m) *
        mulExpTwoPowDiv (compTime sys m) (sys.b * (sys.S : ℝ) * r m / sys.B)
          (sys.P m * sys.σSq m / (sys.B * sys.N₀)) T_D := by
  rw [problemP5Obj_def, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mulExpTwoPowDiv_def, div_div]
  have hexp : ((2 : ℝ) ^ ((sys.b * (sys.S : ℝ) * r m) / (sys.B * (T_D - compTime sys m))) - 1) /
      (sys.P m * sys.σSq m / (sys.B * sys.N₀)) =
    (sys.B * sys.N₀ / (sys.P m * sys.σSq m)) *
      ((2 : ℝ) ^ ((sys.b * (sys.S : ℝ) * r m) / (sys.B * (T_D - compTime sys m))) - 1) := by
    rw [div_div_eq_mul_div]; ring
  rw [hexp]; ring

/-- Equivalence of `problemP3Obj` and `problemP5Obj` with shifted linear slope `B_t - ∑ w_m^2`. -/
theorem problemP3Obj_eq_problemP5Obj (sys : FeelSystem) (B_t : ℝ) (α r : Fin sys.M → ℝ)
    (T_D : ℝ) :
    problemP3Obj sys B_t α r T_D =
      problemP5Obj sys (B_t - ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2) α r T_D := by
  rw [problemP3Obj_def, problemP5Obj_def]
  have hsum : ∑ m : Fin sys.M,
      (deviceWeight sys.d m) ^ 2 * (α m / (r m * llnSuccessProb sys m (r m) T_D) - 1) =
    ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m / r m) *
        Real.exp ((sys.B * sys.N₀ / (sys.P m * sys.σSq m)) *
          ((2 : ℝ) ^ ((sys.b * (sys.S : ℝ) * r m) / (sys.B * (T_D - compTime sys m))) - 1)) -
      ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [llnSuccessProb_def, neg_mul, Real.exp_neg, div_mul_eq_div_div, div_inv_eq_mul]; ring
  rw [hsum]; ring

/-- Convexity of `problemP5Obj sys B_t α r` on `(maxCompTime sys, ∞)`. -/
theorem lemma4_problemP5_convex (sys : FeelSystem) (B_t : ℝ) {α r : Fin sys.M → ℝ}
    (hα : ∀ m, 0 ≤ α m) (hr : ∀ m, 0 < r m) :
    ConvexOn ℝ (Set.Ioi (maxCompTime sys)) (problemP5Obj sys B_t α r) := by
  rw [funext (problemP5Obj_eq_sum_mulExpTwoPowDiv sys B_t α r)]
  exact convexOn_linear_add_sum_mulExpTwoPowDiv Finset.univ B_t _ (compTime sys) _ _ _
    (fun m _ ↦ mul_nonneg (sq_nonneg _) (div_nonneg (hα m) (hr m).le))
    (fun m _ ↦ compTime_nonneg sys m) (fun m _ ↦ compTime_le_maxCompTime sys m)
    (fun m _ ↦ devRateConst_pos sys (hr m)) (fun m _ ↦ devSnr_pos sys m)

/-- Strict convexity of `problemP5Obj` on `(maxCompTime sys, ∞)` when `∃ m, 0 < α m`. -/
theorem lemma4_problemP5_strictConvex (sys : FeelSystem) (B_t : ℝ) {α r : Fin sys.M → ℝ}
    (hα : ∀ m, 0 ≤ α m) (hr : ∀ m, 0 < r m) (hα_pos : ∃ m, 0 < α m) :
    StrictConvexOn ℝ (Set.Ioi (maxCompTime sys)) (problemP5Obj sys B_t α r) := by
  obtain ⟨m₀, hm₀⟩ := hα_pos
  set a : Fin sys.M → ℝ := fun m ↦ (deviceWeight sys.d m) ^ 2 * (α m / r m)
  set g : Fin sys.M → ℝ → ℝ := fun m ↦ mulExpTwoPowDiv (compTime sys m)
    (sys.b * (sys.S : ℝ) * r m / sys.B) (sys.P m * sys.σSq m / (sys.B * sys.N₀))
  have ha₀ := mul_pos (sq_pos_of_pos (deviceWeight_pos (sys.hd_pos m₀))) (div_pos hm₀ (hr m₀))
  have hstrict₀ := strictConvexOn_const_mul_Ioi ha₀
    ((strictConvexOn_mulExpTwoPowDiv (compTime_nonneg sys m₀) (devRateConst_pos sys (hr m₀))
      (devSnr_pos sys m₀)).subset (Ioi_subset_Ioi (compTime_le_maxCompTime sys m₀))
        (convex_Ioi (maxCompTime sys)))
  have hrest := convexOn_linear_add_sum_mulExpTwoPowDiv (Finset.univ.erase m₀) B_t a (compTime sys)
    _ _ (maxCompTime sys) (fun m _ ↦ mul_nonneg (sq_nonneg _) (div_nonneg (hα m) (hr m).le))
    (fun m _ ↦ compTime_nonneg sys m) (fun m _ ↦ compTime_le_maxCompTime sys m)
    (fun m _ ↦ devRateConst_pos sys (hr m)) (fun m _ ↦ devSnr_pos sys m)
  refine (hstrict₀.add_convexOn hrest).congr fun x _ ↦ ?_
  have hsum := (Finset.add_sum_erase Finset.univ (fun m ↦ a m * g m x) (Finset.mem_univ m₀)).symm
  have hp5 := problemP5Obj_eq_sum_mulExpTwoPowDiv sys B_t α r x
  change a m₀ * g m₀ x + (B_t * x + ∑ m ∈ Finset.univ.erase m₀, a m * g m x) =
    problemP5Obj sys B_t α r x
  linarith

/-- Convexity of `problemP3Obj sys B_t α r` on `(maxCompTime sys, ∞)`. -/
theorem problemP3_deadline_convex (sys : FeelSystem) (B_t : ℝ) {α r : Fin sys.M → ℝ}
    (hα : ∀ m, 0 ≤ α m) (hr : ∀ m, 0 < r m) :
    ConvexOn ℝ (Set.Ioi (maxCompTime sys)) (problemP3Obj sys B_t α r) := by
  rw [funext (problemP3Obj_eq_problemP5Obj sys B_t α r)]
  exact lemma4_problemP5_convex sys _ hα hr

/-- Strict convexity of `problemP3Obj sys B_t α r` on `(maxCompTime sys, ∞)`. -/
theorem problemP3_deadline_strictConvex (sys : FeelSystem) (B_t : ℝ) {α r : Fin sys.M → ℝ}
    (hα : ∀ m, 0 ≤ α m) (hr : ∀ m, 0 < r m) (hα_pos : ∃ m, 0 < α m) :
    StrictConvexOn ℝ (Set.Ioi (maxCompTime sys)) (problemP3Obj sys B_t α r) := by
  rw [funext (problemP3Obj_eq_problemP5Obj sys B_t α r)]
  exact lemma4_problemP5_strictConvex sys _ hα hr hα_pos

/-! ### 3. Unique Optimal Deadline and Asymptotic-Slope Sharpness -/

private lemma differentiableAt_sum_mulExpTwoPowDiv
    {ι : Type*} (s : Finset ι) (a b c y : ι → ℝ) {x : ℝ}
    (hb : ∀ i ∈ s, b i < x) (hy : ∀ i ∈ s, 0 < y i) :
    DifferentiableAt ℝ (fun t : ℝ ↦ ∑ i ∈ s, a i * mulExpTwoPowDiv (b i) (c i) (y i) t) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hit ih =>
    have hi : i ∈ insert i t := Finset.mem_insert_self i t
    have ht : ∀ j ∈ t, j ∈ insert i t := fun _ hj ↦ Finset.mem_insert_of_mem hj
    have hterm := ((hasDerivAt_mulExpTwoPowDiv (b i) (c i) (hy i hi)
      (hb i hi)).differentiableAt).const_mul (a i)
    convert hterm.add (ih (fun j hj ↦ hb j (ht j hj)) (fun j hj ↦ hy j (ht j hj))) using 1
    ext u; exact Finset.sum_insert hit

/-- Differentiability of `problemP5Obj sys B_t α r` at every `T_D > maxCompTime sys`. -/
theorem differentiableAt_problemP5Obj (sys : FeelSystem) (B_t : ℝ) (α r : Fin sys.M → ℝ)
    {T_D : ℝ} (hTD : maxCompTime sys < T_D) :
    DifferentiableAt ℝ (problemP5Obj sys B_t α r) T_D := by
  rw [funext (problemP5Obj_eq_sum_mulExpTwoPowDiv sys B_t α r)]
  exact (differentiableAt_id.const_mul B_t).add
    (differentiableAt_sum_mulExpTwoPowDiv Finset.univ _ _ _ _
      (fun m _ ↦ lt_of_maxCompTime_lt hTD m) (fun m _ ↦ devSnr_pos sys m))

/-- Strict monotonicity of `deriv (problemP5Obj sys B_t α r)` on `(maxCompTime sys, ∞)`. -/
theorem strictMonoOn_deriv_problemP5Obj (sys : FeelSystem) (B_t : ℝ) {α r : Fin sys.M → ℝ}
    (hα : ∀ m, 0 ≤ α m) (hr : ∀ m, 0 < r m) (hα_pos : ∃ m, 0 < α m) :
    StrictMonoOn (deriv (problemP5Obj sys B_t α r)) (Set.Ioi (maxCompTime sys)) := by
  have hconv := lemma4_problemP5_strictConvex sys B_t hα hr hα_pos
  exact fun _ hx _ hy hxy ↦ (hconv.lt_slope_of_hasDerivAt hx hy hxy
    (differentiableAt_problemP5Obj sys B_t α r hx).hasDerivAt).trans
      (hconv.slope_lt_of_hasDerivAt hx hy hxy
        (differentiableAt_problemP5Obj sys B_t α r hy).hasDerivAt)

/-- Stationary-point characterization of minimizers of `problemP5Obj` on `(maxCompTime sys, ∞)`. -/
theorem isMinOn_problemP5Obj_iff_deriv_eq_zero (sys : FeelSystem) (B_t : ℝ)
    {α r : Fin sys.M → ℝ} (hα : ∀ m, 0 ≤ α m) (hr : ∀ m, 0 < r m) (hα_pos : ∃ m, 0 < α m)
    {T : ℝ} (hT : T ∈ Set.Ioi (maxCompTime sys)) :
    IsMinOn (problemP5Obj sys B_t α r) (Set.Ioi (maxCompTime sys)) T ↔
      deriv (problemP5Obj sys B_t α r) T = 0 := by
  have hconv := lemma4_problemP5_strictConvex sys B_t hα hr hα_pos
  have hdiff := differentiableAt_problemP5Obj sys B_t α r hT
  refine ⟨fun hmin ↦ (hmin.isLocalMin (Ioi_mem_nhds hT)).deriv_eq_zero, fun hderiv y hy ↦ ?_⟩
  have hd : HasDerivAt (problemP5Obj sys B_t α r) 0 T := hderiv ▸ hdiff.hasDerivAt
  rcases lt_trichotomy T y with hxy | rfl | hyx
  · have hlt := hconv.lt_slope_of_hasDerivAt hT hy hxy hd
    rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr hxy), sub_pos] at hlt; exact hlt.le
  · exact le_rfl
  · have hlt := hconv.slope_lt_of_hasDerivAt hy hT hyx hd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hyx), zero_mul, sub_neg] at hlt; exact hlt.le

/-- Existence, uniqueness, and stationary-point characterization of the optimal deadline for
`problemP5Obj` on `(maxCompTime sys, ∞)` under positive asymptotic slope. -/
theorem existsUnique_optimalDeadline_P5 (sys : FeelSystem) (B_t : ℝ)
    {α r : Fin sys.M → ℝ} (hα : ∀ m, 0 < α m) (hr : ∀ m, 0 < r m)
    (hslope : 0 < B_t + ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m / r m)) :
    (∃! T_star : ℝ, T_star ∈ Set.Ioi (maxCompTime sys) ∧
      IsMinOn (problemP5Obj sys B_t α r) (Set.Ioi (maxCompTime sys)) T_star) ∧
    (∀ T ∈ Set.Ioi (maxCompTime sys),
      IsMinOn (problemP5Obj sys B_t α r) (Set.Ioi (maxCompTime sys)) T ↔
        deriv (problemP5Obj sys B_t α r) T = 0) := by
  obtain ⟨m₀, hm₀⟩ := exists_compTime_eq_maxCompTime sys
  have hα_nn : ∀ m, 0 ≤ α m := fun m ↦ (hα m).le
  refine ⟨?_, fun T hT ↦ isMinOn_problemP5Obj_iff_deriv_eq_zero sys B_t hα_nn hr ⟨m₀, hα m₀⟩ hT⟩
  set F : ℝ → ℝ := problemP5Obj sys B_t α r
  set bMax : ℝ := maxCompTime sys
  set a : Fin sys.M → ℝ := fun m ↦ (deviceWeight sys.d m) ^ 2 * (α m / r m)
  set c : Fin sys.M → ℝ := fun m ↦ sys.b * (sys.S : ℝ) * r m / sys.B
  set y : Fin sys.M → ℝ := fun m ↦ sys.P m * sys.σSq m / (sys.B * sys.N₀)
  set S_inf : ℝ := B_t + ∑ m : Fin sys.M, a m
  have hbMax_nn : 0 ≤ bMax := maxCompTime_nonneg sys
  have ha_nn : ∀ m, 0 ≤ a m := fun m ↦ mul_nonneg (sq_nonneg _) (div_nonneg (hα_nn m) (hr m).le)
  have ha₀_pos : 0 < a m₀ :=
    mul_pos (sq_pos_of_pos (deviceWeight_pos (sys.hd_pos m₀))) (div_pos (hα m₀) (hr m₀))
  have hc_pos : ∀ m, 0 < c m := fun m ↦ devRateConst_pos sys (hr m)
  have hy_pos : ∀ m, 0 < y m := devSnr_pos sys
  have hstrict : StrictConvexOn ℝ (Set.Ioi bMax) F :=
    lemma4_problemP5_strictConvex sys B_t hα_nn hr ⟨m₀, hα m₀⟩
  have hcont : ContinuousOn F (Set.Ioi bMax) := fun x hx ↦
    (differentiableAt_problemP5Obj sys B_t α r hx).continuousAt.continuousWithinAt
  have hF_eq := problemP5Obj_eq_sum_mulExpTwoPowDiv sys B_t α r
  have hF_lin_lower : ∀ t : ℝ, bMax < t → S_inf * t ≤ F t := fun t ht ↦ by
    have ht_nn : 0 ≤ t := hbMax_nn.trans ht.le
    have hsum_ge : (∑ m : Fin sys.M, a m) * t ≤
        ∑ m : Fin sys.M, a m * mulExpTwoPowDiv (compTime sys m) (c m) (y m) t := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (ha_nn m)
      exact mulExpTwoPowDiv_ge_self (hc_pos m) (hy_pos m) (lt_of_maxCompTime_lt ht m) ht_nn
    linarith [hF_eq t]
  set xRef : ℝ := bMax + 1
  set M : ℝ := F xRef
  have hM_pos : 0 < M :=
    (mul_pos hslope (by linarith : 0 < xRef)).trans_le (hF_lin_lower xRef (by simp [xRef]))
  set K : ℝ := (c m₀ * Real.log 2) ^ 2 / (2 * y m₀)
  have hK_pos : 0 < K :=
    div_pos (sq_pos_of_pos (mul_pos (hc_pos m₀) log_two_pos_dl)) (mul_pos zero_lt_two (hy_pos m₀))
  set B_near : ℝ := M + |B_t| * xRef + 1
  have hB_near_pos : 0 < B_near := by positivity
  set δ₀ : ℝ := min 1 (a m₀ * K / B_near)
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (div_pos (mul_pos ha₀_pos hK_pos) hB_near_pos)
  set u : ℝ := bMax + δ₀
  set v : ℝ := max xRef ((M + 1) / S_inf)
  have hu_le_ref : u ≤ xRef := by linarith [min_le_left 1 (a m₀ * K / B_near)]
  have hIcc_sub : Set.Icc u v ⊆ Set.Ioi bMax := fun t ht ↦ (by linarith : bMax < u).trans_le ht.1
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨xRef, hu_le_ref, le_max_left _ _⟩ (hcont.mono hIcc_sub)
  have hxStar_Ioi : xStar ∈ Set.Ioi bMax := hIcc_sub hxStar_mem
  have hxStar_le_M : F xStar ≤ M := hxStar_min ⟨hu_le_ref, le_max_left _ _⟩
  have hxStar_global : IsMinOn F (Set.Ioi bMax) xStar := by
    intro t ht; change F xStar ≤ F t
    rcases lt_or_ge t u with htu | hut
    · have ht_nn : 0 ≤ t := hbMax_nn.trans ht.le
      have hδ_pos : 0 < t - bMax := sub_pos.mpr ht
      have hsingle : a m₀ * mulExpTwoPowDiv bMax (c m₀) (y m₀) t ≤
          ∑ m : Fin sys.M, a m * mulExpTwoPowDiv (compTime sys m) (c m) (y m) t :=
        hm₀ ▸ Finset.single_le_sum (fun m _ ↦ mul_nonneg (ha_nn m)
          (ht_nn.trans (mulExpTwoPowDiv_ge_self (hc_pos m) (hy_pos m)
            (lt_of_maxCompTime_lt ht m) ht_nn))) (Finset.mem_univ m₀)
      have hw_low : -(|B_t| * xRef) ≤ B_t * t := by
        have h1 : -|B_t * t| ≤ B_t * t := neg_abs_le (B_t * t)
        rw [abs_mul, abs_of_nonneg ht_nn] at h1
        linarith [mul_le_mul_of_nonneg_left (htu.le.trans hu_le_ref) (abs_nonneg B_t)]
      have hlow2 := mulExpTwoPowDiv_lower_near_boundary hbMax_nn (hc_pos m₀) (hy_pos m₀) ht
      have hid : a m₀ * K / (t - bMax) =
          a m₀ * ((c m₀ * Real.log 2) ^ 2 / (2 * y m₀ * (t - bMax))) := by
        simp only [K]; field_simp [hδ_pos.ne', (hy_pos m₀).ne']
      have hdiv_lt : a m₀ * K / δ₀ < a m₀ * K / (t - bMax) :=
        div_lt_div_of_pos_left (mul_pos ha₀_pos hK_pos) hδ_pos (by linarith : t - bMax < δ₀)
      have hB_le : B_near ≤ a m₀ * K / δ₀ := by
        rw [le_div_iff₀ hδ₀_pos]
        have h2 := mul_le_mul_of_nonneg_left (min_le_right 1 (a m₀ * K / B_near)) hB_near_pos.le
        rw [mul_div_cancel₀ _ hB_near_pos.ne'] at h2; linarith
      dsimp only [B_near] at hB_le; linarith [hF_eq t, mul_le_mul_of_nonneg_left hlow2 ha₀_pos.le]
    · rcases le_or_gt t v with htv | hvt
      · exact hxStar_min ⟨hut, htv⟩
      · have htv' : (M + 1) / S_inf < t := (le_max_right _ _).trans_lt hvt
        have hM_lt : M + 1 < S_inf * t := by rwa [div_lt_iff₀ hslope, mul_comm] at htv'
        linarith [hF_lin_lower t ht]
  refine ⟨xStar, ⟨hxStar_Ioi, hxStar_global⟩, fun x' ⟨hx'_Ioi, hx'_min⟩ ↦ ?_⟩
  by_contra hne
  set mid : ℝ := (1 / 2 : ℝ) * x' + (1 / 2 : ℝ) * xStar
  have hmid_Ioi : mid ∈ Set.Ioi bMax := (convex_Ioi bMax) hx'_Ioi hxStar_Ioi
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hlt := hstrict.2 hx'_Ioi hxStar_Ioi hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hlt
  have hle1 : F x' ≤ F mid := hx'_min hmid_Ioi
  have hle2 : F xStar ≤ F mid := hxStar_global hmid_Ioi
  linarith

/-- Existence, uniqueness, and stationary-point characterization of the optimal deadline for
`problemP3Obj` on `(maxCompTime sys, ∞)` under positive asymptotic slope. -/
theorem existsUnique_optimalDeadline_P3 (sys : FeelSystem) (B_t : ℝ)
    {α r : Fin sys.M → ℝ} (hα : ∀ m, 0 < α m) (hr : ∀ m, 0 < r m)
    (hslope : 0 < B_t + ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m / r m - 1)) :
    (∃! T_star : ℝ, T_star ∈ Set.Ioi (maxCompTime sys) ∧
      IsMinOn (problemP3Obj sys B_t α r) (Set.Ioi (maxCompTime sys)) T_star) ∧
    (∀ T ∈ Set.Ioi (maxCompTime sys),
      IsMinOn (problemP3Obj sys B_t α r) (Set.Ioi (maxCompTime sys)) T ↔
        deriv (problemP3Obj sys B_t α r) T = 0) := by
  rw [funext (problemP3Obj_eq_problemP5Obj sys B_t α r)]
  refine existsUnique_optimalDeadline_P5 sys _ hα hr ?_
  have hsub : ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m / r m - 1) =
      ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m / r m) -
        ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Unique global optimal deadline of `problemP3Obj sys B_t α r` on `(maxCompTime sys, ∞)` when
well-posed, falling back to `maxCompTime sys + 1` otherwise. -/
def optimalDeadline (sys : FeelSystem) (B_t : ℝ) (α r : Fin sys.M → ℝ) : ℝ :=
  if h : (∀ m, 0 < α m) ∧ (∀ m, 0 < r m) ∧
      0 < B_t + ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m / r m - 1) then
    (existsUnique_optimalDeadline_P3 sys B_t h.1 h.2.1 h.2.2).1.choose
  else maxCompTime sys + 1

/-- Definitional characterization of `optimalDeadline`. -/
theorem optimalDeadline_def (sys : FeelSystem) (B_t : ℝ) (α r : Fin sys.M → ℝ) :
    optimalDeadline sys B_t α r =
      if h : (∀ m, 0 < α m) ∧ (∀ m, 0 < r m) ∧
          0 < B_t + ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m / r m - 1) then
        (existsUnique_optimalDeadline_P3 sys B_t h.1 h.2.1 h.2.2).1.choose
      else maxCompTime sys + 1 := by rfl

/-- Feasibility `maxCompTime sys < optimalDeadline sys B_t α r` holds unconditionally. -/
theorem maxCompTime_lt_optimalDeadline (sys : FeelSystem) (B_t : ℝ) (α r : Fin sys.M → ℝ) :
    maxCompTime sys < optimalDeadline sys B_t α r := by
  rw [optimalDeadline_def]; split_ifs with h
  · exact (existsUnique_optimalDeadline_P3 sys B_t h.1 h.2.1 h.2.2).1.choose_spec.1.1
  · linarith

/-- Global optimality of `optimalDeadline` for `problemP3Obj` on `(maxCompTime sys, ∞)`. -/
theorem problemP3Obj_optimalDeadline_le (sys : FeelSystem) (B_t : ℝ) {α r : Fin sys.M → ℝ}
    {T_D : ℝ} (hα : ∀ m, 0 < α m) (hr : ∀ m, 0 < r m)
    (hslope : 0 < B_t + ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m / r m - 1))
    (hTD : maxCompTime sys < T_D) :
    problemP3Obj sys B_t α r (optimalDeadline sys B_t α r) ≤ problemP3Obj sys B_t α r T_D := by
  rw [optimalDeadline_def]; split_ifs with h
  · exact (existsUnique_optimalDeadline_P3 sys B_t h.1 h.2.1 h.2.2).1.choose_spec.1.2 hTD
  · exact absurd ⟨hα, hr, hslope⟩ h

/-- Strict optimality of `optimalDeadline` for `problemP3Obj` at `T_D ≠ optimalDeadline`. -/
theorem problemP3Obj_optimalDeadline_lt (sys : FeelSystem) (B_t : ℝ) {α r : Fin sys.M → ℝ}
    {T_D : ℝ} (hα : ∀ m, 0 < α m) (hr : ∀ m, 0 < r m)
    (hslope : 0 < B_t + ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m / r m - 1))
    (hTD : maxCompTime sys < T_D) (hne : T_D ≠ optimalDeadline sys B_t α r) :
    problemP3Obj sys B_t α r (optimalDeadline sys B_t α r) < problemP3Obj sys B_t α r T_D := by
  have hle := problemP3Obj_optimalDeadline_le sys B_t hα hr hslope hTD
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  have hmin_TD : IsMinOn (problemP3Obj sys B_t α r) (Set.Ioi (maxCompTime sys)) T_D :=
    fun _ hT' ↦ heq ▸ problemP3Obj_optimalDeadline_le sys B_t hα hr hslope hT'
  rw [optimalDeadline_def]; split_ifs with h
  · exact (existsUnique_optimalDeadline_P3 sys B_t h.1 h.2.1 h.2.2).1.choose_spec.2 T_D
      ⟨hTD, hmin_TD⟩
  · exact absurd ⟨hα, hr, hslope⟩ h

private lemma tendsto_sum_atTop {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (𝓝 (l i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) Filter.atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hit ih =>
    have hi : i ∈ insert i t := Finset.mem_insert_self i t
    have ht : ∀ j ∈ t, j ∈ insert i t := fun _ hj ↦ Finset.mem_insert_of_mem hj
    convert (hf i hi).add (ih (fun j hj ↦ hf j (ht j hj))) using 1
    · ext x; exact Finset.sum_insert hit
    · rw [Finset.sum_insert hit]

/-- Sharpness of positive asymptotic slope: when `B_t + ∑ m, w_m^2 * (α m / r m) < 0`,
`problemP5Obj` diverges to `-∞` at `+∞` and has no minimizer on `(maxCompTime sys, ∞)`. -/
theorem problemP5_unbounded_below_of_neg_slope (sys : FeelSystem) (B_t : ℝ)
    {α r : Fin sys.M → ℝ}
    (hslope : B_t + ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m / r m) < 0) :
    Filter.Tendsto (problemP5Obj sys B_t α r) Filter.atTop Filter.atBot ∧
      ¬ ∃ T_star ∈ Set.Ioi (maxCompTime sys),
        IsMinOn (problemP5Obj sys B_t α r) (Set.Ioi (maxCompTime sys)) T_star := by
  have hlim_term : ∀ m : Fin sys.M,
      Filter.Tendsto (fun T_D : ℝ ↦ (deviceWeight sys.d m) ^ 2 * (α m / r m) *
        Real.exp ((sys.B * sys.N₀ / (sys.P m * sys.σSq m)) *
          ((2 : ℝ) ^ ((sys.b * (sys.S : ℝ) * r m) / (sys.B * (T_D - compTime sys m))) - 1)))
        Filter.atTop (𝓝 ((deviceWeight sys.d m) ^ 2 * (α m / r m))) := fun m ↦ by
    let q : ℝ → ℝ := fun T_D ↦ (sys.b * (sys.S : ℝ) * r m) / (sys.B * (T_D - compTime sys m))
    let γ : ℝ := sys.B * sys.N₀ / (sys.P m * sys.σSq m)
    have hq : Filter.Tendsto q Filter.atTop (𝓝 0) := tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop sys.hB
        (Filter.tendsto_atTop_add_const_right _ (-compTime sys m) tendsto_id))
    have hrpow : Filter.Tendsto (fun T_D ↦ (2 : ℝ) ^ q T_D) Filter.atTop (𝓝 1) := by
      have h := ((Real.continuousAt_const_rpow zero_lt_two.ne' :
        ContinuousAt (fun x : ℝ ↦ (2 : ℝ) ^ x) 0).tendsto).comp hq
      rwa [Real.rpow_zero] at h
    have harg : Filter.Tendsto (fun T_D ↦ γ * ((2 : ℝ) ^ q T_D - 1)) Filter.atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := γ)).mul (hrpow.sub (tendsto_const_nhds (x := (1 : ℝ))))
      rwa [sub_self, mul_zero] at h
    have hexp : Filter.Tendsto (fun T_D ↦ Real.exp (γ * ((2 : ℝ) ^ q T_D - 1)))
        Filter.atTop (𝓝 1) := by
      have h := (Real.continuous_exp.tendsto 0).comp harg; rwa [Real.exp_zero] at h
    have hmul := (tendsto_const_nhds (x := (deviceWeight sys.d m) ^ 2 * (α m / r m))).mul hexp
    rwa [mul_one] at hmul
  have hlim_slope := (tendsto_const_nhds (x := B_t)).add
    (tendsto_sum_atTop Finset.univ fun m _ ↦ hlim_term m)
  have htendsto : Filter.Tendsto (problemP5Obj sys B_t α r) Filter.atTop Filter.atBot := by
    refine (Filter.Tendsto.atTop_mul_neg hslope tendsto_id hlim_slope).congr fun T_D ↦ ?_
    simp only [id_eq, problemP5Obj_def]; ring
  refine ⟨htendsto, fun ⟨T_star, _, hmin⟩ ↦ ?_⟩
  obtain ⟨T, hT_le, hT_gt⟩ := ((htendsto.eventually (eventually_le_atBot
    (problemP5Obj sys B_t α r T_star - 1))).and (eventually_gt_atTop (maxCompTime sys))).exists
  have hle : problemP5Obj sys B_t α r T_star ≤ problemP5Obj sys B_t α r T := hmin hT_gt
  linarith

/-- Adaptive deadline monotonicity: increasing the training-state coefficient `B_t` non-strictly
decreases `optimalDeadline sys B_t α r`. -/
theorem optimalDeadline_anti_B_t (sys : FeelSystem) {B₁ B₂ : ℝ} {α r : Fin sys.M → ℝ}
    (hα : ∀ m, 0 < α m) (hr : ∀ m, 0 < r m) (hB : B₁ ≤ B₂)
    (hslope : 0 < B₁ + ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m / r m - 1)) :
    optimalDeadline sys B₂ α r ≤ optimalDeadline sys B₁ α r := by
  rcases eq_or_lt_of_le hB with rfl | hB_lt
  · exact le_rfl
  · set T₁ : ℝ := optimalDeadline sys B₁ α r
    set T₂ : ℝ := optimalDeadline sys B₂ α r
    have hslope₂ :
        0 < B₂ + ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m / r m - 1) := by linarith
    have hT₁ := maxCompTime_lt_optimalDeadline sys B₁ α r
    have hT₂ := maxCompTime_lt_optimalDeadline sys B₂ α r
    have hmin₁ := problemP3Obj_optimalDeadline_le sys B₁ hα hr hslope hT₂
    have hmin₂ := problemP3Obj_optimalDeadline_le sys B₂ hα hr hslope₂ hT₁
    have hP3_add : ∀ T : ℝ,
        problemP3Obj sys B₂ α r T = problemP3Obj sys B₁ α r T + (B₂ - B₁) * T := fun T ↦ by
      rw [problemP3Obj_eq_problemP5Obj, problemP3Obj_eq_problemP5Obj,
        problemP5Obj_def, problemP5Obj_def]
      ring
    rw [hP3_add T₂, hP3_add T₁] at hmin₂
    exact le_of_mul_le_mul_left (by linarith) (sub_pos.mpr hB_lt)

/-- Strict adaptive deadline monotonicity: strictly increasing the training-state coefficient `B_t`
strictly decreases `optimalDeadline sys B_t α r`. -/
theorem optimalDeadline_strictAnti_B_t (sys : FeelSystem) {B₁ B₂ : ℝ} {α r : Fin sys.M → ℝ}
    (hα : ∀ m, 0 < α m) (hr : ∀ m, 0 < r m) (hB : B₁ < B₂)
    (hslope : 0 < B₁ + ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m / r m - 1)) :
    optimalDeadline sys B₂ α r < optimalDeadline sys B₁ α r := by
  refine lt_of_le_of_ne (optimalDeadline_anti_B_t sys hα hr hB.le hslope) fun heq ↦ ?_
  set T₁ : ℝ := optimalDeadline sys B₁ α r
  have hslope₂ :
      0 < B₂ + ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m / r m - 1) := by linarith
  have hT₁ : maxCompTime sys < T₁ := maxCompTime_lt_optimalDeadline sys B₁ α r
  have hmin₁ : IsMinOn (problemP3Obj sys B₁ α r) (Set.Ioi (maxCompTime sys)) T₁ :=
    fun _ hT ↦ problemP3Obj_optimalDeadline_le sys B₁ hα hr hslope hT
  have hmin₂ : IsMinOn (problemP3Obj sys B₂ α r) (Set.Ioi (maxCompTime sys)) T₁ :=
    fun _ hT ↦ heq ▸ problemP3Obj_optimalDeadline_le sys B₂ hα hr hslope₂ hT
  have hd₁ : deriv (problemP3Obj sys B₁ α r) T₁ = 0 :=
    ((existsUnique_optimalDeadline_P3 sys B₁ hα hr hslope).2 T₁ hT₁).mp hmin₁
  have hd₂ : deriv (problemP3Obj sys B₂ α r) T₁ = 0 :=
    ((existsUnique_optimalDeadline_P3 sys B₂ hα hr hslope₂).2 T₁ hT₁).mp hmin₂
  have hP3_add : problemP3Obj sys B₂ α r = fun T ↦ problemP3Obj sys B₁ α r T + (B₂ - B₁) * T :=
    funext fun T ↦ by
      rw [problemP3Obj_eq_problemP5Obj, problemP3Obj_eq_problemP5Obj,
        problemP5Obj_def, problemP5Obj_def]
      ring
  have hdiff₁ : DifferentiableAt ℝ (problemP3Obj sys B₁ α r) T₁ := by
    rw [funext (problemP3Obj_eq_problemP5Obj sys B₁ α r)]
    exact differentiableAt_problemP5Obj sys _ α r hT₁
  have hdiff_lin : HasDerivAt (fun T : ℝ ↦ (B₂ - B₁) * T) (B₂ - B₁) T₁ := by
    simpa using (hasDerivAt_id T₁).const_mul (B₂ - B₁)
  have hderiv_eq : deriv (problemP3Obj sys B₂ α r) T₁ =
      deriv (problemP3Obj sys B₁ α r) T₁ + (B₂ - B₁) := by
    rw [hP3_add]
    exact (hdiff₁.hasDerivAt.add hdiff_lin).deriv
  linarith

/-! ### 4. Bisection Search on Monotone Derivatives and Deadline Convergence -/

/-- Single bisection update on `[a, b]` for a scalar function `φ`. -/
def bisectionStep (φ : ℝ → ℝ) (ab : ℝ × ℝ) : ℝ × ℝ :=
  let mid := (ab.1 + ab.2) / 2; if φ mid ≤ 0 then (mid, ab.2) else (ab.1, mid)

/-- Definitional equality for `bisectionStep`. -/
theorem bisectionStep_def (φ : ℝ → ℝ) (ab : ℝ × ℝ) :
    bisectionStep φ ab = if φ ((ab.1 + ab.2) / 2) ≤ 0 then ((ab.1 + ab.2) / 2, ab.2)
      else (ab.1, (ab.1 + ab.2) / 2) := by rfl

/-- Midpoint approximation after `k` steps of `bisectionStep φ` starting from `(a₀, b₀)`. -/
def bisectionApprox (φ : ℝ → ℝ) (a₀ b₀ : ℝ) (k : ℕ) : ℝ :=
  let ab := (bisectionStep φ)^[k] (a₀, b₀); (ab.1 + ab.2) / 2

/-- Definitional equality for `bisectionApprox`. -/
theorem bisectionApprox_def (φ : ℝ → ℝ) (a₀ b₀ : ℝ) (k : ℕ) :
    bisectionApprox φ a₀ b₀ k =
      (((bisectionStep φ)^[k] (a₀, b₀)).1 + ((bisectionStep φ)^[k] (a₀, b₀)).2) / 2 := by rfl

@[simp] theorem bisectionApprox_zero (φ : ℝ → ℝ) (a₀ b₀ : ℝ) :
    bisectionApprox φ a₀ b₀ 0 = (a₀ + b₀) / 2 := by rfl

private lemma bisectionStep_iter_invariant {φ : ℝ → ℝ} {a₀ b₀ xStar : ℝ}
    (ha : a₀ ≤ xStar) (hb : xStar ≤ b₀) (hzero : φ xStar = 0)
    (hsign : ∀ x ∈ Set.Icc a₀ b₀, (x < xStar → φ x < 0) ∧ (xStar < x → 0 < φ x)) (k : ℕ) :
    let ab := (bisectionStep φ)^[k] (a₀, b₀)
    a₀ ≤ ab.1 ∧ ab.1 ≤ xStar ∧ xStar ≤ ab.2 ∧ ab.2 ≤ b₀ ∧
      ab.2 - ab.1 = (b₀ - a₀) / (2 : ℝ) ^ k := by
  induction k with
  | zero => simp [ha, hb]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set ab := (bisectionStep φ)^[k] (a₀, b₀)
    obtain ⟨ha₁, hx₁, hx₂, hb₂, hlen⟩ := ih
    have hmid_mem : (ab.1 + ab.2) / 2 ∈ Set.Icc a₀ b₀ := ⟨by linarith, by linarith⟩
    rw [bisectionStep_def]; dsimp only; split_ifs with hle
    · refine ⟨by linarith, by by_contra hlt; linarith [(hsign _ hmid_mem).2 (not_le.mp hlt)],
        hx₂, hb₂, ?_⟩
      rw [show ab.2 - (ab.1 + ab.2) / 2 = (ab.2 - ab.1) / 2 by ring, hlen, div_div, pow_succ]
    · have hxStar_le : xStar ≤ (ab.1 + ab.2) / 2 := by
        rcases lt_trichotomy ((ab.1 + ab.2) / 2) xStar with hlt | heq | hgt
        · linarith [(hsign _ hmid_mem).1 hlt, not_le.mp hle]
        · rw [heq, hzero] at hle; exact absurd le_rfl hle
        · exact hgt.le
      refine ⟨ha₁, hx₁, hxStar_le, by linarith, ?_⟩
      rw [show (ab.1 + ab.2) / 2 - ab.1 = (ab.2 - ab.1) / 2 by ring, hlen, div_div, pow_succ]

/-- Geometric error bound `|bisectionApprox φ a₀ b₀ k - xStar| ≤ (b₀ - a₀) / 2 ^ (k + 1)`. -/
theorem bisectionApprox_dist_le {φ : ℝ → ℝ} {a₀ b₀ xStar : ℝ}
    (ha : a₀ ≤ xStar) (hb : xStar ≤ b₀) (hzero : φ xStar = 0)
    (hsign : ∀ x ∈ Set.Icc a₀ b₀, (x < xStar → φ x < 0) ∧ (xStar < x → 0 < φ x)) (k : ℕ) :
    |bisectionApprox φ a₀ b₀ k - xStar| ≤ (b₀ - a₀) / (2 : ℝ) ^ (k + 1) := by
  obtain ⟨_, hx₁, hx₂, _, hlen⟩ := bisectionStep_iter_invariant ha hb hzero hsign k
  rw [bisectionApprox_def]; set ab := (bisectionStep φ)^[k] (a₀, b₀)
  rw [pow_succ, ← div_div, ← hlen, abs_le]; constructor <;> linarith

/-- Geometric error bound for `bisectionApprox` on strictly increasing `φ` on `[a₀, b₀]`. -/
theorem bisectionApprox_dist_le_of_strictMonoOn {φ : ℝ → ℝ} {a₀ b₀ xStar : ℝ}
    (hmono : StrictMonoOn φ (Set.Icc a₀ b₀))
    (ha : a₀ ≤ xStar) (hb : xStar ≤ b₀) (hzero : φ xStar = 0) (k : ℕ) :
    |bisectionApprox φ a₀ b₀ k - xStar| ≤ (b₀ - a₀) / (2 : ℝ) ^ (k + 1) :=
  bisectionApprox_dist_le ha hb hzero (fun _ hx ↦
    ⟨fun hlt ↦ hzero ▸ hmono hx ⟨ha, hb⟩ hlt, fun hgt ↦ hzero ▸ hmono ⟨ha, hb⟩ hx hgt⟩) k

/-- Geometric convergence of derivative bisection to a minimizer `T_star` of `problemP5Obj`. -/
theorem problemP5_bisection_dist_le (sys : FeelSystem) (B_t : ℝ) {α r : Fin sys.M → ℝ}
    {a₀ b₀ T_star : ℝ} (hα : ∀ m, 0 ≤ α m) (hr : ∀ m, 0 < r m) (hα_pos : ∃ m, 0 < α m)
    (ha₀ : maxCompTime sys < a₀) (ha : a₀ ≤ T_star) (hb : T_star ≤ b₀)
    (hmin : IsMinOn (problemP5Obj sys B_t α r) (Set.Ioi (maxCompTime sys)) T_star) (k : ℕ) :
    |bisectionApprox (deriv (problemP5Obj sys B_t α r)) a₀ b₀ k - T_star| ≤
      (b₀ - a₀) / (2 : ℝ) ^ (k + 1) :=
  bisectionApprox_dist_le_of_strictMonoOn
    ((strictMonoOn_deriv_problemP5Obj sys B_t hα hr hα_pos).mono fun _ ht ↦ ha₀.trans_le ht.1)
    ha hb ((isMinOn_problemP5Obj_iff_deriv_eq_zero sys B_t hα hr hα_pos
      (ha₀.trans_le ha)).mp hmin) k

/-- Geometric convergence of derivative bisection on `problemP3Obj` to `optimalDeadline` from any
sign-change bracket `maxCompTime sys < a₀ ≤ b₀` with `deriv ... a₀ ≤ 0` and `0 ≤ deriv ... b₀`. -/
theorem optimalDeadline_bisection_dist_le (sys : FeelSystem) (B_t : ℝ) {α r : Fin sys.M → ℝ}
    {a₀ b₀ : ℝ} (hα : ∀ m, 0 < α m) (hr : ∀ m, 0 < r m)
    (hslope : 0 < B_t + ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m / r m - 1))
    (ha₀ : maxCompTime sys < a₀) (hab : a₀ ≤ b₀)
    (hleft : deriv (problemP3Obj sys B_t α r) a₀ ≤ 0)
    (hright : 0 ≤ deriv (problemP3Obj sys B_t α r) b₀) (k : ℕ) :
    |bisectionApprox (deriv (problemP3Obj sys B_t α r)) a₀ b₀ k -
        optimalDeadline sys B_t α r| ≤ (b₀ - a₀) / (2 : ℝ) ^ (k + 1) := by
  have hT_gt := maxCompTime_lt_optimalDeadline sys B_t α r
  have hmin : IsMinOn (problemP3Obj sys B_t α r) (Set.Ioi (maxCompTime sys))
      (optimalDeadline sys B_t α r) :=
    fun _ hT ↦ problemP3Obj_optimalDeadline_le sys B_t hα hr hslope hT
  rw [funext (problemP3Obj_eq_problemP5Obj sys B_t α r)] at hleft hright hmin ⊢
  have hα_nn : ∀ m, 0 ≤ α m := fun m ↦ (hα m).le
  have hα_pos : ∃ m, 0 < α m := ⟨⟨0, sys.hM⟩, hα _⟩
  have hmono := strictMonoOn_deriv_problemP5Obj sys
    (B_t - ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2) hα_nn hr hα_pos
  have hzero := (isMinOn_problemP5Obj_iff_deriv_eq_zero sys _ hα_nn hr hα_pos hT_gt).mp hmin
  refine problemP5_bisection_dist_le sys _ hα_nn hr hα_pos ha₀
    (by by_contra hlt; linarith [hmono hT_gt ha₀ (not_le.mp hlt)])
    (by by_contra hgt; linarith [hmono (ha₀.trans_le hab) hT_gt (not_le.mp hgt)]) hmin k

private lemma span_div_two_pow_le_of_natCeil_logb {span tol : ℝ} {k : ℕ}
    (hspan : 0 < span) (htol : 0 < tol) (hk : ⌈Real.logb 2 (span / tol)⌉₊ ≤ k) :
    span / (2 : ℝ) ^ (k + 1) ≤ tol / 2 := by
  have hlog_le : Real.logb 2 (span / tol) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
  have hrpow : span / tol ≤ (2 : ℝ) ^ k := by
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_le
    rwa [Real.rpow_logb zero_lt_two (by norm_num : (2 : ℝ) ≠ 1) (div_pos hspan htol),
      Real.rpow_natCast] at hpow
  have hspan_le : span ≤ (2 : ℝ) ^ k * tol := (div_le_iff₀ htol).mp hrpow
  rw [pow_succ, ← div_div]
  exact div_le_div_of_nonneg_right
    ((div_le_iff₀ (pow_pos zero_lt_two k)).mpr (by linarith)) (by positivity)

/-- Tolerance bound for bisection on a strictly increasing function: after
`⌈Real.logb 2 ((b₀ - a₀) / tol)⌉₊ ≤ k` steps, the interval half-width and error are at most
`tol / 2` and strictly below `tol`. -/
theorem bisectionApprox_tol_of_natCeil_logb {φ : ℝ → ℝ} {a₀ b₀ xStar tol : ℝ}
    (hmono : StrictMonoOn φ (Set.Icc a₀ b₀)) (ha : a₀ ≤ xStar) (hb : xStar ≤ b₀)
    (hzero : φ xStar = 0) (hspan : 0 < b₀ - a₀) (htol : 0 < tol)
    {k : ℕ} (hk : ⌈Real.logb 2 ((b₀ - a₀) / tol)⌉₊ ≤ k) :
    (b₀ - a₀) / (2 : ℝ) ^ (k + 1) ≤ tol / 2 ∧
      |bisectionApprox φ a₀ b₀ k - xStar| ≤ tol / 2 ∧
      |bisectionApprox φ a₀ b₀ k - xStar| < tol := by
  have hbound := span_div_two_pow_le_of_natCeil_logb hspan htol hk
  have hdist := bisectionApprox_dist_le_of_strictMonoOn hmono ha hb hzero k
  exact ⟨hbound, hdist.trans hbound, (hdist.trans hbound).trans_lt (by linarith)⟩

/-- Geometric error bound for bisection solving `x * 2 ^ x = y` on `[a₀, b₀] ⊆ [0, ∞)` toward
`invMulTwoPow y`. -/
theorem invMulTwoPow_bisection_dist_le {y a₀ b₀ : ℝ} (hy : 0 ≤ y) (ha₀ : 0 ≤ a₀)
    (ha : a₀ ≤ invMulTwoPow y) (hb : invMulTwoPow y ≤ b₀) (k : ℕ) :
    |bisectionApprox (fun x ↦ mulTwoPow x - y) a₀ b₀ k - invMulTwoPow y| ≤
      (b₀ - a₀) / (2 : ℝ) ^ (k + 1) := by
  have hmono : StrictMonoOn (fun x ↦ mulTwoPow x - y) (Set.Icc a₀ b₀) :=
    fun _ hx _ hy' hxy ↦ sub_lt_sub_right
      (strictMonoOn_mulTwoPow (ha₀.trans hx.1) (ha₀.trans hy'.1) hxy) y
  exact bisectionApprox_dist_le_of_strictMonoOn hmono ha hb
    (sub_eq_zero.mpr (mulTwoPow_invMulTwoPow hy)) k

/-- Bisection step-complexity tolerance bound for `invMulTwoPow y` after
`⌈Real.logb 2 ((b₀ - a₀) / tol)⌉₊ ≤ k` steps. -/
theorem invMulTwoPow_bisection_tol {y a₀ b₀ tol : ℝ} (hy : 0 ≤ y) (ha₀ : 0 ≤ a₀)
    (ha : a₀ ≤ invMulTwoPow y) (hb : invMulTwoPow y ≤ b₀) (hspan : 0 < b₀ - a₀)
    (htol : 0 < tol) {k : ℕ} (hk : ⌈Real.logb 2 ((b₀ - a₀) / tol)⌉₊ ≤ k) :
    |bisectionApprox (fun x ↦ mulTwoPow x - y) a₀ b₀ k - invMulTwoPow y| ≤ tol / 2 ∧
      |bisectionApprox (fun x ↦ mulTwoPow x - y) a₀ b₀ k - invMulTwoPow y| < tol := by
  have hdist := invMulTwoPow_bisection_dist_le hy ha₀ ha hb k
  have hbound := span_div_two_pow_le_of_natCeil_logb hspan htol hk
  exact ⟨hdist.trans hbound, (hdist.trans hbound).trans_lt (by linarith)⟩

/-- Bisection step-complexity tolerance bound for `optimalDeadline sys B_t α r` after
`⌈Real.logb 2 ((b₀ - a₀) / tol)⌉₊ ≤ k` steps from any bracket `maxCompTime sys < a₀ < b₀` with
`deriv (problemP3Obj sys B_t α r) a₀ ≤ 0` and `0 ≤ deriv (problemP3Obj sys B_t α r) b₀`. -/
theorem optimalDeadline_bisection_tol (sys : FeelSystem) (B_t : ℝ) {α r : Fin sys.M → ℝ}
    {a₀ b₀ tol : ℝ} (hα : ∀ m, 0 < α m) (hr : ∀ m, 0 < r m)
    (hslope : 0 < B_t + ∑ m : Fin sys.M, (deviceWeight sys.d m) ^ 2 * (α m / r m - 1))
    (ha₀ : maxCompTime sys < a₀) (hab : a₀ < b₀)
    (hleft : deriv (problemP3Obj sys B_t α r) a₀ ≤ 0)
    (hright : 0 ≤ deriv (problemP3Obj sys B_t α r) b₀)
    (htol : 0 < tol) {k : ℕ} (hk : ⌈Real.logb 2 ((b₀ - a₀) / tol)⌉₊ ≤ k) :
    |bisectionApprox (deriv (problemP3Obj sys B_t α r)) a₀ b₀ k -
        optimalDeadline sys B_t α r| ≤ tol / 2 ∧
      |bisectionApprox (deriv (problemP3Obj sys B_t α r)) a₀ b₀ k -
        optimalDeadline sys B_t α r| < tol := by
  have hdist := optimalDeadline_bisection_dist_le sys B_t hα hr hslope ha₀ hab.le hleft hright k
  have hbound := span_div_two_pow_le_of_natCeil_logb (sub_pos.mpr hab) htol hk
  exact ⟨hdist.trans hbound, (hdist.trans hbound).trans_lt (by linarith)⟩

end Papers.arxiv_2305_03969
end
