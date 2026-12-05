module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Enhancing the accuracy
   of the Taylor polynomial by determining the remainder term", arXiv:2302.09216 (v1),
   https://arxiv.org/abs/2302.09216v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09216.ExampleOneBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 4.1 Benchmark: `y₁(x) = exp(x / 5) sin x` on `[1, 10]`

Formalizes the global Lagrange branch existence, piecewise strict Lagrange selection, and
quantitative initial-value root verification at `x_z = 1.0005` for `y₁(x) = exp(x / 5) sin x`
on `[1, 10]` (`x₀ = 1`) in Section 4.1 of `arXiv:2302.09216v1` (`prentice_jsc_arxiv.tex:160-231`).

## Main declarations (`Papers.arxiv_2302_09216`)

* `exampleOne_exists_global_lagrange_branches`
* `exampleOne_exists_piecewise_strictLagrange`
* `exampleOne_initial_roots_approx`
* `exampleOne_exists_two_initial_roots`
-/

public section

namespace Papers.arxiv_2302_09216

open Set Filter
open scoped Topology Nat

private noncomputable def exampleOneShift (x : ℝ) : ℝ :=
  exampleOneFn x - (exampleOneFn 1 + deriv exampleOneFn 1 * (x - 1)) + 13 / 20 * (x - 1) ^ 2

private theorem exampleOneShift_derivs (x : ℝ) :
    ContDiff ℝ 2 exampleOneShift ∧
      deriv exampleOneShift x = deriv exampleOneFn x - deriv exampleOneFn 1 + 13 / 10 * (x - 1) ∧
      iteratedDeriv 2 exampleOneShift x = iteratedDeriv 2 exampleOneFn x + 13 / 10 := by
  have hcd : ContDiff ℝ 2 exampleOneShift := by
    unfold exampleOneShift
    exact ((contDiff_exampleOneFn.of_le (by norm_num)).sub
      (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))).add
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))
  have hd1 : ∀ t : ℝ, deriv exampleOneShift t =
      deriv exampleOneFn t - deriv exampleOneFn 1 + 13 / 10 * (t - 1) := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ exampleOneFn 1 + deriv exampleOneFn 1 * (u - 1))
        (deriv exampleOneFn 1) t := by
      simpa using (((hasDerivAt_id t).sub_const 1).const_mul (deriv exampleOneFn 1)).const_add
        (exampleOneFn 1)
    have h2 : HasDerivAt (fun u : ℝ ↦ (13 / 20 : ℝ) * (u - 1) ^ 2) (13 / 10 * (t - 1)) t := by
      have hsub : HasDerivAt (fun u : ℝ ↦ u - 1) 1 t := (hasDerivAt_id t).sub_const 1
      convert (hsub.pow 2).const_mul (13 / 20 : ℝ) using 1
      norm_num; ring
    have hd : HasDerivAt exampleOneShift
        (deriv exampleOneFn t - deriv exampleOneFn 1 + 13 / 10 * (t - 1)) t := by
      unfold exampleOneShift
      exact ((contDiff_exampleOneFn.differentiable (by norm_num) t).hasDerivAt.sub h1).add h2
    exact hd.deriv
  have hd2 : iteratedDeriv 2 exampleOneShift x = iteratedDeriv 2 exampleOneFn x + 13 / 10 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1]
    have hdy1 : HasDerivAt (deriv exampleOneFn) (iteratedDeriv 2 exampleOneFn x) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (((contDiff_exampleOneFn.of_le (by norm_num)).iterate_deriv' 1 1).differentiable
        (by norm_num) x).hasDerivAt
    have hc : HasDerivAt (fun _ : ℝ ↦ deriv exampleOneFn 1) 0 x := hasDerivAt_const x _
    have hlin : HasDerivAt (fun u : ℝ ↦ (13 / 10 : ℝ) * (u - 1)) (13 / 10) x := by
      simpa using ((hasDerivAt_id x).sub_const 1).const_mul (13 / 10 : ℝ)
    have hd : HasDerivAt
        (fun u : ℝ ↦ deriv exampleOneFn u - deriv exampleOneFn 1 + 13 / 10 * (u - 1))
        (iteratedDeriv 2 exampleOneFn x + 13 / 10) x := by
      convert (hdy1.sub hc).add hlin using 1; ring
    exact hd.deriv
  exact ⟨hcd, hd1 x, hd2⟩

private theorem exampleOneQuot_gt_neg_130_small {x : ℝ} (hx : x ∈ Icc (1 : ℝ) (3 / 2)) :
    (-13 / 10 : ℝ) < exampleOneQuot x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hlt
  · rw [exampleOneQuot_one]; linarith [exampleOne_at_one_bounds.2.2.1.1]
  · obtain ⟨ξ, hξ, hq_eq⟩ := exists_lagrange_quot_eq hlt; rw [hq_eq, iteratedDeriv_two_exampleOneFn]
    have hcos := Real.cos_nonneg_of_mem_Icc (x := ξ)
      ⟨by linarith [Real.pi_pos, hξ.1], by linarith [hξ.2, hx.2, Real.pi_gt_d2]⟩
    have htrig : (-24 / 25 : ℝ) ≤ -24 / 25 * Real.sin ξ + 2 / 5 * Real.cos ξ := by
      linarith [Real.sin_le_one ξ]
    have hexp_le : Real.exp (ξ / 5) < 1.35 :=
      lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith [hξ.2, hx.2])) exp_sample_bounds.1
    have h1 := mul_le_mul_of_nonneg_left htrig (Real.exp_pos (ξ / 5)).le; nlinarith

private theorem d2_at_275_bounds :
    (-1.30 : ℝ) < iteratedDeriv 2 exampleOneFn (11 / 4) ∧
      iteratedDeriv 2 exampleOneFn (11 / 4) < -1.20 := by
  have ht := trig_sample_bounds.2.2.2.2.2.2
  have he_lo := exp_sample_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have he_hi := exp_sample_bounds.2.2.2.2.2.2.1
  rw [iteratedDeriv_two_exampleOneFn, show (11 / 4 / 5 : ℝ) = 11 / 20 by norm_num]
  have h1 := mul_lt_mul_of_pos_left (by linarith : (-0.737 : ℝ) <
    -24 / 25 * Real.sin (11 / 4) + 2 / 5 * Real.cos (11 / 4)) (Real.exp_pos (11 / 20))
  have h2 := mul_lt_mul_of_pos_left (by linarith :
    -24 / 25 * Real.sin (11 / 4) + 2 / 5 * Real.cos (11 / 4) < -0.734) (Real.exp_pos (11 / 20))
  exact ⟨by nlinarith, by nlinarith⟩

private theorem exampleOneShift_pos_15_275 {x : ℝ} (hx : x ∈ Icc (3 / 2 : ℝ) (11 / 4)) :
    0 < exampleOneShift x := by
  have hy0 := exampleOne_at_one_bounds.1.2; have hy1 := exampleOne_at_one_bounds.2.1.2
  have he03_lo := exp_sample_bounds.2.2.2.2.2.2.2.2.2.2.1
  have he04_lo := exp_sample_bounds.2.2.2.2.2.2.2.2.2.2.2.1
  have he275_lo := exp_sample_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h15 := trig_sample_bounds.2.2.2.2.2.1; have h275 := trig_sample_bounds.2.2.2.2.2.2
  have hg32 : (0.035 : ℝ) < exampleOneShift (3 / 2) := by
    have hy32 : (1.335 : ℝ) < exampleOneFn (3 / 2) := by
      rw [exampleOneFn_apply, show (3 / 2 / 5 : ℝ) = 3 / 10 by norm_num]; nlinarith
    dsimp [exampleOneShift]; linarith
  have hg275 : (0.10 : ℝ) < exampleOneShift (11 / 4) := by
    have hy275 : (0.659 : ℝ) < exampleOneFn (11 / 4) := by
      rw [exampleOneFn_apply, show (11 / 4 / 5 : ℝ) = 11 / 20 by norm_num]; nlinarith
    dsimp [exampleOneShift]; linarith
  rcases eq_or_lt_of_le hx.1 with rfl | hlt_a; · linarith
  rcases eq_or_lt_of_le hx.2 with rfl | hlt_b; · linarith
  have hd2_ub : ∀ t ∈ Ioo (3 / 2 : ℝ) (11 / 4), iteratedDeriv 2 exampleOneShift t ≤ 1 / 10 := by
    intro t ht; rw [(exampleOneShift_derivs t).2.2]; by_cases h2 : t ≤ 2
    · have hd2_15 : iteratedDeriv 2 exampleOneFn (3 / 2) < -1.20 := by
        rw [iteratedDeriv_two_exampleOneFn, show (3 / 2 / 5 : ℝ) = 3 / 10 by norm_num]
        have h1 := mul_lt_mul_of_pos_left (by linarith : -24 / 25 * Real.sin (3 / 2) +
          2 / 5 * Real.cos (3 / 2) < -0.92) (Real.exp_pos (3 / 10)); nlinarith
      linarith [hd2_15,
        strictAntiOn_d2_small ⟨by norm_num, by norm_num⟩ ⟨by linarith [ht.1], h2⟩ ht.1]
    · have ht2 := lt_of_not_ge h2; by_cases h34 : t ≤ 3 * Real.pi / 4
      · have hpi_lt := Real.pi_lt_d2; have hpi_gt := Real.pi_gt_three
        have hsin34 : Real.sin (3 * Real.pi / 4) ≤ Real.sin t := by
          rcases eq_or_lt_of_le h34 with rfl | hlt; · exact le_rfl
          · exact (strictAntiOn_sin_Icc ⟨by linarith, by linarith⟩
              ⟨by linarith, by linarith⟩ hlt).le
        have hsin34_eq : Real.sin (3 * Real.pi / 4) = √2 / 2 := by
          rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
            Real.sin_pi_div_four]
        have hcos_le := (Real.strictAntiOn_cos ⟨by norm_num, by linarith⟩
          ⟨by linarith, by linarith⟩ ht2).le
        have hsqrt2 : (1.4 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
        have htr : -24 / 25 * Real.sin t + 2 / 5 * Real.cos t < -0.83 := by
          linarith [hsin34, hsin34_eq, hcos_le, trig_sample_bounds.1.2.2.2]
        have hex := he04_lo.trans_le (Real.exp_le_exp.mpr (by linarith : 2 / 5 ≤ t / 5))
        rw [iteratedDeriv_two_exampleOneFn]
        have h1 := mul_lt_mul_of_pos_left htr (Real.exp_pos (t / 5)); nlinarith
      · have h275_mem : (11 / 4 : ℝ) ∈ Icc (3 * Real.pi / 4) (5 * Real.pi / 4) :=
          ⟨by linarith [Real.pi_lt_d2], by linarith [Real.pi_gt_three]⟩
        linarith [d2_at_275_bounds.2, strictMonoOn_d2_mid
          ⟨(lt_of_not_ge h34).le, ht.2.le.trans h275_mem.2⟩ h275_mem ht.2]
  have h1 := taylor_one_remainder_le (exampleOneShift_derivs 0).1 hlt_b.ne (M := 1 / 10)
    fun c hc ↦ hd2_ub c (by rw [uIoo_of_lt hlt_b] at hc; exact ⟨hlt_a.trans hc.1, hc.2⟩)
  have h2 := taylor_one_remainder_le (exampleOneShift_derivs 0).1 hlt_a.ne' (M := 1 / 10)
    fun c hc ↦ hd2_ub c (by rw [uIoo_of_gt hlt_a] at hc; exact ⟨hc.1, hc.2.trans hlt_b⟩)
  have hm1 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ x - 3 / 2)
  have hm2 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 11 / 4 - x)
  have hquad : (x - 3 / 2) * (11 / 4 - x) ≤ 25 / 64 := by nlinarith [sq_nonneg (x - 17 / 8)]
  nlinarith

private theorem exampleOneShift_pos_275_41 {x : ℝ} (hx : x ∈ Icc (11 / 4 : ℝ) (41 / 10)) :
    0 < exampleOneShift x := by
  have hy0 := exampleOne_at_one_bounds.1.2; have hy1 := exampleOne_at_one_bounds.2.1
  have he06_lo := exp_sample_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have he06_hi := exp_sample_bounds.2.2.2.2.1; have ht3 := trig_sample_bounds.2.2.2.2.1
  have hd2_pos : ∀ c ∈ Icc (11 / 4 : ℝ) (41 / 10), 0 ≤ iteratedDeriv 2 exampleOneShift c := by
    intro c hc; rw [(exampleOneShift_derivs c).2.2]; by_cases h54 : c ≤ 5 * Real.pi / 4
    · have h275_mem : (11 / 4 : ℝ) ∈ Icc (3 * Real.pi / 4) (5 * Real.pi / 4) :=
        ⟨by linarith [Real.pi_lt_d2], by linarith [Real.pi_gt_three]⟩
      have hle : iteratedDeriv 2 exampleOneFn (11 / 4) ≤ iteratedDeriv 2 exampleOneFn c := by
        rcases eq_or_lt_of_le hc.1 with rfl | hlt; · exact le_rfl
        · exact (strictMonoOn_d2_mid h275_mem ⟨by linarith [h275_mem.1, hc.1], h54⟩ hlt).le
      linarith [d2_at_275_bounds.1]
    · have hc54 := lt_of_not_ge h54
      have hs5 : Real.sin (5 * Real.pi / 4) = -(√2 / 2) := by
        rw [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.sin_add_pi,
          Real.sin_pi_div_four]
      have hsin_le : Real.sin c ≤ -(√2 / 2) := hs5 ▸ (strictAntiOn_sin_Icc
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos, hc54], by linarith [Real.pi_gt_three, hc.2]⟩ hc54).le
      have hcos_le := (Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos, hc54], by linarith [Real.pi_gt_three, hc.2]⟩
        (by linarith : Real.pi / 4 < c - Real.pi)).le
      have hcos_eq : Real.cos c = -Real.cos (c - Real.pi) := by rw [Real.cos_sub_pi, neg_neg]
      have hcos_ge : -(√2 / 2) ≤ Real.cos c := by
        rw [hcos_eq, ← Real.cos_pi_div_four]; linarith [hcos_le]
      have hsqrt2 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
      rw [iteratedDeriv_two_exampleOneFn]; linarith [mul_pos (Real.exp_pos (c / 5))
        (by linarith : 0 < -24 / 25 * Real.sin c + 2 / 5 * Real.cos c)]
  have hg3 : (0.09 : ℝ) < exampleOneShift 3 := by
    have hprod : (1.82 : ℝ) * 0.1410 < exampleOneFn 3 := by
      rw [exampleOneFn_apply]; nlinarith [ht3.1]
    dsimp [exampleOneShift]; linarith
  have hdg3_abs : |deriv exampleOneShift 3| < 0.03 := by
    rw [(exampleOneShift_derivs 3).2.1, deriv_exampleOneFn]
    have h1 := mul_lt_mul_of_pos_left (by linarith [ht3.1, ht3.2.2.1] :
      (-0.9620 : ℝ) < Real.sin 3 / 5 + Real.cos 3) (Real.exp_pos (3 / 5))
    have h2 := mul_lt_mul_of_pos_left (by linarith [ht3.2.1, ht3.2.2.2] :
      Real.sin 3 / 5 + Real.cos 3 < -0.9616) (Real.exp_pos (3 / 5))
    exact abs_lt.mpr ⟨by nlinarith [hy1.2], by nlinarith [hy1.1]⟩
  by_cases h3eq : x = 3; · rw [h3eq]; linarith
  · have hrem := taylor_one_remainder_ge (exampleOneShift_derivs 0).1 (Ne.symm h3eq) fun c hc ↦
      hd2_pos c ⟨(le_inf (by norm_num) hx.1 |>.trans_lt hc.1).le,
        (hc.2.trans_le (sup_le (by norm_num) hx.2)).le⟩
    have h1 : |deriv exampleOneShift 3 * (x - 3)| ≤ 0.03 * 1.1 := by
      rw [abs_mul]; exact mul_le_mul hdg3_abs.le
        (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩) (abs_nonneg _) (by norm_num)
    linarith [(abs_le.mp h1).1]

private theorem exampleOneQuot_gt_d2_large {x : ℝ} (hx : x ∈ Icc (6 : ℝ) 10) :
    iteratedDeriv 2 exampleOneFn 1 < exampleOneQuot x := by
  have hy0 := exampleOne_at_one_bounds.1.2; have hy1 := exampleOne_at_one_bounds.2.1.2
  have hy2 := exampleOne_at_one_bounds.2.2.1.2
  have hx1_pos : 0 < (x - 1) ^ 2 := sq_pos_of_pos (by linarith [hx.1])
  rw [exampleOneQuot_apply_ne (by linarith [hx.1]), actualRemainder_apply,
    firstOrderTaylor_apply, exampleOneBase_apply, lt_div_iff₀ hx1_pos]
  by_cases h2pi : x ≤ 2 * Real.pi
  · have hex_2pi : Real.exp (x / 5) < 3.55 := by
      have he026 := (exp_bounds_six_eval (t := (13 / 50 : ℝ)) (by norm_num) (by norm_num)).2
      norm_num at he026; have h126 : Real.exp (63 / 50 : ℝ) = Real.exp 1 * Real.exp (13 / 50) := by
        rw [← Real.exp_add]; ring_nf
      exact lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith [Real.pi_lt_d4]))
        (by rw [h126]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos (13 / 50)] :
          Real.exp (63 / 50 : ℝ) < 3.55)
    have hs_eq : Real.sin x = -Real.sin (2 * Real.pi - x) := by
      rw [← Real.sin_two_pi_sub (2 * Real.pi - x), sub_sub_cancel]
    have hsin_lb : -(2 * Real.pi - 6) ≤ Real.sin x := by
      linarith [Real.sin_le (by linarith : 0 ≤ 2 * Real.pi - x), hx.1]
    have hy_lb : (-1.01 : ℝ) < exampleOneFn x := by
      rw [exampleOneFn_apply]; have h1 := mul_lt_mul_of_pos_left
        (by linarith [Real.pi_lt_d6] : (-0.284 : ℝ) < Real.sin x) (Real.exp_pos (x / 5))
      nlinarith
    have hp := mul_le_mul hy1.le (by linarith [Real.pi_lt_d4] : x - 1 ≤ 2 * 3.1416 - 1)
      (by linarith [hx.1]) (by norm_num)
    have hsq_lb : (25 : ℝ) ≤ (x - 1) ^ 2 := by nlinarith [hx.1]
    have h1 := mul_le_mul_of_nonneg_right hy2.le hx1_pos.le
    have h2 : (-0.722692 : ℝ) * (x - 1) ^ 2 ≤ (-0.722692 : ℝ) * 25 := by linarith
    linarith
  · have hx2pi := lt_of_not_ge h2pi; by_cases h3pi : x ≤ 3 * Real.pi
    · have hnn := Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith : 0 ≤ x - 2 * Real.pi) (by linarith : x - 2 * Real.pi ≤ Real.pi)
      rw [Real.sin_sub_two_pi] at hnn
      have hy_nn : (0 : ℝ) ≤ exampleOneFn x := by
        rw [exampleOneFn_apply]; exact mul_nonneg (Real.exp_pos (x / 5)).le hnn
      have hx1_ge : 2 * 3.1415 - 1 ≤ x - 1 := by linarith [Real.pi_gt_d4]
      have h1 := mul_le_mul_of_nonneg_right hy2.le hx1_pos.le
      have h2 : (-0.722692 : ℝ) * (x - 1) ^ 2 < -2 * (1.02778 + 0.86549 * (x - 1)) := by
        nlinarith [hx1_ge]
      have hp := mul_le_mul_of_nonneg_right hy1.le (by linarith [hx.1] : 0 ≤ x - 1); linarith
    · have hx3pi := lt_of_not_ge h3pi
      have hy_lb := neg_exp_le_exampleOneFn (by linarith [hx.2] : x / 5 ≤ 2)
      have he_ub := exp_sample_bounds.2.2.2.2.2.2.2.2.2.1
      have hp := mul_le_mul hy1.le (by linarith [hx.2] : x - 1 ≤ 9) (by linarith [hx.1])
        (by norm_num)
      have hsq_lb : (70 : ℝ) ≤ (x - 1) ^ 2 := by nlinarith [hx3pi, Real.pi_gt_d2]
      have h1 := mul_le_mul_of_nonneg_right hy2.le hx1_pos.le
      have h2 : (-0.722692 : ℝ) * (x - 1) ^ 2 ≤ (-0.722692 : ℝ) * 70 := by linarith
      linarith

private theorem exampleOneQuot_gt_bounds :
    (∀ x ∈ Icc (1 : ℝ) 10, (-13 / 10 : ℝ) < exampleOneQuot x) ∧
      (∀ x ∈ Icc (6 : ℝ) 10, iteratedDeriv 2 exampleOneFn 1 < exampleOneQuot x) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ exampleOneQuot_gt_d2_large hx⟩
  by_cases h15 : x ≤ 3 / 2; · exact exampleOneQuot_gt_neg_130_small ⟨hx.1, h15⟩
  · have hx15 := lt_of_not_ge h15
    by_cases h6 : 6 ≤ x; · exact (by linarith [exampleOne_at_one_bounds.2.2.1.1] :
        (-13 / 10 : ℝ) < iteratedDeriv 2 exampleOneFn 1).trans (exampleOneQuot_gt_d2_large ⟨h6,
          hx.2⟩)
    · have hx6 := lt_of_not_ge h6
      have hx1_pos : 0 < (x - 1) ^ 2 := sq_pos_of_pos (by linarith [hx.1])
      rw [exampleOneQuot_apply_ne (by linarith [hx.1]), actualRemainder_apply,
        firstOrderTaylor_apply, exampleOneBase_apply, lt_div_iff₀ hx1_pos]
      suffices hshift : 0 < exampleOneShift x by dsimp [exampleOneShift] at hshift; linarith
      by_cases h275 : x ≤ 11 / 4; · exact exampleOneShift_pos_15_275 ⟨hx15.le, h275⟩
      · have hx275 := lt_of_not_ge h275
        by_cases h41 : x ≤ 41 / 10; · exact exampleOneShift_pos_275_41 ⟨hx275.le, h41⟩
        · have hx41 := lt_of_not_ge h41; have hy0 := exampleOne_at_one_bounds.1.2
          have hy1 := exampleOne_at_one_bounds.2.1.2; by_cases h44 : x ≤ 22 / 5
          · have hy_lb := neg_exp_le_exampleOneFn (by linarith : x / 5 ≤ 22 / 25)
            have he_ub := exp_sample_bounds.2.2.2.2.2.2.2.1
            have hmul := mul_le_mul_of_nonneg_right hy1.le (by linarith : 0 ≤ x - 41 / 10)
            have hquad : deriv exampleOneFn 1 * (x - 1) - 13 / 20 * (x - 1) ^ 2 ≤
                deriv exampleOneFn 1 * (41 / 10 - 1) - 13 / 20 * (41 / 10 - 1) ^ 2 := by
              nlinarith
            dsimp [exampleOneShift]; linarith
          · have hx44 := lt_of_not_ge h44
            have hy_lb := neg_exp_le_exampleOneFn (by linarith [hx6] : x / 5 ≤ 6 / 5)
            have he_ub := exp_sample_bounds.2.2.2.2.2.2.2.2.1
            have hmul := mul_le_mul_of_nonneg_right hy1.le (by linarith : 0 ≤ x - 22 / 5)
            have hquad : deriv exampleOneFn 1 * (x - 1) - 13 / 20 * (x - 1) ^ 2 ≤
                deriv exampleOneFn 1 * (22 / 5 - 1) - 13 / 20 * (22 / 5 - 1) ^ 2 := by
              nlinarith
            dsimp [exampleOneShift]; linarith

private theorem contDiffOn_branch_of_eq {a b : ℝ} {ξ : ℝ → ℝ}
    (hξ_mem : ∀ x ∈ Icc (1 : ℝ) 10, ξ x ∈ Ioo a b)
    (hξ_eq : ∀ x ∈ Icc (1 : ℝ) 10, iteratedDeriv 2 exampleOneFn (ξ x) = exampleOneQuot x)
    (hξ_cont : ContinuousOn ξ (Icc 1 10))
    (hy3_ne : ∀ t ∈ Ioo a b, iteratedDeriv 3 exampleOneFn t ≠ 0) :
    ContDiffOn ℝ ⊤ ξ (Ioc 1 10) := by
  intro x hx; have hx_icc : x ∈ Icc (1 : ℝ) 10 := ⟨hx.1.le, hx.2⟩
  let f := iteratedDeriv 2 exampleOneFn; let t := ξ x
  have hd_ne := hy3_ne t (hξ_mem x hx_icc)
  have hf_cd : ContDiffAt ℝ ⊤ f t := contDiff_iteratedDeriv_two_exampleOneFn.contDiffAt
  have hf_deriv : HasDerivAt f (iteratedDeriv 3 exampleOneFn t) t := by
    rw [iteratedDeriv_succ]
    exact ((contDiff_iteratedDeriv_two_exampleOneFn.differentiable (by norm_num)) t).hasDerivAt
  let e : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (iteratedDeriv 3 exampleOneFn t) hd_ne)
  have hf' : HasFDerivAt f (e : ℝ →L[ℝ] ℝ) t := by
    convert hf_deriv.hasFDerivAt using 1; exact ContinuousLinearMap.ext fun _ ↦ by
      simp [e, ContinuousLinearEquiv.smulLeft, smul_eq_mul, mul_comm]
  let phi := hf_cd.toOpenPartialHomeomorph f hf' (by simp)
  have hphi_symm_cd : ContDiffAt ℝ ⊤ phi.symm (f t) := by
    have htar := hf_cd.image_mem_toOpenPartialHomeomorph_target hf' (by simp)
    have hsymm_eq : phi.symm (f t) = t := by
      simpa [phi, hf_cd.toOpenPartialHomeomorph_coe] using
        phi.left_inv (hf_cd.mem_toOpenPartialHomeomorph_source hf' (by simp))
    exact phi.contDiffAt_symm_deriv hd_ne htar (by rw [hsymm_eq]; exact hf_deriv)
      (by rw [hsymm_eq]; exact hf_cd)
  have hcomp : ContDiffAt ℝ ⊤ (fun y ↦ phi.symm (exampleOneQuot y)) x := by
    change ContDiffAt ℝ ⊤ phi.symm (iteratedDeriv 2 exampleOneFn (ξ x)) at hphi_symm_cd
    rw [hξ_eq x hx_icc] at hphi_symm_cd
    exact hphi_symm_cd.comp x (contDiffOn_exampleOneQuot.contDiffAt (Ioi_mem_nhds hx.1))
  have h_src_mem : ∀ᶠ y in 𝓝[Ioc (1 : ℝ) 10] x, ξ y ∈ phi.source :=
    ((hξ_cont x hx_icc).mono Ioc_subset_Icc_self).eventually_mem
      (phi.open_source.mem_nhds (hf_cd.mem_toOpenPartialHomeomorph_source hf' (by simp)))
  have h_eq : ξ =ᶠ[𝓝[Ioc (1 : ℝ) 10] x] fun y ↦ phi.symm (exampleOneQuot y) := by
    filter_upwards [h_src_mem, self_mem_nhdsWithin] with y hy_src hy_ioc
    have hy_eq : phi (ξ y) = exampleOneQuot y := by
      simpa [phi, hf_cd.toOpenPartialHomeomorph_coe] using hξ_eq y ⟨hy_ioc.1.le, hy_ioc.2⟩
    rw [← hy_eq, phi.left_inv hy_src]
  exact hcomp.contDiffWithinAt.congr_of_eventuallyEq h_eq (h_eq.self_of_nhdsWithin hx)

private theorem branch_ode_and_lagrange {a b : ℝ} {ξ : ℝ → ℝ}
    (hξ_mem : ∀ x ∈ Icc (1 : ℝ) 10, ξ x ∈ Ioo a b)
    (hξ_eq : ∀ x ∈ Icc (1 : ℝ) 10, iteratedDeriv 2 exampleOneFn (ξ x) = exampleOneQuot x)
    (hξ_cont : ContinuousOn ξ (Icc 1 10))
    (hy3_ne : ∀ t ∈ Ioo a b, iteratedDeriv 3 exampleOneFn t ≠ 0) :
    ContDiffOn ℝ ⊤ ξ (Ioc 1 10) ∧ LagrangeODEOn exampleOneFn exampleOneBase ξ (Ioo 1 10) ∧
      IsLagrangeFunctionOn exampleOneFn exampleOneBase ξ (Icc 1 10) := by
  have hcd := contDiffOn_branch_of_eq hξ_mem hξ_eq hξ_cont hy3_ne
  have h_pt : ∀ x ∈ Icc (1 : ℝ) 10, actualRemainder exampleOneFn exampleOneBase x =
      lagrangeApproxRemainder exampleOneFn exampleOneBase ξ x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hx1
    · simp [actualRemainder_apply, firstOrderTaylor_apply, lagrangeApproxRemainder_apply,
        exampleOneBase_apply]
    · have hq := hξ_eq x hx; rw [exampleOneQuot_apply_ne hx1.ne'] at hq
      have hx1_sq : (x - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx1.ne')
      rw [lagrangeApproxRemainder_apply, hq, exampleOneBase_apply]; field_simp [hx1_sq]
  have hξ_diff : ∀ x ∈ Ioo (1 : ℝ) 10, DifferentiableAt ℝ ξ x := fun x hx ↦
    (hcd.differentiableOn (by norm_num)).differentiableAt
      (Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun _ h ↦ ⟨h.1, h.2.le⟩)
  have hode : LagrangeODEOn exampleOneFn exampleOneBase ξ (Ioo 1 10) := by
    rw [lagrangeODEOn_iff]
    intro x hx
    exact deriv_lagrangeFunction_eq_ode isOpen_Ioo hx
      (by rw [exampleOneBase_apply]; linarith [hx.1])
      (hy3_ne (ξ x) (hξ_mem x ⟨hx.1.le, hx.2.le⟩))
      ((isLagrangeFunctionOn_iff ..).mpr fun t ht ↦ h_pt t ⟨ht.1.le, ht.2.le⟩)
      ((contDiff_exampleOneFn.differentiable (by norm_num)) x)
      ((contDiff_iteratedDeriv_two_exampleOneFn.differentiable (by norm_num)) (ξ x)) (hξ_diff x hx)
  exact ⟨hcd, hode, exampleOne_ivp_recovery (x_z := 1 + 5 / 10000) ⟨by norm_num, by norm_num⟩
    hξ_cont hξ_diff (fun x hx ↦ hy3_ne (ξ x) (hξ_mem x ⟨hx.1.le, hx.2.le⟩)) hode
    (h_pt (1 + 5 / 10000) ⟨by norm_num, by norm_num⟩)⟩

private theorem continuousOn_branch_of_strictMono {f q ξ : ℝ → ℝ} {a₀ b₀ : ℝ}
    (hf_mono : StrictMonoOn f (Icc a₀ b₀)) (hq_cont : ContinuousOn q (Ici 1))
    (hξ_mem : ∀ x ∈ Icc (1 : ℝ) 10, ξ x ∈ Ioo a₀ b₀)
    (hξ_eq : ∀ x ∈ Icc (1 : ℝ) 10, f (ξ x) = q x) : ContinuousOn ξ (Icc 1 10) := by
  intro x hx; rw [Metric.continuousWithinAt_iff]; intro ε hε
  let a := max a₀ (ξ x - ε); let b := min b₀ (ξ x + ε); have hm := hξ_mem x hx
  have ha_lt : a < ξ x := max_lt hm.1 (by linarith)
  have hlt_b : ξ x < b := lt_min hm.2 (by linarith)
  have ha_mem : a ∈ Icc a₀ b₀ := ⟨le_max_left _ _, (ha_lt.trans hm.2).le⟩
  have hb_mem : b ∈ Icc a₀ b₀ := ⟨(hm.1.trans hlt_b).le, min_le_left _ _⟩
  have hfa := hf_mono ha_mem ⟨hm.1.le, hm.2.le⟩ ha_lt
  have hfb := hf_mono ⟨hm.1.le, hm.2.le⟩ hb_mem hlt_b; rw [hξ_eq x hx] at hfa hfb
  obtain ⟨δ, hδ, hδ_prop⟩ := (Metric.continuousWithinAt_iff.mp (hq_cont x (mem_Ici.mpr hx.1)))
    (min (q x - f a) (f b - q x)) (lt_min (sub_pos.mpr hfa) (sub_pos.mpr hfb))
  refine ⟨δ, hδ, fun y hy hyd ↦ ?_⟩; have hqd := hδ_prop (mem_Ici.mpr hy.1) hyd
  rw [Real.dist_eq, lt_min_iff, abs_lt, abs_lt] at hqd; have hym := hξ_mem y hy
  have h1 := (hf_mono.lt_iff_lt ha_mem ⟨hym.1.le, hym.2.le⟩).mp
    (by rw [hξ_eq y hy]; linarith [hqd.1.1])
  have h2 := (hf_mono.lt_iff_lt ⟨hym.1.le, hym.2.le⟩ hb_mem).mp
    (by rw [hξ_eq y hy]; linarith [hqd.2.2])
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [le_max_right a₀ (ξ x - ε)], by linarith [min_le_right b₀ (ξ x + ε)]⟩

private theorem exp_bounds_eight_eval {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720 + t ^ 7 / 5040) ≤
        Real.exp t ∧ Real.exp t ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 +
        t ^ 6 / 720 + t ^ 7 / 5040 + t ^ 8 / 35840 := by
  have hlo := Real.sum_le_exp_of_nonneg ht0 8
  have hhi := Real.exp_bound' ht0 ht1 (n := 8) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hlo hhi
  norm_num [Nat.factorial] at hlo hhi; exact ⟨by linarith, by linarith⟩

private theorem hd3_band_near_one {t : ℝ} (ht : t ∈ Icc (1 : ℝ) (1 + 5 / 10000)) :
    (-1.192 : ℝ) < iteratedDeriv 3 exampleOneFn t ∧ iteratedDeriv 3 exampleOneFn t < -1.187 := by
  obtain ⟨⟨hs_lo, hs_hi⟩, ⟨hc_lo, hc_hi⟩, ⟨he_lo, _⟩⟩ := sin_cos_exp_at_one_bounds
  have htabs : |t - 1| ≤ 5 / 10000 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hds := abs_sub_le_iff.mp ((Real.abs_sin_sub_sin_le t 1).trans htabs)
  have hdc := abs_sub_le_iff.mp ((Real.abs_cos_sub_cos_le t 1).trans htabs)
  have hex_lo : (1.2214027 : ℝ) < Real.exp (t / 5) :=
    lt_of_lt_of_le he_lo (Real.exp_le_exp.mpr (by linarith [ht.1]))
  have hex_step : Real.exp (1 / 10000 : ℝ) < 1.0002 := by
    have hb := (exp_bounds_six_eval (t := (1 / 10000 : ℝ)) (by norm_num) (by norm_num)).2
    norm_num at hb; linarith
  have hex_hi : Real.exp (t / 5) < 1.2217 := by
    have h1 := Real.exp_le_exp.mpr (by linarith [ht.2] : t / 5 ≤ 1 / 5 + 1 / 10000)
    rw [Real.exp_add] at h1; nlinarith [Real.exp_pos (1 / 5), Real.exp_pos (1 / 10000)]
  have htr_lo : (-0.975 : ℝ) < -74 / 125 * Real.sin t + -22 / 25 * Real.cos t := by linarith
  have htr_hi : -74 / 125 * Real.sin t + -22 / 25 * Real.cos t < -0.972 := by linarith
  rw [iteratedDeriv_three_exampleOneFn]; exact ⟨by nlinarith, by nlinarith⟩

private theorem d2_at_ab_bounds :
    iteratedDeriv 2 exampleOneFn (3157781 / 1000000 - 1 / 100000) < -0.722894 ∧
      (-0.722889 : ℝ) < iteratedDeriv 2 exampleOneFn (3157781 / 1000000 + 1 / 100000) := by
  let a : ℝ := 3157781 / 1000000 - 1 / 100000; let b : ℝ := 3157781 / 1000000 + 1 / 100000
  have hpi_lo := Real.pi_gt_d6; have hpi_hi := Real.pi_lt_d6
  have hsin_a : Real.sin a = -Real.sin (a - Real.pi) := by rw [Real.sin_sub_pi, neg_neg]
  have hcos_a : Real.cos a = -Real.cos (a - Real.pi) := by rw [Real.cos_sub_pi, neg_neg]
  have hsin_b : Real.sin b = -Real.sin (b - Real.pi) := by rw [Real.sin_sub_pi, neg_neg]
  have hcos_b : Real.cos b = -Real.cos (b - Real.pi) := by rw [Real.cos_sub_pi, neg_neg]
  have ha_sc := sin_cos_bounds_of_interval (a - Real.pi) 0.016178 0.016179
    (by norm_num) (by norm_num [a]; linarith) (by norm_num [a]; linarith) (by norm_num)
  have hb_sc := sin_cos_bounds_of_interval (b - Real.pi) 0.016198 0.016199
    (by norm_num) (by norm_num [b]; linarith) (by norm_num [b]; linarith) (by norm_num)
  have hea' : (1.880523 : ℝ) < Real.exp (a / 5) := by
    have hea := (exp_bounds_eight_eval (t := (315777 / 500000 : ℝ)) (by norm_num) (by norm_num)).1
    norm_num at hea; exact (by linarith : (1.880523 : ℝ) < Real.exp (315777 / 500000)).trans_le
      (Real.exp_le_exp.mpr (by norm_num [a]))
  have heb' : Real.exp (b / 5) < 1.880543 := by
    have heb := (exp_bounds_eight_eval (t := (15789 / 25000 : ℝ)) (by norm_num) (by norm_num)).2
    have hle : b / 5 ≤ 15789 / 25000 := by norm_num [b]
    norm_num at heb; exact (Real.exp_le_exp.mpr hle).trans_lt (by linarith)
  refine ⟨?_, ?_⟩
  · change iteratedDeriv 2 exampleOneFn a < -0.722894
    rw [iteratedDeriv_two_exampleOneFn, hsin_a, hcos_a]
    have h1 := mul_lt_mul_of_pos_left (by linarith :
      -24 / 25 * -Real.sin (a - Real.pi) + 2 / 5 * -Real.cos (a - Real.pi) < -0.3844164)
      (Real.exp_pos (a / 5))
    linarith [h1, mul_lt_mul_of_neg_right hea' (by norm_num : (-0.3844164 : ℝ) < 0)]
  · change (-0.722889 : ℝ) < iteratedDeriv 2 exampleOneFn b
    rw [iteratedDeriv_two_exampleOneFn, hsin_b, hcos_b]
    have h1 := mul_lt_mul_of_pos_left (by linarith :
      (-0.3843983 : ℝ) < -24 / 25 * -Real.sin (b - Real.pi) + 2 / 5 * -Real.cos (b - Real.pi))
      (Real.exp_pos (b / 5))
    linarith [h1, mul_lt_mul_of_neg_right heb' (by norm_num : (-0.3843983 : ℝ) < 0)]

private theorem exampleOne_initial_branch_approx {ξ₁ ξ₂ : ℝ → ℝ}
    (h1_strict : IsStrictLagrangeFunctionOn exampleOneFn exampleOneBase ξ₁ (Ioc 1 4))
    (hξ₂_mem : ξ₂ (1 + 5 / 10000) ∈ Ioo (3 * Real.pi / 4) (5 * Real.pi / 4))
    (hξ₂_eq : iteratedDeriv 2 exampleOneFn (ξ₂ (1 + 5 / 10000)) =
      exampleOneQuot (1 + 5 / 10000)) :
    |ξ₁ (1 + 5 / 10000) - 1000167 / 1000000| < 1 / 100000 ∧
      |ξ₂ (1 + 5 / 10000) - 3157781 / 1000000| < 1 / 100000 := by
  let x_z : ℝ := 1 + 5 / 10000
  have hstrict₁ := (isStrictLagrangeFunctionOn_iff ..).mp h1_strict x_z
    ⟨by norm_num [x_z], by norm_num [x_z]⟩
  have hgt1 : 1 < ξ₁ x_z := by rw [← exampleOneBase_apply]; exact hstrict₁.1
  have hact₁ : actualRemainder exampleOneFn exampleOneBase x_z =
      lagrangeApproxRemainder exampleOneFn exampleOneBase ξ₁ x_z := hstrict₁.2.2
  have hx1_ne : x_z - 1 ≠ 0 := by norm_num [x_z]
  have hq_xz : iteratedDeriv 2 exampleOneFn (ξ₁ x_z) = exampleOneQuot x_z := by
    rw [exampleOneQuot_apply_ne (by norm_num [x_z]), hact₁, lagrangeApproxRemainder_apply,
      exampleOneBase_apply]
    field_simp [hx1_ne]
  obtain ⟨c, hc, hrem3⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (x₀ := (1 : ℝ))
    (x := x_z) (n := 2) (by norm_num [x_z]) (contDiff_exampleOneFn.contDiffOn.of_le (by norm_num))
  rw [uIoo_of_lt (by norm_num [x_z] : (1 : ℝ) < x_z)] at hc
  rw [taylorWithinEval_two_exampleOneFn (uniqueDiffOn_uIcc (by norm_num [x_z]))
    left_mem_uIcc] at hrem3
  have hq_taylor : exampleOneQuot x_z =
      iteratedDeriv 2 exampleOneFn 1 + iteratedDeriv 3 exampleOneFn c * ((x_z - 1) / 3) := by
    rw [exampleOneQuot_apply_ne (by norm_num [x_z]), actualRemainder_apply,
      firstOrderTaylor_apply, exampleOneBase_apply]
    have hrem3' : exampleOneFn x_z - (exampleOneFn 1 + deriv exampleOneFn 1 * (x_z - 1)) =
        iteratedDeriv 2 exampleOneFn 1 / 2 * (x_z - 1) ^ 2 +
          iteratedDeriv 3 exampleOneFn c / (Nat.factorial 3 : ℝ) * (x_z - 1) ^ 3 := by linarith
    rw [hrem3']; norm_num [Nat.factorial]; field_simp [hx1_ne]; ring
  obtain ⟨d, hd, hslope_d⟩ := exists_hasDerivAt_eq_slope (iteratedDeriv 2 exampleOneFn)
    (iteratedDeriv 3 exampleOneFn) hgt1
    contDiff_iteratedDeriv_two_exampleOneFn.continuous.continuousOn fun t _ ↦ by
      rw [show iteratedDeriv 3 exampleOneFn t = deriv (iteratedDeriv 2 exampleOneFn) t from by
        rw [iteratedDeriv_succ]]
      exact ((contDiff_iteratedDeriv_two_exampleOneFn.differentiable (by norm_num)) t).hasDerivAt
  have hc_band := hd3_band_near_one ⟨hc.1.le, hc.2.le⟩
  have hd_band := hd3_band_near_one ⟨hd.1.le, (hd.2.trans hstrict₁.2.1).le⟩
  have hprod_eq : iteratedDeriv 3 exampleOneFn d * (ξ₁ x_z - 1) =
      iteratedDeriv 3 exampleOneFn c * ((x_z - 1) / 3) := by
    have hne : ξ₁ x_z - 1 ≠ 0 := by linarith [hgt1]
    have hsl : iteratedDeriv 3 exampleOneFn d * (ξ₁ x_z - 1) =
        iteratedDeriv 2 exampleOneFn (ξ₁ x_z) - iteratedDeriv 2 exampleOneFn 1 := by
      rw [hslope_d]; exact div_mul_cancel₀ _ hne
    rw [hsl, hq_xz, hq_taylor]; ring
  have hx3 : (x_z - 1) / 3 = 1 / 6000 := by norm_num [x_z]
  have hξ₁_lo : (1000167 / 1000000 - 1 / 100000 : ℝ) < ξ₁ x_z := by
    have h1 := mul_lt_mul_of_pos_right hd_band.1 (by linarith [hgt1] : 0 < ξ₁ x_z - 1)
    have h2 := mul_lt_mul_of_pos_right hc_band.2 (by norm_num [x_z] : 0 < (x_z - 1) / 3)
    rw [hx3] at hprod_eq h2; linarith
  have hξ₁_hi : ξ₁ x_z < 1000167 / 1000000 + 1 / 100000 := by
    have h1 := mul_lt_mul_of_pos_right hd_band.2 (by linarith [hgt1] : 0 < ξ₁ x_z - 1)
    have h2 := mul_lt_mul_of_pos_right hc_band.1 (by norm_num [x_z] : 0 < (x_z - 1) / 3)
    rw [hx3] at hprod_eq h2; linarith
  have hq_band : (-0.722894 : ℝ) < exampleOneQuot x_z ∧ exampleOneQuot x_z < -0.722889 := by
    have hy2 := exampleOne_at_one_bounds.2.2.1
    have hxc : (-0.000199 : ℝ) < iteratedDeriv 3 exampleOneFn c * ((x_z - 1) / 3) := by
      nlinarith [hc_band.1, hx3]
    have hxc2 : iteratedDeriv 3 exampleOneFn c * ((x_z - 1) / 3) < -0.000197 := by
      nlinarith [hc_band.2, hx3]
    exact ⟨by linarith [hy2.1], by linarith [hy2.2]⟩
  let a : ℝ := 3157781 / 1000000 - 1 / 100000; let b : ℝ := 3157781 / 1000000 + 1 / 100000
  obtain ⟨ha_lt, hb_gt⟩ := d2_at_ab_bounds
  obtain ⟨η, hη_mem, hη_eq⟩ := intermediate_value_Icc (by norm_num [a, b] : a ≤ b)
    contDiff_iteratedDeriv_two_exampleOneFn.continuous.continuousOn
    ⟨hq_band.1.le.trans' ha_lt.le, hq_band.2.le.trans hb_gt.le⟩
  have hη_a : a < η := lt_of_le_of_ne hη_mem.1 fun h ↦ by
    have h1 := hη_eq; rw [← h] at h1; exact (ha_lt.trans hq_band.1).ne h1
  have hη_b : η < b := lt_of_le_of_ne hη_mem.2 fun h ↦ by
    have h1 := hη_eq; rw [h] at h1; exact (hq_band.2.trans hb_gt).ne h1.symm
  have hη_lo : (3157781 / 1000000 - 1 / 100000 : ℝ) < η := hη_a
  have hη_hi : η < 3157781 / 1000000 + 1 / 100000 := hη_b
  have hη_mid : η ∈ Icc (3 * Real.pi / 4) (5 * Real.pi / 4) :=
    ⟨by linarith [hη_lo, Real.pi_lt_d2], by linarith [hη_hi, Real.pi_gt_three]⟩
  have hξ₂_eq_η : ξ₂ x_z = η :=
    strictMonoOn_d2_mid.injOn ⟨hξ₂_mem.1.le, hξ₂_mem.2.le⟩ hη_mid (hξ₂_eq.trans hη_eq.symm)
  rw [hξ₂_eq_η]
  exact ⟨abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩,
    abs_sub_lt_iff.mpr ⟨by linarith [hη_hi], by linarith [hη_lo]⟩⟩

/-- Global branch existence for Section 4.1 (`y₁(x) = exp(x / 5) sin x` on `[1, 10]`). -/
theorem exampleOne_exists_global_lagrange_branches :
    ∃ ξ₁ ξ₂ : ℝ → ℝ,
      ContinuousOn ξ₁ (Icc 1 10) ∧ ContDiffOn ℝ ⊤ ξ₁ (Ioc 1 10) ∧
      ContinuousOn ξ₂ (Icc 1 10) ∧ ContDiffOn ℝ ⊤ ξ₂ (Ioc 1 10) ∧
      LagrangeODEOn exampleOneFn exampleOneBase ξ₁ (Ioo 1 10) ∧
      LagrangeODEOn exampleOneFn exampleOneBase ξ₂ (Ioo 1 10) ∧
      IsLagrangeFunctionOn exampleOneFn exampleOneBase ξ₁ (Icc 1 10) ∧
      IsLagrangeFunctionOn exampleOneFn exampleOneBase ξ₂ (Icc 1 10) ∧
      IsStrictLagrangeFunctionOn exampleOneFn exampleOneBase ξ₁ (Ioc 1 4) ∧
      (∀ x ∈ Icc (6 : ℝ) 10, ξ₁ x < 1) ∧
      IsStrictLagrangeFunctionOn exampleOneFn exampleOneBase ξ₂ (Ioc 4 10) ∧
      (∀ x ∈ Icc (1 : ℝ) (5 / 2), x < ξ₂ x) ∧
      |ξ₁ (1 + 5 / 10000) - 1000167 / 1000000| < 1 / 100000 ∧
      |ξ₂ (1 + 5 / 10000) - 3157781 / 1000000| < 1 / 100000 := by
  have hpi_pos := Real.pi_pos; have hmono2 := strictMonoOn_d2_mid
  have hanti1 : StrictAntiOn (iteratedDeriv 2 exampleOneFn) (Icc 0 (Real.pi / 2)) :=
    strictAntiOn_d2_small.mono fun _ ht ↦ ⟨ht.1, ht.2.trans (by linarith [Real.pi_lt_d2])⟩
  have hd2_0 : 0 < iteratedDeriv 2 exampleOneFn 0 := by
    rw [iteratedDeriv_two_exampleOneFn]; norm_num
  have hd2_pi2 : iteratedDeriv 2 exampleOneFn (Real.pi / 2) < -13 / 10 := by
    rw [iteratedDeriv_two_exampleOneFn, Real.sin_pi_div_two, Real.cos_pi_div_two]
    have h1 : (1.36 : ℝ) < Real.exp (Real.pi / 2 / 5) := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.314) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs
      norm_num [Nat.factorial] at hs
      exact lt_of_lt_of_le (by norm_num)
        (hs.trans (Real.exp_le_exp.mpr (by linarith [Real.pi_gt_d2])))
    nlinarith
  have hd2_34 : iteratedDeriv 2 exampleOneFn (3 * Real.pi / 4) < -13 / 10 := by
    rw [iteratedDeriv_two_exampleOneFn, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
      Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hsqrt2 : (7 / 5 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have he34 : (29 / 20 : ℝ) ≤ Real.exp ((Real.pi - Real.pi / 4) / 5) :=
      (by norm_num : (29 / 20 : ℝ) ≤ 9 / 20 + 1).trans
        ((Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr (by linarith [Real.pi_gt_three])))
    have hmul := mul_lt_mul_of_pos_left (by linarith :
      -24 / 25 * (√2 / 2) + 2 / 5 * -(√2 / 2) < -119 / 125)
      (Real.exp_pos ((Real.pi - Real.pi / 4) / 5))
    nlinarith
  have hd2_54 : 0 < iteratedDeriv 2 exampleOneFn (5 * Real.pi / 4) := by
    rw [iteratedDeriv_two_exampleOneFn, show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring,
      Real.sin_add_pi, Real.cos_add_pi, Real.sin_pi_div_four, Real.cos_pi_div_four]
    exact mul_pos (Real.exp_pos _) (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)])
  have h_ex1 : ∀ x ∈ Icc (1 : ℝ) 10, ∃ t ∈ Ioo 0 (Real.pi / 2),
      iteratedDeriv 2 exampleOneFn t = exampleOneQuot x := fun x hx ↦ by
    have hq_lo := exampleOneQuot_gt_bounds.1 x hx; have hq_hi := exampleOneQuot_lt_bounds.1 x hx
    obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc' (by linarith : 0 ≤ Real.pi / 2)
      contDiff_iteratedDeriv_two_exampleOneFn.continuous.continuousOn ⟨by linarith, by linarith⟩
    exact ⟨t, ⟨lt_of_le_of_ne ht.1 (fun h ↦ by subst h; linarith),
      lt_of_le_of_ne ht.2 (fun h ↦ by subst h; linarith)⟩, hteq⟩
  have h_ex2 : ∀ x ∈ Icc (1 : ℝ) 10, ∃ t ∈ Ioo (3 * Real.pi / 4) (5 * Real.pi / 4),
      iteratedDeriv 2 exampleOneFn t = exampleOneQuot x := fun x hx ↦ by
    have hq_lo := exampleOneQuot_gt_bounds.1 x hx; have hq_hi := exampleOneQuot_lt_bounds.1 x hx
    obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc (by linarith : 3 * Real.pi / 4 ≤ 5 * Real.pi / 4)
      contDiff_iteratedDeriv_two_exampleOneFn.continuous.continuousOn ⟨by linarith, by linarith⟩
    exact ⟨t, ⟨lt_of_le_of_ne ht.1 (fun h ↦ by rw [← h] at hteq; linarith),
      lt_of_le_of_ne ht.2 (fun h ↦ by rw [h] at hteq; linarith)⟩, hteq⟩
  classical
  let ξ₁ : ℝ → ℝ := fun x ↦ if hx : x ∈ Icc (1 : ℝ) 10 then (h_ex1 x hx).choose else 1
  let ξ₂ : ℝ → ℝ := fun x ↦ if hx : x ∈ Icc (1 : ℝ) 10 then (h_ex2 x hx).choose else 3
  have hξ₁_spec : ∀ x ∈ Icc (1 : ℝ) 10, ξ₁ x ∈ Ioo 0 (Real.pi / 2) ∧
      iteratedDeriv 2 exampleOneFn (ξ₁ x) = exampleOneQuot x :=
    fun x hx ↦ by dsimp only [ξ₁]; split_ifs; exact (h_ex1 x hx).choose_spec
  have hξ₂_spec : ∀ x ∈ Icc (1 : ℝ) 10, ξ₂ x ∈ Ioo (3 * Real.pi / 4) (5 * Real.pi / 4) ∧
      iteratedDeriv 2 exampleOneFn (ξ₂ x) = exampleOneQuot x :=
    fun x hx ↦ by dsimp only [ξ₂]; split_ifs; exact (h_ex2 x hx).choose_spec
  have hξ₁_cont := continuousOn_branch_of_strictMono (fun _ ha _ hb h ↦ neg_lt_neg (hanti1 ha hb h))
    continuousOn_exampleOneQuot.neg (fun x hx ↦ (hξ₁_spec x hx).1)
    (fun x hx ↦ by simp [(hξ₁_spec x hx).2])
  have hξ₂_cont := continuousOn_branch_of_strictMono hmono2 continuousOn_exampleOneQuot
    (fun x hx ↦ (hξ₂_spec x hx).1) (fun x hx ↦ (hξ₂_spec x hx).2)
  have h1_res := branch_ode_and_lagrange (fun x hx ↦ (hξ₁_spec x hx).1)
    (fun x hx ↦ (hξ₁_spec x hx).2) hξ₁_cont (fun t ht ↦ (iteratedDeriv_three_exampleOneFn_neg
      ⟨ht.1.le, ht.2.le.trans (by linarith [Real.pi_lt_d2])⟩).ne)
  have h2_res := branch_ode_and_lagrange (fun x hx ↦ (hξ₂_spec x hx).1)
    (fun x hx ↦ (hξ₂_spec x hx).2) hξ₂_cont
    (fun t ht ↦ (iteratedDeriv_three_exampleOneFn_pos ⟨ht.1.le, ht.2.le⟩).ne')
  have h1_mem : (1 : ℝ) ∈ Icc 0 (Real.pi / 2) := ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
  have h1_strict : IsStrictLagrangeFunctionOn exampleOneFn exampleOneBase ξ₁ (Ioc 1 4) := by
    rw [isStrictLagrangeFunctionOn_iff]
    intro x hx
    have hx_icc : x ∈ Icc (1 : ℝ) 10 := ⟨hx.1.le, by linarith [hx.2]⟩
    have hxm := (hξ₁_spec x hx_icc).1
    have hgt1 : 1 < ξ₁ x := (hanti1.lt_iff_gt ⟨hxm.1.le, hxm.2.le⟩ h1_mem).mp
      (by rw [(hξ₁_spec x hx_icc).2]; exact exampleOneQuot_lt_bounds.2 x hx)
    have hltx : ξ₁ x < x := by
      by_cases hpi2 : Real.pi / 2 ≤ x; · exact hxm.2.trans_le hpi2
      · obtain ⟨η, hη, hq_eq⟩ := exists_lagrange_quot_eq hx.1
        rw [hanti1.injOn ⟨hxm.1.le, hxm.2.le⟩ ⟨by linarith [hη.1], (hη.2.trans
          (lt_of_not_ge hpi2)).le⟩ ((hξ₁_spec x hx_icc).2.trans hq_eq)]; exact hη.2
    exact ⟨by rw [exampleOneBase_apply]; exact hgt1, hltx,
      (isLagrangeFunctionOn_iff ..).mp h1_res.2.2 x hx_icc⟩
  have h1_escape : ∀ x ∈ Icc (6 : ℝ) 10, ξ₁ x < 1 := fun x hx ↦ by
    have hx_icc : x ∈ Icc (1 : ℝ) 10 := ⟨by linarith [hx.1], hx.2⟩
    exact (hanti1.lt_iff_gt h1_mem ⟨(hξ₁_spec x hx_icc).1.1.le, (hξ₁_spec x hx_icc).1.2.le⟩).mp
      (by rw [(hξ₁_spec x hx_icc).2]; exact exampleOneQuot_gt_bounds.2 x hx)
  have h2_strict : IsStrictLagrangeFunctionOn exampleOneFn exampleOneBase ξ₂ (Ioc 4 10) := by
    rw [isStrictLagrangeFunctionOn_iff]
    intro x hx
    have hx_icc : x ∈ Icc (1 : ℝ) 10 := ⟨by linarith [hx.1], hx.2⟩
    have hxm := (hξ₂_spec x hx_icc).1
    exact ⟨by rw [exampleOneBase_apply]; linarith [hxm.1, Real.pi_gt_three],
      by linarith [hxm.2, Real.pi_lt_d2, hx.1],
      (isLagrangeFunctionOn_iff ..).mp h2_res.2.2 x hx_icc⟩
  have h2_escape : ∀ x ∈ Icc (1 : ℝ) (5 / 2), x < ξ₂ x := fun x hx ↦ by
    have hx_icc : x ∈ Icc (1 : ℝ) 10 := ⟨hx.1, by linarith [hx.2]⟩
    have hxm := (hξ₂_spec x hx_icc).1
    by_cases h34 : x ≤ 3 * Real.pi / 4; · exact h34.trans_lt hxm.1
    · have hx_mem : x ∈ Icc (3 * Real.pi / 4) (5 * Real.pi / 4) :=
        ⟨(lt_of_not_ge h34).le, by linarith [hx.2, Real.pi_gt_three]⟩
      have h52_mem : (5 / 2 : ℝ) ∈ Icc (3 * Real.pi / 4) (5 * Real.pi / 4) :=
        ⟨by linarith [Real.pi_lt_d2], by linarith [Real.pi_gt_three]⟩
      have hle : iteratedDeriv 2 exampleOneFn x ≤ iteratedDeriv 2 exampleOneFn (5 / 2) := by
        rcases eq_or_lt_of_le hx.2 with rfl | hlt; · exact le_rfl
        · exact (hmono2 hx_mem h52_mem hlt).le
      have h52_lt : iteratedDeriv 2 exampleOneFn (5 / 2) < -13 / 10 := by
        rw [iteratedDeriv_two_exampleOneFn, show (5 / 2 / 5 : ℝ) = 1 / 2 by norm_num]
        have h1 := mul_lt_mul_of_pos_left (by
          linarith [trig_sample_bounds.2.2.1.1, trig_sample_bounds.2.2.1.2] :
          -24 / 25 * Real.sin (5 / 2) + 2 / 5 * Real.cos (5 / 2) < -0.88) (Real.exp_pos (1 / 2))
        have he05 := exp_sample_bounds.2.2.2.2.2.2.2.2.2.2.2.2.1; nlinarith
      exact (hmono2.lt_iff_lt hx_mem ⟨hxm.1.le, hxm.2.le⟩).mp (by
        rw [(hξ₂_spec x hx_icc).2]
        exact (hle.trans_lt h52_lt).trans (exampleOneQuot_gt_bounds.1 x hx_icc))
  have hxz_icc : (1 + 5 / 10000 : ℝ) ∈ Icc (1 : ℝ) 10 := ⟨by norm_num, by norm_num⟩
  have h_approx := exampleOne_initial_branch_approx h1_strict (hξ₂_spec _ hxz_icc).1
    (hξ₂_spec _ hxz_icc).2
  exact ⟨ξ₁, ξ₂, hξ₁_cont, h1_res.1, hξ₂_cont, h2_res.1, h1_res.2.1, h2_res.2.1,
    h1_res.2.2, h2_res.2.2, h1_strict, h1_escape, h2_strict, h2_escape, h_approx.1, h_approx.2⟩

/-- Existence of a piecewise strict Lagrange function `ξ` for `exampleOneFn` on `(1, 10]`. -/
theorem exampleOne_exists_piecewise_strictLagrange :
    ∃ ξ : ℝ → ℝ, IsStrictLagrangeFunctionOn exampleOneFn exampleOneBase ξ (Ioc 1 10) := by
  obtain ⟨ξ₁, ξ₂, _, _, _, _, _, _, _, _, h1_strict, _, h2_strict, _⟩ :=
    exampleOne_exists_global_lagrange_branches
  exact ⟨_, exampleOne_piecewise_strictLagrange h1_strict h2_strict⟩

/-- Quantitative Section 4.1 verification at `x_z = 1.0005`: two distinct roots near
`1.000167` and `3.157781`. -/
theorem exampleOne_initial_roots_approx :
    let x_z : ℝ := 1 + 5 / 10000
    ∃ ξ₁ ∈ Ioo (1 : ℝ) x_z, ∃ ξ₂ ∈ Ioo (2 : ℝ) 4, ξ₁ ≠ ξ₂ ∧
      actualRemainder exampleOneFn exampleOneBase x_z =
        lagrangeRemainder exampleOneFn exampleOneBase ξ₁ x_z ∧
      actualRemainder exampleOneFn exampleOneBase x_z =
        lagrangeRemainder exampleOneFn exampleOneBase ξ₂ x_z ∧
      |ξ₁ - 1000167 / 1000000| < 1 / 100000 ∧ |ξ₂ - 3157781 / 1000000| < 1 / 100000 := by
  intro x_z
  obtain ⟨ξ₁_fn, ξ₂_fn, _, _, _, _, _, _, _, h2_lag, h1_strict, _, _, _, h1_approx, h2_approx⟩ :=
    exampleOne_exists_global_lagrange_branches
  have hstrict₁ := (isStrictLagrangeFunctionOn_iff ..).mp h1_strict x_z
    ⟨by norm_num [x_z], by norm_num [x_z]⟩
  have hlag₂ := (isLagrangeFunctionOn_iff ..).mp h2_lag x_z
    ⟨by norm_num [x_z], by norm_num [x_z]⟩
  have h1_gt : 1 < ξ₁_fn x_z := by rw [← exampleOneBase_apply]; exact hstrict₁.1
  have h1_lt : ξ₁_fn x_z < 1 + 5 / 10000 := hstrict₁.2.1
  have h2_hi : ξ₂_fn x_z - 3157781 / 1000000 < 1 / 100000 := (abs_sub_lt_iff.mp h2_approx).1
  have h2_lo : 3157781 / 1000000 - ξ₂_fn x_z < 1 / 100000 := (abs_sub_lt_iff.mp h2_approx).2
  have h2_gt : (2 : ℝ) < ξ₂_fn x_z :=
    (by norm_num : (2 : ℝ) < 3157781 / 1000000 - 1 / 100000).trans (sub_lt_comm.mp h2_lo)
  have h2_lt : ξ₂_fn x_z < 4 :=
    (sub_lt_iff_lt_add'.mp h2_hi).trans (by norm_num : (3157781 / 1000000 + 1 / 100000 : ℝ) < 4)
  have hne : ξ₁_fn x_z ≠ ξ₂_fn x_z :=
    ((h1_lt.trans (by norm_num : (1 + 5 / 10000 : ℝ) < 2)).trans h2_gt).ne
  refine ⟨ξ₁_fn x_z, ⟨h1_gt, hstrict₁.2.1⟩, ξ₂_fn x_z, ⟨h2_gt, h2_lt⟩,
    hne, ?_, ?_, h1_approx, h2_approx⟩
  · simpa only [lagrangeApproxRemainder_apply, lagrangeRemainder_apply] using hstrict₁.2.2
  · simpa only [lagrangeApproxRemainder_apply, lagrangeRemainder_apply] using hlag₂

/-- Multiplicity of initial-value roots for `exampleOneFn` at `x_z = 1.0005`. -/
theorem exampleOne_exists_two_initial_roots :
    let x_z : ℝ := 1 + 5 / 10000
    ∃ ξ₁ ∈ Ioo (1 : ℝ) x_z, ∃ ξ₂ ∈ Ioo (2 : ℝ) 4, ξ₁ ≠ ξ₂ ∧
      actualRemainder exampleOneFn exampleOneBase x_z =
        lagrangeRemainder exampleOneFn exampleOneBase ξ₁ x_z ∧
      actualRemainder exampleOneFn exampleOneBase x_z =
        lagrangeRemainder exampleOneFn exampleOneBase ξ₂ x_z := by
  obtain ⟨ξ₁, h1, ξ₂, h2, hne, ha1, ha2, _⟩ := exampleOne_initial_roots_approx
  exact ⟨ξ₁, h1, ξ₂, h2, hne, ha1, ha2⟩

end Papers.arxiv_2302_09216
