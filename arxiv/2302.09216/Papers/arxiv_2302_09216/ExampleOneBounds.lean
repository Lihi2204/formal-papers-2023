module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Enhancing the accuracy
   of the Taylor polynomial by determining the remainder term", arXiv:2302.09216 (v4),
   https://arxiv.org/abs/2302.09216v4. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09216.LagrangeFunction
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LeftRight

/-!
# Section 4.1 Analytical Foundations and Quotient Bounds

Analytical derivatives, initial-value remainder recovery, piecewise strict Lagrange gluing,
numerical bounds, and quotient upper bounds for the first benchmark function
`y₁(x) = exp(x / 5) sin x` on `[1, 10]` (`x₀ = 1`) of `arXiv:2302.09216v4` (Section 4.1,
`prentice_jsc_arxiv.tex:160-231`).

## Main declarations (`Papers.arxiv_2302_09216`)

* `exampleOneFn`, `exampleOneFn_def`, `exampleOneFn_apply`, `exampleOneBase`,
  `exampleOneBase_def`, `exampleOneBase_apply`, `contDiff_exampleOneFn`,
  `deriv_exampleOneFn`, `iteratedDeriv_two_exampleOneFn`, `iteratedDeriv_three_exampleOneFn`,
  `exampleOne_ivp_recovery`, `exampleOne_piecewise_strictLagrange`.
* Shared Section 4.1 analytical bounds and remainder quotient (`exampleOneQuot`,
  `exampleOneQuot_def`, `exampleOneQuot_apply`, `exampleOneQuot_lt_bounds`,
  `exampleOne_at_one_bounds`, `exp_sample_bounds`, `trig_sample_bounds`,
  `neg_exp_le_exampleOneFn`).
-/

public section

namespace Papers.arxiv_2302_09216

open Set Filter
open scoped Topology Nat

/-- The first benchmark function `y₁(x) = exp(x / 5) sin x`. -/
noncomputable def exampleOneFn (x : ℝ) : ℝ := Real.exp (x / 5) * Real.sin x

/-- Definitional expansion of `exampleOneFn`. -/
theorem exampleOneFn_def : exampleOneFn = fun x ↦ Real.exp (x / 5) * Real.sin x := by rfl

/-- Evaluation formula for `exampleOneFn`. -/
@[simp] theorem exampleOneFn_apply (x : ℝ) :
    exampleOneFn x = Real.exp (x / 5) * Real.sin x := by rfl

/-- Expansion base point `x₀ = 1` for the first benchmark function. -/
def exampleOneBase : ℝ := 1

/-- Definitional expansion of `exampleOneBase`. -/
theorem exampleOneBase_def : exampleOneBase = 1 := by rfl

/-- Evaluation formula for `exampleOneBase`. -/
@[simp] theorem exampleOneBase_apply : exampleOneBase = 1 := by rfl

/-- Smoothness (`C^∞`) of `exampleOneFn` on `ℝ`. -/
theorem contDiff_exampleOneFn : ContDiff ℝ ⊤ exampleOneFn := by rw [exampleOneFn_def]; fun_prop

private theorem hasDerivAt_exp_div_five (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (t / 5)) (Real.exp (x / 5) * (1 / 5)) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ t / 5) (1 / 5) x := by
    simpa using (hasDerivAt_id x).div_const 5
  exact (Real.hasDerivAt_exp (x / 5)).comp x hd

/-- First derivative `y₁'(x) = exp(x / 5) ((1 / 5) sin x + cos x)`. -/
theorem deriv_exampleOneFn (x : ℝ) :
    deriv exampleOneFn x = Real.exp (x / 5) * (Real.sin x / 5 + Real.cos x) := by
  have hd : HasDerivAt exampleOneFn (Real.exp (x / 5) * (Real.sin x / 5 + Real.cos x)) x := by
    rw [exampleOneFn_def]
    convert (hasDerivAt_exp_div_five x).mul (Real.hasDerivAt_sin x) using 1
    ring
  exact hd.deriv

/-- Second derivative `y₁''(x) = exp(x / 5) ((-24 / 25) sin x + (2 / 5) cos x)`. -/
theorem iteratedDeriv_two_exampleOneFn (x : ℝ) :
    iteratedDeriv 2 exampleOneFn x =
      Real.exp (x / 5) * (-24 / 25 * Real.sin x + 2 / 5 * Real.cos x) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext deriv_exampleOneFn]
  have hd : HasDerivAt (fun t ↦ Real.exp (t / 5) * (Real.sin t / 5 + Real.cos t))
      (Real.exp (x / 5) * (-24 / 25 * Real.sin x + 2 / 5 * Real.cos x)) x := by
    have htrig : HasDerivAt (fun t ↦ Real.sin t / 5 + Real.cos t)
        (Real.cos x / 5 + (-Real.sin x)) x :=
      ((Real.hasDerivAt_sin x).div_const 5).add (Real.hasDerivAt_cos x)
    convert (hasDerivAt_exp_div_five x).mul htrig using 1
    ring
  exact hd.deriv

/-- Third derivative `y₁'''(x) = exp(x / 5) ((-74 / 125) sin x + (-22 / 25) cos x)`. -/
theorem iteratedDeriv_three_exampleOneFn (x : ℝ) :
    iteratedDeriv 3 exampleOneFn x =
      Real.exp (x / 5) * (-74 / 125 * Real.sin x + -22 / 25 * Real.cos x) := by
  rw [iteratedDeriv_succ, funext iteratedDeriv_two_exampleOneFn]
  have hd : HasDerivAt
      (fun t ↦ Real.exp (t / 5) * (-24 / 25 * Real.sin t + 2 / 5 * Real.cos t))
      (Real.exp (x / 5) * (-74 / 125 * Real.sin x + -22 / 25 * Real.cos x)) x := by
    have htrig : HasDerivAt (fun t ↦ -24 / 25 * Real.sin t + 2 / 5 * Real.cos t)
        (-24 / 25 * Real.cos x + 2 / 5 * (-Real.sin x)) x :=
      ((Real.hasDerivAt_sin x).const_mul (-24 / 25)).add
        ((Real.hasDerivAt_cos x).const_mul (2 / 5))
    convert (hasDerivAt_exp_div_five x).mul htrig using 1
    ring
  exact hd.deriv

/-- Smoothness (`C^∞`) of `iteratedDeriv 2 exampleOneFn` on `ℝ`. -/
theorem contDiff_iteratedDeriv_two_exampleOneFn :
    ContDiff ℝ ⊤ (iteratedDeriv 2 exampleOneFn) := by
  rw [funext iteratedDeriv_two_exampleOneFn]; fun_prop

/-- Initial-value remainder recovery on `[1, 10]` for `exampleOneFn`. -/
theorem exampleOne_ivp_recovery {ξ : ℝ → ℝ} {x_z : ℝ} (hxz : x_z ∈ Icc (1 : ℝ) 10)
    (hξ_cont : ContinuousOn ξ (Icc 1 10))
    (hξ_diff : ∀ x ∈ Ioo (1 : ℝ) 10, DifferentiableAt ℝ ξ x)
    (hy₃_ne : ∀ x ∈ Ioo (1 : ℝ) 10, iteratedDeriv 3 exampleOneFn (ξ x) ≠ 0)
    (hode : LagrangeODEOn exampleOneFn exampleOneBase ξ (Ioo 1 10))
    (hinit : actualRemainder exampleOneFn exampleOneBase x_z =
      lagrangeApproxRemainder exampleOneFn exampleOneBase ξ x_z) :
    IsLagrangeFunctionOn exampleOneFn exampleOneBase ξ (Icc 1 10) := by
  have hint : interior (Icc (1 : ℝ) 10) = Ioo 1 10 := interior_Icc
  exact isLagrangeFunctionOn_of_lagrangeODEOn (convex_Icc 1 10) hxz
    contDiff_exampleOneFn.continuous.continuousOn
    contDiff_iteratedDeriv_two_exampleOneFn.continuous.continuousOn hξ_cont
    (fun x _ ↦ (contDiff_exampleOneFn.differentiable (by norm_num)) x)
    (fun x _ ↦ (contDiff_iteratedDeriv_two_exampleOneFn.differentiable (by norm_num)) (ξ x))
    (fun x hx ↦ hξ_diff x (hint ▸ hx)) (fun x hx ↦ hy₃_ne x (hint ▸ hx))
    (fun x hx ↦ by rw [hint] at hx; simp only [exampleOneBase_apply]; linarith [hx.1])
    (by rwa [hint]) hinit

/-- Piecewise selection on `(1, 4] ∪ (4, 10] = (1, 10]` for `exampleOneFn`. -/
theorem exampleOne_piecewise_strictLagrange {ξ₁ ξ₂ : ℝ → ℝ}
    (h₁ : IsStrictLagrangeFunctionOn exampleOneFn exampleOneBase ξ₁ (Ioc 1 4))
    (h₂ : IsStrictLagrangeFunctionOn exampleOneFn exampleOneBase ξ₂ (Ioc 4 10)) :
    IsStrictLagrangeFunctionOn exampleOneFn exampleOneBase
      (fun x ↦ if x ≤ 4 then ξ₁ x else ξ₂ x) (Ioc 1 10) := by
  rw [isStrictLagrangeFunctionOn_iff] at h₁ h₂ ⊢
  intro x hx
  by_cases hle : x ≤ 4
  · simp only [hle, ↓reduceIte, lagrangeApproxRemainder_apply]
    have h := h₁ x ⟨hx.1, hle⟩
    simp only [lagrangeApproxRemainder_apply] at h
    exact h
  · simp only [hle, ↓reduceIte, lagrangeApproxRemainder_apply]
    have h := h₂ x ⟨lt_of_not_ge hle, hx.2⟩
    simp only [lagrangeApproxRemainder_apply] at h
    exact h

private theorem deriv_cos_eq : deriv Real.cos = -Real.sin :=
  funext fun t ↦ (Real.hasDerivAt_cos t).deriv

private theorem iteratedDeriv_sin_add_two (n : ℕ) (x : ℝ) :
    iteratedDeriv (n + 2) Real.sin x = -iteratedDeriv n Real.sin x := by
  rw [iteratedDeriv_succ', iteratedDeriv_succ', Real.deriv_sin, deriv_cos_eq, iteratedDeriv_neg]

private theorem iteratedDeriv_cos_add_two (n : ℕ) (x : ℝ) :
    iteratedDeriv (n + 2) Real.cos x = -iteratedDeriv n Real.cos x := by
  rw [iteratedDeriv_succ', deriv_cos_eq, iteratedDeriv_neg, iteratedDeriv_succ', Real.deriv_sin]

private theorem abs_iteratedDeriv_sin_cos_le :
    ∀ n : ℕ, ∀ x : ℝ, |iteratedDeriv n Real.sin x| ≤ 1 ∧ |iteratedDeriv n Real.cos x| ≤ 1
  | 0, x => by simp [Real.abs_sin_le_one x, Real.abs_cos_le_one x]
  | n + 1, x => by
    have ih := abs_iteratedDeriv_sin_cos_le n x
    refine ⟨by rw [iteratedDeriv_succ', Real.deriv_sin]; exact ih.2,
      by rw [iteratedDeriv_succ', deriv_cos_eq, iteratedDeriv_neg, abs_neg]; exact ih.1⟩

private theorem sin_cos_taylor_nine_at_one :
    |Real.sin 1 - (1 - 1 / 6 + 1 / 120 - 1 / 5040 + 1 / 362880)| ≤ 1 / 3628800 ∧
      |Real.cos 1 - (1 - 1 / 2 + 1 / 24 - 1 / 720 + 1 / 40320)| ≤ 1 / 3628800 := by
  have hu := uniqueDiffOn_uIcc (by norm_num : (0 : ℝ) ≠ 1)
  have h0 : (0 : ℝ) ∈ uIcc 0 1 := left_mem_uIcc
  have hts : taylorWithinEval Real.sin 9 (uIcc 0 1) 0 1 =
      1 - 1 / 6 + 1 / 120 - 1 / 5040 + 1 / 362880 := by
    have hw : ∀ k, iteratedDerivWithin k Real.sin (uIcc 0 1) 0 = iteratedDeriv k Real.sin 0 :=
      fun k ↦ iteratedDerivWithin_eq_iteratedDeriv hu Real.contDiff_sin.contDiffAt h0
    have hs1 : iteratedDeriv 1 Real.sin 0 = 1 := by simp [iteratedDeriv_one, Real.deriv_sin]
    rw [taylor_within_apply]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hw, iteratedDeriv_sin_add_two, iteratedDeriv_zero, Real.sin_zero, hs1, sub_zero, one_pow,
      smul_eq_mul]; norm_num [Nat.factorial]
  have htc : taylorWithinEval Real.cos 9 (uIcc 0 1) 0 1 =
      1 - 1 / 2 + 1 / 24 - 1 / 720 + 1 / 40320 := by
    have hw : ∀ k, iteratedDerivWithin k Real.cos (uIcc 0 1) 0 = iteratedDeriv k Real.cos 0 :=
      fun k ↦ iteratedDerivWithin_eq_iteratedDeriv hu Real.contDiff_cos.contDiffAt h0
    have hc1 : iteratedDeriv 1 Real.cos 0 = 0 := by simp [iteratedDeriv_one]
    rw [taylor_within_apply]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hw, iteratedDeriv_cos_add_two, iteratedDeriv_zero, Real.cos_zero, hc1, sub_zero, one_pow,
      smul_eq_mul]; norm_num [Nat.factorial]
  obtain ⟨cs, _, hrs⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (x₀ := (0 : ℝ)) (x := 1)
    (n := 9) (by norm_num) Real.contDiff_sin.contDiffOn
  obtain ⟨cc, _, hrc⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (x₀ := (0 : ℝ)) (x := 1)
    (n := 9) (by norm_num) Real.contDiff_cos.contDiffOn
  rw [hts] at hrs; rw [htc] at hrc
  have h10 : ((10 : ℕ)! : ℝ) = 3628800 := by norm_num [Nat.factorial]
  have hp : (0 : ℝ) < 3628800 := by norm_num
  refine ⟨?_, ?_⟩
  · rw [hrs, sub_zero, one_pow, mul_one, h10, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (abs_iteratedDeriv_sin_cos_le 10 cs).1 hp.le
  · rw [hrc, sub_zero, one_pow, mul_one, h10, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (abs_iteratedDeriv_sin_cos_le 10 cc).2 hp.le

/-- Tight interval bounds for `sin 1`, `cos 1`, and `exp (1 / 5)`. -/
theorem sin_cos_exp_at_one_bounds :
    ((0.8414706 : ℝ) < Real.sin 1 ∧ Real.sin 1 < 0.8414714) ∧
      ((0.5403019 : ℝ) < Real.cos 1 ∧ Real.cos 1 < 0.5403029) ∧
      ((1.2214027 : ℝ) < Real.exp (1 / 5) ∧ Real.exp (1 / 5) < 1.2214029) := by
  have ⟨hs, hc⟩ := sin_cos_taylor_nine_at_one; rw [abs_sub_le_iff] at hs hc
  have he_lo := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5) 7
  have he_hi :=
    Real.exp_bound' (x := (1 / 5 : ℝ)) (by norm_num) (by norm_num) (n := 7) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at he_lo he_hi
  norm_num [Nat.factorial] at he_lo he_hi
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Tight bounds on `exampleOneFn` and its first three derivatives at `x₀ = 1`. -/
theorem exampleOne_at_one_bounds :
    ((1.02777 : ℝ) < exampleOneFn 1 ∧ exampleOneFn 1 < 1.02778) ∧
      ((0.86547 : ℝ) < deriv exampleOneFn 1 ∧ deriv exampleOneFn 1 < 0.86549) ∧
      ((-0.722695 : ℝ) < iteratedDeriv 2 exampleOneFn 1 ∧
        iteratedDeriv 2 exampleOneFn 1 < -0.722692) ∧
      ((-1.18923 : ℝ) < iteratedDeriv 3 exampleOneFn 1 ∧
        iteratedDeriv 3 exampleOneFn 1 < -1.18916) := by
  obtain ⟨⟨hs_lo, hs_hi⟩, ⟨hc_lo, hc_hi⟩, ⟨he_lo, he_hi⟩⟩ := sin_cos_exp_at_one_bounds
  have h2_tr : (-0.591692 : ℝ) < -24 / 25 * Real.sin 1 + 2 / 5 * Real.cos 1 ∧
      -24 / 25 * Real.sin 1 + 2 / 5 * Real.cos 1 < -0.5916905 := ⟨by linarith, by linarith⟩
  have h3_tr : (-0.973620 : ℝ) < -74 / 125 * Real.sin 1 + -22 / 25 * Real.cos 1 ∧
      -74 / 125 * Real.sin 1 + -22 / 25 * Real.cos 1 < -0.973610 := ⟨by linarith, by linarith⟩
  rw [deriv_exampleOneFn, iteratedDeriv_two_exampleOneFn, iteratedDeriv_three_exampleOneFn]
  exact ⟨⟨by dsimp [exampleOneFn]; nlinarith, by dsimp [exampleOneFn]; nlinarith⟩,
    ⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith [h2_tr.1], by nlinarith [h2_tr.2]⟩,
    ⟨by nlinarith [h3_tr.1], by nlinarith [h3_tr.2]⟩⟩

/-- Sixth-degree Taylor bounds for `Real.exp` on `[0, 1]`. -/
theorem exp_bounds_six_eval {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120) ≤ Real.exp t ∧
      Real.exp t ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 +
        t ^ 6 * 7 / 4320 := by
  have hlo := Real.sum_le_exp_of_nonneg ht0 6
  have hhi := Real.exp_bound' ht0 ht1 (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hlo hhi
  norm_num [Nat.factorial] at hlo hhi; exact ⟨by linarith, by linarith⟩

/-- Exponential sample bounds used across the Section 4.1 branch analysis. -/
theorem exp_sample_bounds :
    Real.exp (3 / 10 : ℝ) < 1.35 ∧ Real.exp (2 / 5 : ℝ) < 1.495 ∧
      Real.exp (12 / 25 : ℝ) < 1.62 ∧ Real.exp (14 / 25 : ℝ) < 1.76 ∧
      Real.exp (3 / 5 : ℝ) < 1.83 ∧ Real.exp (Real.pi / 5) < 1.88 ∧
      Real.exp (11 / 20 : ℝ) < 1.74 ∧ Real.exp (22 / 25 : ℝ) < 2.42 ∧
      Real.exp (6 / 5 : ℝ) < 3.33 ∧ Real.exp 2 < 7.40 ∧
      (1.34 : ℝ) < Real.exp (3 / 10 : ℝ) ∧ (1.49 : ℝ) < Real.exp (2 / 5 : ℝ) ∧
      (1.64 : ℝ) < Real.exp (1 / 2 : ℝ) ∧ (1.82 : ℝ) < Real.exp (3 / 5 : ℝ) ∧
      (1.73 : ℝ) < Real.exp (11 / 20 : ℝ) := by
  have he_lt := Real.exp_one_lt_d9; have he15 := sin_cos_exp_at_one_bounds.2.2.2
  have hb03 := exp_bounds_six_eval (t := (3 / 10 : ℝ)) (by norm_num) (by norm_num)
  have hb04 := exp_bounds_six_eval (t := (2 / 5 : ℝ)) (by norm_num) (by norm_num)
  have hb048 := (exp_bounds_six_eval (t := (12 / 25 : ℝ)) (by norm_num) (by norm_num)).2
  have hb05 := (exp_bounds_six_eval (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).1
  have hb055 := exp_bounds_six_eval (t := (11 / 20 : ℝ)) (by norm_num) (by norm_num)
  have hb056 := (exp_bounds_six_eval (t := (14 / 25 : ℝ)) (by norm_num) (by norm_num)).2
  have hb06 := exp_bounds_six_eval (t := (3 / 5 : ℝ)) (by norm_num) (by norm_num)
  have hb063 := (exp_bounds_six_eval (t := (63 / 100 : ℝ)) (by norm_num) (by norm_num)).2
  have hb088 := (exp_bounds_six_eval (t := (22 / 25 : ℝ)) (by norm_num) (by norm_num)).2
  norm_num at hb03 hb04 hb048 hb05 hb055 hb056 hb06 hb063 hb088
  have hpi : Real.exp (Real.pi / 5) < 1.88 :=
    (Real.exp_le_exp.mpr (by linarith [Real.pi_lt_d4] : Real.pi / 5 ≤ 63 / 100)).trans_lt
      (by linarith)
  have h12 : Real.exp (6 / 5 : ℝ) < 3.33 := by
    rw [show (6 / 5 : ℝ) = 1 + 1 / 5 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1, Real.exp_pos (1 / 5)]
  have h20 : Real.exp 2 < 7.40 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, hpi, by linarith,
    by linarith, h12, h20, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Strict antitonicity of `Real.sin` on `[π / 2, 3π / 2]`. -/
theorem strictAntiOn_sin_Icc :
    StrictAntiOn Real.sin (Icc (Real.pi / 2) (3 * Real.pi / 2)) := fun x hx y hy hxy ↦ by
  rw [← Real.sin_pi_sub x, ← Real.sin_pi_sub y]
  exact Real.strictMonoOn_sin ⟨by linarith [hy.2], by linarith [hy.1]⟩
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)

/-- Monotone polynomial enclosure for `sin` and `cos` on subintervals `[a, b] ⊆ [0, 1]`. -/
theorem sin_cos_bounds_of_interval (u a b : ℝ) (ha : 0 ≤ a) (hlo : a ≤ u) (hhi : u ≤ b)
    (hb : b ≤ 1) :
    (a - b ^ 3 / 6 - b ^ 5 / 100 ≤ Real.sin u ∧ Real.sin u ≤ b - a ^ 3 / 6 + b ^ 5 / 100) ∧
      (1 - b ^ 2 / 2 - b ^ 4 * (5 / 96) ≤ Real.cos u ∧
        Real.cos u ≤ 1 - a ^ 2 / 2 + b ^ 4 * (5 / 96)) := by
  have hu0 : 0 ≤ u := ha.trans hlo
  have hs := abs_sub_le_iff.mp (Real.sin_bound (abs_le.mpr ⟨by linarith, hhi.trans hb⟩))
  have hc := abs_sub_le_iff.mp (Real.cos_bound (abs_le.mpr ⟨by linarith, hhi.trans hb⟩))
  rw [abs_of_nonneg hu0] at hs hc
  have h2a := pow_le_pow_left₀ ha hlo 2; have h2b := pow_le_pow_left₀ hu0 hhi 2
  have h3a := pow_le_pow_left₀ ha hlo 3; have h3b := pow_le_pow_left₀ hu0 hhi 3
  have h4b := pow_le_pow_left₀ hu0 hhi 4; have h5b := pow_le_pow_left₀ hu0 hhi 5
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Trigonometric sample bounds used across the Section 4.1 branch analysis. -/
theorem trig_sample_bounds :
    ((0.906 : ℝ) < Real.sin 2 ∧ Real.sin 2 < 0.91 ∧
        (-0.417 : ℝ) < Real.cos 2 ∧ Real.cos 2 < -0.415) ∧
      Real.sin (24 / 10 : ℝ) < 0.676 ∧
      ((0.59 : ℝ) < Real.sin (5 / 2 : ℝ) ∧ Real.cos (5 / 2 : ℝ) < -0.785) ∧
      Real.sin (28 / 10 : ℝ) < 0.336 ∧
      ((0.1410 : ℝ) < Real.sin 3 ∧ Real.sin 3 < 0.1413 ∧
        (-0.9901 : ℝ) < Real.cos 3 ∧ Real.cos 3 < -0.9899) ∧
      ((0.997 : ℝ) < Real.sin (3 / 2 : ℝ) ∧ Real.cos (3 / 2 : ℝ) < 0.072) ∧
      ((0.381 : ℝ) < Real.sin (11 / 4 : ℝ) ∧ Real.sin (11 / 4 : ℝ) < 0.382 ∧
        (-0.925 : ℝ) < Real.cos (11 / 4 : ℝ) ∧ Real.cos (11 / 4 : ℝ) < -0.922) := by
  have hpi_lo := Real.pi_gt_d6; have hpi_hi := Real.pi_lt_d6
  have h15s : Real.sin (3 / 2 : ℝ) = Real.cos (Real.pi / 2 - 3 / 2) := by
    simpa [sub_sub_cancel] using Real.sin_pi_div_two_sub (Real.pi / 2 - 3 / 2)
  have h15c : Real.cos (3 / 2 : ℝ) = Real.sin (Real.pi / 2 - 3 / 2) := by
    simpa [sub_sub_cancel] using Real.cos_pi_div_two_sub (Real.pi / 2 - 3 / 2)
  have h2s : Real.sin 2 = Real.cos (2 - Real.pi / 2) := by
    simpa [sub_add_cancel] using Real.sin_add_pi_div_two (2 - Real.pi / 2)
  have h2c : Real.cos 2 = -Real.sin (2 - Real.pi / 2) := by
    simpa [sub_add_cancel] using Real.cos_add_pi_div_two (2 - Real.pi / 2)
  have hb15 := sin_cos_bounds_of_interval (Real.pi / 2 - 3 / 2) 0.07079 0.07080
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  have hb2 := sin_cos_bounds_of_interval (2 - Real.pi / 2) 0.429203 0.429204
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  have hb24 := (sin_cos_bounds_of_interval (Real.pi - 24 / 10) 0.741592 0.741593
    (by norm_num) (by linarith) (by linarith) (by norm_num)).1.2
  have hb25 := sin_cos_bounds_of_interval (Real.pi - 5 / 2) 0.641592 0.641593
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  have hb275 := sin_cos_bounds_of_interval (Real.pi - 11 / 4) 0.391592 0.391593
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  have hb28 := (sin_cos_bounds_of_interval (Real.pi - 28 / 10) 0.341592 0.341593
    (by norm_num) (by linarith) (by linarith) (by norm_num)).1.2
  have hb3 := sin_cos_bounds_of_interval (Real.pi - 3) 0.141592 0.141593
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  have hcos_sub : ∀ x : ℝ, Real.cos x = -Real.cos (Real.pi - x) := fun x ↦ by
    rw [← Real.cos_pi_sub (Real.pi - x), sub_sub_cancel]
  rw [← Real.sin_pi_sub (24 / 10 : ℝ), ← Real.sin_pi_sub (5 / 2 : ℝ),
    ← Real.sin_pi_sub (11 / 4 : ℝ), ← Real.sin_pi_sub (28 / 10 : ℝ), ← Real.sin_pi_sub 3] at *
  rw [h15s, h15c, h2s, h2c, hcos_sub (5 / 2 : ℝ), hcos_sub (11 / 4 : ℝ), hcos_sub 3]
  exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith,
    ⟨by linarith, by linarith⟩, by linarith, ⟨by linarith, by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- Negativity of `y₁'''` on `[0, 2]`. -/
theorem iteratedDeriv_three_exampleOneFn_neg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    iteratedDeriv 3 exampleOneFn t < 0 := by
  rw [iteratedDeriv_three_exampleOneFn]; refine mul_neg_of_pos_of_neg (Real.exp_pos _) ?_
  by_cases hpi2 : t ≤ Real.pi / 2
  · have hsin := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [Real.pi_pos, hpi2])
    have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ht.1], hpi2⟩
    have hne : Real.sin t ≠ 0 ∨ Real.cos t ≠ 0 := by
      by_contra h; push Not at h
      have hsq := Real.sin_sq_add_cos_sq t; rw [h.1, h.2] at hsq; norm_num at hsq
    rcases hne with hs | hc
    · linarith [lt_of_le_of_ne hsin hs.symm]
    · linarith [lt_of_le_of_ne hcos hc.symm]
  · have ht_gt := lt_of_not_ge hpi2
    have hpi_lo := Real.pi_gt_three; have hpi_hi := Real.pi_lt_d2
    have hsin : Real.sin 2 ≤ Real.sin t := by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt; · exact le_rfl
      · exact (strictAntiOn_sin_Icc ⟨ht_gt.le, by linarith [ht.2]⟩
          ⟨by linarith, by linarith⟩ hlt).le
    have hcos : Real.cos 2 ≤ Real.cos t := by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt; · exact le_rfl
      · exact (Real.strictAntiOn_cos ⟨ht.1, by linarith [ht.2]⟩ ⟨by norm_num, by linarith⟩ hlt).le
    linarith [trig_sample_bounds.1.1, trig_sample_bounds.1.2.2.1]

/-- Positivity of `y₁'''` on `[3π / 4, 5π / 4]`. -/
theorem iteratedDeriv_three_exampleOneFn_pos {t : ℝ}
    (ht : t ∈ Icc (3 * Real.pi / 4) (5 * Real.pi / 4)) :
    0 < iteratedDeriv 3 exampleOneFn t := by
  rw [iteratedDeriv_three_exampleOneFn]; refine mul_pos (Real.exp_pos _) ?_
  have hpi_pos := Real.pi_pos
  have hsin3 : Real.sin (3 * Real.pi / 4) = √2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]
  have hsin_le : Real.sin t ≤ √2 / 2 := by
    rw [← hsin3]; rcases eq_or_lt_of_le ht.1 with rfl | hlt; · exact le_rfl
    · exact (strictAntiOn_sin_Icc ⟨by linarith, by linarith⟩
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ hlt).le
  have hcos_le : Real.cos t ≤ -(√2 / 2) := by
    by_cases hpi : t ≤ Real.pi
    · have hcos3 : Real.cos (3 * Real.pi / 4) = -(√2 / 2) := by
        rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_four]
      rw [← hcos3]; rcases eq_or_lt_of_le ht.1 with rfl | hlt; · exact le_rfl
      · exact (Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith [ht.1], hpi⟩ hlt).le
    · have hcos_sub : Real.cos (Real.pi / 4) ≤ Real.cos (t - Real.pi) := by
        rcases eq_or_lt_of_le (by linarith [ht.2] : t - Real.pi ≤ Real.pi / 4) with h | hlt
        · rw [h]
        · exact (Real.strictAntiOn_cos ⟨by linarith, by linarith [ht.2]⟩
            ⟨by linarith, by linarith⟩ hlt).le
      have hcos_eq : Real.cos t = -Real.cos (t - Real.pi) := by rw [Real.cos_sub_pi, neg_neg]
      rw [hcos_eq, Real.cos_pi_div_four] at *; linarith
  have hsqrt2 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num); linarith

/-- Strict antitonicity of `y₁''` on `[0, 2]`. -/
theorem strictAntiOn_d2_small :
    StrictAntiOn (iteratedDeriv 2 exampleOneFn) (Icc (0 : ℝ) 2) :=
  strictAntiOn_of_deriv_neg (convex_Icc 0 2)
    contDiff_iteratedDeriv_two_exampleOneFn.continuous.continuousOn fun t ht ↦ by
      rw [← iteratedDeriv_succ]; exact iteratedDeriv_three_exampleOneFn_neg (interior_subset ht)

/-- Strict monotonicity of `y₁''` on `[3π / 4, 5π / 4]`. -/
theorem strictMonoOn_d2_mid :
    StrictMonoOn (iteratedDeriv 2 exampleOneFn) (Icc (3 * Real.pi / 4) (5 * Real.pi / 4)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    contDiff_iteratedDeriv_two_exampleOneFn.continuous.continuousOn fun t ht ↦ by
      rw [← iteratedDeriv_succ]; exact iteratedDeriv_three_exampleOneFn_pos (interior_subset ht)

/-- Normalized Lagrange remainder quotient `2 (y₁(x) - T₁(x)) / (x - 1)²`, extended by `y₁''(1)`
at `x = 1`. -/
noncomputable def exampleOneQuot (x : ℝ) : ℝ :=
  if x = 1 then iteratedDeriv 2 exampleOneFn 1
  else 2 * actualRemainder exampleOneFn exampleOneBase x / (x - 1) ^ 2

/-- Definitional expansion of `exampleOneQuot`. -/
theorem exampleOneQuot_def :
    exampleOneQuot = fun x ↦
      if x = 1 then iteratedDeriv 2 exampleOneFn 1
      else 2 * actualRemainder exampleOneFn exampleOneBase x / (x - 1) ^ 2 := by rfl

/-- Evaluation formula for `exampleOneQuot`. -/
theorem exampleOneQuot_apply (x : ℝ) :
    exampleOneQuot x =
      if x = 1 then iteratedDeriv 2 exampleOneFn 1
      else 2 * actualRemainder exampleOneFn exampleOneBase x / (x - 1) ^ 2 := by rfl

/-- Value of `exampleOneQuot` at `x = 1`. -/
@[simp] theorem exampleOneQuot_one : exampleOneQuot 1 = iteratedDeriv 2 exampleOneFn 1 := by
  simp [exampleOneQuot_apply]

/-- Value of `exampleOneQuot` away from `x = 1`. -/
theorem exampleOneQuot_apply_ne {x : ℝ} (hx : x ≠ 1) :
    exampleOneQuot x = 2 * actualRemainder exampleOneFn exampleOneBase x / (x - 1) ^ 2 := by
  simp only [exampleOneQuot_apply, ite_eq_right_iff]; exact fun h ↦ False.elim (hx h)

/-- Smoothness (`C^∞`) of `exampleOneQuot` on `(1, ∞)`. -/
theorem contDiffOn_exampleOneQuot : ContDiffOn ℝ ⊤ exampleOneQuot (Ioi (1 : ℝ)) := by
  have hbase : ContDiffOn ℝ ⊤
      (fun x ↦ 2 * (exampleOneFn x - (exampleOneFn 1 + deriv exampleOneFn 1 * (x - 1))) /
        (x - 1) ^ 2) (Ioi (1 : ℝ)) :=
    (contDiffOn_const.mul (contDiff_exampleOneFn.contDiffOn.sub (contDiffOn_const.add
      (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const))))).div
      ((contDiffOn_id.sub contDiffOn_const).pow 2)
      (fun x hx ↦ pow_ne_zero 2 (sub_ne_zero.mpr (mem_Ioi.mp hx).ne'))
  refine hbase.congr fun x hx ↦ ?_
  rw [exampleOneQuot_apply_ne (mem_Ioi.mp hx).ne']
  simp only [actualRemainder_apply, firstOrderTaylor_apply, exampleOneBase_apply]

/-- Degree-2 Taylor evaluation formula for `exampleOneFn` at `x₀ = 1`. -/
theorem taylorWithinEval_two_exampleOneFn {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (h1 : (1 : ℝ) ∈ s) (x : ℝ) :
    taylorWithinEval exampleOneFn 2 s 1 x =
      exampleOneFn 1 + deriv exampleOneFn 1 * (x - 1) +
        iteratedDeriv 2 exampleOneFn 1 / 2 * (x - 1) ^ 2 := by
  have hw : ∀ k : ℕ, iteratedDerivWithin k exampleOneFn s 1 = iteratedDeriv k exampleOneFn 1 :=
    fun k ↦ iteratedDerivWithin_eq_iteratedDeriv hs
      (contDiff_exampleOneFn.contDiffAt.of_le (by simp)) h1
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [hw, iteratedDeriv_zero, iteratedDeriv_one, smul_eq_mul]; norm_num [Nat.factorial]; ring

/-- Continuity of `exampleOneQuot` on `[1, ∞)`. -/
theorem continuousOn_exampleOneQuot : ContinuousOn exampleOneQuot (Ici (1 : ℝ)) := by
  intro x hx; rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_gt
  · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, exampleOneQuot_one]
    have h01 : (0 : ℝ) < 1 := by norm_num
    have h_t2 := Real.taylor_tendsto (n := 2) (convex_ball (1 : ℝ) 1) (Metric.mem_ball_self h01)
      (contDiff_exampleOneFn.contDiffOn.of_le (by norm_num))
    have h_le : 𝓝[>] (1 : ℝ) ≤ 𝓝[Metric.ball 1 1] 1 :=
      le_inf inf_le_left (le_principal_iff.mpr (nhdsWithin_le_nhds (Metric.ball_mem_nhds 1 h01)))
    have h_t2_nhds : Tendsto
        (fun t ↦ (exampleOneFn t - taylorWithinEval exampleOneFn 2 univ 1 t) / (t - 1) ^ 2)
        (𝓝[>] 1) (𝓝 0) := by
      refine (h_t2.mono_left h_le).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 1 h01)] with t _
      congr 2; simp only [taylor_within_apply, iteratedDerivWithin_univ]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self h01)]
    have h_eq : exampleOneQuot =ᶠ[𝓝[>] (1 : ℝ)] fun t ↦
        2 * ((exampleOneFn t - taylorWithinEval exampleOneFn 2 univ 1 t) / (t - 1) ^ 2) +
          iteratedDeriv 2 exampleOneFn 1 := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
      have hne : t - 1 ≠ 0 := by linarith
      rw [exampleOneQuot_apply_ne ht.ne']
      simp only [actualRemainder_apply, firstOrderTaylor_apply, exampleOneBase_apply,
        taylorWithinEval_two_exampleOneFn uniqueDiffOn_univ (mem_univ 1) t]
      field_simp [hne]; ring
    exact Tendsto.congr' h_eq.symm
      (by simpa using (tendsto_const_nhds.mul h_t2_nhds).add tendsto_const_nhds)
  · exact (contDiffOn_exampleOneQuot.continuousOn.continuousAt
      (Ioi_mem_nhds hx_gt)).continuousWithinAt

private theorem concave_quad_ge_min {a b x m c₀ c₁ k : ℝ} (hk : 0 ≤ k) (hxa : a ≤ x)
    (hxb : x ≤ b) (ha : m ≤ c₀ + c₁ * (a - 1) - k * (a - 1) ^ 2)
    (hb : m ≤ c₀ + c₁ * (b - 1) - k * (b - 1) ^ 2) :
    m ≤ c₀ + c₁ * (x - 1) - k * (x - 1) ^ 2 := by
  rcases eq_or_lt_of_le (hxa.trans hxb) with rfl | hab; · rwa [le_antisymm hxb hxa]
  · let t : ℝ := (x - a) / (b - a); have hba : 0 < b - a := sub_pos.mpr hab
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxa) hba.le
    have ht1 : 0 ≤ 1 - t := by have : t ≤ 1 := (div_le_one hba).mpr (by linarith); linarith
    have hx_eq : x = (1 - t) * a + t * b := by dsimp [t]; field_simp [hba.ne']; ring
    have hid : (1 - t) * (c₀ + c₁ * (a - 1) - k * (a - 1) ^ 2) +
        t * (c₀ + c₁ * (b - 1) - k * (b - 1) ^ 2) = c₀ + c₁ * (x - 1) - k * (x - 1) ^ 2 -
        k * t * (1 - t) * (b - a) ^ 2 := by rw [hx_eq]; ring
    have hrem_nn := mul_nonneg (mul_nonneg (mul_nonneg hk ht0) ht1) (sq_nonneg (b - a))
    have h1 := mul_le_mul_of_nonneg_left ha ht1; have h2 := mul_le_mul_of_nonneg_left hb ht0
    linarith

/-- Mean Value Theorem witness `ξ ∈ (1, x)` with `y₁''(ξ) = exampleOneQuot x` for `x > 1`. -/
theorem exists_lagrange_quot_eq {x : ℝ} (hx : 1 < x) :
    ∃ ξ ∈ Ioo (1 : ℝ) x, exampleOneQuot x = iteratedDeriv 2 exampleOneFn ξ := by
  obtain ⟨ξ, hξ, hrem⟩ := exists_lagrangeRemainder_eq (x₀ := 1) (x := x) hx isOpen_univ
    (subset_univ _) (contDiff_exampleOneFn.contDiffOn.of_le (by norm_num))
  refine ⟨ξ, hξ, ?_⟩
  rw [exampleOneQuot_apply_ne hx.ne', actualRemainder_apply, hrem, exampleOneBase_apply,
    add_sub_cancel_left, lagrangeRemainder_apply]
  have hx1 : (x - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith); field_simp [hx1]

private theorem exampleOneQuot_lt_d2_small {x : ℝ} (hx : x ∈ Ioc (1 : ℝ) 2) :
    exampleOneQuot x < iteratedDeriv 2 exampleOneFn 1 := by
  obtain ⟨ξ, hξ, hq_eq⟩ := exists_lagrange_quot_eq hx.1; rw [hq_eq]
  exact strictAntiOn_d2_small ⟨by norm_num, by norm_num⟩
    ⟨by linarith [hξ.1], by linarith [hξ.2, hx.2]⟩ hξ.1

private theorem exampleOne_mid_substep {x a₀ b₀ m E S : ℝ} (hxa : a₀ ≤ x) (hxb : x ≤ b₀)
    (hxpi : x ≤ Real.pi) (h1 : Real.pi / 2 ≤ a₀)
    (hxE : Real.exp (x / 5) ≤ E) (hsin : Real.sin a₀ < S) (hm : E * S < m)
    (ha : m ≤ exampleOneFn 1 + deriv exampleOneFn 1 * (a₀ - 1) - 0.365 * (a₀ - 1) ^ 2)
    (hb : m ≤ exampleOneFn 1 + deriv exampleOneFn 1 * (b₀ - 1) - 0.365 * (b₀ - 1) ^ 2) :
    exampleOneFn x <
      exampleOneFn 1 + deriv exampleOneFn 1 * (x - 1) - (0.365 : ℝ) * (x - 1) ^ 2 := by
  have hE_pos : 0 < E := lt_of_lt_of_le (Real.exp_pos _) hxE
  have hsin_x : Real.sin x ≤ Real.sin a₀ := by
    rcases eq_or_lt_of_le hxa with rfl | hlt; · exact le_rfl
    · exact (strictAntiOn_sin_Icc ⟨h1, by linarith [Real.pi_pos]⟩
        ⟨h1.trans hxa, by linarith [Real.pi_pos]⟩ hlt).le
  have hy_ub : exampleOneFn x < E * S :=
    (mul_le_mul hxE hsin_x (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hxpi)
      hE_pos.le).trans_lt (mul_lt_mul_of_pos_left hsin hE_pos)
  linarith [concave_quad_ge_min (a := a₀) (b := b₀) (x := x) (m := m)
    (c₀ := exampleOneFn 1) (c₁ := deriv exampleOneFn 1) (k := 0.365) (by norm_num) hxa hxb ha hb]

private theorem exampleOne_mid_upper {x : ℝ} (hx : x ∈ Icc (2 : ℝ) 4) :
    exampleOneFn x <
      exampleOneFn 1 + deriv exampleOneFn 1 * (x - 1) - (0.365 : ℝ) * (x - 1) ^ 2 := by
  have hy0 := exampleOne_at_one_bounds.1.1; have hy1 := exampleOne_at_one_bounds.2.1.1
  have hpi3 := Real.pi_gt_three; have hpi4 := Real.pi_lt_d2
  by_cases h24 : x ≤ 24 / 10
  · exact exampleOne_mid_substep (m := 1.50) (E := 1.62) (S := 0.91) hx.1 h24
      (h24.trans (by linarith)) (by linarith)
      ((Real.exp_le_exp.mpr (by linarith : x / 5 ≤ 12 / 25)).trans exp_sample_bounds.2.2.1.le)
      trig_sample_bounds.1.2.1 (by norm_num) (by linarith) (by linarith)
  · have hx24 := lt_of_not_ge h24; by_cases h28 : x ≤ 28 / 10
    · exact exampleOne_mid_substep (m := 1.20) (E := 1.76) (S := 0.676) hx24.le h28
        (h28.trans (by linarith)) (by linarith)
        ((Real.exp_le_exp.mpr (by linarith : x / 5 ≤ 14 / 25)).trans exp_sample_bounds.2.2.2.1.le)
        trig_sample_bounds.2.1 (by norm_num) (by linarith) (by linarith)
    · have hx28 := lt_of_not_ge h28; by_cases hpi : x ≤ Real.pi
      · exact exampleOne_mid_substep (m := 0.64) (E := 1.88) (S := 0.336) hx28.le
          (hpi.trans hpi4.le) hpi (by linarith)
          ((Real.exp_le_exp.mpr (by linarith : x / 5 ≤ Real.pi / 5)).trans
            exp_sample_bounds.2.2.2.2.2.1.le)
          trig_sample_bounds.2.2.2.1 (by norm_num) (by linarith) (by linarith)
      · have hxpi := lt_of_not_ge hpi
        have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ x - Real.pi)
          (by linarith [hx.2, hpi3] : x - Real.pi ≤ Real.pi)
        rw [Real.sin_sub_pi] at hnn
        have hy_ub : exampleOneFn x ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
        linarith [concave_quad_ge_min (a := 3) (b := 4) (x := x) (m := 0.10)
          (c₀ := exampleOneFn 1) (c₁ := deriv exampleOneFn 1) (k := 0.365) (by norm_num)
          (by linarith) hx.2 (by linarith) (by linarith)]

private theorem exampleOne_large_lt_T1 {x : ℝ} (hx : x ∈ Ioc (4 : ℝ) 10) :
    exampleOneFn x < exampleOneFn 1 + deriv exampleOneFn 1 * (x - 1) := by
  let t : ℝ := (x - 2) / 8; have ht0 : 0 ≤ t := by dsimp [t]; linarith [hx.1]
  have ht1 : 0 ≤ 1 - t := by dsimp [t]; linarith [hx.2]
  have hsum : (1 - t) + t = 1 := by ring
  have hconv : Real.exp (x / 5) ≤ (1 - t) * Real.exp (2 / 5) + t * Real.exp 2 := by
    rw [show x / 5 = (1 - t) • (2 / 5 : ℝ) + t • (2 : ℝ) by dsimp [t]; ring]
    simpa [smul_eq_mul] using convexOn_exp.2 (mem_univ (2 / 5 : ℝ)) (mem_univ (2 : ℝ)) ht1 ht0 hsum
  have hy_le : exampleOneFn x ≤ Real.exp (x / 5) := by
    rw [exampleOneFn_apply]
    simpa using mul_le_mul_of_nonneg_left (Real.sin_le_one x) (Real.exp_pos _).le
  have he25 := exp_sample_bounds.2.1; have he20 := exp_sample_bounds.2.2.2.2.2.2.2.2.2.1
  have hy0 := exampleOne_at_one_bounds.1.1; have hy1 := exampleOne_at_one_bounds.2.1.1
  have h1 := mul_le_mul_of_nonneg_left he25.le ht1; have h2 := mul_le_mul_of_nonneg_left he20.le ht0
  have hgap : (1 - t) * 1.495 + t * 7.40 < (1 - t) * (exampleOneFn 1 + deriv exampleOneFn 1 *
      (2 - 1)) + t * (exampleOneFn 1 + deriv exampleOneFn 1 * (10 - 1)) := by
    have : 1.495 < exampleOneFn 1 + deriv exampleOneFn 1 * (2 - 1) := by linarith
    have : 7.40 < exampleOneFn 1 + deriv exampleOneFn 1 * (10 - 1) := by linarith
    nlinarith [ht0, ht1, hsum]
  have hT_eq : exampleOneFn 1 + deriv exampleOneFn 1 * (x - 1) = (1 - t) * (exampleOneFn 1 +
      deriv exampleOneFn 1 * (2 - 1)) + t * (exampleOneFn 1 + deriv exampleOneFn 1 * (10 - 1)) := by
    dsimp [t]; ring
  linarith

/-- Upper bounds on `exampleOneQuot` over `[1, 10]` and `(1, 4]`. -/
theorem exampleOneQuot_lt_bounds :
    (∀ x ∈ Icc (1 : ℝ) 10, exampleOneQuot x < 0) ∧
      (∀ x ∈ Ioc (1 : ℝ) 4, exampleOneQuot x < iteratedDeriv 2 exampleOneFn 1) := by
  have hy2 := exampleOne_at_one_bounds.2.2.1
  have h_lt_d2 : ∀ x ∈ Ioc (1 : ℝ) 4, exampleOneQuot x < iteratedDeriv 2 exampleOneFn 1 := by
    intro x hx; by_cases h2 : x ≤ 2; · exact exampleOneQuot_lt_d2_small ⟨hx.1, h2⟩
    · have hx1_pos : 0 < (x - 1) ^ 2 := sq_pos_of_pos (by linarith [hx.1])
      have hm := exampleOne_mid_upper ⟨(lt_of_not_ge h2).le, hx.2⟩
      rw [exampleOneQuot_apply_ne hx.1.ne', actualRemainder_apply, firstOrderTaylor_apply,
        exampleOneBase_apply, div_lt_iff₀ hx1_pos]
      have h2' := mul_lt_mul_of_pos_right (by linarith [hy2.1] :
        (-0.73 : ℝ) < iteratedDeriv 2 exampleOneFn 1) hx1_pos; linarith
  refine ⟨fun x hx ↦ ?_, h_lt_d2⟩; by_cases h4 : x ≤ 4
  · rcases eq_or_lt_of_le hx.1 with rfl | hlt
    · simp only [exampleOneQuot_one]; linarith [hy2.2]
    · exact (h_lt_d2 x ⟨hlt, h4⟩).trans (by linarith [hy2.2])
  · have hx1_pos : 0 < (x - 1) ^ 2 := sq_pos_of_pos (by linarith [hx.1])
    rw [exampleOneQuot_apply_ne (by linarith [hx.1]), actualRemainder_apply,
      firstOrderTaylor_apply, exampleOneBase_apply, div_neg_iff]
    exact Or.inr ⟨by linarith [exampleOne_large_lt_T1 ⟨lt_of_not_ge h4, hx.2⟩], hx1_pos⟩

/-- First-order Taylor remainder lower bound from a lower bound on `f''`. -/
theorem taylor_one_remainder_ge {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x₀ x m : ℝ}
    (hx : x₀ ≠ x) (hm : ∀ c ∈ uIoo x₀ x, m ≤ iteratedDeriv 2 f c) :
    m / 2 * (x - x₀) ^ 2 ≤ f x - (f x₀ + deriv f x₀ * (x - x₀)) := by
  obtain ⟨c, hc, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (x₀ := x₀) (x := x) (n := 1) hx hf.contDiffOn
  have h_t1 : taylorWithinEval f 1 (uIcc x₀ x) x₀ x = f x₀ + deriv f x₀ * (x - x₀) := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    rw [iteratedDerivWithin_zero, iteratedDerivWithin_one,
      ((hf.contDiffAt.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
        (by norm_num)).derivWithin ((uniqueDiffOn_uIcc hx) x₀ left_mem_uIcc)]
    norm_num [Nat.factorial, smul_eq_mul]; ring
  rw [h_t1] at hrem; rw [hrem]; norm_num [Nat.factorial]; have hcm := hm c hc
  nlinarith [sq_nonneg (x - x₀)]

/-- First-order Taylor remainder upper bound from an upper bound on `f''`. -/
theorem taylor_one_remainder_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x₀ x M : ℝ}
    (hx : x₀ ≠ x) (hm : ∀ c ∈ uIoo x₀ x, iteratedDeriv 2 f c ≤ M) :
    f x - (f x₀ + deriv f x₀ * (x - x₀)) ≤ M / 2 * (x - x₀) ^ 2 := by
  have hge := taylor_one_remainder_ge (f := -f) hf.neg hx fun c hc ↦ by
    rw [iteratedDeriv_neg]; exact neg_le_neg (hm c hc)
  have hd : deriv (-f) x₀ = -deriv f x₀ := congrFun deriv.neg' x₀
  simp only [Pi.neg_apply, hd] at hge; linarith

/-- Lower bound `-exp r ≤ exampleOneFn x` whenever `x / 5 ≤ r`. -/
theorem neg_exp_le_exampleOneFn {x r : ℝ} (hr : x / 5 ≤ r) :
    -Real.exp r ≤ exampleOneFn x := by
  have h1 := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin x) (Real.exp_pos (x / 5)).le
  have h2 := Real.exp_le_exp.mpr hr
  rw [exampleOneFn_apply]
  linarith

end Papers.arxiv_2302_09216
