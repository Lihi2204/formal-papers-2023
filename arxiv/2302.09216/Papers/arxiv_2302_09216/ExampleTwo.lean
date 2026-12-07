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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.LeftRight

/-!
# Section 4.2 Benchmark: `y₂(x) = log(1 + x)` on `[0, 10]`

Formalizes Section 4.2 of `arXiv:2302.09216v4` (`prentice_jsc_arxiv.tex:232-250`):
derivatives of `y₂(x) = log(1 + x)` on `(-1, ∞)`, the explicit closed-form Lagrange function
`exampleTwoLagrangeFn x = x / √(2 (x - log(1 + x))) - 1`, strict Mean Value Theorem bounds
`0 < ξ₂(x) < x`, continuity on `[0, ∞)`, exact remainder identity on `[0, 10]`, satisfaction of
Prentice's ODE on `(0, ∞)`, asymptotic slope `1 / 3` as `x → 0⁺`, quantitative root verification
at `x_z = 0.0005` (`exampleTwo_initial_root_at_step`), and the erratum counterexample at the
printed `x_z = 1.0005` (`exampleTwo_printed_xz_counterexample`).

## Main declarations (`Papers.arxiv_2302_09216`)

* `exampleTwoFn`, `exampleTwoFn_def`, `exampleTwoFn_apply`, `exampleTwoBase`,
  `exampleTwoBase_def`, `exampleTwoBase_apply`, `contDiffOn_exampleTwoFn`,
  `deriv_exampleTwoFn`, `iteratedDeriv_two_exampleTwoFn`, `iteratedDeriv_three_exampleTwoFn`,
  `exampleTwoLagrangeFn`, `exampleTwoLagrangeFn_def`, `exampleTwoLagrangeFn_apply_pos`,
  `exampleTwoLagrangeFn_bounds`, `continuousOn_exampleTwoLagrangeFn`,
  `exampleTwoLagrangeFn_isStrictLagrange`, `exampleTwoLagrangeFn_satisfies_ode`,
  `exampleTwoLagrangeFn_slope_one_third`, `exampleTwo_initial_root_at_step`,
  `exampleTwo_printed_xz_counterexample`.
-/

public section

namespace Papers.arxiv_2302_09216

open Set Filter
open scoped Topology

private theorem hasDerivAt_one_add (x : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
  simpa using (hasDerivAt_id x).const_add 1

private theorem hasDerivAt_sq (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
  simpa using hasDerivAt_pow 2 x

private theorem hasDerivAt_sub_log_one_add {x : ℝ} (hne : 1 + x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t - Real.log (1 + t)) (x / (1 + x)) x := by
  have h : HasDerivAt (fun t : ℝ ↦ t - Real.log (1 + t)) (1 - 1 / (1 + x)) x :=
    (hasDerivAt_id x).sub ((hasDerivAt_one_add x).log hne)
  refine h.congr_deriv ?_
  field_simp [hne]; ring

/-- The second benchmark function `y₂(x) = log(1 + x)`. -/
noncomputable def exampleTwoFn (x : ℝ) : ℝ := Real.log (1 + x)

/-- Definitional expansion of `exampleTwoFn`. -/
theorem exampleTwoFn_def : exampleTwoFn = fun x ↦ Real.log (1 + x) := by rfl

/-- Evaluation formula for `exampleTwoFn`. -/
@[simp] theorem exampleTwoFn_apply (x : ℝ) : exampleTwoFn x = Real.log (1 + x) := by rfl

/-- Expansion base point `x₀ = 0` for the second benchmark function. -/
def exampleTwoBase : ℝ := 0

/-- Definitional expansion of `exampleTwoBase`. -/
theorem exampleTwoBase_def : exampleTwoBase = 0 := by rfl

/-- Evaluation formula for `exampleTwoBase`. -/
@[simp] theorem exampleTwoBase_apply : exampleTwoBase = 0 := by rfl

/-- Smoothness (`C^∞`) of `exampleTwoFn` on `(-1, ∞)`. -/
theorem contDiffOn_exampleTwoFn : ContDiffOn ℝ ⊤ exampleTwoFn (Ioi (-1 : ℝ)) :=
  (contDiffOn_const.add contDiffOn_id).log (fun _ hx ↦ by dsimp; linarith [mem_Ioi.mp hx])

/-- First derivative `y₂'(x) = (1 + x)⁻¹` for `x > -1`. -/
theorem deriv_exampleTwoFn {x : ℝ} (hx : -1 < x) : deriv exampleTwoFn x = (1 + x)⁻¹ :=
  (by rw [exampleTwoFn_def]; simpa using (hasDerivAt_one_add x).log (by linarith) :
    HasDerivAt exampleTwoFn ((1 + x)⁻¹) x).deriv

/-- Second derivative `y₂''(x) = -(1 + x)⁻²` for `x > -1`. -/
theorem iteratedDeriv_two_exampleTwoFn {x : ℝ} (hx : -1 < x) :
    iteratedDeriv 2 exampleTwoFn x = -((1 + x) ^ 2)⁻¹ := by
  have heq : deriv exampleTwoFn =ᶠ[𝓝 x] fun t ↦ (1 + t)⁻¹ :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun _ ht ↦ deriv_exampleTwoFn ht
  rw [iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq]
  exact (by convert (hasDerivAt_one_add x).inv (by linarith) using 1; ring :
    HasDerivAt (fun t : ℝ ↦ (1 + t)⁻¹) (-((1 + x) ^ 2)⁻¹) x).deriv

/-- Third derivative `y₂'''(x) = 2 (1 + x)⁻³` for `x > -1`. -/
theorem iteratedDeriv_three_exampleTwoFn {x : ℝ} (hx : -1 < x) :
    iteratedDeriv 3 exampleTwoFn x = 2 * ((1 + x) ^ 3)⁻¹ := by
  have heq : iteratedDeriv 2 exampleTwoFn =ᶠ[𝓝 x] fun t ↦ -((1 + t) ^ 2)⁻¹ :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun _ ht ↦ iteratedDeriv_two_exampleTwoFn ht
  rw [iteratedDeriv_succ, heq.deriv_eq]; have hne : 1 + x ≠ 0 := by linarith
  have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2) (2 * (1 + x)) x := by
    convert (hasDerivAt_one_add x).pow 2 using 1; ring
  exact (by convert (hpow.inv (pow_ne_zero 2 hne)).neg using 1; field_simp [hne] :
    HasDerivAt (fun t : ℝ ↦ -((1 + t) ^ 2)⁻¹) (2 * ((1 + x) ^ 3)⁻¹) x).deriv

private theorem pos_at_of_hasDerivAt_pos {f f' : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hf0 : f 0 = 0)
    (hcont : ContinuousOn f (Icc 0 x)) (hd : ∀ t ∈ Ioo 0 x, HasDerivAt f (f' t) t ∧ 0 < f' t) :
    0 < f x := by
  obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope f f' hx hcont (fun t ht ↦ (hd t ht).1)
  rw [hf0, sub_zero, sub_zero, eq_div_iff hx.ne'] at hs; linarith [mul_pos (hd c hc).2 hx]

private theorem pos_at_of_hasDerivAt_neg {f f' : ℝ → ℝ} {x : ℝ} (hx : x < 0) (hf0 : f 0 = 0)
    (hcont : ContinuousOn f (Icc x 0)) (hd : ∀ t ∈ Ioo x 0, HasDerivAt f (f' t) t ∧ f' t < 0) :
    0 < f x := by
  obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope f f' hx hcont (fun t ht ↦ (hd t ht).1)
  rw [hf0, zero_sub, zero_sub, eq_div_iff (neg_ne_zero.mpr hx.ne)] at hs
  linarith [mul_neg_of_neg_of_pos (hd c hc).2 (neg_pos.mpr hx)]

private theorem continuousOn_sub_log_one_add {a b : ℝ} (ha : -1 < a) :
    ContinuousOn (fun t : ℝ ↦ t - Real.log (1 + t)) (Icc a b) :=
  continuousOn_id.sub ((continuousOn_const.add continuousOn_id).log
    fun _ ht ↦ by dsimp; linarith [ht.1])

private theorem hasDerivAt_pow_div (k : ℕ) (hk : k ≠ 0) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ u ^ k / (k : ℝ)) (t ^ (k - 1)) t := by
  convert (hasDerivAt_pow k t).div_const (k : ℝ) using 1
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk; field_simp [hk']

private theorem zero_lt_sub_log_one_add {x : ℝ} (hx : 0 < x) : 0 < x - Real.log (1 + x) :=
  pos_at_of_hasDerivAt_pos (f := fun t ↦ t - Real.log (1 + t)) (f' := fun t ↦ t / (1 + t)) hx
    (by simp) (continuousOn_sub_log_one_add (by norm_num)) fun t ht ↦
      ⟨hasDerivAt_sub_log_one_add (by linarith [ht.1]), div_pos ht.1 (by linarith [ht.1])⟩

private theorem poly_sub_log_pos {x : ℝ} (hx : 0 < x) :
    x - Real.log (1 + x) < x ^ 2 / 2 ∧
      x ^ 2 / 2 - x ^ 3 / 3 < x - Real.log (1 + x) ∧
      x - Real.log (1 + x) < x ^ 2 / 2 - x ^ 3 / 3 + x ^ 4 / 4 := by
  have h2 := pos_at_of_hasDerivAt_pos (f := fun t ↦ t ^ 2 / 2 - (t - Real.log (1 + t)))
    (f' := fun t ↦ t ^ 2 / (1 + t)) hx (by simp)
    (((continuousOn_id.pow 2).div_const 2).sub (continuousOn_sub_log_one_add (by norm_num)))
    (fun t ht ↦ ⟨(by
      convert (hasDerivAt_pow_div 2 (by norm_num) t).sub
        (hasDerivAt_sub_log_one_add (by linarith [ht.1])) using 1
      field_simp [(by linarith [ht.1] : 1 + t ≠ 0)]; ring),
      div_pos (sq_pos_of_pos ht.1) (by linarith [ht.1])⟩)
  have h3 := pos_at_of_hasDerivAt_pos
    (f := fun t ↦ (t - Real.log (1 + t)) - (t ^ 2 / 2 - t ^ 3 / 3))
    (f' := fun t ↦ t ^ 3 / (1 + t)) hx (by simp)
    ((continuousOn_sub_log_one_add (by norm_num)).sub (((continuousOn_id.pow 2).div_const 2).sub
      ((continuousOn_id.pow 3).div_const 3)))
    (fun t ht ↦ ⟨(by
      convert (hasDerivAt_sub_log_one_add (by linarith [ht.1])).sub
        ((hasDerivAt_pow_div 2 (by norm_num) t).sub (hasDerivAt_pow_div 3 (by norm_num) t)) using 1
      field_simp [(by linarith [ht.1] : 1 + t ≠ 0)]; ring),
      div_pos (pow_pos ht.1 3) (by linarith [ht.1])⟩)
  have h4 := pos_at_of_hasDerivAt_pos
    (f := fun t ↦ (t ^ 2 / 2 - t ^ 3 / 3 + t ^ 4 / 4) - (t - Real.log (1 + t)))
    (f' := fun t ↦ t ^ 4 / (1 + t)) hx (by simp)
    (((((continuousOn_id.pow 2).div_const 2).sub ((continuousOn_id.pow 3).div_const 3)).add
      ((continuousOn_id.pow 4).div_const 4)).sub (continuousOn_sub_log_one_add (by norm_num)))
    (fun t ht ↦ ⟨(by
      convert (((hasDerivAt_pow_div 2 (by norm_num) t).sub
        (hasDerivAt_pow_div 3 (by norm_num) t)).add (hasDerivAt_pow_div 4 (by norm_num) t)).sub
        (hasDerivAt_sub_log_one_add (by linarith [ht.1])) using 1
      field_simp [(by linarith [ht.1] : 1 + t ≠ 0)]; ring),
      div_pos (pow_pos ht.1 4) (by linarith [ht.1])⟩)
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem half_sq_div_one_add_sq_lt_sub_log {x : ℝ} (hx : 0 < x) :
    x ^ 2 / (2 * (1 + x) ^ 2) < x - Real.log (1 + x) := by
  have h := pos_at_of_hasDerivAt_pos
    (f := fun t ↦ (t - Real.log (1 + t)) - t ^ 2 / (2 * (1 + t) ^ 2))
    (f' := fun t ↦ t ^ 2 * (2 + t) / (1 + t) ^ 3) hx (by simp)
    ((continuousOn_sub_log_one_add (by norm_num)).sub ((continuousOn_id.pow 2).div
      (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).pow 2))
      (fun _ ht ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (by dsimp; linarith [ht.1])))))
    (fun t ht ↦ by
      have hne : 1 + t ≠ 0 := by linarith [ht.1]
      have hden : HasDerivAt (fun u : ℝ ↦ 2 * (1 + u) ^ 2) (4 * (1 + t)) t := by
        convert ((hasDerivAt_one_add t).pow 2).const_mul 2 using 1; ring
      exact ⟨(by convert (hasDerivAt_sub_log_one_add hne).sub ((hasDerivAt_sq t).div hden
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 hne))) using 1; field_simp [hne]; ring),
        div_pos (mul_pos (sq_pos_of_pos ht.1) (by linarith [ht.1]))
          (pow_pos (by linarith [ht.1]) 3)⟩); linarith

/-- Explicit closed-form Lagrange function `ξ₂(x) = x / √(2 (x - log(1 + x))) - 1` for
`y₂(x) = log(1 + x)` around `x₀ = 0` (`ξ₂(0) = 0`). -/
noncomputable def exampleTwoLagrangeFn (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else x / Real.sqrt (2 * (x - Real.log (1 + x))) - 1

/-- Definitional expansion of `exampleTwoLagrangeFn`. -/
theorem exampleTwoLagrangeFn_def :
    exampleTwoLagrangeFn =
      fun x ↦ if x ≤ 0 then 0 else x / Real.sqrt (2 * (x - Real.log (1 + x))) - 1 := by rfl

/-- Evaluation formula for `exampleTwoLagrangeFn` for positive `x`. -/
theorem exampleTwoLagrangeFn_apply_pos {x : ℝ} (hx : 0 < x) :
    exampleTwoLagrangeFn x = x / Real.sqrt (2 * (x - Real.log (1 + x))) - 1 := by
  simp only [exampleTwoLagrangeFn, not_le.mpr hx, ↓reduceIte]

private theorem ex2_gt_of_sq {x c : ℝ} (hx : 0 < x) (hc : 0 < 1 + c)
    (hsq : (1 + c) ^ 2 * (2 * (x - Real.log (1 + x))) < x ^ 2) : c < exampleTwoLagrangeFn x := by
  have hsub := zero_lt_sub_log_one_add hx
  have hsqrt := Real.sqrt_pos.mpr (by linarith : 0 < 2 * (x - Real.log (1 + x)))
  rw [exampleTwoLagrangeFn_apply_pos hx, lt_sub_iff_add_lt, lt_div_iff₀ hsqrt]
  have h1 : ((1 + c) * Real.sqrt (2 * (x - Real.log (1 + x)))) ^ 2 < x ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt (by linarith)]
  have hpos := mul_pos hc hsqrt; nlinarith

private theorem ex2_lt_of_sq {x c : ℝ} (hx : 0 < x) (hc : 0 < c + 1)
    (hsq : x ^ 2 < (c + 1) ^ 2 * (2 * (x - Real.log (1 + x)))) : exampleTwoLagrangeFn x < c := by
  have hsub := zero_lt_sub_log_one_add hx
  have hsqrt := Real.sqrt_pos.mpr (by linarith : 0 < 2 * (x - Real.log (1 + x)))
  rw [exampleTwoLagrangeFn_apply_pos hx, sub_lt_iff_lt_add', div_lt_iff₀ hsqrt]
  have h1 : x ^ 2 < ((c + 1) * Real.sqrt (2 * (x - Real.log (1 + x)))) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt (by linarith)]
  have hpos := mul_pos hc hsqrt; nlinarith

/-- Positivity and strict Mean Value Theorem upper bound `0 < ξ₂(x) < x` for `x > 0`. -/
theorem exampleTwoLagrangeFn_bounds {x : ℝ} (hx : 0 < x) :
    0 < exampleTwoLagrangeFn x ∧ exampleTwoLagrangeFn x < x := by
  refine ⟨ex2_gt_of_sq hx (by norm_num) (by linarith [(poly_sub_log_pos hx).1]),
    ex2_lt_of_sq hx (by linarith) ?_⟩
  have hlt := half_sq_div_one_add_sq_lt_sub_log hx; rw [div_lt_iff₀ (by positivity)] at hlt
  linarith

/-- Continuity of `exampleTwoLagrangeFn` on `[0, ∞)`. -/
theorem continuousOn_exampleTwoLagrangeFn : ContinuousOn exampleTwoLagrangeFn (Ici 0) := by
  intro x hx; rcases eq_or_lt_of_le hx with rfl | hxpos
  · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt,
      show exampleTwoLagrangeFn 0 = 0 by simp [exampleTwoLagrangeFn_def]]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds continuousWithinAt_id
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
        (exampleTwoLagrangeFn_bounds ht).1.le)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
        (exampleTwoLagrangeFn_bounds ht).2.le)
  · have hc : ContinuousAt (fun t : ℝ ↦ t / Real.sqrt (2 * (t - Real.log (1 + t))) - 1) x :=
      ((continuousAt_id.div (((continuousAt_const (x := x) (y := (2 : ℝ))).mul
        (continuousAt_id.sub ((continuousAt_const.add continuousAt_id).log
          (by dsimp; linarith)))).sqrt)
        (Real.sqrt_pos.mpr (by dsimp; linarith [zero_lt_sub_log_one_add hxpos])).ne')).sub
        continuousAt_const
    exact hc.continuousWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hxpos)) fun t ht ↦
        exampleTwoLagrangeFn_apply_pos ht)
      (exampleTwoLagrangeFn_apply_pos hxpos)

private theorem exampleTwoLagrangeFn_rem_eq {x : ℝ} (hx : 0 < x) :
    actualRemainder exampleTwoFn exampleTwoBase x =
      lagrangeApproxRemainder exampleTwoFn exampleTwoBase exampleTwoLagrangeFn x := by
  have hb := exampleTwoLagrangeFn_bounds hx; have hsub_pos := zero_lt_sub_log_one_add hx
  have h1ξ : 1 + exampleTwoLagrangeFn x = x / Real.sqrt (2 * (x - Real.log (1 + x))) := by
    rw [exampleTwoLagrangeFn_apply_pos hx]; ring
  simp only [actualRemainder_apply, firstOrderTaylor_apply, lagrangeApproxRemainder_apply,
    exampleTwoBase_apply, exampleTwoFn_apply, add_zero, sub_zero, Real.log_one, zero_add,
    deriv_exampleTwoFn (by norm_num : (-1 : ℝ) < 0), inv_one, one_mul]
  rw [iteratedDeriv_two_exampleTwoFn (by linarith [hb.1]), h1ξ, div_pow, Real.sq_sqrt (by linarith)]
  field_simp [hx.ne', hsub_pos.ne']; ring

/-- Exact verification that `exampleTwoLagrangeFn` is a strict Lagrange function on `(0, 10]`
and a Lagrange function on `[0, 10]`. -/
theorem exampleTwoLagrangeFn_isStrictLagrange :
    IsStrictLagrangeFunctionOn exampleTwoFn exampleTwoBase exampleTwoLagrangeFn (Ioc 0 10) ∧
      IsLagrangeFunctionOn exampleTwoFn exampleTwoBase exampleTwoLagrangeFn (Icc 0 10) := by
  rw [isStrictLagrangeFunctionOn_iff, isLagrangeFunctionOn_iff]
  refine ⟨fun x hx ↦ ⟨(exampleTwoLagrangeFn_bounds hx.1).1,
    (exampleTwoLagrangeFn_bounds hx.1).2, exampleTwoLagrangeFn_rem_eq hx.1⟩, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · simp [actualRemainder_apply, firstOrderTaylor_apply, lagrangeApproxRemainder_apply,
      exampleTwoBase_apply]
  · exact exampleTwoLagrangeFn_rem_eq hxpos

/-- Direct verification that `exampleTwoLagrangeFn` solves Prentice's ODE on `(0, ∞)`. -/
theorem exampleTwoLagrangeFn_satisfies_ode :
    LagrangeODEOn exampleTwoFn exampleTwoBase exampleTwoLagrangeFn (Ioi 0) := by
  rw [lagrangeODEOn_iff]
  intro x hx; have hb := exampleTwoLagrangeFn_bounds hx; have hsub := zero_lt_sub_log_one_add hx
  have hξ_diff : DifferentiableAt ℝ exampleTwoLagrangeFn x := by
    have hd : DifferentiableAt ℝ
        (fun t : ℝ ↦ t / Real.sqrt (2 * (t - Real.log (1 + t))) - 1) x :=
      (((hasDerivAt_id x).div ((Real.hasDerivAt_sqrt (by linarith)).comp x
        ((hasDerivAt_sub_log_one_add (x := x) (by linarith)).const_mul 2))
        (Real.sqrt_pos.mpr (by linarith)).ne').sub_const 1).differentiableAt
    exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦
      exampleTwoLagrangeFn_apply_pos ht)
  have hy₂_diff : DifferentiableAt ℝ (iteratedDeriv 2 exampleTwoFn) (exampleTwoLagrangeFn x) :=
    DifferentiableAt.congr_of_eventuallyEq ((((hasDerivAt_one_add (exampleTwoLagrangeFn x)).pow
      2).inv (pow_ne_zero 2 (by linarith [hb.1]))).neg.differentiableAt)
      (Filter.eventually_of_mem (Ioi_mem_nhds (by linarith [hb.1]))
        fun _ ht ↦ iteratedDeriv_two_exampleTwoFn ht)
  have hy₃_ne : iteratedDeriv 3 exampleTwoFn (exampleTwoLagrangeFn x) ≠ 0 := by
    rw [iteratedDeriv_three_exampleTwoFn (by linarith [hb.1])]
    exact mul_ne_zero two_ne_zero (inv_ne_zero (pow_ne_zero 3 (by linarith [hb.1])))
  have hlag : IsLagrangeFunctionOn exampleTwoFn exampleTwoBase exampleTwoLagrangeFn (Ioi 0) :=
    (isLagrangeFunctionOn_iff _ _ _ _).mpr fun t ht ↦ exampleTwoLagrangeFn_rem_eq ht
  exact deriv_lagrangeFunction_eq_ode isOpen_Ioi hx
    (by rw [exampleTwoBase_apply]; exact hx.out.ne') hy₃_ne hlag
    ((contDiffOn_exampleTwoFn.differentiableOn (by norm_num)).differentiableAt
      (Ioi_mem_nhds (by linarith [hb.1]))) hy₂_diff hξ_diff

private theorem neg_sub_log_bounds {x : ℝ} (hx₁ : -1 < x) (hx₀ : x < 0) :
    x ^ 2 / 2 < x - Real.log (1 + x) ∧ x - Real.log (1 + x) < x ^ 2 / (2 * (1 + x) ^ 2) := by
  have h1 := pos_at_of_hasDerivAt_neg (f := fun t ↦ (t - Real.log (1 + t)) - t ^ 2 / 2)
    (f' := fun t ↦ -(t ^ 2 / (1 + t))) hx₀ (by simp)
    ((continuousOn_sub_log_one_add hx₁).sub ((continuousOn_id.pow 2).div_const 2))
    (fun t ht ↦ ⟨(by
      convert (hasDerivAt_sub_log_one_add (by linarith [ht.1])).sub
        (hasDerivAt_pow_div 2 (by norm_num) t) using 1
      field_simp [(by linarith [ht.1] : 1 + t ≠ 0)]; ring),
      neg_lt_zero.mpr (div_pos (sq_pos_of_neg ht.2) (by linarith [ht.1]))⟩)
  have h2 := pos_at_of_hasDerivAt_neg
    (f := fun t ↦ t ^ 2 / (2 * (1 + t) ^ 2) - (t - Real.log (1 + t)))
    (f' := fun t ↦ -(t ^ 2 * (2 + t) / (1 + t) ^ 3)) hx₀ (by simp)
    ((ContinuousOn.div (continuousOn_id.pow 2)
      (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).pow 2))
      (fun _ ht ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (by dsimp; linarith [ht.1])))).sub
      (continuousOn_sub_log_one_add hx₁))
    (fun t ht ↦ by
      have hne : 1 + t ≠ 0 := by linarith [ht.1]
      have hden : HasDerivAt (fun u : ℝ ↦ 2 * (1 + u) ^ 2) (4 * (1 + t)) t := by
        convert ((hasDerivAt_one_add t).pow 2).const_mul 2 using 1; ring
      exact ⟨(by
        convert ((hasDerivAt_sq t).div hden (mul_ne_zero two_ne_zero
          (pow_ne_zero 2 hne))).sub (hasDerivAt_sub_log_one_add hne) using 1
        field_simp [hne]; ring),
        neg_lt_zero.mpr (div_pos (mul_pos (sq_pos_of_neg ht.2) (by linarith [ht.1]))
          (pow_pos (by linarith [ht.1]) 3))⟩)
  exact ⟨by linarith, by linarith⟩

/-- Right-hand slope limit `(ξ₂(x) - 0) / (x - 0) → 1 / 3` as `x → 0⁺`. -/
theorem exampleTwoLagrangeFn_slope_one_third :
    Tendsto (fun x ↦ (exampleTwoLagrangeFn x - 0) / (x - 0)) (𝓝[>] 0) (𝓝 (1 / 3)) := by
  let ξ_ext : ℝ → ℝ := fun x ↦
    if x = 0 then 0 else |x| / Real.sqrt (2 * (x - Real.log (1 + x))) - 1
  have hξ_pos : ∀ {x : ℝ}, 0 < x → ξ_ext x = exampleTwoLagrangeFn x := fun {x} hx ↦ by
    simp only [ξ_ext, exampleTwoLagrangeFn_apply_pos hx, hx.ne', ↓reduceIte, abs_of_pos hx]
  have h_bounds_neg : ∀ x ∈ Ioo (-1 : ℝ) 0, x < ξ_ext x ∧ ξ_ext x < 0 := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := neg_sub_log_bounds hx.1 hx.2
    have hsub_pos : 0 < x - Real.log (1 + x) := by linarith [div_pos (sq_pos_of_neg hx.2) two_pos]
    have hsqrt_pos := Real.sqrt_pos.mpr (by linarith : 0 < 2 * (x - Real.log (1 + x)))
    have hsq_eq := Real.sq_sqrt (by linarith : 0 ≤ 2 * (x - Real.log (1 + x)))
    simp only [ξ_ext, hx.2.ne, ↓reduceIte, abs_of_neg hx.2]; refine ⟨?_, ?_⟩
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hsqrt_pos]
      have h2' := (lt_div_iff₀ (mul_pos two_pos (pow_pos (by linarith [hx.1]) 2))).mp h2
      have hsq : ((x + 1) * Real.sqrt (2 * (x - Real.log (1 + x)))) ^ 2 < (-x) ^ 2 := by
        rw [mul_pow, hsq_eq, neg_sq]; linarith
      exact lt_of_pow_lt_pow_left₀ 2 (by linarith [hx.2]) hsq
    · rw [sub_lt_zero, div_lt_one hsqrt_pos]
      have hsq : (-x) ^ 2 < Real.sqrt (2 * (x - Real.log (1 + x))) ^ 2 := by
        rw [hsq_eq, neg_sq]; linarith
      exact lt_of_pow_lt_pow_left₀ 2 hsqrt_pos.le hsq
  have hmem : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩
  have hlag_ext : ∀ᶠ x in 𝓝[≠] 0, actualRemainder exampleTwoFn exampleTwoBase x =
      lagrangeApproxRemainder exampleTwoFn exampleTwoBase ξ_ext x := by
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with x hx (hxne : x ≠ 0)
    rcases lt_or_gt_of_ne hxne with hxneg | hxpos
    · have hb := h_bounds_neg x ⟨hx.1, hxneg⟩
      have h1ξ : 1 + ξ_ext x = |x| / Real.sqrt (2 * (x - Real.log (1 + x))) := by
        simp only [ξ_ext, hxne, ↓reduceIte]; ring
      have hsub_pos : 0 < x - Real.log (1 + x) := by
        linarith [div_pos (sq_pos_of_neg hxneg) two_pos, (neg_sub_log_bounds hx.1 hxneg).1]
      have hy2 := iteratedDeriv_two_exampleTwoFn (x := ξ_ext x) (by linarith [hx.1, hb.1])
      simp only [actualRemainder_apply, firstOrderTaylor_apply, lagrangeApproxRemainder_apply,
        exampleTwoBase_apply, exampleTwoFn_apply, add_zero, sub_zero, Real.log_one, zero_add,
        deriv_exampleTwoFn (by norm_num : (-1 : ℝ) < 0), inv_one, one_mul, hy2, h1ξ]
      rw [div_pow, sq_abs, Real.sq_sqrt (by linarith)]; field_simp [hxne, hsub_pos.ne']; ring
    · simpa only [lagrangeApproxRemainder_apply, hξ_pos hxpos] using
        exampleTwoLagrangeFn_rem_eq hxpos
  have hξ_tendsto : Tendsto ξ_ext (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_norm_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with x hx (hxne : x ≠ 0)
    simp only [Real.norm_eq_abs, Function.comp_apply, id_eq]
    rcases lt_or_gt_of_ne hxne with hxneg | hxpos
    · have hb := h_bounds_neg x ⟨hx.1, hxneg⟩
      rw [abs_of_neg hb.2, abs_of_neg hxneg]; linarith [hb.1]
    · have hb := exampleTwoLagrangeFn_bounds hxpos
      rw [hξ_pos hxpos, abs_of_pos hb.1, abs_of_pos hxpos]; exact hb.2.le
  have hy3 : iteratedDeriv 3 exampleTwoFn exampleTwoBase ≠ 0 := by
    rw [exampleTwoBase_apply, iteratedDeriv_three_exampleTwoFn (by norm_num)]; norm_num
  have hslope := tendsto_lagrangeFunction_slope_one_third isOpen_Ioi
    (by norm_num [exampleTwoBase_apply] : exampleTwoBase ∈ Ioi (-1 : ℝ))
    (contDiffOn_exampleTwoFn.of_le (by norm_num)) hy3 hlag_ext hξ_tendsto
  refine (hslope.mono_left (nhdsWithin_mono 0 fun _ hx ↦ (mem_Ioi.mp hx).ne')).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  simp only [exampleTwoBase_apply, hξ_pos hx]

/-- Quantitative Section 4.2 verification: at step `x_z = 0.0005` (`5 / 10000`),
`ξ_z = exampleTwoLagrangeFn (5 / 10000)` satisfies `0 < ξ_z < x_z` and `|ξ_z - 1.67e-4| < 1e-6`,
whereas at the printed `x_z = 1.0005` one has `1 / 4 < exampleTwoLagrangeFn (1 + 5 / 10000)`. -/
theorem exampleTwo_initial_root_at_step :
    let x_z : ℝ := 5 / 10000; let ξ_z : ℝ := exampleTwoLagrangeFn x_z
    0 < ξ_z ∧ ξ_z < x_z ∧ actualRemainder exampleTwoFn exampleTwoBase x_z =
        lagrangeRemainder exampleTwoFn exampleTwoBase ξ_z x_z ∧
      |ξ_z - 167 / 1000000| < 1 / 1000000 ∧ 1 / 4 < exampleTwoLagrangeFn (1 + 5 / 10000) := by
  intro x_z ξ_z; have hxz_pos : 0 < x_z := by norm_num [x_z]
  have hstrict := (isStrictLagrangeFunctionOn_iff _ _ _ _).mp
    exampleTwoLagrangeFn_isStrictLagrange.1 x_z ⟨hxz_pos, by norm_num [x_z]⟩
  obtain ⟨_, hlow_sub, hhigh_sub⟩ := poly_sub_log_pos hxz_pos
  have h_gt : (166 / 1000000 : ℝ) < ξ_z := ex2_gt_of_sq hxz_pos (by norm_num) (by
    have hrat : (1 + 166 / 1000000 : ℝ) ^ 2 * 2 * (x_z ^ 2 / 2 - x_z ^ 3 / 3 + x_z ^ 4 / 4) <
        x_z ^ 2 := by norm_num [x_z]
    have hmul : (1 + 166 / 1000000 : ℝ) ^ 2 * (2 * (x_z - Real.log (1 + x_z))) <
        (1 + 166 / 1000000 : ℝ) ^ 2 * 2 * (x_z ^ 2 / 2 - x_z ^ 3 / 3 + x_z ^ 4 / 4) := by
      nlinarith [show (0 : ℝ) < (1 + 166 / 1000000) ^ 2 by positivity]
    linarith)
  have h_lt : ξ_z < (168 / 1000000 : ℝ) := ex2_lt_of_sq hxz_pos (by norm_num) (by
    have hrat : x_z ^ 2 < (168 / 1000000 + 1 : ℝ) ^ 2 * 2 * (x_z ^ 2 / 2 - x_z ^ 3 / 3) := by
      norm_num [x_z]
    have hmul : (168 / 1000000 + 1 : ℝ) ^ 2 * 2 * (x_z ^ 2 / 2 - x_z ^ 3 / 3) <
        (168 / 1000000 + 1 : ℝ) ^ 2 * (2 * (x_z - Real.log (1 + x_z))) := by
      nlinarith [show (0 : ℝ) < (168 / 1000000 + 1) ^ 2 by positivity]
    linarith)
  have h_printed : 1 / 4 < exampleTwoLagrangeFn (1 + 5 / 10000) := by
    let x₁ : ℝ := 1 + 5 / 10000
    have hlog2 := Real.log_two_gt_d9.trans
      (Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num [x₁] : (2 : ℝ) < 1 + x₁))
    refine ex2_gt_of_sq (by norm_num [x₁]) (by norm_num) (by norm_num [x₁] at hlog2 ⊢; linarith)
  have hstrict1 : 0 < ξ_z := by simpa only [exampleTwoBase_apply] using hstrict.1
  have hstrict_rem : actualRemainder exampleTwoFn exampleTwoBase x_z =
      lagrangeRemainder exampleTwoFn exampleTwoBase ξ_z x_z := by
    simpa only [lagrangeApproxRemainder_apply, lagrangeRemainder_apply] using hstrict.2.2
  exact ⟨hstrict1, hstrict.2.1, hstrict_rem, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩,
    h_printed⟩

/-- Erratum counterexample for Section 4.2 (`prentice_jsc_arxiv.tex:238-240`): at the printed
`x_z = 1.0005` (`1 + 5 / 10000`), the unique positive Lagrange root `exampleTwoLagrangeFn x_z`
exceeds `1 / 4`, so no `ξ_z ∈ [0, 1 / 4]` (in particular not the printed `ξ_z = 1.67 × 10⁻⁴`)
satisfies `actualRemainder = lagrangeRemainder`. -/
theorem exampleTwo_printed_xz_counterexample :
    let x_z : ℝ := 1 + 5 / 10000
    1 / 4 < exampleTwoLagrangeFn x_z ∧
      ∀ ξ_z ∈ Icc (0 : ℝ) (1 / 4),
        actualRemainder exampleTwoFn exampleTwoBase x_z ≠
          lagrangeRemainder exampleTwoFn exampleTwoBase ξ_z x_z := by
  intro x_z
  have hlog2 : (0.6931471803 : ℝ) < Real.log (1 + x_z) :=
    Real.log_two_gt_d9.trans
      (Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num [x_z] : (2 : ℝ) < 1 + x_z))
  have hgt : 1 / 4 < exampleTwoLagrangeFn x_z :=
    ex2_gt_of_sq (by norm_num [x_z]) (by norm_num) (by norm_num [x_z] at hlog2 ⊢; linarith)
  refine ⟨hgt, fun ξ_z hξ heq ↦ ?_⟩
  have hξ_gt : -1 < ξ_z := by linarith [hξ.1]
  have h1ξ_pos : 0 < 1 + ξ_z := by linarith [hξ.1]
  have h1ξ_le : 1 + ξ_z ≤ 5 / 4 := by linarith [hξ.2]
  have hsq_le : (1 + ξ_z) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 :=
    sq_le_sq' (by linarith [hξ.1]) h1ξ_le
  simp only [actualRemainder_apply, firstOrderTaylor_apply, lagrangeRemainder_apply,
    exampleTwoBase_apply, exampleTwoFn_apply, add_zero, sub_zero, Real.log_one, zero_add,
    deriv_exampleTwoFn (by norm_num : (-1 : ℝ) < 0), inv_one, one_mul,
    iteratedDeriv_two_exampleTwoFn hξ_gt] at heq
  have hden : 2 * (1 + ξ_z) ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hmul : 2 * (1 + ξ_z) ^ 2 * (Real.log (1 + x_z) - x_z) = -(x_z ^ 2) := by
    calc
      2 * (1 + ξ_z) ^ 2 * (Real.log (1 + x_z) - x_z)
          = 2 * (1 + ξ_z) ^ 2 * (-((1 + ξ_z) ^ 2)⁻¹ / 2 * x_z ^ 2) := by rw [heq]
      _ = -(x_z ^ 2) := by field_simp [h1ξ_pos.ne']
  have hsub_pos : 0 < x_z - Real.log (1 + x_z) := zero_lt_sub_log_one_add (by norm_num [x_z])
  have hbound : (1 + ξ_z) ^ 2 * (2 * (x_z - Real.log (1 + x_z))) ≤
      (5 / 4 : ℝ) ^ 2 * (2 * (x_z - Real.log (1 + x_z))) :=
    mul_le_mul_of_nonneg_right hsq_le (by linarith)
  norm_num [x_z] at hlog2 hmul hbound
  linarith

end Papers.arxiv_2302_09216
