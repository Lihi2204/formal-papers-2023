/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Teresa Chiri, Kenneth D Czuprynski,
   Ludmil T Zikatanov, "Weakly coupled systems of eikonal equations in path-planning problems"
   (arXiv metadata title: "Weakly coupled systems of eikonal equations for autonomous vehicles"),
   arXiv:2310.02966v2, https://arxiv.org/abs/2310.02966v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2310_02966.Model
public import Papers.arxiv_2310_02966.Comparison

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Lattice
import TauCeti.Analysis.Calculus.Gradient

/-!
# Example 1: Non-Uniqueness and Aubry-Set Boundary Conditions (`arXiv:2310.02966v2`)

This module formalizes Section III, Example 1 (and the 1D system Eq. (7)) of `arXiv:2310.02966v2`
(see `RoadScenario.lean` for the Section V 2D autonomous-vehicle scenario):

- `example1Domain` (`(-1, 1)`), `example1RunningCost` (`2 |x|`), and
  `example1_aubrySet_eq_singleton` proving $\mathcal{A} = \{0\}$.
- `example1_smooth_isViscositySolution` proving $u_1(x) = u_2(x) = 1 - x^2$ is a viscosity
  solution with $u_i(\pm 1) = 0$.
- `example1_family_isViscositySolution` proving $u_1(x) = u_2(x) = \min(1 - x^2, x^2 + C)$ is a
  viscosity solution for every $C \in (0, 1)$ with $u_i(\pm 1) = 0$ and $u_i(0) = C$,
  establishing `example1_nonuniqueness_without_aubry_bc`.
- `example1_unique_with_aubry_bc` proving that prescribing $u_i(0) = \frac{1}{2}$ on
  $\mathcal{A} = \{0\}$ uniquely selects $\min(1 - x^2, x^2 + \frac{1}{2})$.
- `example1_no_solution_at_two` proving that prescribing $u_i(0) = 2$ on $\mathcal{A} = \{0\}$
  with $u_i(\pm 1) = 0$ admits no continuous viscosity solution.

## Main declarations

* `Papers.arxiv_2310_02966.example1Domain`, `Papers.arxiv_2310_02966.example1RunningCost`,
  `Papers.arxiv_2310_02966.example1FamilySol`,
  `Papers.arxiv_2310_02966.example1_aubrySet_eq_singleton`,
  `Papers.arxiv_2310_02966.example1_smooth_isViscositySolution`,
  `Papers.arxiv_2310_02966.example1_family_isViscositySolution`,
  `Papers.arxiv_2310_02966.example1_nonuniqueness_without_aubry_bc`,
  `Papers.arxiv_2310_02966.example1_unique_with_aubry_bc`,
  `Papers.arxiv_2310_02966.example1_no_solution_at_two`.

## Formalization notes

See `Errata.lean` (`errata_example1_sign`) and `README.md` (`## Formalization Notes`) for the sign
correction `min (1 - x^2) (x^2 + C)` versus `min (1 - x^2) (x^2 - C)` when $u_i(0) = \frac{1}{2}$
(`C = 1 / 2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_02966

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient

/-! ### 1. One-Dimensional Aubry-Set Boundary-Condition Example (Section III, Example 1) -/

section Example1

/-- One-dimensional open interval domain `(-1, 1)` for Example 1 (Eq. (7)). -/
@[expose, nolint defsWithUnderscore]
def example1Domain : Set ℝ := Set.Ioo (-1) 1

/-- Definitional unfolding of `example1Domain`. -/
theorem example1Domain_def : example1Domain = Set.Ioo (-1) 1 := rfl

/-- Running cost `K_1(x) = K_2(x) = 2 |x| ≥ 0` so that with `R = 0`,
`K_1(x) + λ(x) R(x) = K_2(x) + φ_2(x) R(x) = 2 |x| = F(x)` in Eq. (7). -/
@[expose, nolint defsWithUnderscore]
def example1RunningCost (x : ℝ) : ℝ := 2 * |x|

/-- Definitional unfolding of `example1RunningCost`. -/
theorem example1RunningCost_def (x : ℝ) : example1RunningCost x = 2 * |x| := rfl

/-- Piecewise-quadratic solution family `u_1(x) = u_2(x) = min (1 - x^2) (x^2 + C)` on `ℝ`. -/
@[expose, nolint defsWithUnderscore]
def example1FamilySol (C x : ℝ) : ℝ × ℝ :=
  (min (1 - x ^ 2) (x ^ 2 + C), min (1 - x ^ 2) (x ^ 2 + C))

/-- Definitional unfolding of `example1FamilySol`. -/
theorem example1FamilySol_def (C x : ℝ) :
    example1FamilySol C x = (min (1 - x ^ 2) (x ^ 2 + C), min (1 - x ^ 2) (x ^ 2 + C)) := rfl

/-- For Example 1 (Eq. (7)), the Aubry set $\mathcal{A}$ is the singleton `{0}`. -/
theorem example1_aubrySet_eq_singleton :
    aubrySet example1Domain example1RunningCost example1RunningCost
      (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) = {0} := by
  ext x
  simp only [mem_aubrySet_iff, example1Domain, example1RunningCost, mem_singleton_iff]
  refine ⟨fun ⟨_, h1, _⟩ ↦ abs_eq_zero.mp (by linarith [abs_nonneg x]), ?_⟩
  rintro rfl; norm_num

private lemma norm_gradient_one_sub_sq (x : ℝ) :
    ‖gradient (fun y : ℝ ↦ 1 - y ^ 2) x‖ = 2 * |x| := by
  have hd : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x := by
    simpa [mul_comm] using ((hasDerivAt_pow 2 x).const_sub (1 : ℝ))
  rw [TauCeti.norm_gradient_eq_norm_fderiv, hd.hasFDerivAt.fderiv,
    ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, abs_mul, abs_neg]
  norm_num

private lemma norm_gradient_sq_add (C x : ℝ) :
    ‖gradient (fun y : ℝ ↦ y ^ 2 + C) x‖ = 2 * |x| := by
  have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 + C) (2 * x) x := by
    simpa [mul_comm] using ((hasDerivAt_pow 2 x).add_const C)
  rw [TauCeti.norm_gradient_eq_norm_fderiv, hd.hasFDerivAt.fderiv,
    ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, abs_mul]
  norm_num

/-- The smooth parabola `u_1(x) = u_2(x) = 1 - x^2` is a viscosity solution of Example 1
(Eq. (7)) on `(-1, 1)` vanishing at `x = ±1`. -/
theorem example1_smooth_isViscositySolution :
    IsViscositySolution example1Domain (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0)
      example1RunningCost example1RunningCost (fun _ ↦ 1) (fun _ ↦ 1)
      (fun x ↦ (1 - x ^ 2, 1 - x ^ 2)) ∧
    (∀ x ∈ frontier example1Domain, (1 - x ^ 2, 1 - x ^ 2) = ((0 : ℝ), (0 : ℝ))) := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · have hdiff : DifferentiableOn ℝ (fun y : ℝ ↦ 1 - y ^ 2) example1Domain :=
      (differentiable_const _ |>.sub (differentiable_pow 2)).differentiableOn
    refine isViscositySolution_of_classical isOpen_Ioo hdiff hdiff (fun x _ ↦ ?_) (fun x _ ↦ ?_)
    · simp only [norm_gradient_one_sub_sq, example1RunningCost]; ring
    · simp only [norm_gradient_one_sub_sq, example1RunningCost]; ring
  · rw [example1Domain, frontier_Ioo (by norm_num : (-1 : ℝ) < 1)] at hx
    rcases hx with rfl | rfl <;> simp

private lemma example1FamilySol_comp_isSubsolution {C : ℝ} (hC : C ∈ Set.Ioo (0 : ℝ) 1)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {x : ℝ} (hx : x ∈ example1Domain)
    (hmax : IsLocalMaxOn (fun y ↦ min (1 - y ^ 2) (y ^ 2 + C) - φ y) example1Domain x) :
    ‖gradient φ x‖ * 1 + 1 * min (1 - x ^ 2) (x ^ 2 + C) ≤
      example1RunningCost x + 1 * 0 + 1 * min (1 - x ^ 2) (x ^ 2 + C) := by
  have h1C_pos : 0 < (1 - C) / 2 := by linarith [hC.2]
  let r : ℝ := Real.sqrt ((1 - C) / 2)
  have hr_sq : r ^ 2 = (1 - C) / 2 := Real.sq_sqrt (le_of_lt h1C_pos)
  have hmax_nhds : IsLocalMax (fun y ↦ min (1 - y ^ 2) (y ^ 2 + C) - φ y) x := by
    rw [IsLocalMaxOn, example1Domain, nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hx)] at hmax
    exact hmax
  rcases lt_trichotomy (x ^ 2) (r ^ 2) with hlt | heq | hgt
  · have hev : (fun y ↦ min (1 - y ^ 2) (y ^ 2 + C) - φ y) =ᶠ[𝓝 x]
        (fun y ↦ y ^ 2 + C - φ y) :=
      Filter.eventually_of_mem ((isOpen_lt (continuous_pow 2) continuous_const).mem_nhds hlt)
        fun y (hy : y ^ 2 < r ^ 2) ↦ by
          dsimp only; rw [min_eq_right (by linarith)]
    have hd : HasDerivAt (fun y ↦ y ^ 2 + C) (2 * x) x := by
      simpa [mul_comm] using ((hasDerivAt_pow 2 x).add_const C)
    have hmax' : IsLocalMax (fun y ↦ y ^ 2 + C - φ y) x := by
      filter_upwards [hmax_nhds, hev] with y hy1 hy2
      rw [hy2, min_eq_right (by linarith)] at hy1; exact hy1
    have hf0 := hmax'.fderiv_eq_zero
    have hfeq : fderiv ℝ φ x = fderiv ℝ (fun y ↦ y ^ 2 + C) x := by
      have hsub : fderiv ℝ (fun y ↦ y ^ 2 + C - φ y) x =
          fderiv ℝ (fun y ↦ y ^ 2 + C) x - fderiv ℝ φ x :=
        (hd.differentiableAt.hasFDerivAt.sub (hφ.differentiable one_ne_zero x).hasFDerivAt).fderiv
      exact (sub_eq_zero.mp (hsub.symm.trans hf0)).symm
    have hgrad : ‖gradient φ x‖ = 2 * |x| := by
      rw [TauCeti.norm_gradient_eq_norm_fderiv, hfeq, ← TauCeti.norm_gradient_eq_norm_fderiv,
        norm_gradient_sq_add]
    simp only [hgrad, example1RunningCost]; linarith
  · have h2x2 : 2 * x ^ 2 = 1 - C := by linarith [heq, hr_sq]
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hmax_nhds
    have hφ_deriv : HasDerivAt φ (deriv φ x) x := (hφ.differentiable one_ne_zero x).hasDerivAt
    have hslope := hasDerivAt_iff_tendsto_slope.mp hφ_deriv
    have hx_ne : x ≠ 0 := by intro h0; subst h0; simp at heq; linarith
    have hx_val1 : min (1 - x ^ 2) (x ^ 2 + C) = x ^ 2 + C := min_eq_right (by linarith)
    have hx_val2 : min (1 - x ^ 2) (x ^ 2 + C) = 1 - x ^ 2 := min_eq_left (by linarith)
    have habs_le : |deriv φ x| ≤ 2 * |x| := by
      rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
      · let u : ℕ → ℝ := fun n ↦ (-x) / ((n : ℝ) + 4)
        have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦ by
          have : 0 < -x := neg_pos.mpr hx_neg
          dsimp only [u]; positivity
        have hu_le : ∀ n : ℕ, u n ≤ (-x) / 4 := fun n ↦ by
          dsimp only [u]
          exact div_le_div_of_nonneg_left (by linarith) (by norm_num)
            (by linarith [show (0 : ℝ) ≤ n by positivity])
        have hu_lim : Tendsto u atTop (𝓝 0) := by
          simpa [u] using tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hev_δ : ∀ᶠ n : ℕ in atTop, u n < δ := hu_lim.eventually (Iio_mem_nhds hδ)
        have h_rslope :
            Tendsto (fun n : ℕ ↦ (φ (x + u n) - φ x) / u n) atTop (𝓝 (deriv φ x)) := by
          have hlim_nhds : Tendsto (fun n : ℕ ↦ x + u n) atTop (𝓝[≠] x) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨by simpa using tendsto_const_nhds.add hu_lim, Eventually.of_forall fun n ↦ ?_⟩
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left]
            exact ne_of_gt (hu_pos n)
          simpa [Function.comp_def, slope_def_field, add_sub_cancel_left] using
            hslope.comp hlim_nhds
        have h_lslope :
            Tendsto (fun n : ℕ ↦ (φ (x - u n) - φ x) / (-u n)) atTop (𝓝 (deriv φ x)) := by
          have hlim_nhds : Tendsto (fun n : ℕ ↦ x - u n) atTop (𝓝[≠] x) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨by simpa using tendsto_const_nhds.sub hu_lim, Eventually.of_forall fun n ↦ ?_⟩
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff, sub_eq_self]
            exact ne_of_gt (hu_pos n)
          simpa [Function.comp_def, slope_def_field, sub_sub_cancel_left] using
            hslope.comp hlim_nhds
        have h_lo : 2 * x ≤ deriv φ x := by
          have ht1 : Tendsto (fun n : ℕ ↦ 2 * x + u n) atTop (𝓝 (2 * x)) := by
            simpa using tendsto_const_nhds.add hu_lim
          refine le_of_tendsto_of_tendsto ht1 h_rslope (hev_δ.mono fun n hn ↦ ?_)
          have hb := hball (y := x + u n)
            (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (hu_pos n)]; exact hn)
          dsimp only at hb; rw [hx_val1] at hb
          have hmin1 : (x + u n) ^ 2 + C ≤ min (1 - (x + u n) ^ 2) ((x + u n) ^ 2 + C) :=
            le_min (by nlinarith [hu_pos n, hu_le n, h2x2]) le_rfl
          have hmul : (2 * x + u n) * u n ≤ φ (x + u n) - φ x := by nlinarith
          exact (le_div_iff₀ (hu_pos n)).mpr hmul
        have h_hi : deriv φ x ≤ -2 * x := by
          have ht2 : Tendsto (fun n : ℕ ↦ 2 * x - u n) atTop (𝓝 (2 * x)) := by
            simpa using tendsto_const_nhds.sub hu_lim
          have hle2 : 2 * x ≤ -deriv φ x := by
            refine le_of_tendsto_of_tendsto ht2 h_lslope.neg (hev_δ.mono fun n hn ↦ ?_)
            have hb := hball (y := x - u n)
              (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (hu_pos n)]; exact hn)
            dsimp only at hb; rw [hx_val2] at hb
            have hmin2 : 1 - (x - u n) ^ 2 ≤ min (1 - (x - u n) ^ 2) ((x - u n) ^ 2 + C) :=
              le_min le_rfl (by nlinarith [hu_pos n, hu_le n, h2x2])
            have hmul : (2 * x - u n) * u n ≤ φ (x - u n) - φ x := by nlinarith
            have hdiv : 2 * x - u n ≤ (φ (x - u n) - φ x) / u n := (le_div_iff₀ (hu_pos n)).mpr hmul
            have hneg_div : (φ (x - u n) - φ x) / (-u n) = -((φ (x - u n) - φ x) / u n) := by
              rw [div_neg]
            linarith
          linarith
        rw [abs_of_neg hx_neg, abs_le]; constructor <;> linarith
      · let u : ℕ → ℝ := fun n ↦ x / ((n : ℝ) + 4)
        have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦ by dsimp only [u]; positivity
        have hu_le : ∀ n : ℕ, u n ≤ x / 4 := fun n ↦ by
          dsimp only [u]
          exact div_le_div_of_nonneg_left (by linarith) (by norm_num)
            (by linarith [show (0 : ℝ) ≤ n by positivity])
        have hu_lim : Tendsto u atTop (𝓝 0) := by
          simpa [u] using tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hev_δ : ∀ᶠ n : ℕ in atTop, u n < δ := hu_lim.eventually (Iio_mem_nhds hδ)
        have h_rslope :
            Tendsto (fun n : ℕ ↦ (φ (x + u n) - φ x) / u n) atTop (𝓝 (deriv φ x)) := by
          have hlim_nhds : Tendsto (fun n : ℕ ↦ x + u n) atTop (𝓝[≠] x) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨by simpa using tendsto_const_nhds.add hu_lim, Eventually.of_forall fun n ↦ ?_⟩
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left]
            exact ne_of_gt (hu_pos n)
          simpa [Function.comp_def, slope_def_field, add_sub_cancel_left] using
            hslope.comp hlim_nhds
        have h_lslope :
            Tendsto (fun n : ℕ ↦ (φ (x - u n) - φ x) / (-u n)) atTop (𝓝 (deriv φ x)) := by
          have hlim_nhds : Tendsto (fun n : ℕ ↦ x - u n) atTop (𝓝[≠] x) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨by simpa using tendsto_const_nhds.sub hu_lim, Eventually.of_forall fun n ↦ ?_⟩
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff, sub_eq_self]
            exact ne_of_gt (hu_pos n)
          simpa [Function.comp_def, slope_def_field, sub_sub_cancel_left] using
            hslope.comp hlim_nhds
        have h_lo : -2 * x ≤ deriv φ x := by
          have ht1 : Tendsto (fun n : ℕ ↦ -2 * x - u n) atTop (𝓝 (-2 * x)) := by
            simpa using tendsto_const_nhds.sub hu_lim
          refine le_of_tendsto_of_tendsto ht1 h_rslope (hev_δ.mono fun n hn ↦ ?_)
          have hb := hball (y := x + u n)
            (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (hu_pos n)]; exact hn)
          dsimp only at hb; rw [hx_val2] at hb
          have hmin1 : 1 - (x + u n) ^ 2 ≤ min (1 - (x + u n) ^ 2) ((x + u n) ^ 2 + C) :=
            le_min le_rfl (by nlinarith [hu_pos n, hu_le n, h2x2])
          have hmul : (-2 * x - u n) * u n ≤ φ (x + u n) - φ x := by nlinarith
          exact (le_div_iff₀ (hu_pos n)).mpr hmul
        have h_hi : deriv φ x ≤ 2 * x := by
          have ht2 : Tendsto (fun n : ℕ ↦ -2 * x + u n) atTop (𝓝 (-2 * x)) := by
            simpa using tendsto_const_nhds.add hu_lim
          have hle2 : -2 * x ≤ -deriv φ x := by
            refine le_of_tendsto_of_tendsto ht2 h_lslope.neg (hev_δ.mono fun n hn ↦ ?_)
            have hb := hball (y := x - u n)
              (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (hu_pos n)]; exact hn)
            dsimp only at hb; rw [hx_val1] at hb
            have hmin2 : (x - u n) ^ 2 + C ≤ min (1 - (x - u n) ^ 2) ((x - u n) ^ 2 + C) :=
              le_min (by nlinarith [hu_pos n, hu_le n, h2x2]) le_rfl
            have hmul : (-2 * x + u n) * u n ≤ φ (x - u n) - φ x := by nlinarith
            have hdiv : -2 * x + u n ≤ (φ (x - u n) - φ x) / u n :=
              (le_div_iff₀ (hu_pos n)).mpr hmul
            have hneg_div : (φ (x - u n) - φ x) / (-u n) = -((φ (x - u n) - φ x) / u n) := by
              rw [div_neg]
            linarith
          linarith
        rw [abs_of_pos hx_pos, abs_le]; constructor <;> linarith
    have hgrad : ‖gradient φ x‖ = |deriv φ x| := by
      rw [TauCeti.norm_gradient_eq_norm_fderiv, hφ_deriv.hasFDerivAt.fderiv,
        ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]
    simp only [hgrad, example1RunningCost]; linarith
  · have hev : (fun y ↦ min (1 - y ^ 2) (y ^ 2 + C) - φ y) =ᶠ[𝓝 x]
        (fun y ↦ 1 - y ^ 2 - φ y) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_pow 2)).mem_nhds hgt)
        fun y (hy : r ^ 2 < y ^ 2) ↦ by
          dsimp only; rw [min_eq_left (by linarith)]
    have hd : HasDerivAt (fun y ↦ 1 - y ^ 2) (-2 * x) x := by
      simpa [mul_comm] using ((hasDerivAt_pow 2 x).const_sub (1 : ℝ))
    have hmax' : IsLocalMax (fun y ↦ 1 - y ^ 2 - φ y) x := by
      filter_upwards [hmax_nhds, hev] with y hy1 hy2
      rw [hy2, min_eq_left (by linarith)] at hy1; exact hy1
    have hf0 := hmax'.fderiv_eq_zero
    have hfeq : fderiv ℝ φ x = fderiv ℝ (fun y ↦ 1 - y ^ 2) x := by
      have hsub : fderiv ℝ (fun y ↦ 1 - y ^ 2 - φ y) x =
          fderiv ℝ (fun y ↦ 1 - y ^ 2) x - fderiv ℝ φ x :=
        (hd.differentiableAt.hasFDerivAt.sub (hφ.differentiable one_ne_zero x).hasFDerivAt).fderiv
      exact (sub_eq_zero.mp (hsub.symm.trans hf0)).symm
    have hgrad : ‖gradient φ x‖ = 2 * |x| := by
      rw [TauCeti.norm_gradient_eq_norm_fderiv, hfeq, ← TauCeti.norm_gradient_eq_norm_fderiv,
        norm_gradient_one_sub_sq]
    simp only [hgrad, example1RunningCost]; linarith

private lemma example1FamilySol_comp_isSupersolution {C : ℝ} (hC : C ∈ Set.Ioo (0 : ℝ) 1)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {x : ℝ} (hx : x ∈ example1Domain)
    (hmin : IsLocalMinOn (fun y ↦ min (1 - y ^ 2) (y ^ 2 + C) - φ y) example1Domain x) :
    example1RunningCost x + 1 * 0 + 1 * min (1 - x ^ 2) (x ^ 2 + C) ≤
      ‖gradient φ x‖ * 1 + 1 * min (1 - x ^ 2) (x ^ 2 + C) := by
  have h1C_pos : 0 < (1 - C) / 2 := by linarith [hC.2]
  let r : ℝ := Real.sqrt ((1 - C) / 2)
  have hr_sq : r ^ 2 = (1 - C) / 2 := Real.sq_sqrt (le_of_lt h1C_pos)
  have hmin_nhds : IsLocalMin (fun y ↦ min (1 - y ^ 2) (y ^ 2 + C) - φ y) x := by
    rw [IsLocalMinOn, example1Domain, nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hx)] at hmin
    exact hmin
  rcases lt_trichotomy (x ^ 2) (r ^ 2) with hlt | heq | hgt
  · have hev : (fun y ↦ min (1 - y ^ 2) (y ^ 2 + C) - φ y) =ᶠ[𝓝 x]
        (fun y ↦ y ^ 2 + C - φ y) :=
      Filter.eventually_of_mem ((isOpen_lt (continuous_pow 2) continuous_const).mem_nhds hlt)
        fun y (hy : y ^ 2 < r ^ 2) ↦ by
          dsimp only; rw [min_eq_right (by linarith)]
    have hd : HasDerivAt (fun y ↦ y ^ 2 + C) (2 * x) x := by
      simpa [mul_comm] using ((hasDerivAt_pow 2 x).add_const C)
    have hmin' : IsLocalMin (fun y ↦ y ^ 2 + C - φ y) x := by
      filter_upwards [hmin_nhds, hev] with y hy1 hy2
      rw [hy2, min_eq_right (by linarith)] at hy1; exact hy1
    have hf0 := hmin'.fderiv_eq_zero
    have hfeq : fderiv ℝ φ x = fderiv ℝ (fun y ↦ y ^ 2 + C) x := by
      have hsub : fderiv ℝ (fun y ↦ y ^ 2 + C - φ y) x =
          fderiv ℝ (fun y ↦ y ^ 2 + C) x - fderiv ℝ φ x :=
        (hd.differentiableAt.hasFDerivAt.sub (hφ.differentiable one_ne_zero x).hasFDerivAt).fderiv
      exact (sub_eq_zero.mp (hsub.symm.trans hf0)).symm
    have hgrad : ‖gradient φ x‖ = 2 * |x| := by
      rw [TauCeti.norm_gradient_eq_norm_fderiv, hfeq, ← TauCeti.norm_gradient_eq_norm_fderiv,
        norm_gradient_sq_add]
    simp only [hgrad, example1RunningCost]; linarith
  · exfalso
    have h2x2 : 2 * x ^ 2 = 1 - C := by linarith [heq, hr_sq]
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hmin_nhds
    have hφ_diff : DifferentiableAt ℝ φ x := hφ.differentiable one_ne_zero x
    have hx_ne : x ≠ 0 := by intro h0; subst h0; simp at heq; linarith
    have hx_val : min (1 - x ^ 2) (x ^ 2 + C) = 1 - x ^ 2 := min_eq_left (by linarith)
    rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
    · have hlim := hasDerivAt_iff_tendsto_slope.mp hφ_diff.hasDerivAt
      rw [Metric.tendsto_nhdsWithin_nhds] at hlim
      obtain ⟨δ₃, hδ₃, hball₃⟩ := hlim ((-x) / 2) (by linarith)
      let u : ℝ := min (min (δ / 2) (δ₃ / 2)) ((-x) / 2)
      have hu_pos : 0 < u := by
        have : 0 < (-x) / 2 := by linarith
        positivity
      have hu_lt_δ : u < δ := lt_of_le_of_lt (min_le_left _ _)
        (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
      have hu_lt_δ₃ : u < δ₃ := lt_of_le_of_lt (min_le_left _ _)
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₃))
      have hu_le : u ≤ (-x) / 2 := min_le_right _ _
      have hu1 := hball (y := x + u)
        (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hu_pos]; exact hu_lt_δ)
      have hu2 := hball (y := x - u)
        (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hu_pos]; exact hu_lt_δ)
      dsimp only at hu1 hu2; rw [hx_val] at hu1 hu2
      have hle1u : min (1 - (x + u) ^ 2) ((x + u) ^ 2 + C) ≤ (x + u) ^ 2 + C := min_le_right _ _
      have hle2u : min (1 - (x - u) ^ 2) ((x - u) ^ 2 + C) ≤ 1 - (x - u) ^ 2 := min_le_left _ _
      have hd1 := hball₃ (x := x + u) (by intro h; simp at h; linarith)
        (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hu_pos]; exact hu_lt_δ₃)
      have hd2 := hball₃ (x := x - u) (by intro h; simp at h; linarith)
        (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hu_pos]; exact hu_lt_δ₃)
      rw [Real.dist_eq, slope_def_field, add_sub_cancel_left] at hd1
      rw [Real.dist_eq, slope_def_field, sub_sub_cancel_left] at hd2
      have hφu1 : -((-x) / 2 * u) ≤ φ (x + u) - φ x - deriv φ x * u := by
        have h1 : -((-x) / 2) ≤ (φ (x + u) - φ x) / u - deriv φ x := (abs_lt.mp hd1).1.le
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hu_pos)
        rwa [neg_mul, sub_mul, div_mul_cancel₀ _ (ne_of_gt hu_pos)] at h2
      have hφu2 : -((-x) / 2 * u) ≤ φ (x - u) - φ x + deriv φ x * u := by
        have hpos' : -((-x) / 2) ≤ (φ (x - u) - φ x) / u + deriv φ x := by
          have : (φ (x - u) - φ x) / (-u) - deriv φ x ≤ (-x) / 2 :=
            (le_abs_self _).trans (le_of_lt hd2)
          rw [div_neg] at this; linarith
        have h2 := mul_le_mul_of_nonneg_right hpos' (le_of_lt hu_pos)
        rwa [neg_mul, add_mul, div_mul_cancel₀ _ (ne_of_gt hu_pos)] at h2
      have hdrop_u : 4 * (-x) * u ≤ (-x) * u := by
        have hsum : (1 - x ^ 2 - φ x) + (1 - x ^ 2 - φ x) +
            (-((-x) / 2 * u)) + (-((-x) / 2 * u)) ≤
            ((x + u) ^ 2 + C - φ (x + u)) + (1 - (x - u) ^ 2 - φ (x - u)) +
            (φ (x + u) - φ x - deriv φ x * u) + (φ (x - u) - φ x + deriv φ x * u) := by
          linarith only [hu1, hle1u, hu2, hle2u, hφu1, hφu2]
        have hid1 : (1 - x ^ 2 - φ x) + (1 - x ^ 2 - φ x) +
            (-((-x) / 2 * u)) + (-((-x) / 2 * u)) =
            (1 + C) + (1 - C - 2 * x ^ 2) - 2 * φ x - (-x) * u := by ring
        have hid2 : ((x + u) ^ 2 + C - φ (x + u)) + (1 - (x - u) ^ 2 - φ (x - u)) +
            (φ (x + u) - φ x - deriv φ x * u) + (φ (x - u) - φ x + deriv φ x * u) =
            (1 + C) - 4 * (-x) * u - 2 * φ x := by ring
        rw [hid1, hid2, h2x2] at hsum
        linarith only [hsum]
      nlinarith [hu_pos, hu_le]
    · have hlim := hasDerivAt_iff_tendsto_slope.mp hφ_diff.hasDerivAt
      rw [Metric.tendsto_nhdsWithin_nhds] at hlim
      obtain ⟨δ₃, hδ₃, hball₃⟩ := hlim (x / 2) (by linarith)
      let u : ℝ := min (min (δ / 2) (δ₃ / 2)) (x / 2)
      have hu_pos : 0 < u := by positivity
      have hu_lt_δ : u < δ := lt_of_le_of_lt (min_le_left _ _)
        (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
      have hu_lt_δ₃ : u < δ₃ := lt_of_le_of_lt (min_le_left _ _)
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₃))
      have hu_le : u ≤ x / 2 := min_le_right _ _
      have hu1 := hball (y := x + u)
        (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hu_pos]; exact hu_lt_δ)
      have hu2 := hball (y := x - u)
        (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hu_pos]; exact hu_lt_δ)
      dsimp only at hu1 hu2; rw [hx_val] at hu1 hu2
      have hle1u : min (1 - (x + u) ^ 2) ((x + u) ^ 2 + C) ≤ 1 - (x + u) ^ 2 := min_le_left _ _
      have hle2u : min (1 - (x - u) ^ 2) ((x - u) ^ 2 + C) ≤ (x - u) ^ 2 + C := min_le_right _ _
      have hd1 := hball₃ (x := x + u) (by intro h; simp at h; linarith)
        (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hu_pos]; exact hu_lt_δ₃)
      have hd2 := hball₃ (x := x - u) (by intro h; simp at h; linarith)
        (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hu_pos]; exact hu_lt_δ₃)
      rw [Real.dist_eq, slope_def_field, add_sub_cancel_left] at hd1
      rw [Real.dist_eq, slope_def_field, sub_sub_cancel_left] at hd2
      have hφu1 : -(x / 2 * u) ≤ φ (x + u) - φ x - deriv φ x * u := by
        have h1 : -(x / 2) ≤ (φ (x + u) - φ x) / u - deriv φ x := (abs_lt.mp hd1).1.le
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hu_pos)
        rwa [neg_mul, sub_mul, div_mul_cancel₀ _ (ne_of_gt hu_pos)] at h2
      have hφu2 : -(x / 2 * u) ≤ φ (x - u) - φ x + deriv φ x * u := by
        have hpos' : -(x / 2) ≤ (φ (x - u) - φ x) / u + deriv φ x := by
          have : (φ (x - u) - φ x) / (-u) - deriv φ x ≤ x / 2 :=
            (le_abs_self _).trans (le_of_lt hd2)
          rw [div_neg] at this; linarith
        have h2 := mul_le_mul_of_nonneg_right hpos' (le_of_lt hu_pos)
        rwa [neg_mul, add_mul, div_mul_cancel₀ _ (ne_of_gt hu_pos)] at h2
      have hdrop_u : 4 * x * u ≤ x * u := by
        have hsum : (1 - x ^ 2 - φ x) + (1 - x ^ 2 - φ x) +
            (-(x / 2 * u)) + (-(x / 2 * u)) ≤
            (1 - (x + u) ^ 2 - φ (x + u)) + ((x - u) ^ 2 + C - φ (x - u)) +
            (φ (x + u) - φ x - deriv φ x * u) + (φ (x - u) - φ x + deriv φ x * u) := by
          linarith only [hu1, hle1u, hu2, hle2u, hφu1, hφu2]
        have hid1 : (1 - x ^ 2 - φ x) + (1 - x ^ 2 - φ x) +
            (-(x / 2 * u)) + (-(x / 2 * u)) =
            (1 + C) + (1 - C - 2 * x ^ 2) - 2 * φ x - x * u := by ring
        have hid2 : (1 - (x + u) ^ 2 - φ (x + u)) + ((x - u) ^ 2 + C - φ (x - u)) +
            (φ (x + u) - φ x - deriv φ x * u) + (φ (x - u) - φ x + deriv φ x * u) =
            (1 + C) - 4 * x * u - 2 * φ x := by ring
        rw [hid1, hid2, h2x2] at hsum
        linarith only [hsum]
      nlinarith [hx_pos, hu_pos]
  · have hx_eq : min (1 - x ^ 2) (x ^ 2 + C) = 1 - x ^ 2 := min_eq_left (by linarith)
    have hev : (fun y ↦ min (1 - y ^ 2) (y ^ 2 + C) - φ y) =ᶠ[𝓝 x]
        (fun y ↦ 1 - y ^ 2 - φ y) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_pow 2)).mem_nhds hgt)
        fun y (hy : r ^ 2 < y ^ 2) ↦ by
          dsimp only; rw [min_eq_left (by linarith)]
    have hd : HasDerivAt (fun y ↦ 1 - y ^ 2) (-2 * x) x := by
      simpa [mul_comm] using ((hasDerivAt_pow 2 x).const_sub (1 : ℝ))
    have hmin' : IsLocalMin (fun y ↦ 1 - y ^ 2 - φ y) x := by
      filter_upwards [hmin_nhds, hev] with y hy1 hy2
      rw [hy2, hx_eq] at hy1; exact hy1
    have hf0 := hmin'.fderiv_eq_zero
    have hfeq : fderiv ℝ φ x = fderiv ℝ (fun y ↦ 1 - y ^ 2) x := by
      have hsub : fderiv ℝ (fun y ↦ 1 - y ^ 2 - φ y) x =
          fderiv ℝ (fun y ↦ 1 - y ^ 2) x - fderiv ℝ φ x :=
        (hd.differentiableAt.hasFDerivAt.sub (hφ.differentiable one_ne_zero x).hasFDerivAt).fderiv
      exact (sub_eq_zero.mp (hsub.symm.trans hf0)).symm
    have hgrad : ‖gradient φ x‖ = 2 * |x| := by
      rw [TauCeti.norm_gradient_eq_norm_fderiv, hfeq, ← TauCeti.norm_gradient_eq_norm_fderiv,
        norm_gradient_one_sub_sq]
    simp only [hgrad, example1RunningCost]; linarith

/-- For every `C ∈ (0, 1)`,
`example1FamilySol C x = (min (1 - x^2) (x^2 + C), min (1 - x^2) (x^2 + C))` is a viscosity
solution of Example 1 (Eq. (7)) on `(-1, 1)` vanishing at `x = ±1` and taking value `(C, C)`
at `0 ∈ aubrySet`. -/
theorem example1_family_isViscositySolution {C : ℝ} (hC : C ∈ Set.Ioo (0 : ℝ) 1) :
    IsViscositySolution example1Domain (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0)
      example1RunningCost example1RunningCost (fun _ ↦ 1) (fun _ ↦ 1) (example1FamilySol C) ∧
    (∀ x ∈ frontier example1Domain, example1FamilySol C x = ((0 : ℝ), (0 : ℝ))) ∧
    example1FamilySol C 0 = (C, C) := by
  refine ⟨⟨⟨fun _ hφ _ hx hmax ↦ example1FamilySol_comp_isSubsolution hC hφ hx hmax,
    fun _ hφ _ hx hmax ↦ example1FamilySol_comp_isSubsolution hC hφ hx hmax⟩,
    ⟨fun _ hφ _ hx hmin ↦ example1FamilySol_comp_isSupersolution hC hφ hx hmin,
    fun _ hφ _ hx hmin ↦ example1FamilySol_comp_isSupersolution hC hφ hx hmin⟩⟩,
    fun x hx ↦ ?_, ?_⟩
  · rw [example1Domain, frontier_Ioo (by norm_num : (-1 : ℝ) < 1)] at hx
    rcases hx with rfl | rfl <;>
      simp [example1FamilySol, min_eq_left (by linarith [hC.1, hC.2] : (0 : ℝ) ≤ 1 + C)]
  · simp [example1FamilySol, min_eq_right (by linarith [hC.2] : C ≤ 1)]

/-- Without prescribing a boundary condition on $\mathcal{A} = \{0\}$, Example 1 (Eq. (7))
admits multiple distinct continuous viscosity solutions satisfying `u(±1) = (0, 0)`. -/
theorem example1_nonuniqueness_without_aubry_bc :
    ∃ u v : ℝ → ℝ × ℝ,
      ContinuousOn u (closure example1Domain) ∧
      ContinuousOn v (closure example1Domain) ∧
      IsViscositySolution example1Domain (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0)
        example1RunningCost example1RunningCost (fun _ ↦ 1) (fun _ ↦ 1) u ∧
      IsViscositySolution example1Domain (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0)
        example1RunningCost example1RunningCost (fun _ ↦ 1) (fun _ ↦ 1) v ∧
      (∀ x ∈ frontier example1Domain, u x = ((0 : ℝ), (0 : ℝ))) ∧
      (∀ x ∈ frontier example1Domain, v x = ((0 : ℝ), (0 : ℝ))) ∧
      u ≠ v := by
  obtain ⟨hu_visc, hu_bc⟩ := example1_smooth_isViscositySolution
  obtain ⟨hv_visc, hv_bc, hv0⟩ := example1_family_isViscositySolution
    (C := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
  refine ⟨fun x ↦ (1 - x ^ 2, 1 - x ^ 2), example1FamilySol (1 / 2),
    ((continuous_const.sub (continuous_pow 2)).prodMk
      (continuous_const.sub (continuous_pow 2))).continuousOn,
    (((continuous_const.sub (continuous_pow 2)).min
        ((continuous_pow 2).add continuous_const)).prodMk
      ((continuous_const.sub (continuous_pow 2)).min
        ((continuous_pow 2).add continuous_const))).continuousOn,
    hu_visc, hv_visc, hu_bc, hv_bc, fun h ↦ ?_⟩
  have h0 := congrFun h 0
  rw [hv0] at h0
  norm_num at h0

private lemma example1_max_le_sol {u : ℝ → ℝ × ℝ}
    (hu_cont : ContinuousOn u (Set.Icc (-1 : ℝ) 1))
    (hu_sub : IsViscositySubsolution example1Domain (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0)
      example1RunningCost example1RunningCost (fun _ ↦ 1) (fun _ ↦ 1) u)
    (hu_neg1 : u (-1) = ((0 : ℝ), (0 : ℝ))) (hu_one : u 1 = ((0 : ℝ), (0 : ℝ)))
    (hu_zero : u 0 = ((1 / 2 : ℝ), (1 / 2 : ℝ))) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      max (u x).1 (u x).2 ≤ min (1 - x ^ 2) (x ^ 2 + 1 / 2) := by
  let w : ℝ → ℝ := fun x ↦ max (u x).1 (u x).2
  have hw_cont : ContinuousOn w (Set.Icc (-1 : ℝ) 1) :=
    (continuous_fst.comp_continuousOn hu_cont).sup (continuous_snd.comp_continuousOn hu_cont)
  have hw_slope : ∀ {φ : ℝ → ℝ}, ContDiff ℝ 1 φ → ∀ {x₀ : ℝ}, x₀ ∈ example1Domain →
      IsLocalMaxOn (fun y ↦ w y - φ y) example1Domain x₀ → ‖gradient φ x₀‖ ≤ 2 * |x₀| := by
    intro φ hφ x₀ hx₀ hmax
    by_cases h12 : (u x₀).2 ≤ (u x₀).1
    · have hmax1 : IsLocalMaxOn (fun y ↦ (u y).1 - φ y) example1Domain x₀ := by
        filter_upwards [hmax] with y hy
        have h1 : (u y).1 - φ y ≤ w y - φ y := sub_le_sub_right (le_max_left _ _) _
        have h2 : w x₀ - φ x₀ = (u x₀).1 - φ x₀ := by simp [w, max_eq_left h12]
        linarith
      have hs := hu_sub.1 φ hφ x₀ hx₀ hmax1
      simp only [example1RunningCost] at hs; linarith
    · have hmax2 : IsLocalMaxOn (fun y ↦ (u y).2 - φ y) example1Domain x₀ := by
        filter_upwards [hmax] with y hy
        have h1 : (u y).2 - φ y ≤ w y - φ y := sub_le_sub_right (le_max_right _ _) _
        have h2 : w x₀ - φ x₀ = (u x₀).2 - φ x₀ := by
          simp [w, max_eq_right (le_of_lt (not_le.mp h12))]
        linarith
      have hs := hu_sub.2 φ hφ x₀ hx₀ hmax2
      simp only [example1RunningCost] at hs; linarith
  have hw_quad_pos : ∀ {ε : ℝ}, 0 < ε → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      w x ≤ x ^ 2 + 1 / 2 + ε * x := by
    intro ε hε
    let φ : ℝ → ℝ := fun y ↦ y ^ 2 + 1 / 2 + ε * y
    have hcont : ContinuousOn (fun y ↦ w y - φ y) (Set.Icc (0 : ℝ) 1) :=
      (hw_cont.mono (Set.Icc_subset_Icc_left (by norm_num))).sub
        (((continuous_pow 2).add continuous_const).add
          (continuous_const.mul continuous_id)).continuousOn
    obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
      ⟨(0 : ℝ), le_rfl, zero_le_one⟩ hcont
    have hx₀_ne0 : x₀ ≠ 0 → False := fun hne0 ↦ by
      have hx₀_ne1 : x₀ ≠ 1 := by
        intro h1; have h0 := hmax (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
        simp only [Set.mem_ofPred_eq, w, φ, h1, hu_one, hu_zero] at h0; norm_num at h0; linarith
      have hx₀_int : x₀ ∈ example1Domain :=
        ⟨by linarith [lt_of_le_of_ne hx₀.1 (Ne.symm hne0)], lt_of_le_of_ne hx₀.2 hx₀_ne1⟩
      have hloc : IsLocalMaxOn (fun y ↦ w y - φ y) example1Domain x₀ := by
        rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
        filter_upwards [isOpen_Ioo.mem_nhds
          ⟨lt_of_le_of_ne hx₀.1 (Ne.symm hne0), lt_of_le_of_ne hx₀.2 hx₀_ne1⟩] with y hy _
        exact hmax ⟨le_of_lt hy.1, le_of_lt hy.2⟩
      have hφ_cd : ContDiff ℝ 1 φ :=
        ((contDiff_id.pow 2).add contDiff_const).add (contDiff_const.mul contDiff_id)
      have hd : HasDerivAt φ (2 * x₀ + ε) x₀ :=
        (((hasDerivAt_pow 2 x₀).add_const (1 / 2 : ℝ)).add
          ((hasDerivAt_id x₀).const_mul ε)).congr_deriv (by simp)
      have hgrad : ‖gradient φ x₀‖ = 2 * x₀ + ε := by
        rw [TauCeti.norm_gradient_eq_norm_fderiv, hd.hasFDerivAt.fderiv,
          ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs,
          abs_of_pos (by linarith [hx₀.1])]
      have hsl := hw_slope hφ_cd hx₀_int hloc
      rw [hgrad, abs_of_nonneg hx₀.1] at hsl; linarith
    have hx₀_eq0 : x₀ = 0 := by_contra hx₀_ne0
    intro x hx
    have hle := hmax hx
    simp only [Set.mem_ofPred_eq, w, φ, hx₀_eq0, hu_zero] at hle
    norm_num at hle; exact max_le hle.1 hle.2
  have hw_quad_neg : ∀ {ε : ℝ}, 0 < ε → ∀ x ∈ Set.Icc (-1 : ℝ) 0,
      w x ≤ x ^ 2 + 1 / 2 - ε * x := by
    intro ε hε
    let φ : ℝ → ℝ := fun y ↦ y ^ 2 + 1 / 2 - ε * y
    have hcont : ContinuousOn (fun y ↦ w y - φ y) (Set.Icc (-1 : ℝ) 0) :=
      (hw_cont.mono (Set.Icc_subset_Icc_right (by norm_num))).sub
        (((continuous_pow 2).add continuous_const).sub
          (continuous_const.mul continuous_id)).continuousOn
    obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
      ⟨(0 : ℝ), by norm_num, le_rfl⟩ hcont
    have hx₀_ne0 : x₀ ≠ 0 → False := fun hne0 ↦ by
      have hx₀_ne1 : x₀ ≠ -1 := by
        intro h1; have h0 := hmax (⟨by norm_num, le_rfl⟩ : (0 : ℝ) ∈ Set.Icc (-1) 0)
        simp only [Set.mem_ofPred_eq, w, φ, h1, hu_neg1, hu_zero] at h0; norm_num at h0; linarith
      have hx₀_int : x₀ ∈ example1Domain :=
        ⟨lt_of_le_of_ne hx₀.1 (Ne.symm hx₀_ne1), by linarith [lt_of_le_of_ne hx₀.2 hne0]⟩
      have hloc : IsLocalMaxOn (fun y ↦ w y - φ y) example1Domain x₀ := by
        rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
        filter_upwards [isOpen_Ioo.mem_nhds
          ⟨lt_of_le_of_ne hx₀.1 (Ne.symm hx₀_ne1), lt_of_le_of_ne hx₀.2 hne0⟩] with y hy _
        exact hmax ⟨le_of_lt hy.1, le_of_lt hy.2⟩
      have hφ_cd : ContDiff ℝ 1 φ :=
        ((contDiff_id.pow 2).add contDiff_const).sub (contDiff_const.mul contDiff_id)
      have hd : HasDerivAt φ (2 * x₀ - ε) x₀ :=
        (((hasDerivAt_pow 2 x₀).add_const (1 / 2 : ℝ)).sub
          ((hasDerivAt_id x₀).const_mul ε)).congr_deriv (by simp)
      have hgrad : ‖gradient φ x₀‖ = -2 * x₀ + ε := by
        rw [TauCeti.norm_gradient_eq_norm_fderiv, hd.hasFDerivAt.fderiv,
          ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs,
          abs_of_neg (by linarith [hx₀.2])]; ring
      have hsl := hw_slope hφ_cd hx₀_int hloc
      rw [hgrad, abs_of_nonpos hx₀.2] at hsl; linarith
    have hx₀_eq0 : x₀ = 0 := by_contra hx₀_ne0
    intro x hx
    have hle := hmax hx
    simp only [Set.mem_ofPred_eq, w, φ, hx₀_eq0, hu_zero] at hle
    norm_num at hle; exact max_le hle.1 hle.2
  have hw_para_pos : ∀ {ε : ℝ}, 0 < ε → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      w x ≤ 1 - x ^ 2 + ε * (1 - x) := by
    intro ε hε
    let φ : ℝ → ℝ := fun y ↦ 1 - y ^ 2 + ε * (1 - y)
    have hcont : ContinuousOn (fun y ↦ w y - φ y) (Set.Icc (0 : ℝ) 1) :=
      (hw_cont.mono (Set.Icc_subset_Icc_left (by norm_num))).sub
        ((continuous_const.sub (continuous_pow 2)).add
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
    obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
      ⟨(1 : ℝ), zero_le_one, le_rfl⟩ hcont
    have hx₀_ne1 : x₀ ≠ 1 → False := fun hne1 ↦ by
      have hx₀_ne0 : x₀ ≠ 0 := by
        intro h0; have h1 := hmax (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
        simp only [Set.mem_ofPred_eq, w, φ, h0, hu_one, hu_zero] at h1; norm_num at h1; linarith
      have hx₀_int : x₀ ∈ example1Domain :=
        ⟨by linarith [lt_of_le_of_ne hx₀.1 (Ne.symm hx₀_ne0)], lt_of_le_of_ne hx₀.2 hne1⟩
      have hloc : IsLocalMaxOn (fun y ↦ w y - φ y) example1Domain x₀ := by
        rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
        filter_upwards [isOpen_Ioo.mem_nhds
          ⟨lt_of_le_of_ne hx₀.1 (Ne.symm hx₀_ne0), lt_of_le_of_ne hx₀.2 hne1⟩] with y hy _
        exact hmax ⟨le_of_lt hy.1, le_of_lt hy.2⟩
      have hφ_cd : ContDiff ℝ 1 φ :=
        (contDiff_const.sub (contDiff_id.pow 2)).add
          (contDiff_const.mul (contDiff_const.sub contDiff_id))
      have hd : HasDerivAt φ (-2 * x₀ - ε) x₀ := by
        have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x₀) x₀ :=
          ((hasDerivAt_pow 2 x₀).const_sub (1 : ℝ)).congr_deriv (by simp)
        have h2 : HasDerivAt (fun y : ℝ ↦ ε * (1 - y)) (-ε) x₀ :=
          (((hasDerivAt_id x₀).const_sub (1 : ℝ)).const_mul ε).congr_deriv (by simp)
        exact (h1.add h2).congr_deriv (by ring)
      have hgrad : ‖gradient φ x₀‖ = 2 * x₀ + ε := by
        rw [TauCeti.norm_gradient_eq_norm_fderiv, hd.hasFDerivAt.fderiv,
          ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs,
          abs_of_neg (by linarith [hx₀.1])]; ring
      have hsl := hw_slope hφ_cd hx₀_int hloc
      rw [hgrad, abs_of_nonneg hx₀.1] at hsl; linarith
    have hx₀_eq1 : x₀ = 1 := by_contra hx₀_ne1
    intro x hx
    have hle := hmax hx
    simp only [Set.mem_ofPred_eq, w, φ, hx₀_eq1, hu_one] at hle
    norm_num at hle; exact max_le hle.1 hle.2
  have hw_para_neg : ∀ {ε : ℝ}, 0 < ε → ∀ x ∈ Set.Icc (-1 : ℝ) 0,
      w x ≤ 1 - x ^ 2 + ε * (1 + x) := by
    intro ε hε
    let φ : ℝ → ℝ := fun y ↦ 1 - y ^ 2 + ε * (1 + y)
    have hcont : ContinuousOn (fun y ↦ w y - φ y) (Set.Icc (-1 : ℝ) 0) :=
      (hw_cont.mono (Set.Icc_subset_Icc_right (by norm_num))).sub
        ((continuous_const.sub (continuous_pow 2)).add
          (continuous_const.mul (continuous_const.add continuous_id))).continuousOn
    obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
      ⟨(-1 : ℝ), le_rfl, by norm_num⟩ hcont
    have hx₀_ne1 : x₀ ≠ -1 → False := fun hne1 ↦ by
      have hx₀_ne0 : x₀ ≠ 0 := by
        intro h0; have h1 := hmax (⟨le_rfl, by norm_num⟩ : (-1 : ℝ) ∈ Set.Icc (-1) 0)
        simp only [Set.mem_ofPred_eq, w, φ, h0, hu_neg1, hu_zero] at h1; norm_num at h1; linarith
      have hx₀_int : x₀ ∈ example1Domain :=
        ⟨lt_of_le_of_ne hx₀.1 (Ne.symm hne1), by linarith [lt_of_le_of_ne hx₀.2 hx₀_ne0]⟩
      have hloc : IsLocalMaxOn (fun y ↦ w y - φ y) example1Domain x₀ := by
        rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
        filter_upwards [isOpen_Ioo.mem_nhds
          ⟨lt_of_le_of_ne hx₀.1 (Ne.symm hne1), lt_of_le_of_ne hx₀.2 hx₀_ne0⟩] with y hy _
        exact hmax ⟨le_of_lt hy.1, le_of_lt hy.2⟩
      have hφ_cd : ContDiff ℝ 1 φ :=
        (contDiff_const.sub (contDiff_id.pow 2)).add
          (contDiff_const.mul (contDiff_const.add contDiff_id))
      have hd : HasDerivAt φ (-2 * x₀ + ε) x₀ := by
        have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x₀) x₀ :=
          ((hasDerivAt_pow 2 x₀).const_sub (1 : ℝ)).congr_deriv (by simp)
        have h2 : HasDerivAt (fun y : ℝ ↦ ε * (1 + y)) ε x₀ :=
          (((hasDerivAt_id x₀).const_add (1 : ℝ)).const_mul ε).congr_deriv (by simp)
        exact h1.add h2
      have hgrad : ‖gradient φ x₀‖ = -2 * x₀ + ε := by
        rw [TauCeti.norm_gradient_eq_norm_fderiv, hd.hasFDerivAt.fderiv,
          ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs,
          abs_of_pos (by linarith [hx₀.2])]
      have hsl := hw_slope hφ_cd hx₀_int hloc
      rw [hgrad, abs_of_nonpos hx₀.2] at hsl; linarith
    have hx₀_eq1 : x₀ = -1 := by_contra hx₀_ne1
    intro x hx
    have hle := hmax hx
    simp only [Set.mem_ofPred_eq, w, φ, hx₀_eq1, hu_neg1] at hle
    norm_num at hle; exact max_le hle.1 hle.2
  intro x hx
  refine le_min ?_ ?_
  · rcases le_total 0 x with hx_nn | hx_np
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rcases eq_or_lt_of_le hx.2 with rfl | hx1
      · simp [hu_one]; linarith
      · have hpos : 0 < 1 - x := by linarith
        have := hw_para_pos (div_pos hε hpos) x ⟨hx_nn, hx.2⟩
        rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rcases eq_or_lt_of_le hx.1 with rfl | hx1
      · simp [hu_neg1]; linarith
      · have hpos : 0 < 1 + x := by linarith
        have := hw_para_neg (div_pos hε hpos) x ⟨hx.1, hx_np⟩
        rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
  · rcases le_total 0 x with hx_nn | hx_np
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rcases eq_or_lt_of_le hx_nn with hx0 | hx_pos
      · subst hx0; simp [hu_zero]; linarith
      · have := hw_quad_pos (div_pos hε hx_pos) x ⟨hx_nn, hx.2⟩
        rwa [div_mul_cancel₀ _ (ne_of_gt hx_pos)] at this
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rcases eq_or_lt_of_le hx_np with hx0 | hx_neg
      · subst hx0; simp [hu_zero]; linarith
      · have hpos : 0 < -x := by linarith
        have hx_ne : x ≠ 0 := ne_of_lt hx_neg
        have := hw_quad_neg (div_pos hε hpos) x ⟨hx.1, hx_np⟩
        have hrew : ε / -x * x = -ε := by field_simp
        linarith

private lemma example1_sum_ge_two_sol_nonneg {u : ℝ → ℝ × ℝ}
    (hu_cont : ContinuousOn u (Set.Icc (-1 : ℝ) 1))
    (hu_sup : IsViscositySupersolution example1Domain (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ 1) (fun _ ↦ 0) example1RunningCost example1RunningCost (fun _ ↦ 1) (fun _ ↦ 1) u)
    (hu_one : u 1 = ((0 : ℝ), (0 : ℝ)))
    (hu_zero : u 0 = ((1 / 2 : ℝ), (1 / 2 : ℝ))) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      2 * min (1 - x ^ 2) (x ^ 2 + 1 / 2) ≤ (u x).1 + (u x).2 := by
  let w : ℝ → ℝ := fun x ↦ min (u x).1 (u x).2
  let s : ℝ → ℝ := fun x ↦ 2 * w x
  have hs_cont : ContinuousOn s (Set.Icc (-1 : ℝ) 1) :=
    continuous_const.continuousOn.mul
      ((continuous_fst.comp_continuousOn hu_cont).inf (continuous_snd.comp_continuousOn hu_cont))
  have hs_slope : ∀ {φ : ℝ → ℝ}, ContDiff ℝ 1 φ → ∀ {x₀ : ℝ}, x₀ ∈ example1Domain →
      IsLocalMinOn (fun y ↦ s y - 2 * φ y) example1Domain x₀ → 2 * |x₀| ≤ ‖gradient φ x₀‖ := by
    intro φ hφ x₀ hx₀ hmin
    by_cases h12 : (u x₀).1 ≤ (u x₀).2
    · have hmin1 : IsLocalMinOn (fun y ↦ (u y).1 - φ y) example1Domain x₀ := by
        filter_upwards [hmin] with y hy
        dsimp only [s, w] at hy
        rw [min_eq_left h12] at hy
        have hle_y : min (u y).1 (u y).2 ≤ (u y).1 := min_le_left _ _
        linarith
      have hs := hu_sup.1 φ hφ x₀ hx₀ hmin1
      simp only [example1RunningCost] at hs; linarith
    · have hmin2 : IsLocalMinOn (fun y ↦ (u y).2 - φ y) example1Domain x₀ := by
        filter_upwards [hmin] with y hy
        dsimp only [s, w] at hy
        rw [min_eq_right (le_of_lt (not_le.mp h12))] at hy
        have hle_y : min (u y).1 (u y).2 ≤ (u y).2 := min_le_right _ _
        linarith
      have hs := hu_sup.2 φ hφ x₀ hx₀ hmin2
      simp only [example1RunningCost] at hs; linarith
  have hs_pos_half : ∀ {ε : ℝ}, 0 < ε → ε < 1 / 4 → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      2 * (if x ≤ 1 / 2 - ε / 8 then 1 / 2 - ε / 2 + (1 - ε) * x ^ 2
        else if x ≤ 1 / 2 + ε / 8 then
          1 / 2 - ε / 2 + (1 - ε) * (1 / 2 - ε / 8) ^ 2 +
            2 * (1 - ε) * (1 / 2 - ε / 8) * (x - (1 / 2 - ε / 8)) -
            (1 - ε) / (ε / 4) * (x - (1 / 2 - ε / 8)) ^ 2
        else (1 - ε) * (1 - x ^ 2) - 2 * (1 - ε) * (ε / 8) ^ 2) ≤ s x := by
    intro ε hε hε4
    let δ : ℝ := ε / 8
    let a : ℝ := 1 / 2 - δ
    let b : ℝ := 1 / 2 + δ
    let P₁ : ℝ → ℝ := fun y ↦ 1 / 2 - ε / 2 + (1 - ε) * y ^ 2
    let P₂ : ℝ → ℝ := fun y ↦ P₁ a + 2 * (1 - ε) * a * (y - a) -
      (1 - ε) / (2 * δ) * (y - a) ^ 2
    let P₃ : ℝ → ℝ := fun y ↦ (1 - ε) * (1 - y ^ 2) - 2 * (1 - ε) * δ ^ 2
    let φ : ℝ → ℝ := fun y ↦ if y ≤ a then P₁ y else if y ≤ b then P₂ y else P₃ y
    let φ' : ℝ → ℝ := fun y ↦ if y ≤ a then 2 * (1 - ε) * y
      else if y ≤ b then 2 * (1 - ε) * a - (1 - ε) / δ * (y - a)
      else -2 * (1 - ε) * y
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    have hab : a < b := by dsimp only [a, b]; linarith
    have ha_pos : 0 < a := by dsimp only [a, δ]; linarith
    have hb_lt1 : b < 1 := by dsimp only [b, δ]; linarith
    have hP12_val : P₂ a = P₁ a := by simp [P₂]
    have hP12_der : 2 * (1 - ε) * a - (1 - ε) / δ * (a - a) = 2 * (1 - ε) * a := by ring
    have hP23_val : P₃ b = P₂ b := by
      dsimp only [P₃, P₂, P₁, a, b, δ]
      have hne : ε ≠ 0 := ne_of_gt hε
      field_simp; ring
    have hP23_der : -2 * (1 - ε) * b = 2 * (1 - ε) * a - (1 - ε) / δ * (b - a) := by
      dsimp only [a, b, δ]
      have hne : ε ≠ 0 := ne_of_gt hε
      field_simp; ring
    have hφ_deriv : ∀ y : ℝ, HasDerivAt φ (φ' y) y := by
      intro y
      have h1 : ∀ z, HasDerivAt P₁ (2 * (1 - ε) * z) z := fun z ↦ by
        have := ((hasDerivAt_pow 2 z).const_mul (1 - ε)).const_add (1 / 2 - ε / 2 : ℝ)
        exact this.congr_deriv (by simp; ring)
      have h2 : ∀ z, HasDerivAt P₂ (2 * (1 - ε) * a - (1 - ε) / δ * (z - a)) z := fun z ↦ by
        have hd_lin : HasDerivAt (fun w : ℝ ↦ P₁ a + 2 * (1 - ε) * a * (w - a))
            (2 * (1 - ε) * a) z := by
          have := (((hasDerivAt_id z).sub_const a).const_mul (2 * (1 - ε) * a)).const_add (P₁ a)
          exact this.congr_deriv (by simp)
        have hd_quad : HasDerivAt (fun w : ℝ ↦ (1 - ε) / (2 * δ) * (w - a) ^ 2)
            ((1 - ε) / δ * (z - a)) z := by
          have := (((hasDerivAt_id z).sub_const a).pow 2).const_mul ((1 - ε) / (2 * δ))
          refine this.congr_deriv ?_
          have hne : δ ≠ 0 := ne_of_gt hδ_pos
          simp; field_simp
        exact hd_lin.sub hd_quad
      have h3 : ∀ z, HasDerivAt P₃ (-2 * (1 - ε) * z) z := fun z ↦ by
        have := (((hasDerivAt_pow 2 z).const_sub (1 : ℝ)).const_mul (1 - ε)).sub_const
          (2 * (1 - ε) * δ ^ 2)
        exact this.congr_deriv (by simp; ring)
      rcases lt_trichotomy y a with hlt_a | rfl | hgt_a
      · have hev : φ =ᶠ[𝓝 y] P₁ := by
          filter_upwards [isOpen_Iio.mem_nhds hlt_a] with z hz
          simp only [φ, le_of_lt hz, ↓reduceIte]
        have hd_y : HasDerivAt P₁ (φ' y) y := by simpa [φ', le_of_lt hlt_a] using h1 y
        exact hd_y.congr_of_eventuallyEq hev
      · simp only [φ, φ', le_rfl, ↓reduceIte]
        refine hasDerivAt_iff_tendsto_slope.mpr ?_
        have hl := (hasDerivAt_iff_tendsto_slope.mp (h1 a)).mono_left
          (nhdsWithin_mono a fun _ (h : _ ∈ Set.Iio a) ↦ ne_of_lt h)
        have hr := (hasDerivAt_iff_tendsto_slope.mp (h2 a)).mono_left
          (nhdsWithin_mono a fun _ (h : _ ∈ Set.Ioi a) ↦ ne_of_gt h)
        have hl' : Tendsto (slope φ a) (𝓝[<] a) (𝓝 (2 * (1 - ε) * a)) := by
          refine hl.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z (hz : z < a)
          simp only [slope, φ, le_of_lt hz, le_rfl, ↓reduceIte]
        have hr' : Tendsto (slope φ a) (𝓝[>] a) (𝓝 (2 * (1 - ε) * a)) := by
          have hr_eq : Tendsto (slope φ a) (𝓝[>] a)
              (𝓝 (2 * (1 - ε) * a - (1 - ε) / δ * (a - a))) := by
            refine hr.congr' ?_
            filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hab] with z (hz : a < z)
              (hzb : z ∈ Set.Ioo a b)
            simp only [slope, vsub_eq_sub, φ, not_le.mpr hz, le_of_lt hzb.2, le_rfl,
              ↓reduceIte, hP12_val]
          simpa [sub_self, mul_zero, sub_zero] using hr_eq
        have hunion : (Set.Iio a ∪ Set.Ioi a : Set ℝ) = {a}ᶜ := Set.Iio_union_Ioi
        rw [← hunion, nhdsWithin_union]
        exact hl'.sup hr'
      · rcases lt_trichotomy y b with hlt_b | rfl | hgt_b
        · have hev : φ =ᶠ[𝓝 y] P₂ := by
            filter_upwards [(isOpen_Ioo (a := a) (b := b)).mem_nhds ⟨hgt_a, hlt_b⟩] with z hz
            simp only [φ, not_le.mpr hz.1, le_of_lt hz.2, ↓reduceIte]
          have hd_y : HasDerivAt P₂ (φ' y) y := by
            simpa [φ', not_le.mpr hgt_a, le_of_lt hlt_b] using h2 y
          exact hd_y.congr_of_eventuallyEq hev
        · simp only [φ, φ', not_le.mpr hab, le_rfl, ↓reduceIte]
          refine hasDerivAt_iff_tendsto_slope.mpr ?_
          have hl := (hasDerivAt_iff_tendsto_slope.mp (h2 b)).mono_left
            (nhdsWithin_mono b fun _ (h : _ ∈ Set.Iio b) ↦ ne_of_lt h)
          have hr := (hasDerivAt_iff_tendsto_slope.mp (h3 b)).mono_left
            (nhdsWithin_mono b fun _ (h : _ ∈ Set.Ioi b) ↦ ne_of_gt h)
          have hl' : Tendsto (slope φ b) (𝓝[<] b)
              (𝓝 (2 * (1 - ε) * a - (1 - ε) / δ * (b - a))) := by
            refine hl.congr' ?_
            filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT hab] with z (hz : z < b)
              (hza : z ∈ Set.Ioo a b)
            simp only [slope, φ, not_le.mpr hza.1, le_of_lt hz, not_le.mpr hab, le_rfl, ↓reduceIte]
          have hr' : Tendsto (slope φ b) (𝓝[>] b)
              (𝓝 (2 * (1 - ε) * a - (1 - ε) / δ * (b - a))) := by
            rw [← hP23_der]
            refine hr.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with z (hz : b < z)
            have hza : ¬ z ≤ a := not_le.mpr (lt_trans hab hz)
            have hzb : ¬ z ≤ b := not_le.mpr hz
            simp only [slope, φ, hza, hzb, not_le.mpr hab, le_rfl, ↓reduceIte, hP23_val]
          have hunion : (Set.Iio b ∪ Set.Ioi b : Set ℝ) = {b}ᶜ := Set.Iio_union_Ioi
          rw [← hunion, nhdsWithin_union]
          exact hl'.sup hr'
        · have hev : φ =ᶠ[𝓝 y] P₃ := by
            filter_upwards [isOpen_Ioi.mem_nhds hgt_b] with z hz
            have hza : ¬ z ≤ a := not_le.mpr (lt_trans hab hz)
            have hzb : ¬ z ≤ b := not_le.mpr hz
            simp only [φ, hza, hzb, ↓reduceIte]
          have hya : ¬ y ≤ a := not_le.mpr (lt_trans hab hgt_b)
          have hyb : ¬ y ≤ b := not_le.mpr hgt_b
          have hd_y : HasDerivAt P₃ (φ' y) y := by simpa [φ', hya, hyb] using h3 y
          exact hd_y.congr_of_eventuallyEq hev
    have hφ'_cont : Continuous φ' := by
      have h1 : ContinuousOn φ' (Set.Iic a) :=
        (((continuous_const (y := 2 * (1 - ε))).mul continuous_id).continuousOn).congr
          fun y hy ↦ by
            simp only [φ', show y ≤ a from hy, ↓reduceIte, Pi.mul_apply, id_eq]
      have h2 : ContinuousOn φ' (Set.Icc a b) :=
        (((continuous_const (y := 2 * (1 - ε) * a)).sub
          ((continuous_const (y := (1 - ε) / δ)).mul
            (continuous_id.sub (continuous_const (y := a))))).continuousOn).congr
          fun y hy ↦ by
            by_cases hya : y ≤ a
            · have heq : y = a := le_antisymm hya hy.1
              simp [φ', heq]
            · simp [φ', hya, hy.2]
      have h3 : ContinuousOn φ' (Set.Ici b) :=
        (((continuous_const (y := -2 * (1 - ε))).mul continuous_id).continuousOn).congr
          fun y hy ↦ by
            by_cases hyb : y ≤ b
            · have heq : y = b := le_antisymm hyb hy
              simp only [φ', heq, not_le.mpr hab, le_rfl, ↓reduceIte, Pi.mul_apply, id_eq]
              exact hP23_der.symm
            · have hya : ¬ y ≤ a := not_le.mpr (lt_of_lt_of_le hab hy)
              simp [φ', hya, hyb]
      have h12 : ContinuousOn φ' (Set.Iic b) := by
        rw [← Set.Iic_union_Icc_eq_Iic (le_of_lt hab)]
        exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc
      rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := b)]
      exact h12.union_of_isClosed h3 isClosed_Iic isClosed_Ici
    have hφ_cd : ContDiff ℝ 1 φ := by
      rw [contDiff_one_iff_fderiv]
      refine ⟨fun y ↦ (hφ_deriv y).differentiableAt, ?_⟩
      have hfeq : fderiv ℝ φ =
          fun y ↦ φ' y • ContinuousLinearMap.id ℝ ℝ :=
        funext fun y ↦ by
          rw [(hφ_deriv y).hasFDerivAt.fderiv]
          ext; simp
      rw [hfeq]
      exact (hφ'_cont.smul continuous_const)
    have hcont : ContinuousOn (fun y ↦ s y - 2 * φ y) (Set.Icc (0 : ℝ) 1) :=
      (hs_cont.mono (Set.Icc_subset_Icc_left (by norm_num))).sub
        (continuous_const.mul hφ_cd.continuous).continuousOn
    obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn
      ⟨(0 : ℝ), le_rfl, zero_le_one⟩ hcont
    have hx₀_ne01 : x₀ ≠ 0 ∧ x₀ ≠ 1 → False := fun ⟨hne0, hne1⟩ ↦ by
      have hx₀_pos : 0 < x₀ := lt_of_le_of_ne hx₀.1 (Ne.symm hne0)
      have hx₀_lt1 : x₀ < 1 := lt_of_le_of_ne hx₀.2 hne1
      have hx₀_int : x₀ ∈ example1Domain := ⟨by linarith, hx₀_lt1⟩
      have hloc : IsLocalMinOn (fun y ↦ s y - 2 * φ y) example1Domain x₀ := by
        rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hx₀_pos, hx₀_lt1⟩] with y hy _
        exact hmin ⟨le_of_lt hy.1, le_of_lt hy.2⟩
      have hgrad : ‖gradient φ x₀‖ = |φ' x₀| := by
        rw [TauCeti.norm_gradient_eq_norm_fderiv, (hφ_deriv x₀).hasFDerivAt.fderiv,
          ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]
      have hsl := hs_slope hφ_cd hx₀_int hloc
      rw [hgrad, abs_of_pos hx₀_pos] at hsl
      have habs_lt : |φ' x₀| < 2 * x₀ := by
        dsimp only [φ']
        split_ifs with h1 h2
        · rw [abs_of_nonneg (by nlinarith)]; nlinarith
        · push Not at h1
          have hne : δ ≠ 0 := ne_of_gt hδ_pos
          have hbound : |2 * (1 - ε) * a - (1 - ε) / δ * (x₀ - a)| ≤ 2 * (1 - ε) * b := by
            rw [abs_le]; constructor
            · have : (1 - ε) / δ * (x₀ - a) ≤ (1 - ε) / δ * (b - a) :=
                mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) (le_of_lt hδ_pos))
              have h_eq : 2 * (1 - ε) * a - (1 - ε) / δ * (b - a) = -2 * (1 - ε) * b := by
                dsimp only [a, b, δ]; field_simp; ring
              linarith
            · have : 0 ≤ (1 - ε) / δ * (x₀ - a) :=
                mul_nonneg (div_nonneg (by linarith) (le_of_lt hδ_pos)) (by linarith)
              dsimp only [a, b] at *; nlinarith
          have hlt_a : 2 * (1 - ε) * b < 2 * a := by
            dsimp only [a, b, δ]; nlinarith
          linarith
        · push Not at h1 h2
          rw [abs_of_neg (by nlinarith)]; nlinarith
      linarith
    have hend_nonneg : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ s y - 2 * φ y := by
      intro y hy
      have hle := hmin hy
      dsimp only [Set.mem_ofPred_eq] at hle
      by_cases h0 : x₀ = 0
      · have h0_val : 0 ≤ s 0 - 2 * φ 0 := by
          simp only [s, w, φ, P₁, hu_zero, le_of_lt ha_pos, ↓reduceIte, min_self]; linarith
        rw [h0] at hle; linarith
      · have h1 : x₀ = 1 := by_contra fun hne1 ↦ hx₀_ne01 ⟨h0, hne1⟩
        have h1_val : 0 ≤ s 1 - 2 * φ 1 := by
          have h1a : ¬ (1 : ℝ) ≤ a := not_le.mpr (lt_trans hab hb_lt1)
          have h1b : ¬ (1 : ℝ) ≤ b := not_le.mpr hb_lt1
          simp only [s, w, φ, P₃, hu_one, h1a, h1b, ↓reduceIte, min_self]
          nlinarith [sq_nonneg δ]
        rw [h1] at hle; linarith
    intro x hx
    have hxy := hend_nonneg x hx
    dsimp only [φ, P₁, P₂, P₃, a, b, δ] at hxy
    have hdiv : (1 - ε) / (2 * (ε / 8)) = (1 - ε) / (ε / 4) := by ring
    rw [hdiv] at hxy; linarith
  have hs_symm : ∀ x ∈ Set.Icc (0 : ℝ) 1, 2 * min (1 - x ^ 2) (x ^ 2 + 1 / 2) ≤ s x := by
    intro x hx
    have hlim : Tendsto (fun n : ℕ ↦ 2 *
        (if x ≤ 1 / 2 - (1 / ((n : ℝ) + 5)) / 8 then
          1 / 2 - (1 / ((n : ℝ) + 5)) / 2 + (1 - 1 / ((n : ℝ) + 5)) * x ^ 2
        else if x ≤ 1 / 2 + (1 / ((n : ℝ) + 5)) / 8 then
          1 / 2 - (1 / ((n : ℝ) + 5)) / 2 +
            (1 - 1 / ((n : ℝ) + 5)) * (1 / 2 - (1 / ((n : ℝ) + 5)) / 8) ^ 2 +
            2 * (1 - 1 / ((n : ℝ) + 5)) * (1 / 2 - (1 / ((n : ℝ) + 5)) / 8) *
              (x - (1 / 2 - (1 / ((n : ℝ) + 5)) / 8)) -
            (1 - 1 / ((n : ℝ) + 5)) / ((1 / ((n : ℝ) + 5)) / 4) *
              (x - (1 / 2 - (1 / ((n : ℝ) + 5)) / 8)) ^ 2
        else (1 - 1 / ((n : ℝ) + 5)) * (1 - x ^ 2) -
          2 * (1 - 1 / ((n : ℝ) + 5)) * ((1 / ((n : ℝ) + 5)) / 8) ^ 2))
        atTop (𝓝 (2 * min (1 - x ^ 2) (x ^ 2 + 1 / 2))) := by
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 5)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      rcases lt_trichotomy x (1 / 2 : ℝ) with hlt | rfl | hgt
      · have hev : ∀ᶠ n : ℕ in atTop, x ≤ 1 / 2 - (1 / ((n : ℝ) + 5)) / 8 := by
          have hlim_sub : Tendsto (fun n : ℕ ↦ 1 / 2 - (1 / ((n : ℝ) + 5)) / 8)
              atTop (𝓝 (1 / 2)) := by
            simpa using tendsto_const_nhds.sub (hinv.div_const 8)
          exact hlim_sub.eventually (Ioi_mem_nhds hlt) |>.mono fun _ h ↦ le_of_lt h
        have hmin_eq : min (1 - x ^ 2) (x ^ 2 + 1 / 2) = x ^ 2 + 1 / 2 :=
          min_eq_right (by nlinarith [hx.1])
        rw [hmin_eq]
        have ht : Tendsto (fun n : ℕ ↦ 2 *
            (1 / 2 - (1 / ((n : ℝ) + 5)) / 2 + (1 - 1 / ((n : ℝ) + 5)) * x ^ 2))
            atTop (𝓝 (2 * (x ^ 2 + 1 / 2))) := by
          have := (((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (hinv.div_const 2)).add
            (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const (x ^ 2)))
          convert this.const_mul 2 using 2; ring
        refine ht.congr' (hev.mono fun n hn ↦ ?_)
        simp only [hn, ↓reduceIte]
      · have hmin_eq : min (1 - (1 / 2 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ 2 + 1 / 2) = 3 / 4 := by
          rw [min_eq_left (by norm_num)]; norm_num
        rw [hmin_eq]
        have ht : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 - (1 / ((n : ℝ) + 5)) / 2 +
            (1 - 1 / ((n : ℝ) + 5)) * (1 / 2 - (1 / ((n : ℝ) + 5)) / 8) ^ 2 +
            2 * (1 - 1 / ((n : ℝ) + 5)) * (1 / 2 - (1 / ((n : ℝ) + 5)) / 8) *
              ((1 / 2 : ℝ) - (1 / 2 - (1 / ((n : ℝ) + 5)) / 8)) -
            (1 - 1 / ((n : ℝ) + 5)) / ((1 / ((n : ℝ) + 5)) / 4) *
              ((1 / 2 : ℝ) - (1 / 2 - (1 / ((n : ℝ) + 5)) / 8)) ^ 2))
            atTop (𝓝 (2 * (3 / 4))) := by
          have hsimp : ∀ n : ℕ, 2 * (1 / 2 - (1 / ((n : ℝ) + 5)) / 2 +
              (1 - 1 / ((n : ℝ) + 5)) * (1 / 2 - (1 / ((n : ℝ) + 5)) / 8) ^ 2 +
              2 * (1 - 1 / ((n : ℝ) + 5)) * (1 / 2 - (1 / ((n : ℝ) + 5)) / 8) *
                ((1 / 2 : ℝ) - (1 / 2 - (1 / ((n : ℝ) + 5)) / 8)) -
              (1 - 1 / ((n : ℝ) + 5)) / ((1 / ((n : ℝ) + 5)) / 4) *
                ((1 / 2 : ℝ) - (1 / 2 - (1 / ((n : ℝ) + 5)) / 8)) ^ 2) =
              (1 - 1 / ((n : ℝ) + 5)) * (3 / 2 - (1 / ((n : ℝ) + 5)) / 8 -
                2 * ((1 / ((n : ℝ) + 5)) / 8) ^ 2) := fun n ↦ by
            have hne : (1 : ℝ) / ((n : ℝ) + 5) ≠ 0 := by positivity
            field_simp; ring
          simp_rw [hsimp]
          have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul
            (((tendsto_const_nhds (x := (3 / 2 : ℝ))).sub (hinv.div_const 8)).sub
              ((tendsto_const_nhds (x := (2 : ℝ))).mul ((hinv.div_const 8).pow 2)))
          convert h1 using 2; norm_num
        refine ht.congr fun n ↦ ?_
        have hpos : (0 : ℝ) < (1 / ((n : ℝ) + 5)) / 8 := by positivity
        have h1 : ¬ (1 / 2 : ℝ) ≤ 1 / 2 - (1 / ((n : ℝ) + 5)) / 8 := by linarith
        have h2 : (1 / 2 : ℝ) ≤ 1 / 2 + (1 / ((n : ℝ) + 5)) / 8 := by linarith
        simp only [h1, h2, ↓reduceIte]
      · have hev1 : ∀ᶠ n : ℕ in atTop, ¬ x ≤ 1 / 2 - (1 / ((n : ℝ) + 5)) / 8 := by
          have hlim_sub : Tendsto (fun n : ℕ ↦ 1 / 2 - (1 / ((n : ℝ) + 5)) / 8)
              atTop (𝓝 (1 / 2)) := by
            simpa using tendsto_const_nhds.sub (hinv.div_const 8)
          exact hlim_sub.eventually (Iio_mem_nhds hgt) |>.mono fun _ h ↦ not_le.mpr h
        have hev2 : ∀ᶠ n : ℕ in atTop, ¬ x ≤ 1 / 2 + (1 / ((n : ℝ) + 5)) / 8 := by
          have hlim_add : Tendsto (fun n : ℕ ↦ 1 / 2 + (1 / ((n : ℝ) + 5)) / 8)
              atTop (𝓝 (1 / 2)) := by
            simpa using tendsto_const_nhds.add (hinv.div_const 8)
          exact hlim_add.eventually (Iio_mem_nhds hgt) |>.mono fun _ h ↦ not_le.mpr h
        have hmin_eq : min (1 - x ^ 2) (x ^ 2 + 1 / 2) = 1 - x ^ 2 :=
          min_eq_left (by nlinarith)
        rw [hmin_eq]
        have ht : Tendsto (fun n : ℕ ↦ 2 * ((1 - 1 / ((n : ℝ) + 5)) * (1 - x ^ 2) -
            2 * (1 - 1 / ((n : ℝ) + 5)) * ((1 / ((n : ℝ) + 5)) / 8) ^ 2))
            atTop (𝓝 (2 * (1 - x ^ 2))) := by
          have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const (1 - x ^ 2)).sub
            ((((tendsto_const_nhds (x := (2 : ℝ))).mul
              ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)).mul ((hinv.div_const 8).pow 2)))
          convert h1.const_mul 2 using 2; norm_num
        refine ht.congr' ((hev1.and hev2).mono fun n ⟨hn1, hn2⟩ ↦ ?_)
        simp only [hn1, hn2, ↓reduceIte]
    refine le_of_tendsto' hlim fun n ↦ ?_
    have hε_pos : (0 : ℝ) < 1 / ((n : ℝ) + 5) := by positivity
    have hε_lt : (1 : ℝ) / ((n : ℝ) + 5) < 1 / 4 :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith [show (0 : ℝ) ≤ n by positivity])
    exact hs_pos_half hε_pos hε_lt x hx
  intro x hx
  dsimp only [s, w] at hs_symm
  have hle := hs_symm x hx
  linarith [min_le_left (u x).1 (u x).2, min_le_right (u x).1 (u x).2]

private lemma example1_sum_ge_two_sol {u : ℝ → ℝ × ℝ}
    (hu_cont : ContinuousOn u (Set.Icc (-1 : ℝ) 1))
    (hu_sup : IsViscositySupersolution example1Domain (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ 1) (fun _ ↦ 0) example1RunningCost example1RunningCost (fun _ ↦ 1) (fun _ ↦ 1) u)
    (hu_neg1 : u (-1) = ((0 : ℝ), (0 : ℝ))) (hu_one : u 1 = ((0 : ℝ), (0 : ℝ)))
    (hu_zero : u 0 = ((1 / 2 : ℝ), (1 / 2 : ℝ))) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      2 * min (1 - x ^ 2) (x ^ 2 + 1 / 2) ≤ (u x).1 + (u x).2 := by
  intro x hx
  rcases le_total 0 x with hx_nn | hx_np
  · exact example1_sum_ge_two_sol_nonneg hu_cont hu_sup hu_one hu_zero x ⟨hx_nn, hx.2⟩
  · have h_refl_sup : IsViscositySupersolution example1Domain (fun _ ↦ 1) (fun _ ↦ 1)
        (fun _ ↦ 1) (fun _ ↦ 0) example1RunningCost example1RunningCost (fun _ ↦ 1)
        (fun _ ↦ 1) (fun y ↦ u (-y)) := by
      refine ⟨fun φ hφ x₀ hx₀ hmin ↦ ?_, fun φ hφ x₀ hx₀ hmin ↦ ?_⟩
      · have hmin' : IsLocalMinOn (fun z ↦ (u z).1 - φ (-z)) example1Domain (-x₀) := by
          rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
          have ht : Tendsto (fun z : ℝ ↦ -z) (𝓝 (-x₀)) (𝓝 x₀) := by
            simpa [neg_neg] using (continuous_neg.tendsto (-x₀))
          filter_upwards [ht.eventually hmin] with z hz hzd
          have hz_dom : -z ∈ example1Domain := ⟨by linarith [hzd.2], by linarith [hzd.1]⟩
          simpa using hz hz_dom
        have hφ' : ContDiff ℝ 1 (fun z ↦ φ (-z)) := hφ.comp contDiff_neg
        have hgrad' : ‖gradient (fun z ↦ φ (-z)) (-x₀)‖ = ‖gradient φ x₀‖ := by
          have hd1 : HasDerivAt (fun z ↦ φ (-z)) (-deriv φ x₀) (-x₀) := by
            have := ((hφ.differentiable one_ne_zero (-(-x₀))).hasDerivAt).comp (-x₀)
              (hasDerivAt_neg (-x₀))
            rw [neg_neg] at this
            exact this.congr_deriv (by simp)
          have hd2 : HasDerivAt φ (deriv φ x₀) x₀ := (hφ.differentiable one_ne_zero x₀).hasDerivAt
          rw [TauCeti.norm_gradient_eq_norm_fderiv, hd1.hasFDerivAt.fderiv,
            ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, abs_neg,
            TauCeti.norm_gradient_eq_norm_fderiv, hd2.hasFDerivAt.fderiv,
            ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]
        have hs := hu_sup.1 (fun z ↦ φ (-z)) hφ' (-x₀)
          ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩ hmin'
        rw [hgrad'] at hs; simp only [example1RunningCost, abs_neg] at hs ⊢; exact hs
      · have hmin' : IsLocalMinOn (fun z ↦ (u z).2 - φ (-z)) example1Domain (-x₀) := by
          rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
          have ht : Tendsto (fun z : ℝ ↦ -z) (𝓝 (-x₀)) (𝓝 x₀) := by
            simpa [neg_neg] using (continuous_neg.tendsto (-x₀))
          filter_upwards [ht.eventually hmin] with z hz hzd
          have hz_dom : -z ∈ example1Domain := ⟨by linarith [hzd.2], by linarith [hzd.1]⟩
          simpa using hz hz_dom
        have hφ' : ContDiff ℝ 1 (fun z ↦ φ (-z)) := hφ.comp contDiff_neg
        have hgrad' : ‖gradient (fun z ↦ φ (-z)) (-x₀)‖ = ‖gradient φ x₀‖ := by
          have hd1 : HasDerivAt (fun z ↦ φ (-z)) (-deriv φ x₀) (-x₀) := by
            have := ((hφ.differentiable one_ne_zero (-(-x₀))).hasDerivAt).comp (-x₀)
              (hasDerivAt_neg (-x₀))
            rw [neg_neg] at this
            exact this.congr_deriv (by simp)
          have hd2 : HasDerivAt φ (deriv φ x₀) x₀ := (hφ.differentiable one_ne_zero x₀).hasDerivAt
          rw [TauCeti.norm_gradient_eq_norm_fderiv, hd1.hasFDerivAt.fderiv,
            ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, abs_neg,
            TauCeti.norm_gradient_eq_norm_fderiv, hd2.hasFDerivAt.fderiv,
            ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]
        have hs := hu_sup.2 (fun z ↦ φ (-z)) hφ' (-x₀)
          ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩ hmin'
        rw [hgrad'] at hs; simp only [example1RunningCost, abs_neg] at hs ⊢; exact hs
    have h_refl_cont : ContinuousOn (fun y ↦ u (-y)) (Set.Icc (-1 : ℝ) 1) :=
      hu_cont.comp continuous_neg.continuousOn fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h_refl := example1_sum_ge_two_sol_nonneg h_refl_cont h_refl_sup
      (by simpa using hu_neg1) (by simpa using hu_zero) (-x)
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simpa [neg_sq] using h_refl

/-- Prescribing `u(0) = (1 / 2, 1 / 2)` on $\mathcal{A} = \{0\}$ together with `u(±1) = (0, 0)`
uniquely selects `u = example1FamilySol (1 / 2)` among all continuous viscosity solutions of
Example 1 (Eq. (7)) on `[-1, 1]`. -/
theorem example1_unique_with_aubry_bc {u : ℝ → ℝ × ℝ}
    (hu_cont : ContinuousOn u (closure example1Domain))
    (hu_visc : IsViscositySolution example1Domain (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0)
      example1RunningCost example1RunningCost (fun _ ↦ 1) (fun _ ↦ 1) u)
    (hu_bdry : ∀ x ∈ frontier example1Domain, u x = ((0 : ℝ), (0 : ℝ)))
    (hu_aubry : u 0 = ((1 / 2 : ℝ), (1 / 2 : ℝ))) :
    ∀ x ∈ closure example1Domain, u x = example1FamilySol (1 / 2) x := by
  have hcl : closure example1Domain = Set.Icc (-1 : ℝ) 1 := by
    rw [example1Domain, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
  have hu_cont_icc : ContinuousOn u (Set.Icc (-1 : ℝ) 1) := by rwa [← hcl]
  have hu_neg1 : u (-1) = ((0 : ℝ), (0 : ℝ)) := hu_bdry (-1) (by
    rw [example1Domain, frontier_Ioo (by norm_num : (-1 : ℝ) < 1)]; exact Or.inl rfl)
  have hu_one : u 1 = ((0 : ℝ), (0 : ℝ)) := hu_bdry 1 (by
    rw [example1Domain, frontier_Ioo (by norm_num : (-1 : ℝ) < 1)]; exact Or.inr rfl)
  have hmax := example1_max_le_sol hu_cont_icc hu_visc.1 hu_neg1 hu_one hu_aubry
  have hsum := example1_sum_ge_two_sol hu_cont_icc hu_visc.2 hu_neg1 hu_one hu_aubry
  intro x hx
  rw [hcl] at hx
  have hm := hmax x hx
  have hs := hsum x hx
  have hm1 : (u x).1 ≤ min (1 - x ^ 2) (x ^ 2 + 1 / 2) := (le_max_left _ _).trans hm
  have hm2 : (u x).2 ≤ min (1 - x ^ 2) (x ^ 2 + 1 / 2) := (le_max_right _ _).trans hm
  ext <;> dsimp only [example1FamilySol] <;> linarith

/-- Prescribing `u(0) = (2, 2)` on $\mathcal{A} = \{0\}$ together with `u(±1) = (0, 0)` admits no
continuous viscosity solution of Example 1 (Eq. (7)) on `[-1, 1]`. -/
theorem example1_no_solution_at_two :
    ¬ ∃ u : ℝ → ℝ × ℝ,
      ContinuousOn u (closure example1Domain) ∧
      IsViscositySolution example1Domain (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0)
        example1RunningCost example1RunningCost (fun _ ↦ 1) (fun _ ↦ 1) u ∧
      (∀ x ∈ frontier example1Domain, u x = ((0 : ℝ), (0 : ℝ))) ∧
      u 0 = ((2 : ℝ), (2 : ℝ)) := by
  rintro ⟨u, hu_cont, hu_visc, hu_bdry, hu0⟩
  have hcl : closure example1Domain = Set.Icc (-1 : ℝ) 1 := by
    rw [example1Domain, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
  have hu_neg1 : u (-1) = ((0 : ℝ), (0 : ℝ)) := hu_bdry (-1) (by
    rw [example1Domain, frontier_Ioo (by norm_num : (-1 : ℝ) < 1)]; exact Or.inl rfl)
  have hu1 : u 1 = ((0 : ℝ), (0 : ℝ)) := hu_bdry 1 (by
    rw [example1Domain, frontier_Ioo (by norm_num : (-1 : ℝ) < 1)]; exact Or.inr rfl)
  have hglobal_slope : ∀ (c : ℝ) {x₀ : ℝ}, x₀ ∈ example1Domain →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, max (u x).1 (u x).2 + c * x ≤ max (u x₀).1 (u x₀).2 + c * x₀) →
      |c| ≤ 2 * |x₀| := by
    intro c x₀ hx₀ hmax
    have hd_c : HasDerivAt (fun y : ℝ ↦ -c * y) (-c) x₀ := by
      simpa using (hasDerivAt_id x₀).const_mul (-c)
    have hgrad_c : ‖gradient (fun y : ℝ ↦ -c * y) x₀‖ = |c| := by
      rw [TauCeti.norm_gradient_eq_norm_fderiv, hd_c.hasFDerivAt.fderiv,
        ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, abs_neg]
    have hphi_cd : ContDiff ℝ 1 (fun y : ℝ ↦ -c * y) := contDiff_const.mul contDiff_id
    by_cases h12 : (u x₀).2 ≤ (u x₀).1
    · have hmax1 : IsLocalMaxOn (fun y ↦ (u y).1 - (-c * y)) example1Domain x₀ := by
        rw [IsLocalMaxOn, IsMaxFilter]
        refine eventually_nhdsWithin_of_forall fun y hy ↦ ?_
        have h1 : max (u y).1 (u y).2 + c * y ≤ max (u x₀).1 (u x₀).2 + c * x₀ :=
          hmax y ⟨le_of_lt hy.1, le_of_lt hy.2⟩
        have h2 : max (u x₀).1 (u x₀).2 + c * x₀ = (u x₀).1 + c * x₀ := by
          rw [max_eq_left h12]
        linarith [le_max_left (u y).1 (u y).2]
      have hineq := hu_visc.1.1 (fun y ↦ -c * y) hphi_cd x₀ hx₀ hmax1
      rw [hgrad_c] at hineq; simp only [example1RunningCost] at hineq; linarith
    · have hmax2 : IsLocalMaxOn (fun y ↦ (u y).2 - (-c * y)) example1Domain x₀ := by
        rw [IsLocalMaxOn, IsMaxFilter]
        refine eventually_nhdsWithin_of_forall fun y hy ↦ ?_
        have h1 : max (u y).1 (u y).2 + c * y ≤ max (u x₀).1 (u x₀).2 + c * x₀ :=
          hmax y ⟨le_of_lt hy.1, le_of_lt hy.2⟩
        have h2 : max (u x₀).1 (u x₀).2 + c * x₀ = (u x₀).2 + c * x₀ := by
          rw [max_eq_right (le_of_lt (not_le.mp h12))]
        linarith [le_max_right (u y).1 (u y).2]
      have hineq := hu_visc.1.2 (fun y ↦ -c * y) hphi_cd x₀ hx₀ hmax2
      rw [hgrad_c] at hineq; simp only [example1RunningCost] at hineq; linarith
  have hu_cont_icc : ContinuousOn u (Set.Icc (-1 : ℝ) 1) := by rwa [← hcl]
  let g₁ : ℝ → ℝ := fun x ↦ max (u x).1 (u x).2 + (3 / 2 : ℝ) * x
  have hg₁_cont : ContinuousOn g₁ (Set.Icc (-1 : ℝ) 1) :=
    ((continuous_fst.comp_continuousOn hu_cont_icc).sup
      (continuous_snd.comp_continuousOn hu_cont_icc)).add
      (continuous_const.mul continuous_id).continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨x₀, hx₀_icc, hmax₁⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0_mem⟩ hg₁_cont
  have hx₀_ne_neg1 : x₀ ≠ -1 := by
    intro h; have hle := hmax₁ h0_mem
    dsimp only [Set.mem_ofPred_eq] at hle
    simp only [g₁, h, hu_neg1, hu0] at hle; norm_num at hle
  have hx₀_ne_one : x₀ ≠ 1 := by
    intro h; have hle := hmax₁ h0_mem
    dsimp only [Set.mem_ofPred_eq] at hle
    simp only [g₁, h, hu1, hu0] at hle; norm_num at hle
  have hx₀_int : x₀ ∈ example1Domain :=
    ⟨lt_of_le_of_ne hx₀_icc.1 (Ne.symm hx₀_ne_neg1), lt_of_le_of_ne hx₀_icc.2 hx₀_ne_one⟩
  have hge34 : 3 / 4 ≤ |x₀| := by
    have hineq := hglobal_slope (3 / 2) hx₀_int hmax₁
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at hineq; linarith
  have hval_x₀ : 2 ≤ max (u x₀).1 (u x₀).2 + (3 / 2 : ℝ) * x₀ := by
    have h0 := hmax₁ h0_mem
    dsimp only [Set.mem_ofPred_eq] at h0
    simp only [g₁, hu0] at h0; norm_num at h0; exact h0
  rcases le_or_gt 0 x₀ with hx₀_nn | hx₀_neg
  · rw [abs_of_nonneg hx₀_nn] at hge34
    let g₂ : ℝ → ℝ := fun x ↦ max (u x).1 (u x).2 + (5 / 2 : ℝ) * x
    have hg₂_cont : ContinuousOn g₂ (Set.Icc (-1 : ℝ) 1) :=
      ((continuous_fst.comp_continuousOn hu_cont_icc).sup
        (continuous_snd.comp_continuousOn hu_cont_icc)).add
        (continuous_const.mul continuous_id).continuousOn
    obtain ⟨x₁, hx₁_icc, hmax₂⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0_mem⟩ hg₂_cont
    have hx₁_ge : 11 / 4 ≤ g₂ x₁ := by
      have h0 := hmax₂ hx₀_icc; dsimp only [Set.mem_ofPred_eq, g₂] at h0 ⊢; linarith
    have hx₁_ne_neg1 : x₁ ≠ -1 := by
      intro h; simp only [g₂, h, hu_neg1] at hx₁_ge; norm_num at hx₁_ge
    have hx₁_ne_one : x₁ ≠ 1 := by
      intro h; simp only [g₂, h, hu1] at hx₁_ge; norm_num at hx₁_ge
    have hx₁_int : x₁ ∈ example1Domain :=
      ⟨lt_of_le_of_ne hx₁_icc.1 (Ne.symm hx₁_ne_neg1), lt_of_le_of_ne hx₁_icc.2 hx₁_ne_one⟩
    have hineq2 := hglobal_slope (5 / 2) hx₁_int hmax₂
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)] at hineq2
    have habs_le : |x₁| ≤ 1 := abs_le.mpr ⟨by linarith [hx₁_icc.1], by linarith [hx₁_icc.2]⟩
    linarith
  · rw [abs_of_neg hx₀_neg] at hge34
    let g₃ : ℝ → ℝ := fun x ↦ max (u x).1 (u x).2 + (-5 / 2 : ℝ) * x
    have hg₃_cont : ContinuousOn g₃ (Set.Icc (-1 : ℝ) 1) :=
      ((continuous_fst.comp_continuousOn hu_cont_icc).sup
        (continuous_snd.comp_continuousOn hu_cont_icc)).add
        (continuous_const.mul continuous_id).continuousOn
    obtain ⟨x₁, hx₁_icc, hmax₃⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0_mem⟩ hg₃_cont
    have hx₁_ge : 5 ≤ g₃ x₁ := by
      have h0 := hmax₃ hx₀_icc; dsimp only [Set.mem_ofPred_eq, g₃] at h0 ⊢; linarith
    have hx₁_ne_neg1 : x₁ ≠ -1 := by
      intro h; simp only [g₃, h, hu_neg1] at hx₁_ge; norm_num at hx₁_ge
    have hx₁_ne_one : x₁ ≠ 1 := by
      intro h; simp only [g₃, h, hu1] at hx₁_ge; norm_num at hx₁_ge
    have hx₁_int : x₁ ∈ example1Domain :=
      ⟨lt_of_le_of_ne hx₁_icc.1 (Ne.symm hx₁_ne_neg1), lt_of_le_of_ne hx₁_icc.2 hx₁_ne_one⟩
    have hineq3 := hglobal_slope (-5 / 2) hx₁_int hmax₃
    rw [abs_of_neg (by norm_num : (-5 / 2 : ℝ) < 0)] at hineq3
    have habs_le : |x₁| ≤ 1 := abs_le.mpr ⟨by linarith [hx₁_icc.1], by linarith [hx₁_icc.2]⟩
    linarith

end Example1

end Papers.arxiv_2310_02966
