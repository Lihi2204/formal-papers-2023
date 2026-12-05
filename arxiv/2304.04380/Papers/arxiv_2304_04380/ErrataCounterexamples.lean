module

/- Source paper attribution (adapted work):
Title: A sequential quadratic programming method for nonsmooth stochastic optimization with
upper-C^2 objective
Authors: Jingyi Wang, Ignacio Aravena, Cosmin G. Petra
Source: arXiv:2304.04380 (v1), https://arxiv.org/abs/2304.04380
Copyright: Copyright (c) 2023 Jingyi Wang, Ignacio Aravena, Cosmin G. Petra
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2304_04380.LineSearchBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Formal Counterexamples for Compiled-Source Discrepancies (`README.md#formalization-notes`)

Machine-checked counterexamples on genuine Euclidean and probability carriers for the
compiled-source discrepancies in `arXiv:2304.04380v1`:

1. `exists_limsup_pos_not_bddBelow_pos_counterexample`: `\limsup_{k → ∞} ν_k > 0` in Theorems 4.11
   and 5.2 does not bound `ν_k` away from `0` and permits `∑ ν_k a_k < ∞` with `a_k ↛ 0`.
2. `exists_cBeta_formula_counterexample`: the formula `c_β = π_u - π_l` in Lemma 4.8 fails to
   bound `E[βBar ⟪g - gBar, d⟫]` when `βBar ∈ [ν π_l, ν (π_u + μ_k)]` and `μ_k > 0`.
3. `exists_licq_at_x_unbounded_subproblem_multipliers_counterexample`: classical LICQ at `x_k`
   alone does not imply bounded subproblem multipliers `(λ^{k+1}, v_k)` when `x_k + d_k ∈ ∂C`
   fails subproblem LICQ (Lemmas 4.3 and 4.6).
4. `exists_adaptive_strict_ineq_zero_dir_counterexample`: the strict inequality `>` in eq. (5.3)
   of Lemma 5.1 fails at any stationary iterate `d_k = 0`, even with `cPhiAdaptive > 0` and a
   genuine probability space satisfying Assumption 5.1.
5. `exists_line_search_damped_beta_counterexample`: in Lemma 4.2 eq. (4.10), choosing
   `βBar_k = min(ν_k ζBar_k, ν_k (πBar_k + μ_k))` with `μ_k > 0` can violate `LineSearchCond`
   when `ζBar_k > πBar_k` and `βBar_k > πBar_k`.
6. `exists_monotone_max_penalty_not_eventually_const_counterexample`: the pure max update
   `θ_{k+1} = max(θ_k, ‖λ^{k+1}‖ + γ)` with bounded multipliers can increase strictly at every
   step without ever stabilizing to a constant (Lemmas 4.3, 4.6, and 4.7).

## Main declarations

* `Papers.«arxiv-2304.04380».exists_limsup_pos_not_bddBelow_pos_counterexample`
* `Papers.«arxiv-2304.04380».exists_cBeta_formula_counterexample`
* `Papers.«arxiv-2304.04380».exists_licq_at_x_unbounded_subproblem_multipliers_counterexample`
* `Papers.«arxiv-2304.04380».exists_adaptive_strict_ineq_zero_dir_counterexample`
* `Papers.«arxiv-2304.04380».exists_line_search_damped_beta_counterexample`
* `Papers.«arxiv-2304.04380».exists_monotone_max_penalty_not_eventually_const_counterexample`
-/

public section

namespace Papers.arxiv_2304_04380

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology Gradient

/-! ### Private Euclidean, Measure, and Variational Helpers -/

section Helpers

private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def e1_0 : E1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
private noncomputable def e2_0 : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
private noncomputable def e2_1 : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
private noncomputable def boolHalf : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

private lemma isProbabilityMeasure_boolHalf : IsProbabilityMeasure boolHalf := by
  constructor
  simp only [boolHalf, one_div, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private lemma integral_boolHalf (f : Bool → ℝ) :
    ∫ ω, f ω ∂boolHalf = (1 / 2 : ℝ) * (f false + f true) := by
  simp only [boolHalf, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac' _ _ (Measurable.of_discrete.stronglyMeasurable), smul_eq_mul]

private lemma e1_0_apply : e1_0 0 = 1 := by simp [e1_0, EuclideanSpace.single]

private lemma e1_0_norm : ‖e1_0‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e1_0_apply]

private lemma inner_e1_0 (w : E1) : ⟪e1_0, w⟫_ℝ = w 0 := by
  rw [PiLp.inner_apply]; simp [e1_0, EuclideanSpace.single]

private lemma e2_0_zero : e2_0 0 = 1 := by simp [e2_0, EuclideanSpace.single]
private lemma e2_0_one : e2_0 1 = 0 := by simp [e2_0, EuclideanSpace.single]
private lemma e2_1_zero : e2_1 0 = 0 := by simp [e2_1, EuclideanSpace.single]
private lemma e2_1_one : e2_1 1 = 1 := by simp [e2_1, EuclideanSpace.single]

private lemma inner_e2_0 (w : E2) : ⟪e2_0, w⟫_ℝ = w 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e2_0, EuclideanSpace.single]

private lemma inner_e2_1 (w : E2) : ⟪e2_1, w⟫_ℝ = w 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e2_1, EuclideanSpace.single]

private lemma norm_sq_e2 (w : E2) : ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma mem_closedBall_e2_iff (w : E2) :
    w ∈ Metric.closedBall (0 : E2) 1 ↔ (w 0) ^ 2 + (w 1) ^ 2 ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, ← norm_sq_e2]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg w], fun h ↦ by nlinarith [norm_nonneg w]⟩

private lemma e2_0_norm : ‖e2_0‖ = 1 := by
  have hsq : ‖e2_0‖ ^ 2 = 1 := by rw [norm_sq_e2]; simp [e2_0_zero, e2_0_one]
  nlinarith [norm_nonneg e2_0]

private lemma isWeaklyConcave_const_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    NonsmoothOptimization.IsWeaklyConcave 1 (fun _ : E ↦ (0 : ℝ)) := by
  have h0 : NonsmoothOptimization.IsWeaklyConvex 0 (-(fun _ : E ↦ (0 : ℝ))) := by
    rw [NonsmoothOptimization.isWeaklyConvex_iff]
    simpa using convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set E))
  exact h0.mono zero_le_one

private lemma clarkeGradSubdiff_const_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) :
    (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff (fun _ : E ↦ (0 : ℝ)) x := by
  have hstrict : HasStrictFDerivAt (fun _ : E ↦ (0 : ℝ)) (innerSL ℝ (0 : E)) x := by
    have h0 : (innerSL ℝ (0 : E)) = 0 := by ext w; simp
    rw [h0]; exact hasStrictFDerivAt_const (0 : ℝ) x
  rw [hstrict.clarkeGradSubdiff_eq_singleton]; rfl

private lemma grad_e1_sub_const (a : ℝ) (y : E1) : ∇ (fun z : E1 ↦ z 0 - a) y = e1_0 := by
  have hfun : (fun z : E1 ↦ z 0 - a) = fun z : E1 ↦ (innerSL ℝ e1_0) z - a := by
    ext z; simp [innerSL_apply_apply, inner_e1_0]
  have hfd : HasFDerivAt (fun z : E1 ↦ z 0 - a) (innerSL ℝ e1_0) y := by
    rw [hfun]; exact (innerSL ℝ e1_0).hasFDerivAt.sub_const a
  have hgr : HasGradientAt (fun z : E1 ↦ z 0 - a) e1_0 y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hdual : InnerProductSpace.toDual ℝ E1 e1_0 = innerSL ℝ e1_0 := by ext w; rfl
    rwa [hdual]
  exact hgr.gradient

private lemma hasLipschitzGradOn_e1_sub_const (a : ℝ) :
    HasLipschitzGradOn 0 (Metric.closedBall (0 : E1) 1) (fun (y : E1) (_ : Fin 1) ↦ y 0 - a) := by
  refine hasLipschitzGradOn_iff.mpr ⟨le_rfl, fun j ↦ ?_⟩
  fin_cases j
  refine ⟨fun y _ ↦ ?_, fun y _ z _ ↦ ?_⟩
  · have hfun : (fun w : E1 ↦ w 0 - a) = fun w : E1 ↦ (innerSL ℝ e1_0) w - a := by
      ext w; simp [innerSL_apply_apply, inner_e1_0]
    rw [hfun]; exact (innerSL ℝ e1_0).differentiableAt.sub_const a
  · rw [grad_e1_sub_const a y, grad_e1_sub_const a z, sub_self, norm_zero, zero_mul]

private lemma hasDerivAt_sq (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 2) (1 * t + t * 1) t := by
  convert (hasDerivAt_id t).mul (hasDerivAt_id t) using 1
  · ext s; simp [sq]
  · rfl

private lemma hasDerivAt_poly_c (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ 2 * (1 - s) ^ 2) (2 * t - 6 * t ^ 2 + 4 * t ^ 3) t := by
  have h2 : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) t :=
    (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
  have h3 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) ((0 - 1) * (1 - t) + (1 - t) * (0 - 1)) t := by
    convert h2.mul h2 using 1; ext s; simp [sq]
  convert (hasDerivAt_sq t).mul h3 using 1; ring

private lemma hasDerivAt_poly_c' (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 2 * s - 6 * s ^ 2 + 4 * s ^ 3) (2 - 12 * t + 12 * t ^ 2) t := by
  have hcube : HasDerivAt (fun s : ℝ ↦ s ^ 3) ((1 * t + t * 1) * t + t ^ 2 * 1) t := by
    have hpow : (fun s : ℝ ↦ s ^ 3) = fun s : ℝ ↦ s ^ 2 * s := by ext s; ring
    rw [hpow]; exact (hasDerivAt_sq t).mul (hasDerivAt_id t)
  convert (((hasDerivAt_id t).const_mul 2).sub ((hasDerivAt_sq t).const_mul 6)).add
    (hcube.const_mul 4) using 1
  · ext s; simp
  · ring

private lemma poly_c'_lipschitz_Icc {t s : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (hs : s ∈ Icc (-1 : ℝ) 1) :
    |(2 * t - 6 * t ^ 2 + 4 * t ^ 3) - (2 * s - 6 * s ^ 2 + 4 * s ^ 3)| ≤ 26 * |t - s| := by
  have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ ↦ 2 * u - 6 * u ^ 2 + 4 * u ^ 3)
    (f' := fun u : ℝ ↦ 2 - 12 * u + 12 * u ^ 2) (C := 26)
    (fun u _ ↦ (hasDerivAt_poly_c' u).hasDerivWithinAt)
    (fun u hu ↦ by rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [hu.1, hu.2]) hs ht
  simpa only [Real.norm_eq_abs] using h

private lemma hasFDerivAt_poly_c_e2 (y : E2) :
    HasFDerivAt (fun z : E2 ↦ z 1 + (z 0) ^ 2 * (1 - z 0) ^ 2)
      (innerSL ℝ (e2_1 + (2 * (y 0) - 6 * (y 0) ^ 2 + 4 * (y 0) ^ 3) • e2_0)) y := by
  have hfd1 : HasFDerivAt (fun z : E2 ↦ z 1) (innerSL ℝ e2_1) y := by
    have hz1 : (fun z : E2 ↦ z 1) = fun z : E2 ↦ (innerSL ℝ e2_1) z := by
      ext z; simp [innerSL_apply_apply, inner_e2_1]
    rw [hz1]; exact (innerSL ℝ e2_1).hasFDerivAt
  have hfd0 : HasFDerivAt (fun z : E2 ↦ z 0) (innerSL ℝ e2_0) y := by
    have hz0 : (fun z : E2 ↦ z 0) = fun z : E2 ↦ (innerSL ℝ e2_0) z := by
      ext z; simp [innerSL_apply_apply, inner_e2_0]
    rw [hz0]; exact (innerSL ℝ e2_0).hasFDerivAt
  have hcomp : HasFDerivAt (fun z : E2 ↦ (z 0) ^ 2 * (1 - z 0) ^ 2)
      ((2 * (y 0) - 6 * (y 0) ^ 2 + 4 * (y 0) ^ 3) • innerSL ℝ e2_0) y := by
    convert HasDerivAt.comp_hasFDerivAt y (hasDerivAt_poly_c (y 0)) hfd0 using 1; rfl
  have hlin : innerSL ℝ e2_1 + (2 * (y 0) - 6 * (y 0) ^ 2 + 4 * (y 0) ^ 3) • innerSL ℝ e2_0 =
      innerSL ℝ (e2_1 + (2 * (y 0) - 6 * (y 0) ^ 2 + 4 * (y 0) ^ 3) • e2_0) := by
    ext w; simp [innerSL_apply_apply]
  rw [← hlin]; exact hfd1.add hcomp

private lemma grad_poly_c_e2 (y : E2) :
    ∇ (fun z : E2 ↦ z 1 + (z 0) ^ 2 * (1 - z 0) ^ 2) y =
      e2_1 + (2 * (y 0) - 6 * (y 0) ^ 2 + 4 * (y 0) ^ 3) • e2_0 := by
  have hgr : HasGradientAt (fun z : E2 ↦ z 1 + (z 0) ^ 2 * (1 - z 0) ^ 2)
      (e2_1 + (2 * (y 0) - 6 * (y 0) ^ 2 + 4 * (y 0) ^ 3) • e2_0) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hdual : InnerProductSpace.toDual ℝ E2
        (e2_1 + (2 * (y 0) - 6 * (y 0) ^ 2 + 4 * (y 0) ^ 3) • e2_0) =
        innerSL ℝ (e2_1 + (2 * (y 0) - 6 * (y 0) ^ 2 + 4 * (y 0) ^ 3) • e2_0) := by ext w; rfl
    rw [hdual]; exact hasFDerivAt_poly_c_e2 y
  exact hgr.gradient

private lemma hasLipschitzGradOn_poly_c_e2 :
    HasLipschitzGradOn 26 (Metric.closedBall (0 : E2) 1)
      (fun (y : E2) (_ : Fin 1) ↦ y 1 + (y 0) ^ 2 * (1 - y 0) ^ 2) := by
  refine hasLipschitzGradOn_iff.mpr ⟨by norm_num, fun j ↦ ?_⟩
  fin_cases j
  refine ⟨fun y _ ↦ (hasFDerivAt_poly_c_e2 y).differentiableAt, fun y hy z hz ↦ ?_⟩
  have hy_sq := (mem_closedBall_e2_iff y).mp hy
  have hz_sq := (mem_closedBall_e2_iff z).mp hz
  have hy0 : y 0 ∈ Icc (-1 : ℝ) 1 :=
    ⟨by nlinarith [sq_nonneg (y 1)], by nlinarith [sq_nonneg (y 1)]⟩
  have hz0 : z 0 ∈ Icc (-1 : ℝ) 1 :=
    ⟨by nlinarith [sq_nonneg (z 1)], by nlinarith [sq_nonneg (z 1)]⟩
  rw [grad_poly_c_e2 y, grad_poly_c_e2 z]
  have hsub : (e2_1 + (2 * (y 0) - 6 * (y 0) ^ 2 + 4 * (y 0) ^ 3) • e2_0) -
      (e2_1 + (2 * (z 0) - 6 * (z 0) ^ 2 + 4 * (z 0) ^ 3) • e2_0) =
      ((2 * (y 0) - 6 * (y 0) ^ 2 + 4 * (y 0) ^ 3) -
        (2 * (z 0) - 6 * (z 0) ^ 2 + 4 * (z 0) ^ 3)) • e2_0 := by module
  rw [hsub, norm_smul, Real.norm_eq_abs, e2_0_norm, mul_one]
  have hcoord : |y 0 - z 0| ≤ ‖y - z‖ := by
    have hcs := abs_real_inner_le_norm e2_0 (y - z)
    rw [inner_e2_0, e2_0_norm, one_mul] at hcs; simpa using hcs
  exact (poly_c'_lipschitz_Icc hy0 hz0).trans (mul_le_mul_of_nonneg_left hcoord (by norm_num))

private lemma hasSubproblemLICQ_poly_c_e2 :
    HasSubproblemLICQ (fun y : E2 ↦ fun _ : Fin 1 ↦ y 1 + (y 0) ^ 2 * (1 - y 0) ^ 2)
      (Metric.closedBall (0 : E2) 1) 0 (0 + e2_0) := by
  rw [hasSubproblemLICQ_iff, zero_add]
  intro lam v hv hstat
  simp only [Fin.sum_univ_one, grad_poly_c_e2 0] at hstat
  have hgrad0 : e2_1 + (2 * ((0 : E2) 0) - 6 * ((0 : E2) 0) ^ 2 +
      4 * ((0 : E2) 0) ^ 3) • e2_0 = e2_1 := by simp
  rw [hgrad0] at hstat
  have hv_eq : v = -(lam 0) • e2_1 := by
    calc v = (lam 0 • e2_1 + v) - lam 0 • e2_1 := by module
      _ = 0 - lam 0 • e2_1 := by rw [hstat]
      _ = -(lam 0) • e2_1 := by module
  let pPlus : E2 := (1 / 2 : ℝ) • e2_0 + (1 / 2 : ℝ) • e2_1
  let pMinus : E2 := (1 / 2 : ℝ) • e2_0 - (1 / 2 : ℝ) • e2_1
  have hpPlus_mem : pPlus ∈ Metric.closedBall (0 : E2) 1 := by
    rw [mem_closedBall_e2_iff]; simp [pPlus, e2_0_zero, e2_0_one, e2_1_zero, e2_1_one]; norm_num
  have hpMinus_mem : pMinus ∈ Metric.closedBall (0 : E2) 1 := by
    rw [mem_closedBall_e2_iff]; simp [pMinus, e2_0_zero, e2_0_one, e2_1_zero, e2_1_one]; norm_num
  have h1 := hv.2 pPlus hpPlus_mem
  have h2 := hv.2 pMinus hpMinus_mem
  rw [hv_eq, neg_smul, inner_neg_left, real_inner_smul_left, inner_sub_right,
    inner_e2_1, inner_e2_1] at h1 h2
  simp only [pPlus, pMinus, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    e2_0_one, e2_1_one, mul_zero, mul_one, zero_add, zero_sub] at h1 h2
  have hlam0 : lam 0 = 0 := by linarith
  refine ⟨funext fun j ↦ ?_, by simp [hv_eq, hlam0]⟩
  fin_cases j; exact hlam0

end Helpers

/-! ### 1. Counterexamples for Compiled-Source Discrepancies -/

/-- **Counterexample 1 (`README.md#formalization-notes`, Theorems 4.11 & 5.2 `\limsup ν_k > 0`
hypothesis)**:
there exists a sequence `ν : ℕ → ℝ` satisfying `ν k ∈ (0, 1]` for all `k` and
`∀ c < 1, ∃ᶠ k, c < ν k` (so `\limsup ν_k = 1 > 0`), yet `¬ ∃ c_ν > 0, ∀ k, c_ν ≤ ν k`, and
there exists a nonnegative sequence `a : ℕ → ℝ` (`‖dBar_k‖^2`) such that
`∑ k, ν k * a k < ∞` while `∑ k, a k = ∞` and `¬ Tendsto a atTop (𝓝 0)`. -/
theorem exists_limsup_pos_not_bddBelow_pos_counterexample :
    ∃ (ν a : ℕ → ℝ),
      (∀ k, 0 < ν k ∧ ν k ≤ 1) ∧
      (∀ c : ℝ, c < 1 → ∃ᶠ k in atTop, c < ν k) ∧
      (¬ ∃ cν > (0 : ℝ), ∀ k, cν ≤ ν k) ∧
      (∀ k, 0 ≤ a k) ∧
      Summable (fun k ↦ ν k * a k) ∧
      ¬ Summable a ∧
      ¬ Tendsto a atTop (𝓝 0) := by
  let ν : ℕ → ℝ := fun k ↦ if Even k then 1 else (1 / 2 : ℝ) ^ k
  let a : ℕ → ℝ := fun k ↦ if Even k then 0 else 1
  refine ⟨ν, a, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; dsimp only [ν]; split_ifs
    · exact ⟨zero_lt_one, le_rfl⟩
    · exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  · intro c hc; rw [frequently_atTop]; intro N; refine ⟨2 * N, by omega, ?_⟩; simp [ν, hc]
  · rintro ⟨cν, hcν_pos, hcν⟩
    have htend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hcν_pos)).exists
    have hodd : ¬ Even (2 * N + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨N, rfl⟩
    have hle1 : cν ≤ (1 / 2 : ℝ) ^ (2 * N + 1) := by simpa [ν, hodd] using hcν (2 * N + 1)
    have hle2 : (1 / 2 : ℝ) ^ (2 * N + 1) ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  · intro k; dsimp only [a]; split_ifs <;> norm_num
  · have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hgeom
    · dsimp only [ν, a]; split_ifs <;> positivity
    · dsimp only [ν, a]; split_ifs <;> simp [pow_nonneg]
  · intro hsum
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero) (1 / 2) (by norm_num)
    have hodd : ¬ Even (2 * N + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨N, rfl⟩
    have hdist := hN (2 * N + 1) (by omega)
    simp only [a, hodd, ↓reduceIte, Real.dist_eq, sub_zero, abs_one] at hdist; norm_num at hdist
  · intro hlim
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (1 / 2) (by norm_num)
    have hodd : ¬ Even (2 * N + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨N, rfl⟩
    have hdist := hN (2 * N + 1) (by omega)
    simp only [a, hodd, ↓reduceIte, Real.dist_eq, sub_zero, abs_one] at hdist; norm_num at hdist

/-- **Counterexample 2 (`README.md#formalization-notes`, Lemma 4.8 `c_β = π_u - π_l` formula)**:
when `π_l = π_u = 1 / 2` and `μ_k = 1 / 2` (all in `(0, 1]`), the printed formula
`c_β = π_u - π_l` equals `0` and strictly underestimates `E[βBar ⟪g - gBar, d⟫]` on a fair-coin
unbiased stochastic subgradient with `βBar ∈ [ν π_l, ν (π_u + μ_k)]`. -/
theorem exists_cBeta_formula_counterexample :
    let πl : ℝ := 1 / 2
    let πu : ℝ := 1 / 2
    let mu : ℝ := 1 / 2
    let ν : ℝ := 1
    let M : ℝ := 1
    let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)
    let g : Bool → ℝ := fun _ ↦ 0
    let gBar : Bool → ℝ := fun ω ↦ if ω then -1 else 1
    let d : Bool → ℝ := fun _ ↦ 1
    let βBar : Bool → ℝ := fun ω ↦ if ω then ν * (πu + mu) else ν * πl
    IsProbabilityMeasure μ ∧
    (∀ ω, ν * πl ≤ βBar ω ∧ βBar ω ≤ ν * (πu + mu)) ∧
    (∫ ω, gBar ω ∂μ = 0) ∧
    (∫ ω, (gBar ω - g ω) ^ 2 ∂μ ≤ M) ∧
    (πu - πl) * ν * Real.sqrt M * ‖d true‖ < ∫ ω, βBar ω * ((g ω - gBar ω) * d ω) ∂μ := by
  dsimp only
  have hμ : (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true) = boolHalf := rfl
  rw [hμ]
  refine ⟨isProbabilityMeasure_boolHalf, ?_, ?_, ?_, ?_⟩
  · intro ω; cases ω <;> norm_num
  · rw [integral_boolHalf]; norm_num
  · rw [integral_boolHalf]; norm_num
  · rw [integral_boolHalf]; norm_num

/-- **Counterexample 3 (`README.md#formalization-notes`, Lemma 4.3 LICQ at `x_k` vs subproblem
LICQ)**:
on the genuine compact convex interval `C = [-1, 1] ⊂ ℝ` (in `EuclideanSpace ℝ (Fin 1)`) with
smooth linear equality constraint `c(x) = x 0 - 1` (`H = 0`), constant objective `r(x) = 0`,
and constant iterate `x_k = 0 ∈ interior C`, classical LICQ `HasConstrainedLICQ c C 0` holds at the
unique accumulation point `0` of `{x_k}`, every subproblem is feasible with unique primal step
`d_k = 1` (`x_k + d_k = 1 ∈ ∂C`), yet `lam k = -(k + 1)` forms an unbounded sequence of valid
subproblem KKT multipliers satisfying `IsEqConsSubproblemKKT`. -/
theorem exists_licq_at_x_unbounded_subproblem_multipliers_counterexample :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 1))) (r : EuclideanSpace ℝ (Fin 1) → ℝ)
      (c : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ)
      (x g d v : ℕ → EuclideanSpace ℝ (Fin 1)) (lam : ℕ → Fin 1 → ℝ),
      IsCompact C ∧ Convex ℝ C ∧
      NonsmoothOptimization.IsWeaklyConcave 1 r ∧ LipschitzWith 1 r ∧
      HasLipschitzGradOn 0 C c ∧
      (∀ k, x k = 0) ∧
      (∀ k, g k ∈ VariationalAnalysis.clarkeGradSubdiff r (x k)) ∧
      HasConstrainedLICQ c C 0 ∧
      (∀ k, IsEqConsSubproblemKKT c C (x k) (g k) 1 (d k) (lam k) (v k)) ∧
      (¬ ∃ M : ℝ, ∀ k, ‖lam k‖ ≤ M) := by
  let C : Set E1 := Metric.closedBall 0 1
  let r : E1 → ℝ := fun _ ↦ 0
  let c : E1 → Fin 1 → ℝ := fun y _ ↦ y 0 - 1
  have hr_lip : LipschitzWith 1 r := by
    rw [lipschitzWith_iff_dist_le_mul]; intro _ _; simp [r]
  have hlicq0 : HasConstrainedLICQ c C 0 := by
    have h0_int : (0 : E1) ∈ interior C := by
      rw [mem_interior_iff_mem_nhds]; exact Metric.closedBall_mem_nhds 0 zero_lt_one
    rw [hasConstrainedLICQ_iff_linearIndependent_of_mem_interior h0_int,
      Fintype.linearIndependent_iff]
    intro a hsum j; fin_cases j
    simp only [Fin.sum_univ_one] at hsum
    rw [grad_e1_sub_const 1 0] at hsum
    simpa [e1_0_apply] using congrArg (fun z : E1 ↦ z 0) hsum
  have he0_mem : e1_0 ∈ C := by simp [C, Metric.mem_closedBall, dist_zero_right, e1_0_norm]
  have he0_normal : e1_0 ∈ VariationalAnalysis.convexNormalCone C e1_0 := by
    refine ⟨he0_mem, fun y hy ↦ ?_⟩
    have hy1 : ‖y‖ ≤ 1 := by simpa [C, Metric.mem_closedBall, dist_zero_right] using hy
    have hinner : ⟪e1_0, y - e1_0⟫_ℝ = ⟪e1_0, y⟫_ℝ - ‖e1_0‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    have hcs : ⟪e1_0, y⟫_ℝ ≤ ‖e1_0‖ * ‖y‖ :=
      le_trans (le_abs_self _) (abs_real_inner_le_norm e1_0 y)
    rw [hinner, e1_0_norm] at *; linarith
  let x : ℕ → E1 := fun _ ↦ 0
  let g : ℕ → E1 := fun _ ↦ 0
  let d : ℕ → E1 := fun _ ↦ e1_0
  let lam : ℕ → Fin 1 → ℝ := fun k _ ↦ -((k : ℝ) + 1)
  let v : ℕ → E1 := fun k ↦ (k : ℝ) • e1_0
  refine ⟨C, r, c, x, g, d, v, lam, isCompact_closedBall 0 1, convex_closedBall 0 1,
    isWeaklyConcave_const_zero, hr_lip, hasLipschitzGradOn_e1_sub_const 1, fun _ ↦ rfl,
    fun k ↦ clarkeGradSubdiff_const_zero (x k), hlicq0, ?_, ?_⟩
  · intro k
    refine isEqConsSubproblemKKT_iff.mpr
      ⟨by simp [x, C], by simpa [x, d] using he0_mem, fun j ↦ ?_, ?_, ?_⟩
    · fin_cases j
      change c 0 0 + ⟪∇ (fun z : E1 ↦ c z 0) 0, e1_0⟫_ℝ = 0
      rw [grad_e1_sub_const 1 0, inner_e1_0]; simp [c, e1_0_apply]
    · simpa [x, d, v] using
        VariationalAnalysis.smul_mem_convexNormalCone (Nat.cast_nonneg k) he0_normal
    · change (0 : E1) + (1 : ℝ) • e1_0 +
          (∑ j : Fin 1, lam k j • ∇ (fun z : E1 ↦ c z j) 0) + (k : ℝ) • e1_0 = 0
      simp only [Fin.sum_univ_one, zero_add, one_smul, lam]; rw [grad_e1_sub_const 1 0]; module
  · rintro ⟨M, hM⟩
    obtain ⟨k, hk⟩ := exists_nat_gt M
    have hle := hM k
    have hcoord : |lam k 0| ≤ ‖lam k‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (lam k) 0
    have hval : |lam k 0| = (k : ℝ) + 1 := by
      simp only [lam, abs_neg]; exact abs_of_pos (by positivity)
    linarith

/-- **Counterexample 4 (`README.md#formalization-notes`, Lemma 5.1 strict inequality `>` when
`d_k = 0`)**:
at a stationary iterate `x_k` with `d_k = 0`, Assumption 5.1 forces `gBar_k = g_k` a.s. and
`dBar_k = 0` a.s., so `meritFun r c x_k θBar_k - meritFun r c (x_k + βBar_k • dBar_k) θBar_k = 0`
while `cPhiAdaptive (1 / 2) 1 1 (1 / 100) 4 0 > 0`, refuting the strict inequality `>` in eq. (5.3)
of Lemma 5.1. -/
theorem exists_adaptive_strict_ineq_zero_dir_counterexample :
    ∃ (r : EuclideanSpace ℝ (Fin 1) → ℝ) (c : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ)
      (C : Set (EuclideanSpace ℝ (Fin 1))) (x g d : EuclideanSpace ℝ (Fin 1))
      (lam : Fin 1 → ℝ) (v : EuclideanSpace ℝ (Fin 1))
      (μ : Measure Bool) (gBar : Bool → EuclideanSpace ℝ (Fin 1)),
      let θ : ℝ := 1
      let α : ℝ := 4
      let ηβ : ℝ := 1 / 2
      let ν : ℝ := 1
      let η : ℝ := 1 / 100
      let cφ : ℝ := cPhiAdaptive ηβ 1 1 η α 0
      IsProbabilityMeasure μ ∧
      IsCompact C ∧ Convex ℝ C ∧
      NonsmoothOptimization.IsWeaklyConcave 1 r ∧ Continuous r ∧
      HasLipschitzGradOn 0 C c ∧
      0 < cφ ∧
      g ∈ VariationalAnalysis.clarkeGradSubdiff r x ∧
      IsEqConsSubproblemKKT c C x g α d lam v ∧
      d = 0 ∧
      (∀ ω, gBar ω = 0) ∧
      (μ[gBar | ⊥] =ᵐ[μ] fun _ ↦ g) ∧
      (μ[fun ω ↦ ‖gBar ω - g‖ ^ 2 | ⊥] ≤ᵐ[μ] fun _ ↦ η * α * ‖d‖ ^ 2) ∧
      ¬ (cφ * ν * ‖d‖ ^ 2 < meritFun r c x θ - meritFun r c (x + ν • d) θ) := by
  let r : E1 → ℝ := fun _ ↦ 0
  let c : E1 → Fin 1 → ℝ := fun y _ ↦ y 0 - 0
  let C : Set E1 := Metric.closedBall 0 1
  let gBar : Bool → E1 := fun _ ↦ 0
  have hcphi_pos : 0 < cPhiAdaptive (1 / 2) 1 1 (1 / 100) 4 0 := by
    rw [cPhiAdaptive_def]
    have hsqrt : Real.sqrt ((1 / 100 : ℝ) * 4) = 1 / 5 := by
      have hsq : (1 / 100 : ℝ) * 4 = (1 / 5 : ℝ) ^ 2 := by norm_num
      rw [hsq, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]; norm_num
  refine ⟨r, c, C, 0, 0, 0, 0, 0, boolHalf, gBar,
    isProbabilityMeasure_boolHalf, isCompact_closedBall 0 1, convex_closedBall 0 1,
    isWeaklyConcave_const_zero, continuous_const, hasLipschitzGradOn_e1_sub_const 0, hcphi_pos,
    clarkeGradSubdiff_const_zero 0, ?_, rfl, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · refine isEqConsSubproblemKKT_iff.mpr ⟨by simp [C], by simp [C], fun j ↦ ?_,
      VariationalAnalysis.zero_mem_convexNormalCone (by simp [C]), by simp⟩
    fin_cases j; simp [c]
  · change boolHalf[(0 : Bool → E1) | ⊥] =ᵐ[boolHalf] 0; rw [condExp_zero]
  · have hzero : (fun ω : Bool ↦ ‖gBar ω - (0 : E1)‖ ^ 2) = (0 : Bool → ℝ) := by
      ext ω; simp [gBar]
    rw [hzero, condExp_zero]; exact Eventually.of_forall fun _ ↦ by simp
  · simp

/-- **Counterexample 5 (`README.md#formalization-notes`, Lemma 4.2 eq. 4.10 damped step `βBar_k`)**:
on `C = closedBall 0 1 ⊂ ℝ^2` with `r(y) = -(y 0)` and `c(y) 0 = y 1 + (y 0)^2 (1 - y 0)^2`
(`H = 26`), backtracking line search terminates at `ζBar = 1` (`c(e_0) = 0`), so
`βBar = min(ν * 1, ν * (πBar + 1)) = 1 / 2` for `ν = 1 / 2, μ = 1`, yet `LineSearchCond` fails at
`βBar = 1 / 2` because `c((1 / 2) e_0) = 1 / 16 > 1 / 20`. -/
theorem exists_line_search_damped_beta_counterexample :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2))) (r : EuclideanSpace ℝ (Fin 2) → ℝ)
      (c : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ)
      (x g d : EuclideanSpace ℝ (Fin 2)),
      let α : ℝ := 1
      let ηβ : ℝ := 1 / 5
      let θ : ℝ := 1
      let ν : ℝ := 1 / 2
      let mu : ℝ := 1
      let ζBar : ℝ := 1
      let βBar : ℝ := min (ν * ζBar) (ν * (piThreshold ηβ α 26 θ 1 + mu))
      IsCompact C ∧ Convex ℝ C ∧
      NonsmoothOptimization.IsWeaklyConcave 1 r ∧ LipschitzWith 1 r ∧
      HasLipschitzGradOn 26 C c ∧
      g ∈ VariationalAnalysis.clarkeGradSubdiff r x ∧
      HasSubproblemLICQ c C x (x + d) ∧
      IsEqConsSubproblemKKT c C x g α d 0 0 ∧
      LineSearchCond c x d 0 θ α ηβ ζBar ∧
      βBar = 1 / 2 ∧
      ¬ LineSearchCond c x d 0 θ α ηβ βBar := by
  let C : Set E2 := Metric.closedBall 0 1
  let r : E2 → ℝ := fun y ↦ -(y 0)
  let c : E2 → Fin 1 → ℝ := fun y _ ↦ y 1 + (y 0) ^ 2 * (1 - y 0) ^ 2
  have hr_wc : NonsmoothOptimization.IsWeaklyConcave 1 r := by
    have h0 : NonsmoothOptimization.IsWeaklyConvex 0 (-r) := by
      rw [NonsmoothOptimization.isWeaklyConvex_iff]
      have hlin : (fun x : E2 ↦ (-r) x + 0 / 2 * ‖x‖ ^ 2) = (innerSL ℝ e2_0).toLinearMap := by
        ext y; simp [r, inner_e2_0]
      rw [hlin]; exact (innerSL ℝ e2_0).toLinearMap.convexOn convex_univ
    exact h0.mono zero_le_one
  have hr_lip : LipschitzWith 1 r := by
    rw [lipschitzWith_iff_dist_le_mul]; intro y z
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, norm_sub_rev]
    have hcs := abs_real_inner_le_norm e2_0 (z - y)
    rw [inner_e2_0, e2_0_norm, one_mul] at hcs; simpa [r, sub_eq_add_neg, add_comm] using hcs
  have hg_mem : -e2_0 ∈ VariationalAnalysis.clarkeGradSubdiff r 0 := by
    have hr_eq : r = innerSL ℝ (-e2_0) := by ext y; simp [r, inner_e2_0]
    have hstrict : HasStrictFDerivAt r (innerSL ℝ (-e2_0)) 0 := by
      rw [hr_eq]; exact (innerSL ℝ (-e2_0)).hasStrictFDerivAt
    rw [hstrict.clarkeGradSubdiff_eq_singleton]; rfl
  have he2_0_mem : e2_0 ∈ C := by simp [C, Metric.mem_closedBall, dist_zero_right, e2_0_norm]
  have hkkt : IsEqConsSubproblemKKT c C 0 (-e2_0) 1 e2_0 0 0 := by
    refine isEqConsSubproblemKKT_iff.mpr ⟨by simp [C], by simpa using he2_0_mem, fun j ↦ ?_,
      VariationalAnalysis.zero_mem_convexNormalCone (by simpa using he2_0_mem), ?_⟩
    · fin_cases j
      change c 0 0 + ⟪∇ (fun z : E2 ↦ c z 0) 0, e2_0⟫_ℝ = 0
      rw [grad_poly_c_e2 0]; simp [c, inner_e2_1, e2_0_one]
    · simp
  have hls_one : LineSearchCond c 0 e2_0 0 1 1 (1 / 5) 1 := by
    rw [lineSearchCond_iff, l1Norm_def, l1Norm_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [c, e2_0_zero, e2_0_one, e2_0_norm]
  have hβBar_eq : min ((1 / 2 : ℝ) * 1) ((1 / 2 : ℝ) * (piThreshold (1 / 5) 1 26 1 1 + 1)) =
      1 / 2 := by
    have hpi_pos := (piThreshold_pos_and_le_one (1 / 5) 1 26 1 1).1
    have hle : (1 / 2 : ℝ) * 1 ≤ (1 / 2 : ℝ) * (piThreshold (1 / 5) 1 26 1 1 + 1) := by linarith
    rw [min_eq_left hle]; norm_num
  have hls_half : ¬ LineSearchCond c 0 e2_0 0 1 1 (1 / 5) (1 / 2) := by
    rw [lineSearchCond_iff, l1Norm_def, l1Norm_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [c, e2_0_zero, e2_0_one, e2_0_norm]; norm_num
  refine ⟨C, r, c, 0, -e2_0, e2_0, isCompact_closedBall 0 1, convex_closedBall 0 1,
    hr_wc, hr_lip, hasLipschitzGradOn_poly_c_e2, hg_mem, hasSubproblemLICQ_poly_c_e2,
    hkkt, hls_one, hβBar_eq, ?_⟩
  rw [hβBar_eq]; exact hls_half

/-- **Counterexample 6 (`README.md#formalization-notes`, Lemmas 4.3, 4.6, and 4.7 penalty
stabilization)**:
with bounded multipliers `λ^{k+1}_0 = 1 - 2^{-(k+1)}`, the pure max update
`θ_{k+1} = max(θ_k, ‖λ^{k+1}‖ + 1)` yields `θ_k = 2 - 2^{-k} ≤ 2`, which increases strictly at
every iteration (`θ_k < θ_{k+1}`) and never becomes eventually constant. -/
theorem exists_monotone_max_penalty_not_eventually_const_counterexample :
    ∃ (lam : ℕ → Fin 1 → ℝ) (θ : ℕ → ℝ),
      (∀ k, ‖lam (k + 1)‖ ≤ 1) ∧
      (∀ k, θ (k + 1) = max (θ k) (‖lam (k + 1)‖ + 1)) ∧
      (∀ k, θ k ≤ 2) ∧
      (∀ k, θ k < θ (k + 1)) ∧
      ¬ ∃ N : ℕ, ∀ k ≥ N, θ k = θ N := by
  let lam : ℕ → Fin 1 → ℝ := fun k _ ↦ 1 - (1 / 2 : ℝ) ^ k
  let θ : ℕ → ℝ := fun k ↦ 2 - (1 / 2 : ℝ) ^ k
  have hpow_pos : ∀ k : ℕ, 0 < (1 / 2 : ℝ) ^ k := fun _ ↦ by positivity
  have hpow_le : ∀ k : ℕ, (1 / 2 : ℝ) ^ k ≤ 1 := fun _ ↦ pow_le_one₀ (by norm_num) (by norm_num)
  have hlam_norm : ∀ k : ℕ, ‖lam k‖ = 1 - (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hnn : 0 ≤ 1 - (1 / 2 : ℝ) ^ k := by linarith [hpow_le k]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg hnn]; intro j; fin_cases j
      simp only [lam, Real.norm_eq_abs]; exact (abs_of_nonneg hnn).le
    · have h0 := norm_le_pi_norm (lam k) 0
      simp only [lam, Real.norm_eq_abs] at h0; exact (le_abs_self _).trans h0
  have hstrict : ∀ k : ℕ, θ k < θ (k + 1) := fun k ↦ by
    dsimp only [θ]; have hp := hpow_pos k
    have hnext : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k * (1 / 2) := pow_succ _ _; linarith
  refine ⟨lam, θ, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, hstrict, ?_⟩
  · rw [hlam_norm (k + 1)]; linarith [hpow_pos (k + 1)]
  · rw [hlam_norm (k + 1)]
    have hmax : max (θ k) ((1 - (1 / 2 : ℝ) ^ (k + 1)) + 1) = max (θ k) (θ (k + 1)) := by
      congr 1; dsimp only [θ]; ring
    rw [hmax, max_eq_right (hstrict k).le]
  · dsimp only [θ]; linarith [hpow_pos k]
  · rintro ⟨N, hN⟩; have heq := hN (N + 1) (Nat.le_succ N); linarith [hstrict N]

end Papers.arxiv_2304_04380
